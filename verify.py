"""Offline verifier for the subexponential bound, Python 3.10+.

Inputs: a local copy of Brofos's erdos-451 at the documented revision,
a Lean 4.35.0 toolchain, and the matching Mathlib build. This script never
calls git or lake. Each run creates a new output directory.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import hashlib
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parent
UPSTREAM_DIGEST = "61578c03d47a6a8db9cb1cc54737f40018493672c2e2cc55ce53e0fe85b9b344"
LAKE_MANIFEST = "6baa1d13768e2174aacc2ac325b9c27275d0198d55883f3d203a4ceebcd45bb7"
VERSION = "eb6cafb7290e8bd5f2937522d8d804f58f02bafc"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
TARGETS = ["Good1095." + name for name in (
    "minimum", "upper_bound", "log_limit", "root_limit", "ecklund_erdos_selfridge_1974_four")]
IMPORT = re.compile(r"^\s*(?:(?:public|private|meta|all)\s+)*import\s+"
                    r"(?:(?:all|meta)\s+)?([A-Za-z_][\w.]+)", re.M)


def require(test, msg):
    if not test:
        raise RuntimeError(msg)


def digest(path):
    return hashlib.sha256(path.read_bytes().replace(b"\r\n", b"\n")).hexdigest()


def sources(upstream):
    where = {"Good1095": ROOT / "lean", "Audit": ROOT / "lean",
             "Erdos451": upstream / "shared", "OAI": upstream / "vendor"}
    deps = {}
    files = {}

    def visit(mod):
        if mod in files:
            return
        folder = where[mod.split(".")[0]]
        rel = Path(*mod.split(".")).with_suffix(".lean")
        src = folder / rel
        files[mod] = (folder, rel)
        code = src.read_text(encoding="utf8")
        deps[mod] = {x for x in IMPORT.findall(code) if x.split(".")[0] in where}
        for x in deps[mod]:
            visit(x)

    visit("Audit")
    d = hashlib.sha256()
    for m, (folder, rel) in sorted(files.items()):
        if m.startswith(("Erdos451.", "OAI.")):
            d.update((m + " " + digest(folder / rel) + "\n").encode())
    require(d.hexdigest() == UPSTREAM_DIGEST, "The upstream source closure differs from the pin")
    require(len(files) == 673, f"Unexpected source closure ({len(files)} modules)")
    return files, deps


def audit(report):
    code = (ROOT / "lean" / "Audit.lean").read_text(encoding="utf8")
    queries = set(re.findall(r"^#print axioms ([\w.]+)", code, re.M))
    require(len(queries) == 15 and set(TARGETS) <= queries, "Unexpected audit targets")
    results = re.findall(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", report)
    require(len(results) == len(queries) and {m for m, _ in results} == queries,
            "Incomplete axiom audit")
    for mod, raw in results:
        names = {name.strip() for name in raw.split(",") if name.strip()}
        require(names <= AXIOMS, f"Additional axioms in {mod}: {names - AXIOMS}")
    print(report)
    print("Axiom checks passed for", len(results), "declarations.", flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("upstream", type=Path, help="Root directory of erdos-451")
    p.add_argument("--mathlib", type=Path, help="Mathlib source directory with a populated .lake")
    p.add_argument("--lean-bin", type=Path, required=True, help="Toolchain directory containing lean")
    p.add_argument("--output", type=Path, default=Path("check1095"), help="A new directory")
    p.add_argument("--workers", type=int, default=3, choices=range(1, 17))
    p.add_argument("--replay", action="store_true", help="Export and recheck the final proof terms")
    args = p.parse_args()
    up = args.upstream.resolve() / "lean"
    dest = args.output.resolve()
    require(not dest.exists(), f"Please choose a new output directory. Already exists: {dest}")
    tools = args.lean_bin.resolve()
    suffix = ".exe" if os.name == "nt" else ""
    lean = tools / ("lean" + suffix)
    env = os.environ.copy()
    env["PATH"] = str(tools) + os.pathsep + env.get("PATH", "")
    env["LEAN_NUM_THREADS"] = "2"
    ml = args.mathlib.resolve() if args.mathlib else up / ".lake/packages/mathlib"
    subdirs = {ml / ".lake/packages", up / ".lake/packages"}
    libs = [ml / ".lake/build/lib/lean"]
    for subdir in sorted(subdirs):
        if subdir.is_dir():
            libs.extend(path / ".lake/build/lib/lean" for path in sorted(subdir.iterdir())
                        if path.is_dir() and path.resolve() != ml)
    require((libs[0] / "Mathlib/Init.olean").is_file(), "Mathlib oleans missing")
    require(digest(up / "lake-manifest.json") == LAKE_MANIFEST, "Wrong upstream manifest")
    env["LEAN_PATH"] = os.pathsep.join(map(str, [dest] + [p for p in libs if p.is_dir()]))
    version = subprocess.check_output([lean, "--version"], env=env, text=True).strip()
    require("4.35.0" in version and VERSION in version, "Wrong Lean version: " + version)
    print(version, flush=True)
    files, deps = sources(up)
    print("Found 658 pinned external modules, 14 proof modules and one audit.", flush=True)
    dest.mkdir(parents=True)
    logs = dest / "reports"
    logs.mkdir()
    start = time.monotonic()

    def compile_one(m):
        folder, rel = files[m]
        out = dest / rel.with_suffix(".olean")
        out.parent.mkdir(parents=True, exist_ok=True)
        cmd = [lean, "-j2", "-R", ".", "--trust=0"]
        if m.startswith("OAI."):
            cmd.append("-DautoImplicit=false")
        cmd.extend(["-o", out, rel])
        proc = subprocess.run(cmd, env=env, cwd=folder, stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        text = proc.stdout.decode("utf8", "replace")
        (logs / (m + ".txt")).write_bytes(proc.stdout)
        require(proc.returncode == 0 and out.exists(), f"Build failed: {m}\n{text[-2000:]}")
        require("declaration uses 'sorry'" not in text, "Proof gap in " + m)
        if m == "Audit":
            audit(text)

    done, running = set(), {}
    with ThreadPoolExecutor(args.workers) as pool:
        while len(done) < len(files):
            ready = sorted(m for m in files.keys() - done - set(running.values()) if deps[m] <= done)
            for m in ready[:args.workers-len(running)]:
                running[pool.submit(compile_one, m)] = m
            require(running, "Blocked dependency graph")
            completed, _ = wait(running, return_when=FIRST_COMPLETED)
            for f in completed:
                m = running.pop(f)
                f.result()
                done.add(m)
                if len(done) % 25 == 0 or m.startswith("Good1095.") or m == "Audit":
                    print(f"{time.monotonic()-start:7.1f}s {len(done):3d}/{len(files)} {m}",
                          flush=True)
    print("Clean build passed.", flush=True)
    if args.replay:
        export = dest / "solution.jsonl"
        with export.open("wb") as stream:
            subprocess.run([tools / ("leanexport" + suffix), "Good1095.Solution", "--", *TARGETS],
                           env=env, cwd=dest, stdout=stream, check=True)
        print("Export size:", export.stat().st_size, "bytes", flush=True)
        subprocess.run([tools / ("leanchecker" + suffix), "--from-export", export],
                       env=env, cwd=dest, check=True)
        print("Kernel replay passed.", flush=True)


if __name__ == "__main__":
    main()
