# A subexponential bound for the Erdős–Selfridge function

**Juan Camilo Osorio-Oviedo** · 31 December 2026

**Attribution correction, 31 December 2026.** [Bennet Luis Koch, 26 December 2026](https://doi.org/10.5281/zenodo.25664503) already proved the limit below, supplied a Lean proof, and obtained relative counts for whole blocks in a common row. We missed that preprint in the initial posting. Koch used [Adam Henriksson's short-list theorem for problem 451](https://doi.org/10.5281/zenodo.25479656). In particular, Koch's Lemma 3 already gives the key sharp local estimate used in the counting argument. We claim no priority for the limit, its formalization or that estimate. This revision leaves the proofs and code unchanged.

[Article (PDF)](paper/binomial.pdf) · [TeX](paper/binomial.tex) · [Final Lean theorems](lean/Good1095/Solution.lean) · [Audit queries](lean/Audit.lean)

Let $g(k)$ be the least $n>k+1$ for which every prime factor of $\binom nk$ exceeds $k$. We prove

$$\lim_{k\to\infty}g(k)^{1/k}=1.$$

This answers **conjecture (4) on p. 648** of [Ecklund, Erdős and Selfridge (1974)](https://www.renyi.hu/~p_erdos/1974-01.pdf#page=2). It gives a partial answer to [Erdős problem 1095](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/1095.lean). Conjecture (5) on the same page, the proposed order $\log g(k)\asymp k/\log k$, and the oscillation questions remain beyond this result.

For example, $g(7)=143$ and $g(8)=44$. The theorem concerns the eventual growth rate, without any monotonicity assumption or numerical threshold.

### What is proved in the paper

For a fixed number of lower indices $1\le k_i\le K$, put $m=a+dj$ with $a\ge0$ and $d\ge1$. Count those $j$ for which every $\binom{m+k_i}{k_i}$ is coprime to $K!$. Theorem 2 proves that in **every** interval of $N\ge\exp(\varepsilon K)$ consecutive nonnegative indices, the count is

$$N\Delta\left(1+O\left(\exp(-\gamma K/\log K)\right)\right).$$

Here $\varepsilon>0$ is fixed, $\gamma>0$ depends on it and the number of indices, and $\Delta$ is the product of the local densities defined in the paper. The estimate is uniform in the progression, including nonunit steps, and in the list of lower indices. A vanishing local density gives exactly zero. Compared with a full-period count, the main issue is the relative error on much shorter intervals.

Koch's Theorem 3 counts a common **upper index** over consecutive lower indices. Here the common variable is the **shift** $m$, with varying upper indices $m+k_i$, and the list has fixed length. The progression step is arbitrary. The single-index case with $k_1=K$ and unit step is already covered by the earlier work. The application to simultaneous shifts also uses the same sharp-counting mechanism.

The proof applies the bounded-cluster argument of [James Brofos](https://github.com/sesco-llc/erdos-451/tree/37c03502cdb579d15fa4200d620206c10a81ab6d) from the solution of Erdős problem 451. Its arithmetic input is [OpenAI's joint radical bound](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean). The proof separates primes with little room in the first digit and then expands around smooth interval weights. Keeping track of the negative part of each remainder lets us remove second-digit failures without losing the relative error. See also [Alvarez's earlier fixed-rate bound](https://github.com/Gusanidas/erdos-1095/tree/b8b06bc744fa76f27532021d1b33f37af4cdcfc4) and [Sorenson, Sorenson and Webster, §5](https://msp.org/obs/2020/4-1/obs-v4-n1-p23-s.pdf).

### What is proved in Lean

The Lean development proves **Theorem 1** directly. Theorem 2, the sharper distribution statement, has a written proof only. The formal statement `Good1095.ecklund_erdos_selfridge_1974_four` expands the minimum in full. The separate theorem `Good1095.minimum` proves attainment and minimality for every positive index. Theorems `upper_bound`, `log_limit` and `root_limit` give the exponential, logarithmic and root formulations.

* [Digits](lean/Good1095/Digits.lean) and [Multiplier](lean/Good1095/Multiplier.lean) handle carries and primes where the first digit has little room.
* The four `Broad` modules extend the Fourier estimates to a wider prime range. [Positive](lean/Good1095/Positive.lean), [Translate](lean/Good1095/Translate.lean) and [Sift](lean/Good1095/Sift.lean) compare the total weight with the cost of forbidden residue classes modulo prime squares.
* [Frame](lean/Good1095/Frame.lean), [Tests](lean/Good1095/Tests.lean), [Witness](lean/Good1095/Witness.lean) and [Limit](lean/Good1095/Limit.lean) assemble a witness and pass to the limit. [Solution](lean/Good1095/Solution.lean) supplies the arithmetic input as a proved theorem from the pinned sources.

The axiom audit checks 15 declarations, including the joint radical theorem, the cluster estimate and the final expanded statement. The only axioms reported were `propext`, `Classical.choice` and `Quot.sound`. We also exported the five final theorems with their dependencies and replayed them with Lean's default kernel using `leanchecker --from-export`. This is a second kernel pass within the Lean toolchain. It is not an independently implemented checker or a human review.

### Reproduction

Use Python 3.10 or later. The two Python scripts need only the standard library. Run `python examples.py` for exact finite checks of the first 15 minima, 700,260 local binomial tests, 270 full periods and 4,464 signed remainder identities. These tests are separate from the asymptotic proofs.

For the formal proof, prepare the following local inputs.

1. Lean **4.35.0**, commit [eb6cafb7](https://github.com/leanprover/lean4/tree/eb6cafb7290e8bd5f2937522d8d804f58f02bafc). Use the toolchain's actual bin directory, with `lean`, `leanexport` and `leanchecker`.
2. A source checkout of [sesco-llc/erdos-451 at 37c03502](https://github.com/sesco-llc/erdos-451/tree/37c03502cdb579d15fa4200d620206c10a81ab6d), including its `lean/shared`, `lean/vendor` and `lean/lake-manifest.json`.
3. Built Mathlib [56a00585](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679) and dependencies from that manifest. One way to prepare them is to run `lake exe cache get` inside the upstream checkout's `lean` directory with its pinned toolchain.

From the directory containing this README, run the following with the local paths substituted.

```sh
python verify.py /path/to/erdos-451 --lean-bin /path/to/lean-4.35.0/bin --output fresh --workers 3 --replay
```

If using a separate Mathlib checkout, add `--mathlib /path/to/mathlib` pointing to its root with its populated `.lake` directory. Choose a new output directory for each run. The verifier works offline. It checks the Lean version, the manifest digest and a normalized source digest for the external proof modules. It uses prebuilt Mathlib and its support libraries. It recompiles the required 646 OAI and 12 Erdos451 modules, the 14 local proof modules and the audit with `--trust=0`. Reports go into the output directory. Allow several GB of free space for compilation and optional replay. The exported proof alone was about 985 MB in our run. Omit `--replay` for compilation and the axiom checks alone.

The [SHA-256 manifest](SHA256SUMS) covers all other distributed files using LF line endings. For example, on an LF checkout run `sha256sum -c SHA256SUMS`. Compile the manuscript twice with pdfLaTeX and the packages specified in the TeX source.

### Attribution and review

OpenAI Codex conducted the mathematical search, developed the argument, wrote the manuscript and worked on the formal proof under Juan Camilo Osorio-Oviedo's direction. Other AI agents assisted with formalization, independent checks and critical review. No human mathematical review or priority certification is claimed.

The four `Broad` modules and a proof in `Multiplier.lean` adapt code by James Brofos, distributed under the [Apache License, Version 2.0](LICENSE-APACHE-2.0.txt). Each identifies its source and changes. The source checkout used for the other imports is a separate dependency. See its [provenance record](https://github.com/sesco-llc/erdos-451/blob/37c03502cdb579d15fa4200d620206c10a81ab6d/PROVENANCE.md) for credits and the precise adaptations of OpenAI's Lean sources. The external vendor tree, Mathlib and toolchain are not redistributed here.
