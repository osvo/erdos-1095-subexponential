module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! # The limit of the Erdős–Selfridge function from small witnesses -/

namespace Good1095

open Filter Real
open scoped Topology

/-- The function in Formal Conjectures' statement of Erdős problem 1095. -/
noncomputable def g (k : ℕ) : ℕ :=
  sInf {m | k + 1 < m ∧ k < (m.choose k).minFac}

/-- An input that supplies subexponential witnesses for the defining predicate. -/
def SmallWitness : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in Filter.atTop,
    ∃ m : ℕ, 2 ≤ m ∧ k < ((m+k).choose k).minFac ∧ (m:ℝ) ≤ Real.exp (ε * k)

theorem g_le_of_candidate {k n : ℕ}
    (hn : k + 1 < n ∧ k < (n.choose k).minFac) : g k ≤ n := by
  exact Nat.sInf_le hn

theorem g_spec_of_exists {k : ℕ}
    (h : ∃ n : ℕ, k + 1 < n ∧ k < (n.choose k).minFac) :
    k + 1 < g k ∧ k < ((g k).choose k).minFac := by
  exact Nat.sInf_mem h

theorem eventually_g_spec (h : SmallWitness) :
    ∀ᶠ k : ℕ in Filter.atTop,
      k + 1 < g k ∧ k < ((g k).choose k).minFac := by
  filter_upwards [h 1 (by norm_num)] with k hk
  obtain ⟨m, hm, hfac, _⟩ := hk
  apply g_spec_of_exists
  exact ⟨m+k, by omega, hfac⟩

/-- The infimum is eventually attained and is the least admissible number. -/
theorem eventually_g_minimal (h : SmallWitness) :
    ∀ᶠ k : ℕ in Filter.atTop,
      k + 1 < g k ∧ k < ((g k).choose k).minFac ∧
        ∀ n : ℕ, (k + 1 < n ∧ k < (n.choose k).minFac) → g k ≤ n := by
  filter_upwards [eventually_g_spec h] with k hk
  exact ⟨hk.1, hk.2, fun _ hn => g_le_of_candidate hn⟩

private theorem eventually_nat_le_exp {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) ≤ Real.exp (ε * k) := by
  have ht : Filter.Tendsto
      (fun k : ℕ => Real.exp (ε * (k : ℝ)) / (k : ℝ) ^ (1 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_exp_mul_div_rpow_atTop 1 ε hε).comp
      tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1 : ℝ)),
    eventually_ge_atTop 1] with k hk hkpos
  have hkp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk' : (1 : ℝ) ≤ Real.exp (ε * k) / (k : ℝ) := by simpa using hk
  simpa only [one_mul] using (le_div_iff₀ hkp).mp hk'

/-- Every positive exponential rate eventually bounds `g`, given small witnesses. -/
theorem eventually_g_le_exp (h : SmallWitness) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in Filter.atTop, (g k : ℝ) ≤ Real.exp (ε * k) := by
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [h δ hδ, eventually_nat_le_exp hδ,
    eventually_ge_atTop 2] with k hk hke hk2
  obtain ⟨m, hm2, hfac, hm⟩ := hk
  have hnk : g k ≤ m + k :=
    g_le_of_candidate ⟨by omega, hfac⟩
  have hg : (g k : ℝ) ≤ (m : ℝ) + k := by exact_mod_cast hnk
  have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hx : (2 : ℝ) ≤ Real.exp (δ * k) := hk2r.trans hke
  calc
    (g k : ℝ) ≤ (m : ℝ) + k := hg
    _ ≤ Real.exp (δ * k) + Real.exp (δ * k) := add_le_add hm hke
    _ = 2 * Real.exp (δ * k) := by ring
    _ ≤ Real.exp (δ * k) * Real.exp (δ * k) :=
      mul_le_mul_of_nonneg_right hx (Real.exp_pos _).le
    _ = Real.exp (ε * k) := by rw [← Real.exp_add]; congr 1; dsimp [δ]; ring

/-- The logarithmic form of the conditional limit. -/
theorem log_limit_of_witness (h : SmallWitness) :
    Filter.Tendsto (fun k : ℕ => Real.log (g k : ℝ) / (k : ℝ))
      Filter.atTop (nhds 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [eventually_g_spec h, eventually_ge_atTop 1] with k hk hk1
    have hg1 : (1 : ℝ) ≤ g k := by
      have : 1 ≤ g k := by omega
      exact_mod_cast this
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have : 0 ≤ Real.log (g k : ℝ) / (k : ℝ) :=
      div_nonneg (Real.log_nonneg hg1) hkpos.le
    linarith
  · intro a ha
    have he : 0 < a / 2 := by linarith
    filter_upwards [eventually_g_spec h, eventually_g_le_exp h he,
      eventually_ge_atTop 1] with k hg hbound hk1
    have hg1 : (1 : ℝ) ≤ g k := by
      have : 1 ≤ g k := by omega
      exact_mod_cast this
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hlog : Real.log (g k : ℝ) ≤ (a / 2) * k := by
      calc
        Real.log (g k : ℝ) ≤ Real.log (Real.exp ((a / 2) * k)) :=
          Real.log_le_log (by positivity) hbound
        _ = (a / 2) * k := Real.log_exp _
    have hdiv : Real.log (g k : ℝ) / (k : ℝ) ≤ a / 2 := by
      exact (div_le_iff₀ hkpos).2 hlog
    linarith

/-- The root limit follows from subexponential witnesses. -/
theorem root_limit_of_witness (h : SmallWitness) :
    Filter.Tendsto (fun k : ℕ => (g k : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
      Filter.atTop (nhds 1) := by
  have ht := Real.tendsto_exp_nhds_zero_nhds_one.comp (log_limit_of_witness h)
  apply ht.congr'
  filter_upwards [eventually_g_spec h] with k hk
  have hgpos : (0 : ℝ) < g k := by
    have : 0 < g k := by omega
    exact_mod_cast this
  simp only [Function.comp_apply, Real.rpow_def_of_pos hgpos, div_eq_mul_inv, one_mul]

end Good1095
