module

public import Good1095.Witness
public import Erdos451.Cluster
public import Erdos451.Marks
public import Erdos451.Rational
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

@[expose] public section

/-!
# The Erdős–Selfridge function is subexponential

Theorem (4) on page 648 of Ecklund, Erdős and Selfridge (1974).
The stronger bound (5) and the order of log g are separate questions.
-/

namespace Good1095

open Filter Real Erdos451
open OAI.NumberTheory.Vojta.Unbounded.LinearForms

/-- The input is instantiated with the theorem in the vendored OpenAI sources. -/
theorem clusters : ClusterBound :=
  clusterBound (markedBound (joint_of_oai jointRadicalBound))

/-- Existence of witnesses on every fixed positive exponential scale. -/
theorem small_witness : SmallWitness := witness_of_clusters clusters

/-- For every positive k the defining set is nonempty and its infimum is attained. -/
theorem minimum (k : ℕ) (hk : 1 ≤ k) :
    k+1 < g k ∧ k < ((g k).choose k).minFac ∧
      ∀ n : ℕ, k+1 < n → k < (n.choose k).minFac → g k ≤ n := by
  let m := 2 * (k.factorial)^k
  have hm : 2 ≤ m := Nat.le_mul_of_pos_right _ (pow_pos (Nat.factorial_pos _) k)
  have ht : ∀ p : ℕ, p.Prime → p ≤ k → Digits.PrimeTest k m k p := by
    intro p hp hpk
    exact Or.inl ⟨k,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le k),
      dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos hpk) k) 2⟩
  have hx := g_spec_of_exists (k:=k) ⟨m+k,by omega,Digits.minFac_gt hk hm ht⟩
  exact ⟨hx.1,hx.2,fun _ hn hfac => g_le_of_candidate ⟨hn,hfac⟩⟩

theorem upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (g k:ℝ) ≤ Real.exp (ε*k) :=
  eventually_g_le_exp small_witness hε

theorem log_limit :
    Tendsto (fun k : ℕ => Real.log (g k:ℝ) / (k:ℝ)) atTop (nhds 0) :=
  log_limit_of_witness small_witness

/-- Conjecture (4) of Ecklund, Erdős and Selfridge, with the strict cutoff n > k+1. -/
theorem root_limit :
    Tendsto (fun k : ℕ => (g k:ℝ) ^ ((1:ℝ) / (k:ℝ))) atTop (nhds 1) :=
  root_limit_of_witness small_witness

/-- Direct statement writing out the minimum, independent of any custom notation. -/
theorem ecklund_erdos_selfridge_1974_four :
    Tendsto (fun k : ℕ =>
      ((sInf {n : ℕ | k + 1 < n ∧ k < (n.choose k).minFac} : ℕ) : ℝ) ^
        ((1 : ℝ) / (k : ℝ))) atTop (nhds 1) :=
  root_limit

end Good1095
