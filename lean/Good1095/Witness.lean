module

public import Good1095.Tests
public import Good1095.Limit

@[expose] public section

/-!
Subexponential witnesses from the bounded-cluster estimate.
All fixed Fourier and prime cutoffs precede the choice of k.
-/

noncomputable section

namespace Good1095
open Filter Real Erdos451 Erdos451.Fourier

theorem polynomial_budget (D : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, 4*(k:ℝ)^(2*D+2) ≤ Real.exp (δ * k) := by
  have hh := tendsto_pow_const_div_const_pow_of_one_lt (2*D+2)
    (Real.one_lt_exp_iff.mpr hδ)
  filter_upwards [hh.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/4))] with k hk
  change (k:ℝ)^(2*D+2) / Real.exp δ ^ k < 1/4 at hk
  rw [mul_comm δ,Real.exp_nat_mul]
  linarith [(div_lt_iff₀ (by positivity : 0 < Real.exp δ ^ k)).mp hk]

theorem witness_of_clusters (hc : ClusterBound) : SmallWitness := by
  intro ε hε
  let δ := ε/4
  let η := min (δ/8) (1/2)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have he : 0 < η := lt_min (by positivity) (by norm_num)
  have hu : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη : 8*η ≤ δ := by linarith [show η ≤ δ/8 from min_le_left _ _]
  obtain ⟨M,hM,hB⟩ := exists_multiplier δ hδ
  obtain ⟨K,D,T,C,u⟩ := Erdos451.Fourier.choose hc (show 1 ≤ M*8 by omega) he hu
  filter_upwards [hB, eventually_room M K hM, eventually_gap M hM,
    eventually_ge_atTop 1, polynomial_budget D hδ] with k hmul hroom hgap hk hpoly
  obtain ⟨B,hpos,hprice,htest⟩ := hmul
  obtain ⟨hw,hw1,hsq⟩ := hroom
  obtain ⟨t,ht,hcost,hall⟩ := all_primes hk hM u he hw hw1 hsq htest hgap
  have htwo : 2 ≤ B*t := ht.trans (Nat.le_mul_of_pos_left _ hpos)
  refine ⟨B*t,htwo,Digits.minFac_gt hk htwo hall,?_⟩
  rw [Nat.cast_mul]
  apply le_trans (mul_le_mul hprice hcost (by positivity) (by positivity))
  unfold budget
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le) (Real.exp_pos _).le)
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
  have heps : δ+δ+8*η ≤ ε := by dsimp only [δ] at *; linarith
  linarith [mul_le_mul_of_nonneg_right heps (Nat.cast_nonneg (α:=ℝ) k)]

end Good1095
