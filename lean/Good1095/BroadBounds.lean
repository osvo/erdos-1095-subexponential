/-
Adapted from James Brofos, Prime avoidance in consecutive integers (Apache-2.0).
https://github.com/sesco-llc/erdos-451/blob/37c03502cdb579d15fa4200d620206c10a81ab6d/lean/shared/Erdos451/Fourier.lean
Changes for Erdős 1095, December 2026, made with OpenAI Codex.
Changed the import and range to p ≤ k^2. Retained the estimates through Thresholds.error.
-/
module

public import Good1095.BroadExpansion

@[expose] public section

/-!
# Fix all parameters before the prime set is chosen
-/

noncomputable section

namespace Erdos451.Fourier

open Finset Real
open scoped ComplexConjugate

section

open Filter Topology

variable {A T : ℕ} {δ η : ℝ}

theorem width_choice (hd : 0 < δ) : ∃ A : ℕ, 1 ≤ A ∧ 4 ≤ (A:ℝ)*δ := by
  obtain ⟨A,hA⟩ := exists_nat_gt (4/δ)
  have ha : 0 < (A:ℝ) := lt_trans (by positivity) hA
  exact ⟨A,by exact_mod_cast (show 0 < A by exact_mod_cast ha),(div_lt_iff₀ hd).mp hA |>.le⟩

theorem label_choice (ha : 1 ≤ A) (he : 0 < η) :
    ∃ T : ℕ, base A η * total A T < 1 := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => total A n) atTop (𝓝 1) := by
    simpa only [total,add_zero] using
      (ht.const_div_atTop (4*(A:ℝ)^2 / rho A)).const_add 1
  have hh : Tendsto (fun n => base A η * total A n) atTop (𝓝 (base A η)) := by
    simpa only [mul_one] using hs.const_mul (base A η)
  exact (hh.eventually (gt_mem_nhds (base_lt ha he))).exists

theorem count_choice (ha : 1 ≤ A) (hT : base A η * total A T < 1) (C : ℕ) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ d ≥ D, (C:ℝ)*(base A η * total A T)^d ≤ 1/4 := by
  have hp := base_pos ha η
  have ht : 0 < total A T := by linarith [total_one ha T]
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hT).const_mul (C:ℝ)
  rw [mul_zero] at hl
  obtain ⟨d,hd⟩ := (hl.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/4))).exists_forall_of_atTop
  exact ⟨d+1, by omega, fun n hn => hd n (by omega)⟩

theorem height_choice (ha : 1 ≤ A) (he : 0 < η) :
    ∃ K : ℕ, 8*A ≤ K ∧ ∀ k ≥ K, 4*total A 0 ≤ (k:ℝ)^(η/2) := by
  have hh : 0 ≤ 4*total A 0 := by linarith [total_one ha 0]
  obtain ⟨n,hn⟩ := exists_nat_gt ((4*total A 0)^((η/2)⁻¹))
  refine ⟨8*A+n,by omega,?_⟩
  intro k hk
  have hnk : (n:ℝ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
  have hp := Real.rpow_le_rpow (by positivity) (hn.le.trans hnk) (by positivity : 0 ≤ η/2)
  rwa [Real.rpow_inv_rpow hh (by positivity)] at hp

/-- Uniform thresholds for a fixed width parameter. -/
structure Thresholds (A K D T C : ℕ) (η : ℝ) : Prop where
  width : 1 ≤ A
  size : 8*A ≤ K
  count : 1 ≤ D
  power : ∀ k ≥ K, 4*total A 0 ≤ (k:ℝ)^(η/2)
  classes : BoundedClasses T C η
  close : ∀ d ≥ D, (C:ℝ)*(base A η * total A T)^d ≤ 1/4

theorem choose (hc : ClusterBound) (ha : 1 ≤ A) (he : 0 < η) (hu : η < 1) :
    ∃ K D T C : ℕ, Thresholds A K D T C η := by
  obtain ⟨T,hT⟩ := label_choice ha he
  obtain ⟨C,hC⟩ := bounded_classes hc T he hu
  obtain ⟨D,hD,hc'⟩ := count_choice ha hT C
  obtain ⟨K,hK,hp⟩ := height_choice ha he
  exact ⟨K,D,T,C,ha,hK,hD,hp,hC,hc'⟩

theorem Thresholds.frame {K D C k : ℕ} {s : Finset ℕ} {a : ℕ → ℕ}
    (u : Thresholds A K D T C η) (hd : 4 ≤ (A:ℝ)*δ) (hk : K ≤ k)
    (hs : ∀ p ∈ s, Nat.Prime p ∧ k < p ∧ p ≤ k^2 ∧ δ*p ≤ (p:ℝ)-k)
    (ha : ∀ p ∈ s, ¬ p ∣ a p) : Frame A k s a := by
  have h := u.size
  have h1 := u.width
  refine ⟨by omega,h1,?_,?_,ha⟩
  · exact fun p hp => ⟨(hs p hp).1,(hs p hp).2.1,(hs p hp).2.2.1⟩
  · intro p hp
    obtain ⟨_,hkp,_,hl⟩ := hs p hp
    refine ⟨h1,by omega,?_⟩
    have he : 4*(p:ℝ) ≤ (A:ℝ)*((p-k:ℕ):ℝ) := by
      rw [Nat.cast_sub hkp.le]
      linarith [mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) p),
        mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) A)]
    exact_mod_cast he

end

/-!
## Comparison with the zero frequency
-/

section

variable {A K D C T k N : ℕ} {s : Finset ℕ} {a : ℕ → ℕ} {η : ℝ}

theorem Thresholds.active (u : Thresholds A K D T C η) (r : Frame A k s a)
    (he : 0 < η) (hk : K ≤ k) (hd : D ≤ s.card) :
    2 ≤ (modulus s:ℝ)^(η/2) := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := r.two; omega)
  have hm : (k:ℝ) ≤ modulus s :=
    (le_self_pow₀ hk' (by have := u.count; omega)).trans r.mod_lower
  exact (by linarith [total_one u.width 0] : (2:ℝ) ≤ 4*total A 0).trans
    ((u.power k hk).trans (Real.rpow_le_rpow (by positivity) hm (by positivity)))

theorem Thresholds.growth (u : Thresholds A K D T C η) (r : Frame A k s a)
    (he : 0 < η) (hk : K ≤ k) (hd : D ≤ s.card) :
    4*(total A 0)^s.card ≤ (modulus s:ℝ)^η := by
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by have := r.two; omega)
  have hl : 4*total A 0 ≤ (k:ℝ)^η :=
    (u.power k hk).trans (Real.rpow_le_rpow_of_exponent_le hk' (by linarith))
  have hp : 0 ≤ total A 0 := by linarith [total_one u.width 0]
  apply le_trans _ (Real.rpow_le_rpow (by positivity) r.mod_lower he.le)
  rw [← Real.rpow_natCast_mul (by positivity),mul_comm _ η,Real.rpow_mul_natCast (by positivity)]
  have hw := pow_le_pow_left₀ (by positivity) hl s.card
  rw [mul_pow] at hw
  exact (mul_le_mul_of_nonneg_right
    (le_self_pow₀ (by norm_num) (by have := u.count; omega)) (by positivity)).trans hw

theorem Thresholds.far (u : Thresholds A K D T C η) (r : Frame A k s a)
    (he : 0 < η) (hk : K ≤ k) (hd : D ≤ s.card) (hN : (modulus s:ℝ)^(2*η) ≤ N) :
    (modulus s:ℝ)^η * (total A 0)^s.card ≤ (N:ℝ)/4 := by
  have hp : 0 < (modulus s:ℝ) := by exact_mod_cast r.mod_pos
  rw [two_mul,Real.rpow_add hp] at hN
  linarith [mul_le_mul_of_nonneg_left (u.growth r he hk hd) (Real.rpow_nonneg hp.le η)]

theorem Thresholds.error (u : Thresholds A K D T C η) (r : Frame A k s a)
    (he : 0 < η) (hk : K ≤ k) (hd : D ≤ s.card) (hN : (modulus s:ℝ)^(2*η) ≤ N) :
    ‖(∑ i ∈ range N, test A k s a (i+1)) - N‖ ≤ (N:ℝ)/2 := by
  apply (r.error N he u.classes (u.active r he hk hd)).trans
  linarith [u.far r he hk hd hN,
    mul_le_mul_of_nonneg_left (u.close s.card hd) (Nat.cast_nonneg (α:=ℝ) N)]

end

end Erdos451.Fourier
