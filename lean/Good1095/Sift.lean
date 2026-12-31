module

public import Good1095.Translate

@[expose] public section

/-!
For each active prime we exclude at most k classes modulo its square.
We use the upper bound for translated sums on the remaining primes.
-/

noncomputable section

namespace Good1095
open Finset Erdos451 Erdos451.Fourier

/-- Each occupied forbidden class can be covered by a progression of length L. -/
theorem residue_bound {N L B b p j : ℕ} {c : ℝ} {f : ℕ → ℝ}
    (hp : p.Prime) (hB : ¬ p ∣ B) (hN : N ≤ L * p^2)
    (hn : ∀ i, 0 ≤ f i) (hc : 0 ≤ c)
    (hu : ∀ r : ℕ, ∑ i ∈ range L, f (r + p^2*i) ≤ c) :
    ∑ i ∈ range N, (if p^2 ∣ b+B*i+j then f i else 0) ≤ c := by
  rw [← sum_filter]
  let F := (range N).filter fun i => p^2 ∣ b+B*i+j
  change ∑ i ∈ F, f i ≤ c
  rcases F.eq_empty_or_nonempty with hz|⟨t, ht⟩
  · rw [hz,sum_empty]
    exact hc
  have hpt : 0 < p^2 := pow_pos hp.pos _
  let r := t % p^2
  let g (i : ℕ) := r + p^2*i
  have hsub : F ⊆ (range L).image g := by
    intro i hi
    have hd := (mem_filter.mp hi).2
    have hdt := (mem_filter.mp ht).2
    have heq : b+B*i+j ≡ b+B*t+j [MOD p^2] :=
      (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr hdt).symm
    have hm : i ≡ t [MOD p^2] :=
      Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr hB).pow_left 2)
        (Nat.ModEq.add_left_cancel (Nat.ModEq.refl b)
          (Nat.ModEq.add_right_cancel (Nat.ModEq.refl j) heq))
    refine mem_image.mpr ⟨i/p^2,mem_range.mpr ((Nat.div_lt_iff_lt_mul hpt).mpr
      ((mem_range.mp (mem_filter.mp hi).1).trans_le hN)),?_⟩
    exact (show r+p^2*(i/p^2) = i by
      rw [show r = i % p^2 from hm.symm,Nat.mod_add_div])
  have hinj : Set.InjOn g ↑(range L) := by
    intro i _ j' _ he
    exact Nat.eq_of_mul_eq_mul_left hpt (Nat.add_left_cancel he)
  exact (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hn i)).trans
    ((sum_image hinj).trans_le (hu r))

/-- A union bound retaining the same nonnegative weight in every class. -/
theorem survive {N k B b : ℕ} {s : Finset ℕ} {f : ℕ → ℝ} {c : ℝ}
    (hn : ∀ i, 0 ≤ f i)
    (hu : ∀ p ∈ s, ∀ j ∈ Icc 1 k,
      ∑ i ∈ range N, (if p^2 ∣ b+B*i+j then f i else 0) ≤ c)
    (hgap : s.card * (k:ℝ) * c < ∑ i ∈ range N, f i) :
    ∃ i ∈ range N, 0 < f i ∧ ∀ p ∈ s, ∀ j : ℕ, 1 ≤ j → j ≤ k → ¬ p^2 ∣ b+B*i+j := by
  classical
  let g (i p j : ℕ) := if p^2 ∣ b+B*i+j then f i else 0
  have gn (i p j : ℕ) : 0 ≤ g i p j := by
    dsimp [g]
    split <;> simp [hn]
  by_contra! h
  apply (not_le.mpr hgap)
  calc
    _ ≤ ∑ i ∈ range N, ∑ p ∈ s, ∑ j ∈ Icc 1 k, g i p j := by
      apply sum_le_sum
      intro i hi
      rcases lt_or_eq_of_le (hn i) with hf|hf
      · obtain ⟨p,hp,j,hj,hjk,hd⟩ := h i hi hf
        have hj' : j ∈ Icc 1 k := mem_Icc.mpr ⟨hj,hjk⟩
        rw [show f i = g i p j by simp [g,hd]]
        exact (single_le_sum (fun j _ => gn i p j) hj').trans
          (single_le_sum (fun p _ => sum_nonneg (fun j _ => gn i p j)) hp)
      · rw [← hf]
        exact sum_nonneg fun p _ => sum_nonneg fun j _ => gn i p j
    _ ≤ ∑ _p ∈ s, ∑ _j ∈ Icc 1 k, c := by
      rw [sum_comm]
      apply sum_le_sum
      intro p hp
      rw [sum_comm]
      exact sum_le_sum (hu p hp)
    _ = _ := by simp [Nat.card_Icc,mul_assoc]


variable {A w K D T C L B : ℕ} {s : Finset ℕ} {η : ℝ}

theorem erase_frame (r : Frame A w s (fun _ => B)) {p : ℕ} (hp : p ∈ s) :
    Frame A w (s.erase p) (fun _ => B * p^2) := by
  refine ⟨r.two,r.pos,fun q hq => r.bounds q (mem_erase.mp hq).2,
    fun q hq => r.room q (mem_erase.mp hq).2,?_⟩
  intro q hq
  obtain ⟨hne,hqs⟩ := mem_erase.mp hq
  have hqp := r.prime hqs
  exact hqp.not_dvd_mul (r.invertible q hqs) (fun hd =>
    hne ((Nat.dvd_prime (r.prime hp)).mp (hqp.dvd_of_dvd_pow hd) |>.resolve_left hqp.ne_one))

theorem erase_length (r : Frame A w s (fun _ => B))
    (he : 0 < η) (hL : (modulus s:ℝ)^(2*η) ≤ L) (p : ℕ) :
    (modulus (s.erase p):ℝ)^(2*η) ≤ L := by
  have hd : modulus (s.erase p) ∣ modulus s :=
    prod_dvd_prod_of_subset _ _ _ (erase_subset p s)
  have hl : (modulus (s.erase p):ℝ) ≤ modulus s := by
    exact_mod_cast Nat.le_of_dvd r.mod_pos hd
  exact (Real.rpow_le_rpow (by positivity) hl (by positivity)).trans hL

theorem progression_bound (u : Thresholds A K D T C η)
    (r : Frame A w s (fun _ => B)) (he : 0 < η) (hw : K ≤ w)
    (hd : D < s.card) (hL : (modulus s:ℝ)^(2*η) ≤ L)
    {p : ℕ} (hp : p ∈ s) (b x : ℕ) :
    ∑ i ∈ range L, mass A w s (b+B*(x+p^2*i)) ≤ total A 0 * (2*(L:ℝ)) := by
  have herase : D ≤ (s.erase p).card := by rw [card_erase_of_mem hp]; omega
  have hh := (weighted_bounds u (erase_frame r hp) (b+B*x) he hw herase
    (erase_length r he hL p)).2
  have ht : 0 ≤ total A 0 := by linarith [total_one u.width 0]
  apply le_trans _ (mul_le_mul_of_nonneg_left hh ht)
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [show b+B*(x+p^2*i)=b+B*x+B*p^2*i by ring]
  exact erase_mass (r.room p hp) hp _


/-- A simultaneous interval hit away from all the forbidden square classes. -/
theorem sift (u : Thresholds A K D T C η)
    (r : Frame A w s (fun _ => B)) (he : 0 < η) (hw : K ≤ w)
    (hd : D < s.card) (hL : (modulus s:ℝ)^(2*η) ≤ L)
    {X : ℕ} (hX : 1 ≤ X) (hsize : ∀ p ∈ s, X ≤ p)
    (b k : ℕ) (hgap : 4 * s.card * (k:ℝ) * total A 0 < (X:ℝ)^2) :
    ∃ i < L * X^2, (∀ p ∈ s, (b+B*i) % p ≤ w+1+shift A p+2*width A p) ∧
      ∀ p ∈ s, ∀ j : ℕ, 1 ≤ j → j ≤ k → ¬ p^2 ∣ b+B*i+j := by
  let N := L*X^2
  let f (i : ℕ) := mass A w s (b+B*i)
  have hpos : 0 < (L:ℝ) := lt_of_lt_of_le
    (Real.rpow_pos_of_pos (by exact_mod_cast r.mod_pos) _) hL
  have hlen : (modulus s:ℝ)^(2*η) ≤ N := by
    apply hL.trans
    exact_mod_cast Nat.le_mul_of_pos_right L (pow_pos hX 2)
  have hmass := (weighted_bounds u r b he hw hd.le hlen).1
  have hlt : s.card * (k:ℝ) * (total A 0 * (2*(L:ℝ))) < ∑ i ∈ range N, f i := by
    apply lt_of_lt_of_le _ hmass
    dsimp only [N]
    push_cast
    linarith [mul_lt_mul_of_pos_right hgap hpos]
  have hn (i : ℕ) : 0 ≤ f i := mass_nonneg _ _ _ _
  have ht : 0 ≤ total A 0 := by linarith [total_one u.width 0]
  have hbad : ∀ p ∈ s, ∀ j ∈ Icc 1 k,
      ∑ i ∈ range N, (if p^2 ∣ b+B*i+j then f i else 0) ≤ total A 0 * (2*(L:ℝ)) := by
    intro p hp j _
    have hNp : N ≤ L * p^2 := Nat.mul_le_mul_left L (Nat.pow_le_pow_left (hsize p hp) 2)
    exact residue_bound (r.prime hp) (r.invertible p hp) hNp hn
      (by positivity) (progression_bound u r he hw hd hL hp b)
  obtain ⟨i,hi,hf,htest⟩ := survive hn hbad hlt
  exact ⟨i,mem_range.mp hi,mass_hit r.room hf,htest⟩

end Good1095
