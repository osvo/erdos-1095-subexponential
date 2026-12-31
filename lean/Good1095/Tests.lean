module

public import Good1095.Frame

@[expose] public section

/-!
Finding a positive multiplier for the active primes.
The case of boundedly many primes is handled by direct divisibility.
-/

noncomputable section

namespace Good1095
open Finset Filter Real Erdos451 Erdos451.Fourier Digits

variable {M k B K D T C : ℕ} {s : Finset ℕ} {η : ℝ}

def budget (D k : ℕ) (η : ℝ) : ℝ := 4 * (k:ℝ)^(2*D+2) * Real.exp ((8*η)*k)

theorem small_family (hk : 1 ≤ k) (he : 0 < η)
    (hs : ∀ p ∈ s, Active M k B p) (hd : s.card ≤ D) :
    ∃ t : ℕ, 2 ≤ t ∧ (t:ℝ) ≤ budget D k η ∧ ∀ p ∈ s, PrimeTest k (B*t) k p := by
  have hp : 0 < modulus s := Finset.prod_pos fun p h => (hs p h).1.pos
  have hP : modulus s ≤ k^D := by
    refine (prod_le_pow_card s id k (fun p h => (hs p h).2.1)).trans ?_
    exact pow_le_pow_right₀ hk hd
  refine ⟨2*(modulus s)^2,Nat.le_mul_of_pos_right _ (pow_pos hp 2),?_,?_⟩
  · have hpow : modulus s ^ 2 ≤ k^(2*D+2) := by
      refine (Nat.pow_le_pow_left hP 2).trans ?_
      rw [← pow_mul]
      exact pow_le_pow_right₀ hk (by omega)
    have he1 : 1 ≤ Real.exp ((8*η)*k) := Real.one_le_exp (by positivity)
    unfold budget
    apply le_trans _ (le_mul_of_one_le_right (by positivity) he1)
    exact_mod_cast (show 2 * modulus s ^ 2 ≤ 4 * k^(2*D+2) by omega)
  · intro p h
    have hdiv : p ∣ modulus s := Finset.dvd_prod_of_mem (fun q => q) h
    exact Or.inl ⟨2,(hs p h).2.2.2.2.1,dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hdiv 2) 2) B⟩

theorem sieve_cost {L i : ℕ} (M D : ℕ) (hk : 1 ≤ k) (he : 0 < η)
    (hL : L = ⌈Real.exp ((8*η)*k)⌉₊) (hi : i < L * (k / M)^2) :
    ((2+i:ℕ):ℝ) ≤ budget D k η := by
  have hsum : (2+i:ℕ) ≤ 2 * (L*(k/M)^2) := by omega
  have hpow : (k/M)^2 ≤ k^(2*D+2) :=
    (Nat.pow_le_pow_left (Nat.div_le_self _ _) 2).trans
      (pow_le_pow_right₀ hk (by omega))
  have hle : (L:ℝ) ≤ 2 * Real.exp ((8*η)*k) := by
    rw [hL]
    have hexp : 1 ≤ Real.exp ((8*η)*k) := Real.one_le_exp (by positivity)
    linarith [(Nat.ceil_lt_add_one (Real.exp_pos ((8*η)*k)).le)]
  calc
    _ ≤ 2*((L:ℝ)*(k:ℝ)^(2*D+2)) := by
      exact_mod_cast hsum.trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left L hpow))
    _ ≤ 2*((2 * Real.exp ((8*η)*k))*(k:ℝ)^(2*D+2)) := by gcongr
    _ = budget D k η := by unfold budget; ring

theorem active_family (hk : 1 ≤ k) (hM : 2 ≤ M)
    (u : Thresholds (M*8) K D T C η) (he : 0 < η)
    (hw : K ≤ k/M/8) (hw1 : 1 ≤ k/M/8) (hsq : k ≤ (k/M/8)^2)
    (hs : ∀ p ∈ s, Active M k B p)
    (hgap : 4 * s.card * (k:ℝ) * total (M*8) 0 < (((k/M:ℕ):ℝ))^2) :
    ∃ t : ℕ, 2 ≤ t ∧ (t:ℝ) ≤ budget D k η ∧ ∀ p ∈ s, PrimeTest k (B*t) k p := by
  rcases le_or_gt s.card D with hd|hd
  · exact small_family hk he hs hd
  let L := ⌈Real.exp ((8*η)*k)⌉₊
  have hL : (modulus s:ℝ)^(2*η) ≤ (L:ℝ) := (active_exponential hs he).trans
    (Nat.le_ceil _)
  have hX : 1 ≤ k/M := by omega
  have hsize : ∀ p ∈ s, k/M ≤ p := fun p hp => (active_large hM (hs p hp)).le
  obtain ⟨i,hi,hu,hbad⟩ := sift u (wide_frame hM u hw hsq hs) he hw hd hL hX hsize
    (B*2) k hgap
  refine ⟨2+i,by omega,sieve_cost M D hk he rfl hi,?_⟩
  intro p hp
  rw [mul_add]
  exact Or.inr ⟨(hs p hp).2.2.2.2.1,units_safe hM hw1 (hs p hp) (hu p hp),hbad p hp⟩

theorem all_primes (hk : 1 ≤ k) (hM : 2 ≤ M)
    (u : Thresholds (M*8) K D T C η) (he : 0 < η)
    (hw : K ≤ k/M/8) (hw1 : 1 ≤ k/M/8) (hsq : k ≤ (k/M/8)^2)
    (hB : ∀ p : ℕ, p.Prime → p ≤ k →
      ((∃ e : ℕ, k < p ^ e ∧ p ^ e ∣ B) ∨
       (¬ p ∣ B ∧ k < M * p ∧ k < p ^ 2 ∧ k % p + k / M < p)))
    (hgap : ∀ s : Finset ℕ, s ⊆ k.primesLE →
      4 * s.card * (k:ℝ) * total (M*8) 0 < (((k/M:ℕ):ℝ))^2) :
    ∃ t : ℕ, 2 ≤ t ∧ (t:ℝ) ≤ budget D k η ∧
      ∀ p : ℕ, p.Prime → p ≤ k → PrimeTest k (B*t) k p := by
  classical
  let s := k.primesLE.filter fun p => ¬ (∃ e : ℕ, k < p ^ e ∧ p ^ e ∣ B)
  have hs : ∀ p ∈ s, Active M k B p := by
    intro p hp
    obtain ⟨hpl,hno⟩ := mem_filter.mp hp
    obtain ⟨hb,hp'⟩ := Nat.mem_primesLE.mp hpl
    exact ⟨hp',hb,(hB p hp' hb).resolve_left hno⟩
  obtain ⟨t,ht,hcost,hact⟩ := active_family hk hM u he hw hw1 hsq hs
    (hgap s (active_subset hs))
  refine ⟨t,ht,hcost,?_⟩
  intro p hp hpk
  by_cases h : ∃ e : ℕ, k < p ^ e ∧ p ^ e ∣ B
  · obtain ⟨e,he,hdiv⟩ := h
    exact Or.inl ⟨e,he,dvd_mul_of_dvd_left hdiv t⟩
  · exact hact p (mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpk,hp⟩,h⟩)

end Good1095
