module

public import Good1095.Sift
public import Good1095.Multiplier
public import Good1095.Digits
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-!
Size and room estimates used to apply the weighted sieve.
Here X = k/M and w = X/8 (integer divisions). The width parameter is 8M.
-/

noncomputable section

namespace Good1095
open Finset Filter Real Erdos451 Erdos451.Fourier

def Active (M k B p : ℕ) : Prop :=
  p.Prime ∧ p ≤ k ∧ ¬ p ∣ B ∧ k < M * p ∧ k < p ^ 2 ∧ k % p + k / M < p

variable {M k B K D T C : ℕ} {s : Finset ℕ} {η : ℝ}

theorem active_large (hM : 2 ≤ M) {p : ℕ} (h : Active M k B p) : k/M < p :=
  (Nat.div_lt_iff_lt_mul (by omega : 0 < M)).mpr (by rw [mul_comm]; exact h.2.2.2.1)

theorem wide_frame (hM : 2 ≤ M) (u : Thresholds (M*8) K D T C η)
    (hw : K ≤ k/M/8) (hsq : k ≤ (k/M/8)^2)
    (hs : ∀ p ∈ s, Active M k B p) :
    Frame (M*8) (k/M/8) s (fun _ => B) := by
  have hm : 2 ≤ (M:ℝ) := by exact_mod_cast hM
  apply u.frame (δ:=1/2) (by push_cast; linarith) hw _ (fun p hp => (hs p hp).2.2.1)
  intro p hp
  have hn := active_large hM (hs p hp)
  have hh : 2*(k/M/8) ≤ p := by omega
  have hr : 2*(((k/M/8 : ℕ)):ℝ) ≤ (p:ℝ) := by exact_mod_cast hh
  exact ⟨(hs p hp).1,by omega,(hs p hp).2.1.trans hsq,by linarith⟩

theorem units_safe (hM : 2 ≤ M) (hw : 1 ≤ k/M/8) {p m : ℕ}
    (hp : Active M k B p) (hx : m%p ≤ k/M/8+1+shift (M*8) p+2*width (M*8) p) :
    m%p+k%p < p := by
  have hh : shift (M*8) p ≤ width (M*8) p :=
    Nat.div_le_div_left (by omega) (by omega : 0 < M*8)
  have hl : width (M*8) p ≤ k/M/8 := by
    rw [width,Nat.div_div_eq_div_mul]
    exact Nat.div_le_div_right hp.2.1
  have hm := hp.2.2.2.2.2
  omega

theorem active_subset (hs : ∀ p ∈ s, Active M k B p) : s ⊆ k.primesLE :=
  fun p hp => Nat.mem_primesLE.mpr ⟨(hs p hp).2.1,(hs p hp).1⟩

theorem active_product (hs : ∀ p ∈ s, Active M k B p) : modulus s ≤ 4 ^ k := by
  have hd : modulus s ∣ primorial k := prod_dvd_prod_of_subset _ _ _ (active_subset hs)
  exact (Nat.le_of_dvd (by
    unfold primorial
    exact prod_pos fun p hp => (Nat.mem_primesLE.mp hp).2.pos) hd).trans (primorial_le_four_pow k)

theorem active_exponential (hs : ∀ p ∈ s, Active M k B p)
    (he : 0 < η) :
    (modulus s:ℝ)^(2*η) ≤ Real.exp ((8*η)*k) := by
  have hh : (modulus s:ℝ) ≤ Real.exp ((k:ℝ)*4) := by
    rw [Real.exp_nat_mul]
    refine le_trans (b := (4:ℝ)^k) (by exact_mod_cast active_product hs) ?_
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 4]) _
  refine (Real.rpow_le_rpow (by positivity) hh (by positivity : 0 ≤ 2*η)).trans ?_
  rw [← Real.exp_mul]
  exact le_of_eq (by congr 1; ring)


theorem eventually_room (M K : ℕ) (hM : 2 ≤ M) :
    ∀ᶠ k : ℕ in atTop, K ≤ k/M/8 ∧ 1 ≤ k/M/8 ∧ k ≤ (k/M/8)^2 := by
  let a := M*8
  have ha : 0 < a := by dsimp only [a]; omega
  filter_upwards [eventually_ge_atTop ((K+a+1) * a)] with k hk
  rw [Nat.div_div_eq_div_mul]
  have hqa : K+a+1 ≤ k/a := (Nat.le_div_iff_mul_le ha).mpr hk
  have hh : k < (k/a+1)*a := (Nat.div_lt_iff_lt_mul ha).mp (by omega)
  have he : (k/a+1)*a ≤ (k/a)^2 := by
    have hle : k/a * (a+1) ≤ k/a * (k/a) := Nat.mul_le_mul_left _ (by omega)
    rw [mul_add,mul_one] at hle
    rw [add_mul,one_mul,sq]
    omega
  change K ≤ k/a ∧ 1 ≤ k/a ∧ k ≤ (k/a)^2
  omega

theorem eventually_few (F : ℝ) (hF : 0 < F) :
    ∀ᶠ k : ℕ in atTop, F * k.primeCounting < (k:ℝ) := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le one_pos),
    (Real.tendsto_log_atTop.comp ht).eventually
      (eventually_gt_atTop (F * (Real.log 4 + 1))),eventually_ge_atTop 2] with k hb hl hk
  rw [Nat.floor_natCast] at hb
  change F * (Real.log 4 + 1) < Real.log (k:ℝ) at hl
  have hp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog : 0 < Real.log (k:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb hF.le)
  rw [← mul_div_assoc,div_lt_iff₀ hlog]
  linarith [mul_lt_mul_of_pos_right hl hp]

theorem eventually_gap (M : ℕ) (hM : 2 ≤ M) :
    ∀ᶠ k : ℕ in atTop, ∀ (s : Finset ℕ), s ⊆ k.primesLE →
      4 * s.card * (k:ℝ) * total (M*8) 0 < (((k/M:ℕ):ℝ))^2 := by
  let t := total (M*8) 0
  have ht : 0 < t := zero_lt_one.trans_le (total_one (by omega) _)
  have hm : 0 < (M:ℝ) := by exact_mod_cast (by omega : 0 < M)
  filter_upwards [eventually_few (16*t*(M:ℝ)^2) (by positivity),eventually_ge_atTop M]
    with k hs hk s hsub
  have hcard := card_le_card hsub
  rw [Nat.primesLE_card_eq_primeCounting] at hcard
  have hcard' : (s.card:ℝ) ≤ k.primeCounting := by exact_mod_cast hcard
  have hsk := lt_of_le_of_lt (mul_le_mul_of_nonneg_left hcard'
    (by positivity : 0 ≤ 16*t*(M:ℝ)^2)) hs
  have hkp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hhalf : k ≤ 2*M*(k/M) := by
    have hrem := Nat.mod_lt k (by omega : 0 < M)
    have he := Nat.mod_add_div k M
    have hq := Nat.le_mul_of_pos_right M (Nat.div_pos hk (by omega : 0 < M))
    rw [mul_assoc]
    omega
  have hhalf' : (k:ℝ) ≤ 2*(M:ℝ)*((k/M:ℕ):ℝ) := by exact_mod_cast hhalf
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 4*(M:ℝ)^2)
  dsimp only [t] at hsk
  nlinarith only [mul_lt_mul_of_pos_right hsk hkp,
    pow_le_pow_left₀ hkp.le hhalf' 2]

end Good1095
