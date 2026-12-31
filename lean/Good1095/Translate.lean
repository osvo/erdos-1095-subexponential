module

public import Good1095.BroadBounds
public import Good1095.Positive

@[expose] public section

/-!
Translated arithmetic progressions for the weighted prime sieve.
The offset contributes a phase of norm one at each word.
-/

noncomputable section

namespace Good1095

open Finset Erdos451 Erdos451.Fourier

def value (A k : ℕ) (s : Finset ℕ) (x : ℕ) : ℂ := ∏ p ∈ s, localSum A k p x

def mass (A k : ℕ) (s : Finset ℕ) (x : ℕ) : ℝ := ‖value A k s x‖

theorem value_test (A k : ℕ) (s : Finset ℕ) (x : ℕ) :
    value A k s x = test A k s (fun _ => 1) x := by
  simp only [value,test,one_mul]
  exact (Finset.prod_coe_sort s (fun p => localSum A k p x)).symm

theorem mass_nonneg (A k : ℕ) (s : Finset ℕ) (x : ℕ) : 0 ≤ mass A k s x :=
  norm_nonneg _

theorem mass_value {A k : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Room A k p) (x : ℕ) :
    (mass A k s x : ℂ) = value A k s x := by
  rw [mass,value,norm_prod,Complex.ofReal_prod]
  exact prod_congr rfl fun p hp => (aligned_local (hs p hp) x).norm_cast

theorem mass_hit {A k x : ℕ} {s : Finset ℕ} (hs : ∀ p ∈ s, Room A k p)
    (hx : 0 < mass A k s x) :
    ∀ p ∈ s, x % p ≤ k+1+shift A p+2*width A p := by
  intro p hp
  apply local_support (hs p hp)
  intro h
  have hz : value A k s x = 0 := prod_eq_zero hp h
  rw [mass,hz,norm_zero] at hx
  exact lt_irrefl _ hx

theorem erase_mass {A k p : ℕ} {s : Finset ℕ} (r : Room A k p) (hp : p ∈ s) (x : ℕ) :
    mass A k s x ≤ total A 0 * mass A k (s.erase p) x := by
  simp only [mass,value]
  rw [← mul_prod_erase s (fun q => localSum A k q x) hp,norm_mul]
  exact mul_le_mul_of_nonneg_right (local_bound r x) (norm_nonneg _)

def shifted (A k N : ℕ) (s : Finset ℕ) (a b : ℕ) (h : s → ℤ) : ℂ :=
  phase (b*freq s (fun _ => 1) h) * wave N (freq s (fun _ => a) h) * amplitude A k s h

theorem freq_mul (s : Finset ℕ) (a : ℕ) (h : s → ℤ) :
    freq s (fun _ => a) h = a * freq s (fun _ => 1) h := by
  simp only [freq, Nat.cast_one, one_mul, Finset.mul_sum, mul_div_assoc]

theorem shifted_expansion (A k N : ℕ) (s : Finset ℕ) (a b : ℕ) :
    ∑ i ∈ range N, value A k s (b+a*i) =
      ∑ h ∈ words s, shifted A k N s a b h := by
  simp only [value_test, test_expansion]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [shifted,wave,mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [← phase_add, Nat.cast_add,Nat.cast_mul,freq_mul s a]
  congr 2
  ring

theorem shifted_norm (A k N : ℕ) (s : Finset ℕ) (a b : ℕ) (h : s → ℤ) :
    ‖shifted A k N s a b h‖ = ‖term A k N s (fun _ => a) h‖ := by
  simp only [shifted,term,packet_wave,norm_mul,phase_norm,mul_one,one_mul]

theorem shifted_zero {A k N a : ℕ} {s : Finset ℕ} (b : ℕ)
    (r : Frame A k s (fun _ => a)) : shifted A k N s a b 0 = N := by
  simp only [shifted, freq_zero, mul_zero, phase_zero, one_mul, r.amp_zero, mul_one]
  simp [wave,phase_zero]

theorem weighted_bounds {A k K D T C N a : ℕ} {s : Finset ℕ} {η : ℝ}
    (u : Thresholds A K D T C η) (r : Frame A k s (fun _ => a)) (b : ℕ)
    (he : 0 < η) (hk : K ≤ k) (hd : D ≤ s.card) (hN : (modulus s:ℝ)^(2*η) ≤ N) :
    (N:ℝ)/2 ≤ ∑ i ∈ range N, mass A k s (b+a*i) ∧
    ∑ i ∈ range N, mass A k s (b+a*i) ≤ 2*(N:ℝ) := by
  classical
  let W := (words s).erase 0
  let f (h : s → ℤ) := ‖term A k N s (fun _ => a) h‖
  have hdiff : ‖(∑ i ∈ range N, value A k s (b+a*i)) - N‖ ≤ (N:ℝ)/2 := by
    rw [shifted_expansion,← sum_erase_add _ _ r.zero_mem,shifted_zero b r,add_sub_cancel_right]
    apply (norm_sum_le _ _).trans
    simp only [shifted_norm]
    rw [← sum_filter_add_sum_filter_not W (Near s (fun _ => a) η) f]
    have hn := r.near_total N he u.classes (u.active r he hk hd)
      (U:=W.filter (Near s (fun _ => a) η))
      (fun _ hh => (mem_erase.mp (mem_filter.mp hh).1).2)
      (fun _ hh => (mem_erase.mp (mem_filter.mp hh).1).1)
      (fun _ hh => (mem_filter.mp hh).2)
    have hf := r.far_total N (η:=η) (U:=W.filter (fun h => ¬ Near s (fun _ => a) η h))
      (fun _ hh => (mem_erase.mp (mem_filter.mp hh).1).2)
      (fun _ hh => (mem_filter.mp hh).2)
    refine (add_le_add hn hf).trans ?_
    linarith [u.far r he hk hd hN,
      mul_le_mul_of_nonneg_left (u.close s.card hd) (Nat.cast_nonneg (α:=ℝ) N)]
  have heq : (∑ i ∈ range N, value A k s (b+a*i)) - (N:ℂ) =
      (↑((∑ i ∈ range N, mass A k s (b+a*i)) - (N:ℝ)) : ℂ) := by
    simp only [Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_natCast, mass_value r.room]
  rw [heq,Complex.norm_real,Real.norm_eq_abs,abs_le] at hdiff
  constructor <;> linarith [hdiff.1,hdiff.2,Nat.cast_nonneg (α:=ℝ) N]

end Good1095
