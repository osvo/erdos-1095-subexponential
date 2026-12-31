module

public import Erdos451.FourierLocal

@[expose] public section

/-!
The local Fourier sums from Brofos's proof are real nonnegative.
We also need the upper endpoint of their support.
-/

noncomputable section

namespace Good1095

open Finset Erdos451.Fourier

def Aligned (z : ℂ) : Prop := ∃ w : ℝ, 0 ≤ w ∧ z = w

theorem aligned_zero : Aligned 0 := ⟨0, le_rfl, by simp⟩
theorem aligned_one : Aligned 1 := ⟨1, zero_le_one, by simp⟩

theorem Aligned.add {x y : ℂ} (hx : Aligned x) (hy : Aligned y) : Aligned (x+y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨u+v,add_nonneg hu hv,by simp⟩

theorem Aligned.div_nat {x : ℂ} (hx : Aligned x) (n : ℕ) : Aligned (x/n) := by
  obtain ⟨u,hu,rfl⟩ := hx
  exact ⟨u/n,by positivity,by simp⟩

theorem Aligned.norm_cast {x : ℂ} (hx : Aligned x) : (‖x‖ : ℂ) = x := by
  obtain ⟨u,hu,rfl⟩ := hx
  rw [Complex.norm_real, Real.norm_of_nonneg hu]

theorem aligned_sum {ι : Type*} {f : ι → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, Aligned (f i)) : Aligned (∑ i ∈ s, f i) := by
  refine ⟨∑ i ∈ s, ‖f i‖,sum_nonneg fun i _ => norm_nonneg _,?_⟩
  rw [Complex.ofReal_sum]
  exact sum_congr rfl fun i hi => (h i hi).norm_cast.symm

theorem aligned_atom {p H r e : ℕ} (x : ℕ) (hp : r+e*H < p) :
    Aligned (∑ h ∈ labels p, atom p H x r e h) := by
  induction e generalizing r with
  | zero =>
    simp only [atom,pow_zero,mul_one]
    by_cases he : x % p = r
    · have hq : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
      let q := x / p
      have hx : (x:ℝ) = (r:ℝ)+(p:ℝ)*q := by
        exact_mod_cast (show x=r+p*(x/p) by rw [← he,Nat.mod_add_div])
      apply aligned_sum
      intro h _
      have ht : ((x:ℝ)-r)*h/p = (((q:ℤ)*h:ℤ):ℝ) := by
        rw [hx]
        push_cast
        field_simp
        ring
      rw [ht,phase_int]
      exact aligned_one
    · rw [complete (by omega) he]
      exact aligned_zero
  | succ e ih =>
    simp_rw [atom_succ]
    rw [← sum_div,sum_comm]
    apply Aligned.div_nat
    apply aligned_sum
    intro i hi
    rw [mem_range] at hi
    rw [Nat.succ_mul] at hp
    exact ih (by omega)

theorem aligned_local {A k p : ℕ} (r : Room A k p) (x : ℕ) :
    Aligned (localSum A k p x) := by
  have hp := r.fit
  simp only [localSum, weight, local_split, ← sum_div, sum_add_distrib]
  have h₁ := aligned_atom (p:=p) (H:=width A p) (r:=k+1) (e:=2) x (by omega)
  have h₂ := aligned_atom (p:=p) (H:=width A p) (r:=k+1+shift A p) (e:=2) x (by omega)
  simpa using (h₁.add h₂).div_nat 2

theorem atom_above {p H x r e : ℕ} (hp : r+e*H < p) (hx : r+e*H < x%p) :
    ∑ h ∈ labels p, atom p H x r e h = 0 := by
  induction e generalizing r with
  | zero =>
    simp only [atom,pow_zero,mul_one]
    exact complete (by omega) (by omega)
  | succ e ih =>
    simp_rw [atom_succ]
    rw [← sum_div,sum_comm]
    have hz : ∀ i ∈ range H, ∑ h ∈ labels p, atom p H x (r+i) e h = 0 := by
      intro i hi
      rw [mem_range] at hi
      rw [Nat.succ_mul] at hp hx
      exact ih (by omega) (by omega)
    rw [sum_eq_zero hz,zero_div]

theorem local_support {A k p x : ℕ} (r : Room A k p) (h : localSum A k p x ≠ 0) :
    x % p ≤ k+1+shift A p+2*width A p := by
  by_contra! hx
  have hp := r.fit
  apply h
  simp only [localSum, weight, local_split, ← sum_div, sum_add_distrib]
  rw [atom_above (by omega) (by omega),atom_above (by omega) (by omega),add_zero,zero_div]

theorem local_bound {A k p : ℕ} (r : Room A k p) (x : ℕ) :
    ‖localSum A k p x‖ ≤ total A 0 := by
  apply (norm_sum_le _ _).trans
  apply le_trans _ (r.local_mass 0)
  have he : labels p = large p 0 := by
    ext h
    simp only [large,tail,mem_insert,mem_filter]
    by_cases hh : h = 0
    · subst h
      simp [zero_mem r.p_pos]
    · have hp : 0 < h.natAbs := by omega
      simp [hh,hp]
  rw [← he]
  apply sum_le_sum
  intro h hh
  rw [norm_mul,phase_norm,one_mul]
  have hc := r.label_cost hh 0
  rw [retain_zero] at hc
  exact hc.trans (mul_le_of_le_one_left (cost_nonneg r.pos _ _ _)
    (by split <;> first | exact le_rfl | exact (rho_lt r.pos).le))

end Good1095
