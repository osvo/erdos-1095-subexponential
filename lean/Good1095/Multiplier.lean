/-
Adaptation notice. The binomial_bound proof below is adapted from James Brofos,
Prime avoidance in consecutive integers, Apache-2.0, revision 37c03502.
https://github.com/sesco-llc/erdos-451/blob/37c03502cdb579d15fa4200d620206c10a81ab6d/lean/shared/Erdos451/Application.lean
For problem 1095 we use it with a different exceptional-prime multiplier.
Changes made with OpenAI Codex, December 2026.
-/
module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A small multiplier for exceptional prime tests

The candidate combines a power of `lcmUpto` with the square of a binomial
coefficient. A divisor from the lcm part is a high prime power. A prime
dividing the binomial part appears twice, while a prime outside both parts
has no carry in the units digit.
-/

@[expose] public section

open Filter Real

namespace Good1095

/-- The arithmetic candidate, with `m = k / M`. -/
def multiplierCandidate (k M : ℕ) : ℕ :=
  (Nat.lcmUpto (k / M)) ^ 4 * ((k + k / M).choose (k / M)) ^ 2

private theorem binomial_bound {a : ℝ} (ha : 0 < a) {m k : ℕ}
    (hm : m ≤ k) (hm' : (m : ℝ) ≤ 2 * a ^ 2 * k) :
    (((m + k).choose m : ℕ) : ℝ) ≤ exp (4 * a * k) := by
  have h₁ : (((m + k).choose m : ℕ) : ℝ) * a ^ m ≤
      exp ((↑(m + k) : ℝ) * a) := by
    calc
      _ ≤ (((↑(m + k) : ℝ) ^ m / m.factorial) * a ^ m) :=
        mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div m (m + k)) (by positivity)
      _ = ((↑(m + k) : ℝ) * a) ^ m / m.factorial := by
        rw [mul_pow, div_mul_eq_mul_div]
      _ ≤ _ := Real.pow_div_factorial_le_exp _ (by positivity) _
  have h₂ : (a⁻¹) ^ m ≤ exp (m * a⁻¹) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp a⁻¹]) _
  have h₃ : (m : ℝ) * a⁻¹ ≤ 2 * a * k := by
    rw [← div_eq_mul_inv, div_le_iff₀ ha]
    linarith
  calc
    _ = ((((m + k).choose m : ℕ) : ℝ) * a ^ m) * (a⁻¹) ^ m := by
      rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ ha.ne', one_pow, mul_one]
    _ ≤ exp ((↑(m + k) : ℝ) * a) * exp (m * a⁻¹) :=
      mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ ≤ _ := by
      rw [← exp_add, Real.exp_le_exp, Nat.cast_add]
      have hmk : (m : ℝ) ≤ k := by exact_mod_cast hm
      linarith [mul_le_mul_of_nonneg_right hmk ha.le]

private theorem sq_div_gt {k M : ℕ} (hM : 0 < M)
    (hk : (M + 1) * M ≤ k) : k < (k / M) ^ 2 := by
  let m := k / M
  have hmge : M + 1 ≤ m := (Nat.le_div_iff_mul_le hM).2 hk
  have hrem : k % M < M := Nat.mod_lt _ hM
  have hdecomp : m * M + k % M = k := by
    simpa [m, mul_comm] using Nat.div_add_mod k M
  have hmul : m * M + m ≤ m ^ 2 := by
    calc
      m * M + m = m * (M + 1) := by ring
      _ ≤ m * m := Nat.mul_le_mul_left m hmge
      _ = m ^ 2 := by ring
  change k < m ^ 2
  omega

private theorem candidate_exp_bound {a c δ : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hca : c ≤ a ^ 2) (hcostL : 4 * (log 4 + 4) * c ≤ δ / 2)
    (hcostB : 8 * a ≤ δ / 2) {M : ℕ} (_hM : 0 < M)
    (hMinv : c⁻¹ ≤ (M : ℝ)) (k : ℕ) :
    (multiplierCandidate k M : ℝ) ≤ exp (δ * k) := by
  let m := k / M
  let C : ℝ := log 4 + 4
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmnat : m ≤ k := Nat.div_le_self k M
  have hMbound : 1 ≤ c * (M : ℝ) := by
    calc
      1 = c * c⁻¹ := by field_simp
      _ ≤ c * M := mul_le_mul_of_nonneg_left hMinv hc.le
  have hmcast : (m : ℝ) ≤ c * k := by
    have hdiv : (m : ℝ) * M ≤ k := by
      exact_mod_cast (Nat.div_mul_le_self k M)
    calc
      (m : ℝ) = m * 1 := by ring
      _ ≤ m * (c * M) := mul_le_mul_of_nonneg_left hMbound (by positivity)
      _ = c * (m * M) := by ring
      _ ≤ c * k := mul_le_mul_of_nonneg_left hdiv hc.le
  have hmchoose : (m : ℝ) ≤ 2 * a ^ 2 * k := by
    calc
      (m : ℝ) ≤ c * k := hmcast
      _ ≤ a ^ 2 * k := mul_le_mul_of_nonneg_right hca (by positivity)
      _ ≤ 2 * a ^ 2 * k := by
        nlinarith [mul_nonneg (sq_nonneg a) (show (0 : ℝ) ≤ k by positivity)]
  have hchoose : (((k + m).choose m : ℕ) : ℝ) ≤ exp (4 * a * k) := by
    simpa [add_comm] using binomial_bound ha hmnat hmchoose
  have hlogL : log (Nat.lcmUpto m : ℝ) ≤ C * m := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    exact Chebyshev.psi_le_const_mul_self (by positivity)
  have hL : (Nat.lcmUpto m : ℝ) ≤ exp (C * m) := by
    calc
      _ = exp (log (Nat.lcmUpto m : ℝ)) :=
        (Real.exp_log (by exact_mod_cast Nat.lcmUpto_pos m)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hlogL
  have hL4 : (Nat.lcmUpto m : ℝ) ^ 4 ≤ exp (4 * C * m) := by
    calc
      _ ≤ (exp (C * m)) ^ 4 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; apply congrArg Real.exp; push_cast; ring
  have hchoose2 : (((k + m).choose m : ℕ) : ℝ) ^ 2 ≤ exp (8 * a * k) := by
    calc
      _ ≤ (exp (4 * a * k)) ^ 2 := by gcongr
      _ = _ := by rw [← Real.exp_nat_mul]; apply congrArg Real.exp; push_cast; ring
  have hLC : 4 * C * m ≤ (δ / 2) * k := by
    calc
      _ ≤ 4 * C * (c * k) := mul_le_mul_of_nonneg_left hmcast (by positivity)
      _ = (4 * C * c) * k := by ring
      _ ≤ (δ / 2) * k :=
        mul_le_mul_of_nonneg_right (by simpa [C] using hcostL) (by positivity)
  have hBC : 8 * a * k ≤ (δ / 2) * k :=
    mul_le_mul_of_nonneg_right hcostB (by positivity)
  calc
    (multiplierCandidate k M : ℝ) =
        (Nat.lcmUpto m : ℝ) ^ 4 * (((k + m).choose m : ℕ) : ℝ) ^ 2 := by
          simp [multiplierCandidate, m]
    _ ≤ exp (4 * C * m) * exp (8 * a * k) :=
      mul_le_mul hL4 hchoose2 (by positivity) (by positivity)
    _ = exp (4 * C * m + 8 * a * k) := (Real.exp_add _ _).symm
    _ ≤ exp (δ * k) := Real.exp_le_exp.mpr (by linarith)

private theorem small_prime_power {k m p : ℕ} (hp : p.Prime)
    (hpm : p ≤ m) (hm : m ^ 2 > k) :
    ∃ e : ℕ, k < p ^ e ∧ p ^ e ∣ (Nat.lcmUpto m) ^ 4 := by
  let a := Nat.log p m
  have ha : 1 ≤ a := Nat.le_log_of_pow_le hp.one_lt (by simpa [a] using hpm)
  have hmlt : m < p ^ (a + 1) := Nat.lt_pow_succ_log_self hp.one_lt m
  have hmlt' : m < p ^ (2 * a) := hmlt.trans_le
    (Nat.pow_le_pow_right hp.pos (by omega))
  have hkpow : k < p ^ (a * 4) := by
    have hpow : m ^ 2 < (p ^ (2 * a)) ^ 2 :=
      Nat.pow_lt_pow_left hmlt' (by decide)
    rw [← pow_mul] at hpow
    convert hm.trans hpow using 1
    ring
  have hdiv : p ^ a ∣ Nat.lcmUpto m :=
    (hp.pow_dvd_iff_le_factorization (Nat.lcmUpto_ne_zero m)).2 (by
      rw [Nat.factorization_lcmUpto m hp])
  refine ⟨a * 4, hkpow, ?_⟩
  simpa [pow_mul] using pow_dvd_pow_of_dvd hdiv 4

private theorem units_carry_implies_prime_dvd {k m p : ℕ} (hp : p.Prime)
    (hpm : m < p) (hpk : p ≤ k)
    (hcarry : p ≤ k % p + m) : p ∣ (k + m).choose m := by
  have hlog : 1 ≤ Nat.log p (k + m) :=
    Nat.le_log_of_pow_le hp.one_lt (by simpa using hpk.trans (Nat.le_add_right k m))
  have hfac : 0 < ((k + m).choose m).factorization p := by
    rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    apply Finset.card_pos.mpr
    refine ⟨1, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_of_le hlog⟩
    · simpa [Nat.mod_eq_of_lt hpm, add_comm] using hcarry
  exact Nat.dvd_of_factorization_pos hfac.ne'

/-- If `m² > k`, every prime at most `k` either has a high power in the
candidate or has a safe units digit and does not divide the candidate. -/
theorem multiplierCandidate_prime_test {k M p : ℕ} (hp : p.Prime)
    (hM : 0 < M) (hm : (k / M) ^ 2 > k) (hpk : p ≤ k) :
    (∃ e : ℕ, k < p ^ e ∧ p ^ e ∣ multiplierCandidate k M) ∨
    (¬ p ∣ multiplierCandidate k M ∧ k < M * p ∧ k < p ^ 2 ∧
      k % p + k / M < p) := by
  let m := k / M
  have hmc : m ^ 2 > k := hm
  by_cases hpm : p ≤ m
  · obtain ⟨e, he, hdiv⟩ := small_prime_power hp hpm hmc
    exact Or.inl ⟨e, he, dvd_mul_of_dvd_left hdiv _⟩
  · have hmp : m < p := by omega
    have hsq : k < p ^ 2 := hm.trans (Nat.pow_lt_pow_left hmp (by decide))
    have hstep : k < M * p := by
      have hrem : k % M < M := Nat.mod_lt _ hM
      have hdecomp : m * M + k % M = k := by
        simpa [m, mul_comm] using Nat.div_add_mod k M
      have hmul : m * M + M ≤ p * M := by
        simpa [add_mul] using Nat.mul_le_mul_right M (by omega : m + 1 ≤ p)
      rw [mul_comm M p]
      omega
    by_cases hd : p ∣ multiplierCandidate k M
    · have hnotL : ¬ p ∣ Nat.lcmUpto m := by
        intro h
        have hpos := hp.factorization_pos_of_dvd (Nat.lcmUpto_ne_zero m) h
        rw [Nat.factorization_lcmUpto m hp, Nat.log_of_lt hmp] at hpos
        omega
      have hbin : p ∣ (k + m).choose m := by
        have hd' : p ∣ (Nat.lcmUpto m) ^ 4 * ((k + m).choose m) ^ 2 := hd
        rcases (hp.dvd_mul).mp hd' with h | h
        · exact False.elim (hnotL (hp.dvd_of_dvd_pow h))
        · exact hp.dvd_of_dvd_pow h
      have hdiv : p ^ 2 ∣ multiplierCandidate k M := by
        unfold multiplierCandidate
        dsimp [m] at hbin ⊢
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hbin 2) _
      exact Or.inl ⟨2, hsq, hdiv⟩
    · refine Or.inr ⟨hd, hstep, hsq, ?_⟩
      by_contra hcarry
      have hc : p ≤ k % p + m := by omega
      have hdiv : p ∣ (k + m).choose m :=
        units_carry_implies_prime_dvd hp hmp hpk hc
      have hdivB : p ∣ multiplierCandidate k M := by
        unfold multiplierCandidate
        dsimp [m] at hdiv ⊢
        exact dvd_mul_of_dvd_right
          (by simpa [pow_two] using dvd_mul_of_dvd_left hdiv ((k + m).choose m)) _
      exact hd hdivB

/-- A fixed denominator `M` makes the multiplier subexponential and gives
every prime up to `k` one of the two required tests. -/
theorem exists_multiplier (δ : ℝ) (hδ : 0 < δ) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp (δ * k) ∧
        ∀ p : ℕ, p.Prime → p ≤ k →
          ((∃ e : ℕ, k < p ^ e ∧ p ^ e ∣ B) ∨
            (¬ p ∣ B ∧ k < M * p ∧ k < p ^ 2 ∧ k % p + (k / M) < p)) := by
  let a : ℝ := min (δ / 32) (1 / 2)
  have ha : 0 < a := lt_min (by positivity) (by norm_num)
  have haδ : a ≤ δ / 32 := min_le_left _ _
  have hcostB : 8 * a ≤ δ / 2 := by linarith
  let C : ℝ := log 4 + 4
  have hC : 0 < C := by dsimp [C]; positivity
  let c : ℝ := min (a ^ 2) (δ / (8 * C))
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hca : c ≤ a ^ 2 := min_le_left _ _
  have hcδ : c ≤ δ / (8 * C) := min_le_right _ _
  have hcostL : 4 * (log 4 + 4) * c ≤ δ / 2 := by
    have hbound : c * (8 * C) ≤ δ :=
      (le_div_iff₀ (by positivity : 0 < 8 * C)).mp hcδ
    dsimp [C] at hbound
    linarith
  obtain ⟨M, hM⟩ := exists_nat_gt (max (2 : ℝ) c⁻¹)
  have hM2 : 2 ≤ M := by
    have h : (2 : ℝ) ≤ M := (le_max_left _ _).trans hM.le
    exact_mod_cast h
  have hMpos : 0 < M := by omega
  have hMinv : c⁻¹ ≤ (M : ℝ) := (le_max_right _ _).trans hM.le
  refine ⟨M, hM2, ?_⟩
  filter_upwards [eventually_ge_atTop ((M + 1) * M)] with k hk
  let B := multiplierCandidate k M
  have hBpos : 0 < B := by
    dsimp [B, multiplierCandidate]
    have hch : 0 < (k + k / M).choose (k / M) :=
      Nat.choose_pos (Nat.le_add_left (k / M) k)
    exact mul_pos (pow_pos (Nat.lcmUpto_pos _) _) (pow_pos hch _)
  refine ⟨B, Nat.succ_le_of_lt hBpos, ?_, ?_⟩
  · exact candidate_exp_bound ha hc hca hcostL hcostB hMpos hMinv k
  · intro p hp hpk
    exact multiplierCandidate_prime_test hp hMpos (sq_div_gt hMpos hk) hpk

end Good1095
