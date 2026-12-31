module

public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Prime tests for binomial coefficients

This module reduces the interval construction to explicit divisibility tests.
The arithmetic input is Kummer's formula in `Nat.factorization_choose'`.
-/

@[expose] public section

namespace Good1095.Digits

private theorem carry_gives_multiple {m k q : ℕ} (hq : 0 < q) (hk : k < q)
    (hcarry : q ≤ k % q + m % q) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ q ∣ m + j := by
  have hr : m % q < q := Nat.mod_lt _ hq
  have hkm : k % q = k := Nat.mod_eq_of_lt hk
  let j := q - m % q
  have hjpos : 1 ≤ j := by dsimp [j]; omega
  have hjk : j ≤ k := by dsimp [j]; omega
  have hjq : m % q + j = q := by dsimp [j]; omega
  refine ⟨j, hjpos, hjk, ?_⟩
  refine ⟨m / q + 1, ?_⟩
  have hm := Nat.mod_add_div m q
  rw [Nat.mul_add]
  omega

private theorem no_carry_of_large_divisor {p e m k K i : ℕ}
    (hp : p.Prime) (hK : k ≤ K) (hd : K < p ^ e) (hm : p ^ e ∣ m)
    (_hi : 1 ≤ i) : k % p ^ i + m % p ^ i < p ^ i := by
  have hqpos : 0 < p ^ i := pow_pos hp.pos _
  rcases le_total i e with hie | hei
  · have hdiv : p ^ i ∣ m := (pow_dvd_pow p hie).trans hm
    simp [Nat.mod_eq_zero_of_dvd hdiv, Nat.mod_lt _ hqpos]
  · have hdi : p ^ e ∣ p ^ i := pow_dvd_pow p hei
    have hmod : p ^ e ∣ m % p ^ i := (Nat.dvd_mod_iff hdi).2 hm
    have hq : k < p ^ i := lt_of_le_of_lt hK (hd.trans_le
      (Nat.pow_le_pow_right hp.pos hei))
    have hr : m % p ^ i < p ^ i := Nat.mod_lt _ hqpos
    have hsub : p ^ e ∣ p ^ i - m % p ^ i := Nat.dvd_sub hdi hmod
    have hgap : p ^ e ≤ p ^ i - m % p ^ i :=
      Nat.le_of_dvd (by omega) hsub
    rw [Nat.mod_eq_of_lt hq]
    omega

private theorem no_carry_of_square_exclusion {p m k K i : ℕ}
    (hp : p.Prime) (hK : k ≤ K) (hsq : K < p ^ 2)
    (hunit : m % p + k % p < p)
    (hexclude : ∀ j : ℕ, 1 ≤ j → j ≤ k → ¬ p ^ 2 ∣ m + j)
    (hi : 1 ≤ i) : k % p ^ i + m % p ^ i < p ^ i := by
  by_cases hi1 : i = 1
  · subst i
    simpa [add_comm] using hunit
  · have htwo : 2 ≤ i := by omega
    have hq : k < p ^ i := lt_of_le_of_lt hK (hsq.trans_le
      (Nat.pow_le_pow_right hp.pos htwo))
    by_contra hcarry
    have hc : p ^ i ≤ k % p ^ i + m % p ^ i := by omega
    obtain ⟨j, hj1, hjk, hjdvd⟩ :=
      carry_gives_multiple (pow_pos hp.pos _) hq hc
    exact (hexclude j hj1 hjk) ((pow_dvd_pow p htwo).trans hjdvd)

/-- Either a large prime power divides `m`, or units do not carry and the interval
contains no multiple of `p²`. -/
def PrimeTest (K m k p : ℕ) : Prop :=
  (∃ e : ℕ, K < p ^ e ∧ p ^ e ∣ m) ∨
  (K < p ^ 2 ∧ m % p + k % p < p ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ k → ¬ p ^ 2 ∣ m + j)

/-- The prime test excludes `p` from each binomial coefficient. -/
theorem no_small_prime_dvd_choose {K m k p : ℕ}
    (hp : p.Prime) (hk : k ≤ K) (htest : PrimeTest K m k p) :
    ¬ p ∣ (m + k).choose k := by
  have hcarry : ∀ i : ℕ, 1 ≤ i → k % p ^ i + m % p ^ i < p ^ i := by
    intro i hi
    rcases htest with ⟨e, hK, hm⟩ | ⟨hsq, hunit, hexclude⟩
    · exact no_carry_of_large_divisor hp hk hK hm hi
    · exact no_carry_of_square_exclusion hp hk hsq hunit hexclude hi
  have hfac : ((m + k).choose k).factorization p = 0 := by
    rw [Nat.factorization_choose' hp (Nat.lt_succ_self _)]
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro i hiI hiC
    exact (Nat.not_le.mpr (hcarry i (Finset.mem_Ico.mp hiI).1)) hiC
  intro hdvd
  exact (hp.factorization_pos_of_dvd (Nat.choose_ne_zero (Nat.le_add_left k m)) hdvd).ne' hfac

/-- The same test can be imposed for every prime up to `K` while `k ≤ K`. -/
theorem all_small_primes_not_dvd_choose {K m k : ℕ} (hk : k ≤ K)
    (htest : ∀ p : ℕ, p.Prime → p ≤ K → PrimeTest K m k p) :
    ∀ p : ℕ, p.Prime → p ≤ K → ¬ p ∣ (m + k).choose k := by
  intro p hp hpk
  exact no_small_prime_dvd_choose hp hk (htest p hp hpk)

/-- A family of prime tests yields a lower bound for the least prime factor. -/
theorem minFac_gt {K m : ℕ} (hK : 1 ≤ K) (hm : 2 ≤ m)
    (htest : ∀ p : ℕ, p.Prime → p ≤ K → PrimeTest K m K p) :
    K < ((m + K).choose K).minFac := by
  have hchoose : 1 < (m + K).choose K := by
    have hbase : (K + 1).choose K = K + 1 := by
      simp
    have hle : (K + 1).choose K ≤ (m + K).choose K :=
      Nat.choose_le_choose K (by omega)
    omega
  by_contra hnot
  have hp : ((m + K).choose K).minFac.Prime :=
    Nat.minFac_prime (by omega)
  have hpk : ((m + K).choose K).minFac ≤ K := by omega
  exact no_small_prime_dvd_choose hp le_rfl (htest _ hp hpk)
    (Nat.minFac_dvd _)

/-- Bound the infimum in the Formal Conjectures definition of `g`, using its
defining set directly so that this file does not import the conjecture module. -/
theorem g_set_sInf_le {K m : ℕ} (hK : 1 ≤ K) (hm : 2 ≤ m)
    (htest : ∀ p : ℕ, p.Prime → p ≤ K → PrimeTest K m K p) :
    sInf {n : ℕ | K + 1 < n ∧ K < (n.choose K).minFac} ≤ m + K := by
  apply Nat.sInf_le
  exact ⟨by omega, minFac_gt hK hm htest⟩

end Good1095.Digits
