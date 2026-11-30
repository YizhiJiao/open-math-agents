import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.IntervalCases

/-!
# Prime powers in the minus-one progression

Up to `2^(5s)`, the residue class `-1` modulo `2^(2s)` contains no higher
prime powers when `s ≥ 2`.
-/

namespace A350577

private theorem four_not_dvd_sq_add_one (a : ℕ) : ¬ 4 ∣ a ^ 2 + 1 := by
  intro h
  have hmod := ((Nat.mod_modEq a 4).pow 2).add_right 1
  change ((a % 4) ^ 2 + 1) % 4 = (a ^ 2 + 1) % 4 at hmod
  rw [Nat.mod_eq_zero_of_dvd h] at hmod
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  interval_cases a % 4 <;> norm_num at hmod

private theorem two_pow_dvd_add_one_of_odd_pow {p k e : ℕ} (hk : Odd k)
    (he : 1 ≤ e) (h : 2 ^ e ∣ p ^ k + 1) : 2 ^ e ∣ p + 1 := by
  have htwo : 2 ∣ p ^ k + 1 := by
    exact (show 2 ∣ 2 ^ e by simpa only [pow_one] using pow_dvd_pow (2 : ℕ) he).trans h
  have hpodd : ¬ 2 ∣ p := by
    intro hp
    have hkpos : 1 ≤ k := by rcases hk with ⟨r, hr⟩; omega
    have hp' : 2 ∣ p ^ k := (hp.trans (show p ∣ p ^ k by
      simpa only [pow_one] using pow_dvd_pow p hkpos))
    have hone : 2 ∣ 1 := (Nat.dvd_add_iff_right hp').mpr htwo
    norm_num at hone
  have hpplus : 2 ∣ p + 1 :=
    Nat.dvd_iff_mod_eq_zero.2 (by have := Nat.two_dvd_ne_zero.1 hpodd; omega)
  have hsum : (2 : ℤ) ∣ (p : ℤ) - (-1) := by
    rw [sub_neg_eq_add]
    exact_mod_cast hpplus
  have hpoddInt : ¬ (2 : ℤ) ∣ (p : ℤ) := by exact_mod_cast hpodd
  have hodd : ¬ (2 : ℤ) ∣ (k : ℤ) := by
    exact_mod_cast hk.not_two_dvd_nat
  -- For odd exponents the geometric factor in the lifting-the-exponent proof is odd.
  have hmult := emultiplicity_pow_sub_pow_of_prime
    (Nat.prime_iff_prime_int.1 Nat.prime_two) hsum hpoddInt hodd
  have hcast (a : ℕ) : emultiplicity (2 : ℤ) (a : ℤ) = emultiplicity 2 a :=
    Int.natCast_emultiplicity 2 a
  have hmultNat : emultiplicity 2 (p ^ k + 1) = emultiplicity 2 (p + 1) := by
    rw [← hcast, ← hcast, Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    simpa only [Nat.cast_two, hk.neg_one_pow, sub_neg_eq_add] using hmult
  exact pow_dvd_iff_le_emultiplicity.2 (hmultNat ▸ pow_dvd_iff_le_emultiplicity.1 h)

private theorem cube_gt_cutoff {s p : ℕ} (hs : 2 ≤ s) (hp : 2 ^ (2 * s) ≤ p + 1) :
    2 ^ (5 * s) < p ^ 3 := by
  let t := s - 2
  have hq : 2 ^ (2 * s) = 16 * 2 ^ (2 * t) := by
    rw [show 2 * s = 4 + 2 * t by dsimp [t]; omega, pow_add]
    rfl
  have hx : 2 ^ (5 * s) = 1024 * 2 ^ (5 * t) := by
    rw [show 5 * s = 10 + 5 * t by dsimp [t]; omega, pow_add]
    rfl
  have hbase : 15 * 2 ^ (2 * t) ≤ p := by
    have hpos : 0 < (2 : ℕ) ^ (2 * t) := by positivity
    omega
  calc
    2 ^ (5 * s) = 1024 * 2 ^ (5 * t) := hx
    _ < 15 ^ 3 * 2 ^ (5 * t) := by
      exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ ≤ 15 ^ 3 * 2 ^ (6 * t) := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = (15 * 2 ^ (2 * t)) ^ 3 := by
      rw [mul_pow, ← pow_mul]
      congr 2
      omega
    _ ≤ p ^ 3 := Nat.pow_le_pow_left hbase _

/-- The von Mangoldt weight agrees with the prime weight throughout this progression. -/
theorem vonMangoldt_eq_prime_of_mod_pow_two (s n : ℕ) (hs : 2 ≤ s)
    (hn : n ≤ 2 ^ (5 * s)) (hmod : n % 2 ^ (2 * s) = 2 ^ (2 * s) - 1) :
    ArithmeticFunction.vonMangoldt n = if n.Prime then Real.log (n : ℝ) else 0 := by
  by_cases hp : n.Prime
  · rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [if_neg hp, ArithmeticFunction.vonMangoldt_eq_zero_iff]
  intro hpow
  obtain ⟨p, k, hprime, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpow
  have hq : 1 ≤ (2 : ℕ) ^ (2 * s) := Nat.succ_le_of_lt (by positivity)
  have hd : 2 ^ (2 * s) ∣ p ^ k + 1 := by
    refine ⟨p ^ k / 2 ^ (2 * s) + 1, ?_⟩
    have hdiv := Nat.mod_add_div (p ^ k) (2 ^ (2 * s))
    rw [Nat.mul_add, mul_one]
    omega
  have hkodd : Odd k := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ho
    · have hfour : 4 ∣ 2 ^ (2 * s) := by
        simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using pow_dvd_pow (2 : ℕ) (by omega : 2 ≤ 2 * s)
      have hsquare : p ^ (r + r) = (p ^ r) ^ 2 := by rw [← two_mul, pow_mul']
      rw [hsquare] at hd
      exact (four_not_dvd_sq_add_one (p ^ r) (hfour.trans hd)).elim
    · exact ho
  have hkne : k ≠ 1 := by
    intro heq
    exact hp (by simpa [heq] using hprime)
  have hkge : 3 ≤ k := by rcases hkodd with ⟨r, hr⟩; omega
  have hdp := two_pow_dvd_add_one_of_odd_pow hkodd (by omega : 1 ≤ 2 * s) hd
  have hplen := Nat.le_of_dvd (Nat.succ_pos p) hdp
  exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_right hprime.one_le hkge) hn))
    (cube_gt_cutoff hs hplen)

end A350577
