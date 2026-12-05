import OMAReductions.R_mo_139058_R2
import Mathlib

/-!
# Periodic lifts in the dyadic reciprocal recurrence

This reduction refines UlteriorAI's second hypothesis in MathOverflow 139058
(PR #124535). For modulus D at time n, the lower endpoint two steps later
is either the old lower endpoint or that endpoint plus D. Each parity has
its own binary sequence of these choices.

If either sequence is eventually periodic, some upper endpoint on that
parity is composite. Over one period the upper endpoints have geometric
successive differences. If all were prime, an affine permutation modulo
one of those primes would force a larger term to be divisible by it.
The companion proof establishes H1 for both parities.
The case in which neither parity is eventually periodic remains open.
-/

namespace OMA.R_mo_139058_R2_H2_R1

/-- An eventually periodic sequence of lift choices on either parity forces
a nonprime upper endpoint on that parity. -/
def H1 : Prop :=
  ∀ (d : ℕ) (a : ℕ → ℕ), 0 < d →
    (∀ n, a (n + 2) = a n ∨ a (n + 2) = a n + 2 ^ n * d) →
    ∀ b < 2, (∃ N P : ℕ, 0 < P ∧ ∀ k ≥ N,
      (a (2 * (k + P) + b + 2) = a (2 * (k + P) + b) ↔
       a (2 * k + b + 2) = a (2 * k + b))) →
    ∃ k : ℕ, ¬ (a (2 * k + b) + 2 ^ (2 * k + b) * d).Prime

/-- If neither parity's lift choices are eventually periodic and both
endpoints always remain prime, some intervening midpoint is prime. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → 6 ∣ d → ∀ a : ℕ → ℕ, a 0 < d →
    (∀ n, a (n + 1) < 2 ^ n * d ∧ a n * a (n + 1) ≡ 1 [MOD 2 ^ n * d]) →
    (∀ n, ∃ k, a n < a (n + 2 * k)) →
    (∀ b < 2, ¬ ∃ N P : ℕ, 0 < P ∧ ∀ k ≥ N,
      (a (2 * (k + P) + b + 2) = a (2 * (k + P) + b) ↔
       a (2 * k + b + 2) = a (2 * k + b))) →
    (∀ n, (a n).Prime ∧ (a n + 2 ^ n * d).Prime) →
    ∃ n, (a (n + 1) + 2 ^ n * d).Prime


/-- Two successive inverse relations fix the same residue modulo the old modulus.
The new representative lies below twice that modulus. -/
theorem inverse_lifts {d : ℕ} {a : ℕ → ℕ} (h0 : a 0 < d)
    (h : ∀ n, a (n + 1) < 2 ^ n * d ∧ a n * a (n + 1) ≡ 1 [MOD 2 ^ n * d])
    (n : ℕ) : a (n + 2) = a n ∨ a (n + 2) = a n + 2 ^ n * d := by
  let D := 2 ^ n * d
  have hdouble : 2 ^ (n + 1) * d = 2 * D := by dsimp [D]; rw [pow_succ', Nat.mul_assoc]
  have hlo : a n < D := by
    cases n with
    | zero => simpa [D] using h0
    | succ k =>
      have hprev := (h k).1
      dsimp [D]
      rw [pow_succ', Nat.mul_assoc]
      omega
  have hup : a (n + 2) < 2 * D := hdouble ▸ (h (n + 1)).1
  have hcop : (a (n + 1)).Coprime D :=
    Nat.coprime_of_mul_modEq_one (a n) (by simpa [D, Nat.mul_comm] using (h n).2)
  have hnext := (h (n + 1)).2
  rw [hdouble, Nat.mul_comm (a (n + 1))] at hnext
  have hc : a (n + 2) ≡ a n [MOD D] :=
    Nat.ModEq.cancel_right_of_coprime hcop.symm
      ((hnext.of_dvd (dvd_mul_left D 2)).trans (h n).2.symm)
  change a (n + 2) % D = a n % D at hc
  rw [Nat.mod_eq_of_lt hlo] at hc
  by_cases hsmall : a (n + 2) < D
  · exact Or.inl ((Nat.mod_eq_of_lt hsmall).symm.trans hc)
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt hsmall),
      Nat.mod_eq_of_lt (by omega : a (n + 2) - D < D)] at hc
    exact Or.inr (by omega)

theorem main : H1 → H2 → OMA.R_mo_139058_R2.H2 := by
  intro periodic irregular d hd h6 a h0 inv growth tests
  have lifts := inverse_lifts h0 inv
  have no_period (b : ℕ) (hb : b < 2) :
      ¬ ∃ N P : ℕ, 0 < P ∧ ∀ k ≥ N,
        (a (2 * (k + P) + b + 2) = a (2 * (k + P) + b) ↔
         a (2 * k + b + 2) = a (2 * k + b)) := by
    intro hp
    obtain ⟨k, hk⟩ := periodic d a hd lifts b hb hp
    exact hk (tests (2 * k + b)).2.1
  obtain ⟨n, hn⟩ := irregular d hd h6 a h0 inv growth no_period
    (fun n => ⟨(tests n).1, (tests n).2.1⟩)
  exact (tests n).2.2 hn

end OMA.R_mo_139058_R2_H2_R1
