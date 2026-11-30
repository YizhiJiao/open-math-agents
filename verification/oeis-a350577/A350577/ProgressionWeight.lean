import A350577.CharacterSum
import A350577.PrimePowerSupport
import OMAReductions.R_oeis_a350577_R1

/-!
# The precise Chebyshev weight in the residue class used by A350577

The sum occurring in H1 is exactly the Chebyshev sum of a progression once
`s ≥ 2`. At this cutoff the progression contains no higher prime powers.
-/

namespace A350577

open Finset ArithmeticFunction

noncomputable def indexedPrimeWeight (s : ℕ) : ℝ :=
  ∑ m ∈ (range (2 ^ (3 * s))).filter
    (fun m : ℕ => (2 ^ (2 * s) * m + (2 ^ (2 * s) - 1)).Prime),
    Real.log ((2 ^ (2 * s) * m + (2 ^ (2 * s) - 1) : ℕ) : ℝ)

private theorem sum_progression {q : ℕ} (B : ℕ) (hq : 1 < q) (f : ℕ → ℝ) :
    (∑ m ∈ range B, f (q * m + (q - 1))) =
      ∑ n ∈ (Icc 1 (q * B)).filter (fun n => n % q = q - 1), f n := by
  refine sum_bij (fun m _ => q * m + (q - 1)) ?_ ?_ ?_ (by intros; rfl)
  · intro m hm
    have hupper := Nat.mul_le_mul_left q (mem_range.mp hm : m + 1 ≤ B)
    rw [Nat.mul_succ] at hupper
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    simp [Nat.add_mod, Nat.mod_eq_of_lt (show q - 1 < q by omega)]
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < q) (Nat.add_right_cancel h)
  · intro n hn
    obtain ⟨hr, hmod⟩ := mem_filter.mp hn
    have he : q * (n / q) + (q - 1) = n := by
      rw [← hmod, Nat.add_comm, Nat.mod_add_div]
    refine ⟨n / q, mem_range.mpr ?_, he⟩
    by_contra! h
    have := Nat.mul_le_mul_left q h
    have := (mem_Icc.mp hr).2
    omega

theorem indexedPrimeWeight_eq_chebyshevWeight (s : ℕ) (hs : 2 ≤ s) :
    indexedPrimeWeight s = chebyshevWeight (2 ^ (5 * s)) (2 ^ (2 * s)) := by
  let q : ℕ := 2 ^ (2 * s)
  let B : ℕ := 2 ^ (3 * s)
  have hq : 1 < q := one_lt_pow₀ (by decide) (by omega)
  have hprod : q * B = 2 ^ (5 * s) := by
    dsimp [q, B]
    rw [← pow_add]
    congr 1
    omega
  let f (n : ℕ) : ℝ := if n.Prime then Real.log n else 0
  rw [indexedPrimeWeight, sum_filter]
  change (∑ m ∈ range B, f (q * m + (q - 1))) = _
  rw [sum_progression B hq f, hprod, chebyshevWeight]
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨hi, hm⟩ := mem_filter.mp hn
  exact (vonMangoldt_eq_prime_of_mod_pow_two s n hs (mem_Icc.mp hi).2 hm).symm

/-- The normalized real mass required by H1 is one quarter of x after
multiplication by the number of reduced residue classes. -/
theorem h1_iff_quarter_chebyshev :
    OMA.R_oeis_a350577_R1.H1 ↔ ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
      (2 : ℝ) ^ (5 * s) / 4 ≤
        (Nat.totient (2 ^ (2 * s)) : ℝ) * chebyshevWeight (2 ^ (5 * s)) (2 ^ (2 * s)) := by
  have hscale (s : ℕ) (hs : 2 ≤ s) :
      (8 : ℝ) ^ s ≤ 2 * indexedPrimeWeight s ↔
        (2 : ℝ) ^ (5 * s) / 4 ≤
          (Nat.totient (2 ^ (2 * s)) : ℝ) * chebyshevWeight (2 ^ (5 * s)) (2 ^ (2 * s)) := by
    have hsucc : 2 * s - 1 + 1 = 2 * s := by omega
    have hφ := Nat.totient_prime_pow_succ Nat.prime_two (2 * s - 1)
    rw [hsucc] at hφ
    have hq : 2 * Nat.totient (2 ^ (2 * s)) = 2 ^ (2 * s) := by
      calc
        _ = 2 * 2 ^ (2 * s - 1) := by simp [hφ]
        _ = 2 ^ (2 * s - 1 + 1) := (pow_succ' ..).symm
        _ = _ := by rw [hsucc]
    have hqR : 2 * (Nat.totient (2 ^ (2 * s)) : ℝ) = (2 : ℝ) ^ (2 * s) := by
      exact_mod_cast hq
    have hpow : (2 : ℝ) ^ (5 * s) = 2 ^ (2 * s) * 8 ^ s := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_mul, ← pow_add]
      congr 1
      omega
    have hpos : (0 : ℝ) < 2 ^ (2 * s) := by positivity
    rw [indexedPrimeWeight_eq_chebyshevWeight s hs, hpow, div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    calc
      _ ↔ (2 : ℝ) ^ (2 * s) * 8 ^ s ≤
          2 ^ (2 * s) * (2 * chebyshevWeight (2 ^ (5 * s)) (2 ^ (2 * s))) :=
        (mul_le_mul_iff_right₀ hpos).symm
      _ ↔ _ := by rw [← hqR]; ring_nf
  constructor <;> rintro ⟨S, h⟩ <;> refine ⟨max S 2, ?_⟩ <;> intro s hs
  · exact (hscale s (by omega)).mp (h s (by omega))
  · exact (hscale s (by omega)).mpr (h s (by omega))

end A350577
