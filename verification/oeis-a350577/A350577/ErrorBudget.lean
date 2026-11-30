import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace A350577

open Filter
open scoped Topology

/-- The total error of at most `2^(2s)` twists with exponent `11/20`
eventually fits between the principal lower bound `27x/100` and the target `x/4`. -/
theorem eventual_twist_error (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ s : ℕ in atTop,
      (2 : ℝ) ^ (2 * s) *
        (C * ((2 : ℝ) ^ (5 * s)) ^ (11 / 20 : ℝ) *
          (Real.log (2 * (2 : ℝ) ^ (2 * s)) + 1)) ≤ (2 : ℝ) ^ (5 * s) / 50 := by
  let b : ℝ := (2 : ℝ) ^ (1 / 4 : ℝ)
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hlin : Tendsto (fun s : ℕ => (s : ℝ) / b ^ s) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hb
  have hconst : Tendsto (fun s : ℕ => 1 / b ^ s) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 hb
  have ht : Tendsto (fun s : ℕ => 2 * C * ((s : ℝ) / b ^ s + 1 / b ^ s)) atTop (𝓝 0) := by
    simpa using (hlin.add hconst).const_mul (2 * C)
  filter_upwards [(tendsto_order.mp ht).2 (1 / 50 : ℝ) (by norm_num)] with s hs
  have hbpos : 0 < b ^ s := pow_pos (by linarith : 0 < b) _
  rw [← add_div, ← mul_div_assoc] at hs
  have hpoly := (div_lt_iff₀ hbpos).mp hs
  have hlog : Real.log (2 * (2 : ℝ) ^ (2 * s)) + 1 ≤ 2 * ((s : ℝ) + 1) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
    nlinarith [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (s : ℝ))]
  have hcoeff : C * (Real.log (2 * (2 : ℝ) ^ (2 * s)) + 1) ≤ b ^ s / 50 := by
    nlinarith [mul_le_mul_of_nonneg_left hlog hC]
  have hidentity :
      (2 : ℝ) ^ (2*s) * (((2 : ℝ) ^ (5*s)) ^ (11/20 : ℝ)) * b ^ s = 2 ^ (5*s) := by
    dsimp [b]
    simp only [← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  calc
    _ = ((2 : ℝ) ^ (2*s) * (((2 : ℝ) ^ (5*s)) ^ (11/20 : ℝ))) *
        (C * (Real.log (2 * (2 : ℝ) ^ (2 * s)) + 1)) := by ring
    _ ≤ ((2 : ℝ) ^ (2*s) * (((2 : ℝ) ^ (5*s)) ^ (11/20 : ℝ))) * (b ^ s / 50) :=
      mul_le_mul_of_nonneg_left hcoeff (by positivity)
    _ = _ := by rw [← mul_div_assoc, hidentity]

end A350577
