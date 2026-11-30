import A350577.WeightedPerron

namespace A350577

open Complex MeasureTheory

/-- The weighted sum of a Dirichlet character against the von Mangoldt function,
expressed as a vertical integral on the line with real part 2. -/
theorem character_perron {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℕ)
    (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Ioo 0 x, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) *
      ((1 - (n : ℝ) / x : ℝ) : ℂ)) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        (-logDeriv χ.LFunction ((2 : ℂ) + t * I)) *
          ((x : ℂ) ^ ((2 : ℂ) + t * I) /
            (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))) := by
  let a (n : ℕ) : ℂ := χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)
  have hsum : LSeriesSummable a (2 : ℂ) :=
    χ.LSeriesSummable_twist_vonMangoldt (by norm_num)
  have hnorm : Summable (fun n : ℕ ↦ ‖a n‖ / (n : ℝ) ^ (2 : ℝ)) := by
    apply hsum.norm.congr
    intro n
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · subst n
      simp [a]
    · simp [hn]
  have hseries (z : ℂ) (hz : 1 < z.re) : LSeries a z = -logDeriv χ.LFunction z := by
    rw [logDeriv_apply, ← neg_div, χ.deriv_LFunction_eq_deriv_LSeries hz,
      χ.LFunction_eq_LSeries hz]
    exact χ.LSeries_twist_vonMangoldt_eq hz
  have hkernel (z : ℂ) (hz : z ≠ 0) (hz₁ : z + 1 ≠ 0) :
      (x : ℂ) ^ z * (1 / z - 1 / (z + 1)) = (x : ℂ) ^ z / (z * (z + 1)) := by
    field_simp <;> ring
  calc
    _ = ∑ n ∈ Finset.Ioo 0 x, a n * ((1 - ((n : ℝ) / x) ^ (1 : ℝ) : ℝ) : ℂ) := by
      simp only [Real.rpow_one, a, mul_comm (χ _)]
    _ = _ := by
      rw [SchoenfeldRH.Explicit.perron_weighted_mu a 2 1 (by norm_num) (by norm_num)
        hnorm x hx]
      simp only [ofReal_ofNat, ofReal_one]
      congr 1
      apply integral_congr_ae
      filter_upwards [] with t
      let z : ℂ := (2 : ℂ) + t * I
      have hz : 1 < z.re := by norm_num [z]
      have h0 : z ≠ 0 := ne_zero_of_re_pos (by linarith)
      have h1 : z + 1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
      change LSeries a z * ((x : ℂ) ^ z * (1 / z - 1 / (z + 1))) =
        (-logDeriv χ.LFunction z) * ((x : ℂ) ^ z / (z * (z + 1)))
      rw [hseries z hz, hkernel z h0 h1]

/-- The same identity with the endpoint included, where the weight vanishes. -/
theorem character_perron_Icc {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℕ)
    (hx : 1 ≤ x) :
    (∑ n ∈ Finset.Icc 1 x, (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod q) *
      ((1 - (n : ℝ) / x : ℝ) : ℂ)) =
      (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        (-logDeriv χ.LFunction ((2 : ℂ) + t * I)) *
          ((x : ℂ) ^ ((2 : ℂ) + t * I) /
            (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))) := by
  rw [← character_perron χ x hx]
  symm
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Icc, Finset.mem_Ioo] at *
    omega
  · intro n hn hnot
    simp only [Finset.mem_Icc, Finset.mem_Ioo] at hn hnot
    have hnx : n = x := by omega
    subst n
    have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    simp [hx0]

end A350577
