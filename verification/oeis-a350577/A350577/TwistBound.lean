import A350577.CharacterLogDerivative
import A350577.CharacterPerron
import A350577.ContourShift
import A350577.SmoothedFourier

/-!
# Uniform bound for smoothed nonprincipal twists

Zero-freeness on the right half of the critical strip makes the logarithmic derivative
holomorphic along the contour shift. The character Perron identity then turns the
shifted integral estimate into a bound for the smoothed von Mangoldt sum.
-/

namespace A350577

open Set

/-- A right half-plane nonvanishing hypothesis gives a uniform smoothed character estimate. -/
theorem uniform_smoothedTwist_bound
    (nonvanishing : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → ∀ z : ℂ, 1 / 2 < z.re → χ.LFunction z ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → 1 ≤ x → ‖smoothedTwist x χ‖ ≤
        C * (x : ℝ) ^ (11 / 20 : ℝ) * (Real.log (2 * (q : ℝ)) + 1) := by
  obtain ⟨K, hK, hlog⟩ := exists_uniform_norm_logDeriv_LFunction_le
  obtain ⟨C, hC, hPerron⟩ := normalizedSmoothedPerron_bound K hK.le
  refine ⟨C, hC, ?_⟩
  intro x q inst χ hχ hx
  have hzero := nonvanishing χ hχ
  have hL := DirichletCharacter.differentiable_LFunction hχ
  have hd : DifferentiableOn ℂ (fun z => -logDeriv χ.LFunction z)
      {z : ℂ | z.re ∈ Icc (11 / 20 : ℝ) 2} := by
    intro z hz
    have hleft : 11 / 20 ≤ z.re := hz.1
    have hz0 : χ.LFunction z ≠ 0 := hzero z (by linarith)
    change DifferentiableWithinAt ℂ (-(deriv χ.LFunction / χ.LFunction)) _ z
    apply DifferentiableWithinAt.neg
    exact (hL.deriv z).differentiableWithinAt.div (hL z).differentiableWithinAt hz0
  have hg (z : ℂ) (hz : z.re ∈ Icc (11 / 20 : ℝ) 2) :
      ‖-logDeriv χ.LFunction z‖ ≤
        K * (1 + Real.log (2 * (q : ℝ)) + Real.log (2 + ‖z.im‖)) := by
    simpa only [norm_neg, Real.norm_eq_abs] using hlog χ hχ hzero hz.1 hz.2
  have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hq' : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [smoothedTwist, character_perron χ x hx]
  simpa only [Complex.ofReal_natCast] using
    hPerron x q (fun z => -logDeriv χ.LFunction z) hx' hq' hd hg

end A350577
