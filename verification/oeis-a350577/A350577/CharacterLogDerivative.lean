import A350577.CharacterBounds
import A350577.LogDerivative
import Mathlib.Tactic.NormNum

namespace A350577

open Metric

/-- A nonprincipal Dirichlet `L`-function with no zeros to the right of `1 / 2` has a
logarithmic derivative of logarithmic size, uniformly in the modulus and height. -/
theorem norm_logDeriv_LFunction_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hχ : χ ≠ 1) (hzero : ∀ w : ℂ, 1 / 2 < w.re → χ.LFunction w ≠ 0)
    {z : ℂ} (hzlo : 11 / 20 ≤ z.re) (hzhi : z.re ≤ 2) :
    ‖logDeriv χ.LFunction z‖ ≤ 29800 *
      (1 + Real.log (2 * (q : ℝ)) + Real.log (2 + |z.im|)) := by
  let c : ℂ := ⟨2, z.im⟩
  let Q : ℝ := 2 * (q : ℝ)
  let H : ℝ := 2 + |z.im|
  let M : ℝ := 2 * Q * H
  have hq : (1 : ℝ) ≤ q := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hQ : 1 ≤ Q := by dsimp [Q]; linarith
  have hH : 1 ≤ H := by dsimp [H]; linarith [abs_nonneg z.im]
  have hcNorm : ‖c‖ ≤ H := by
    rw [show c = (2 : ℂ) + (z.im : ℂ) * Complex.I by simp [c, Complex.mk_eq_add_mul_I]]
    simpa [H, norm_mul, Complex.norm_real, Real.norm_eq_abs] using
      norm_add_le (2 : ℂ) ((z.im : ℂ) * Complex.I)
  have diskProperty (w : ℂ) (hw : w ∈ ball c (149 / 100 : ℝ)) :
      1 / 2 < w.re ∧ ‖w‖ ≤ 2 * H := by
    have hwNorm : ‖w - c‖ < (149 / 100 : ℝ) := by
      simpa only [mem_ball, dist_eq_norm] using hw
    have hreal := (Complex.abs_re_le_norm (w - c)).trans_lt hwNorm
    rw [Complex.sub_re] at hreal
    change |w.re - 2| < (149 / 100 : ℝ) at hreal
    refine ⟨by linarith [(abs_lt.mp hreal).1], ?_⟩
    have hnorm : ‖w‖ ≤ ‖w - c‖ + ‖c‖ := norm_le_norm_sub_add w c
    dsimp [H] at hcNorm ⊢
    linarith [abs_nonneg z.im]
  have hzdist : dist z c ≤ (29 / 20 : ℝ) := by
    rw [dist_eq_norm, show z - c = ((z.re - 2 : ℝ) : ℂ) by
      apply Complex.ext <;> simp [c], Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hzhi)]
    linarith
  have hupper (w : ℂ) (hw : w ∈ ball c (149 / 100 : ℝ)) : ‖χ.LFunction w‖ ≤ M := by
    obtain ⟨hwRe, hwNorm⟩ := diskProperty w hw
    calc
      ‖χ.LFunction w‖ ≤ Q * ‖w‖ := norm_LFunction_le_two_mul_of_half_le_re χ hχ hwRe.le
      _ ≤ Q * (2 * H) := mul_le_mul_of_nonneg_left hwNorm (zero_le_one.trans hQ)
      _ = M := by dsimp [M]; ring
  have hbound := norm_logDeriv_le_of_ball (r := 29 / 20) (R := 149 / 100) (m := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (half_le_norm_LFunction χ (s := c) le_rfl)
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn
    (fun w hw => hzero w (diskProperty w hw).1) hupper hzdist
  have hlog : Real.log (M / (1 / 2)) + 1 ≤ 4 * (1 + Real.log Q + Real.log H) := by
    have hM : M / (1 / 2) = 4 * (Q * H) := by dsimp [M]; ring
    have hQ0 : Q ≠ 0 := (zero_lt_one.trans_le hQ).ne'
    have hH0 : H ≠ 0 := (zero_lt_one.trans_le hH).ne'
    rw [hM, Real.log_mul (by norm_num) (mul_ne_zero hQ0 hH0), Real.log_mul hQ0 hH0]
    have hlog4 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)
    linarith [Real.log_nonneg hQ, Real.log_nonneg hH]
  calc
    ‖logDeriv χ.LFunction z‖ ≤ 7450 * (Real.log (M / (1 / 2)) + 1) := by
      convert hbound using 1
      ring
    _ ≤ 7450 * (4 * (1 + Real.log Q + Real.log H)) := by gcongr
    _ = 29800 * (1 + Real.log (2 * (q : ℝ)) + Real.log (2 + |z.im|)) := by
      dsimp [Q, H]
      ring

theorem exists_uniform_norm_logDeriv_LFunction_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → (∀ w : ℂ, 1 / 2 < w.re → χ.LFunction w ≠ 0) →
      ∀ {z : ℂ}, 11 / 20 ≤ z.re → z.re ≤ 2 →
        ‖logDeriv χ.LFunction z‖ ≤ C *
          (1 + Real.log (2 * (q : ℝ)) + Real.log (2 + |z.im|)) :=
  ⟨29800, by norm_num, fun χ hχ hzero _ hzlo hzhi =>
    norm_logDeriv_LFunction_le χ hχ hzero hzlo hzhi⟩

end A350577
