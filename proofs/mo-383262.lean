import OMAStatements.S_mo_383262
import Mathlib

/-!
# MathOverflow 383262: an inequality for weighted complex numbers

Problem: for complex numbers `a_1, ..., a_n` and weights `p_i ≥ 0` with `p_1 + ... + p_n = 1`,

  `∑ i, p_i * |a_i| ≤ ∑ i, ∑ j, |a_i + a_j| * (p_i * p_j)`.

Proof.

Step 1 (the real case).  Let `x_1, ..., x_n` be real.  Put `u_i = 1` if `x_i < 0` and `u_i = 0`
otherwise, `U = ∑ p_i u_i` (so `0 ≤ U ≤ 1`) and `c = 2 U - 1` (so `|c| ≤ 1`).  For each pair
`(i, j)` put

  `m_ij = 1 - (1 - c) (u_i + u_j) - 2 c u_i u_j`.

It equals `1`, `c`, `c`, `-1` in the four cases for `(u_i, u_j)`, so `|m_ij| ≤ 1` and therefore
`m_ij (x_i + x_j) ≤ |x_i + x_j|`.  Multiplying by `p_i p_j ≥ 0` and summing, the right side of
the claim is at least `T = ∑ i, ∑ j, m_ij (x_i + x_j) p_i p_j`.  Expanding `T` in terms of the
three sums `∑ p_i x_i`, `∑ p_i u_i`, `∑ p_i u_i x_i`, and using `|x_i| = x_i - 2 u_i x_i` and
`∑ p_i = 1`, one finds `T = (1 + c ^ 2) ∑ p_i |x_i|`, which is at least `∑ p_i |x_i|`.

Step 2 (averaging over directions).  For a complex number `z` and a real `θ` put
`l_θ(z) = Re z * cos θ + Im z * sin θ`.  Writing `z` in polar form gives
`l_θ(z) = |z| cos (θ - arg z)`.  Since `|cos|` has period `2π`,

  `∫_0^{2π} |l_θ(z)| dθ = |z| * K`,  where  `K = ∫_0^{2π} |cos θ| dθ`.

Moreover `K ≥ ∫_0^{2π} cos² θ dθ = π > 0`, because `cos² ≤ |cos|`.

Step 3.  The map `l_θ` is additive, so Step 1 applied to `x_i = l_θ(a_i)` gives, for every `θ`,
`∑ p_i |l_θ(a_i)| ≤ ∑ i, ∑ j, |l_θ(a_i + a_j)| p_i p_j`.  Integrating over `θ` from `0` to `2π`
and using Step 2 gives `K ∑ p_i |a_i| ≤ K ∑ i, ∑ j, |a_i + a_j| p_i p_j`.  Dividing by `K > 0`
finishes the proof.
-/

namespace OMA.P383262

/-- Step 1: the inequality for real numbers. -/
theorem one_dim {n : ℕ} (x p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) :
    ∑ i, p i * |x i| ≤ ∑ i, ∑ j, |x i + x j| * (p i * p j) := by
  obtain ⟨u, hu⟩ : ∃ u : Fin n → ℝ, ∀ i, u i = if x i < 0 then 1 else 0 :=
    ⟨fun i => if x i < 0 then 1 else 0, fun i => rfl⟩
  have hu01 : ∀ i, u i = 0 ∨ u i = 1 := by
    intro i
    rw [hu i]
    split_ifs
    · right; rfl
    · left; rfl
  have habs : ∀ i, |x i| = x i - 2 * u i * x i := by
    intro i
    rw [hu i]
    split_ifs with h
    · rw [abs_of_neg h]; ring
    · rw [abs_of_nonneg (not_lt.mp h)]; ring
  have hU0 : 0 ≤ ∑ i, p i * u i := by
    apply Finset.sum_nonneg
    intro i _
    rcases hu01 i with h | h <;> rw [h] <;> nlinarith [hp i]
  have hU1 : ∑ i, p i * u i ≤ 1 := by
    rw [← hsum]
    apply Finset.sum_le_sum
    intro i _
    rcases hu01 i with h | h <;> rw [h] <;> nlinarith [hp i]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * (∑ i, p i * u i) - 1 := ⟨_, rfl⟩
  have hc1 : |c| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  have hM1 : 0 ≤ ∑ i, p i * |x i| :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (hp i) (abs_nonneg _))
  -- each term of the double sum is bounded below
  have hterm : ∀ i j,
      (1 - (1 - c) * (u i + u j) - 2 * c * (u i * u j)) * (x i + x j) * (p i * p j)
        ≤ |x i + x j| * (p i * p j) := by
    intro i j
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (hp i) (hp j))
    have hmu : |1 - (1 - c) * (u i + u j) - 2 * c * (u i * u j)| ≤ 1 := by
      rcases hu01 i with hi | hi <;> rcases hu01 j with hj | hj <;> rw [hi, hj]
      · norm_num
      · have e : (1 : ℝ) - (1 - c) * (0 + 1) - 2 * c * (0 * 1) = c := by ring
        rw [e]; exact hc1
      · have e : (1 : ℝ) - (1 - c) * (1 + 0) - 2 * c * (1 * 0) = c := by ring
        rw [e]; exact hc1
      · have e : (1 : ℝ) - (1 - c) * (1 + 1) - 2 * c * (1 * 1) = -1 := by ring
        rw [e]; norm_num
    calc (1 - (1 - c) * (u i + u j) - 2 * c * (u i * u j)) * (x i + x j)
        ≤ |(1 - (1 - c) * (u i + u j) - 2 * c * (u i * u j)) * (x i + x j)| := le_abs_self _
      _ = |1 - (1 - c) * (u i + u j) - 2 * c * (u i * u j)| * |x i + x j| := abs_mul _ _
      _ ≤ 1 * |x i + x j| := mul_le_mul_of_nonneg_right hmu (abs_nonneg _)
      _ = |x i + x j| := one_mul _
  -- the lower bounds add up to `(1 + c ^ 2) * ∑ p_i |x_i|`
  have e1 : ∑ i, p i * |x i| = (∑ i, p i * x i) - 2 * ∑ i, p i * u i * x i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [habs i]; ring
  have e2 : ∑ i, ∑ j,
      (1 - (1 - c) * (u i + u j) - 2 * c * (u i * u j)) * (x i + x j) * (p i * p j)
      = (∑ i, p i * x i) * (∑ j, p j) + (∑ i, p i) * (∑ j, p j * x j)
        - (1 - c) * ((∑ i, p i * u i * x i) * (∑ j, p j) + (∑ i, p i * u i) * (∑ j, p j * x j)
          + (∑ i, p i * x i) * (∑ j, p j * u j) + (∑ i, p i) * (∑ j, p j * u j * x j))
        - 2 * c * ((∑ i, p i * u i * x i) * (∑ j, p j * u j)
          + (∑ i, p i * u i) * (∑ j, p j * u j * x j)) := by
    have dsum : ∀ f g : Fin n → ℝ, (∑ i, f i) * (∑ j, g j) = ∑ i, ∑ j, f i * g j :=
      fun f g => Finset.sum_mul_sum _ _ _ _
    simp only [dsum]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    ring
  have hT : ∑ i, ∑ j,
      (1 - (1 - c) * (u i + u j) - 2 * c * (u i * u j)) * (x i + x j) * (p i * p j)
      = (1 + c ^ 2) * ∑ i, p i * |x i| := by
    rw [e2, e1, hsum, hc]
    ring
  calc ∑ i, p i * |x i| ≤ (1 + c ^ 2) * ∑ i, p i * |x i| := by
        nlinarith [mul_nonneg (sq_nonneg c) hM1]
    _ = ∑ i, ∑ j,
          (1 - (1 - c) * (u i + u j) - 2 * c * (u i * u j)) * (x i + x j) * (p i * p j) :=
        hT.symm
    _ ≤ ∑ i, ∑ j, |x i + x j| * (p i * p j) :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hterm i j))

/-- The constant `K = ∫_0^{2π} |cos θ| dθ`; only its positivity is used. -/
noncomputable def cosMass : ℝ := ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ|

theorem cont_abs_cos : Continuous fun θ : ℝ => |Real.cos θ| := Real.continuous_cos.abs

theorem cosMass_pos : 0 < cosMass := by
  have h1 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 ≤ cosMass := by
    unfold cosMass
    apply intervalIntegral.integral_mono_on (by positivity)
    · exact (Real.continuous_cos.pow 2).intervalIntegrable _ _
    · exact cont_abs_cos.intervalIntegrable _ _
    · intro θ _
      have h0 : 0 ≤ |Real.cos θ| := abs_nonneg _
      have h2 : |Real.cos θ| ≤ 1 := Real.abs_cos_le_one θ
      rw [← sq_abs]
      nlinarith
  rw [integral_cos_sq] at h1
  simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_zero, zero_add] at h1
  linarith [Real.pi_pos]

/-- Step 2: the average of `|Re z * cos θ + Im z * sin θ|` over a full turn is `‖z‖ * K`. -/
theorem integral_abs_proj (z : ℂ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |z.re * Real.cos θ + z.im * Real.sin θ|
      = ‖z‖ * cosMass := by
  have h : ∀ θ : ℝ, |z.re * Real.cos θ + z.im * Real.sin θ|
      = ‖z‖ * |Real.cos (θ - Complex.arg z)| := by
    intro θ
    have hre := Complex.norm_mul_cos_arg z
    have him := Complex.norm_mul_sin_arg z
    have e : z.re * Real.cos θ + z.im * Real.sin θ
        = ‖z‖ * Real.cos (θ - Complex.arg z) := by
      rw [Real.cos_sub, ← hre, ← him]
      ring
    rw [e, abs_mul, abs_of_nonneg (norm_nonneg z)]
  simp only [h]
  rw [intervalIntegral.integral_const_mul]
  congr 1
  have hper : Function.Periodic (fun v : ℝ => |Real.cos v|) (2 * Real.pi) := by
    intro v
    simp only [Real.cos_add_two_pi]
  calc ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (θ - Complex.arg z)|
      = ∫ θ in (0 - Complex.arg z)..(2 * Real.pi - Complex.arg z), |Real.cos θ| :=
        intervalIntegral.integral_comp_sub_right (fun v : ℝ => |Real.cos v|) (Complex.arg z)
    _ = ∫ θ in (0 - Complex.arg z)..(0 - Complex.arg z + 2 * Real.pi), |Real.cos θ| := by
        rw [show 2 * Real.pi - Complex.arg z = 0 - Complex.arg z + 2 * Real.pi by ring]
    _ = ∫ θ in (0 : ℝ)..(0 + 2 * Real.pi), |Real.cos θ| :=
        hper.intervalIntegral_add_eq _ _
    _ = cosMass := by
        rw [zero_add]
        rfl

theorem cont_proj (z : ℂ) :
    Continuous fun θ : ℝ => |z.re * Real.cos θ + z.im * Real.sin θ| :=
  ((continuous_const.mul Real.continuous_cos).add
    (continuous_const.mul Real.continuous_sin)).abs

end OMA.P383262

open OMA.P383262

theorem OMA.solution : type_of% @OMA.S_mo_383262.main := by
  intro n a p hp hsum
  -- Step 3: the real inequality in every direction
  have hpt : ∀ θ : ℝ, ∑ i, p i * |(a i).re * Real.cos θ + (a i).im * Real.sin θ|
      ≤ ∑ i, ∑ j,
        |(a i + a j).re * Real.cos θ + (a i + a j).im * Real.sin θ| * (p i * p j) := by
    intro θ
    have h := one_dim (fun i => (a i).re * Real.cos θ + (a i).im * Real.sin θ) p hp hsum
    have e : ∀ i j, (a i).re * Real.cos θ + (a i).im * Real.sin θ
        + ((a j).re * Real.cos θ + (a j).im * Real.sin θ)
        = (a i + a j).re * Real.cos θ + (a i + a j).im * Real.sin θ := by
      intro i j
      rw [Complex.add_re, Complex.add_im]
      ring
    simp only [e] at h
    exact h
  have hf : Continuous fun θ : ℝ =>
      ∑ i, p i * |(a i).re * Real.cos θ + (a i).im * Real.sin θ| :=
    continuous_finsetSum _ (fun i _ => continuous_const.mul (cont_proj (a i)))
  have hg : Continuous fun θ : ℝ => ∑ i, ∑ j,
      |(a i + a j).re * Real.cos θ + (a i + a j).im * Real.sin θ| * (p i * p j) :=
    continuous_finsetSum _ (fun i _ => continuous_finsetSum _
      (fun j _ => (cont_proj (a i + a j)).mul continuous_const))
  have hint := intervalIntegral.integral_mono_on (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    (hf.intervalIntegrable (μ := MeasureTheory.volume) _ _)
    (hg.intervalIntegrable (μ := MeasureTheory.volume) _ _) (fun θ _ => hpt θ)
  -- both integrals are computed with Step 2
  have hL : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ∑ i, p i * |(a i).re * Real.cos θ + (a i).im * Real.sin θ|
      = cosMass * ∑ i, p i * ‖a i‖ := by
    have hsw := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 2 * Real.pi) (s := Finset.univ)
      (f := fun (i : Fin n) (θ : ℝ) => p i * |(a i).re * Real.cos θ + (a i).im * Real.sin θ|)
      (fun i _ => (continuous_const.mul (cont_proj (a i))).intervalIntegrable _ _)
    rw [hsw, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [intervalIntegral.integral_const_mul, integral_abs_proj]
    ring
  have hR : ∫ θ in (0 : ℝ)..(2 * Real.pi), ∑ i, ∑ j,
      |(a i + a j).re * Real.cos θ + (a i + a j).im * Real.sin θ| * (p i * p j)
      = cosMass * ∑ i, ∑ j, ‖a i + a j‖ * (p i * p j) := by
    have hsw := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 2 * Real.pi) (s := Finset.univ)
      (f := fun (i : Fin n) (θ : ℝ) => ∑ j,
        |(a i + a j).re * Real.cos θ + (a i + a j).im * Real.sin θ| * (p i * p j))
      (fun i _ => (continuous_finsetSum _
        (fun j _ => (cont_proj (a i + a j)).mul continuous_const)).intervalIntegrable _ _)
    rw [hsw, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsw2 := intervalIntegral.integral_finsetSum (μ := MeasureTheory.volume)
      (a := (0 : ℝ)) (b := 2 * Real.pi) (s := Finset.univ)
      (f := fun (j : Fin n) (θ : ℝ) =>
        |(a i + a j).re * Real.cos θ + (a i + a j).im * Real.sin θ| * (p i * p j))
      (fun j _ => ((cont_proj (a i + a j)).mul continuous_const).intervalIntegrable _ _)
    rw [hsw2, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [intervalIntegral.integral_mul_const, integral_abs_proj]
    ring
  rw [hL, hR] at hint
  exact le_of_mul_le_mul_left hint cosMass_pos
