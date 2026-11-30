import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Contour shift for the smoothed Perron integral

An integrable bound that is uniform on a closed strip makes the horizontal sides of
the Cauchy rectangle vanish as its height tends to infinity.
-/

namespace A350577

open Complex Filter MeasureTheory Set
open scoped Topology Interval

/-- The point at height `t` on the vertical line with real part `a`. -/
def verticalPoint (a t : ℝ) : ℂ := (a : ℂ) + (t : ℂ) * I

@[simp] theorem verticalPoint_re (a t : ℝ) : (verticalPoint a t).re = a := by
  simp [verticalPoint]

@[simp] theorem verticalPoint_im (a t : ℝ) : (verticalPoint a t).im = t := by
  simp [verticalPoint]

/-- A fixed positive and integrable decay envelope on a vertical line. -/
noncomputable def contourEnvelope (t : ℝ) : ℝ := (1 + ‖t‖) ^ (-(3 / 2) : ℝ)

theorem contourEnvelope_nonneg (t : ℝ) : 0 ≤ contourEnvelope t := by
  unfold contourEnvelope
  positivity

theorem integrable_contourEnvelope : Integrable contourEnvelope := by
  exact integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3 / 2) (by norm_num)

theorem integrable_vertical_of_decay {a b D : ℝ} {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F {z : ℂ | z.re ∈ Icc a b})
    (hD : ∀ u ∈ Icc a b, ∀ t : ℝ, ‖F (verticalPoint u t)‖ ≤ D * contourEnvelope t)
    {u : ℝ} (hu : u ∈ Icc a b) :
    Integrable (fun t : ℝ => F (verticalPoint u t)) := by
  have hcont : Continuous (fun t : ℝ => F (verticalPoint u t)) :=
    hF.continuousOn.comp_continuous (by unfold verticalPoint; fun_prop) (by simpa)
  exact (integrable_contourEnvelope.const_mul D).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall (hD u hu))

/-- Shifting within a closed strip preserves the unnormalized vertical line integral. -/
theorem integral_vertical_eq_of_decay {a b D : ℝ} {F : ℂ → ℂ}
    (hab : a ≤ b)
    (hF : DifferentiableOn ℂ F {z : ℂ | z.re ∈ Icc a b})
    (hD : ∀ u ∈ Icc a b, ∀ t : ℝ, ‖F (verticalPoint u t)‖ ≤ D * contourEnvelope t) :
    (∫ t : ℝ, F (verticalPoint b t)) = ∫ t : ℝ, F (verticalPoint a t) := by
  let H (T : ℝ) : ℂ := ∫ u : ℝ in a..b, F (verticalPoint u T)
  let V (u T : ℝ) : ℂ := ∫ t : ℝ in -T..T, F (verticalPoint u t)
  have he : Tendsto contourEnvelope atTop (𝓝 0) := by
    have ht : Tendsto (fun T : ℝ => 1 + T) atTop atTop :=
      tendsto_atTop_add_const_left _ _ tendsto_id
    refine ((tendsto_rpow_neg_atTop (y := 3 / 2) (by norm_num)).comp ht).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    simp [contourEnvelope, Real.norm_eq_abs, abs_of_nonneg hT]
  have hH (neg : Bool) : Tendsto (fun T : ℝ => H (if neg then -T else T)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℝ => (D * |b - a|) * contourEnvelope T) atTop (𝓝 0) := by
      simpa using he.const_mul (D * |b - a|)
    apply squeeze_zero_norm' ?_ hlim
    apply Eventually.of_forall
    intro T
    calc
      ‖H (if neg then -T else T)‖ ≤ D * contourEnvelope (if neg then -T else T) * |b - a| :=
        intervalIntegral.norm_integral_le_of_norm_le_const
          (fun u hu => hD u (by simpa [uIcc_of_le hab] using uIoc_subset_uIcc hu) _)
      _ = (D * |b - a|) * contourEnvelope T := by
        cases neg <;> simp [contourEnvelope, mul_right_comm]
  have ha : Tendsto (V a) atTop (𝓝 (∫ t : ℝ, F (verticalPoint a t))) :=
    intervalIntegral_tendsto_integral
      (integrable_vertical_of_decay hF hD ⟨le_rfl, hab⟩) tendsto_neg_atTop_atBot tendsto_id
  have hb : Tendsto (V b) atTop (𝓝 (∫ t : ℝ, F (verticalPoint b t))) :=
    intervalIntegral_tendsto_integral
      (integrable_vertical_of_decay hF hD ⟨hab, le_rfl⟩) tendsto_neg_atTop_atBot tendsto_id
  have heq : ∀ T : ℝ, H (-T) - H T + I * V b T - I * V a T = 0 := by
    intro T
    have hRect :
        DifferentiableOn ℂ F ([[((⟨a, -T⟩ : ℂ).re), ((⟨b, T⟩ : ℂ).re)]] ×ℂ
          [[((⟨a, -T⟩ : ℂ).im), ((⟨b, T⟩ : ℂ).im)]]) := by
      apply hF.mono
      intro z hz
      simpa [uIcc_of_le hab] using hz.1
    simpa [H, V, verticalPoint, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨a, -T⟩ ⟨b, T⟩ hRect
  have hlim : Tendsto (fun T : ℝ => H (-T) - H T + I * V b T - I * V a T)
      atTop (𝓝 (I * (∫ t : ℝ, F (verticalPoint b t)) -
        I * (∫ t : ℝ, F (verticalPoint a t)))) := by
    have hl : Tendsto (fun T : ℝ => H (-T)) atTop (𝓝 0) := hH true
    have hr : Tendsto H atTop (𝓝 0) := hH false
    simpa using (((hl.sub hr).add (hb.const_mul I)).sub (ha.const_mul I))
  have hz : I * (∫ t : ℝ, F (verticalPoint b t)) -
      I * (∫ t : ℝ, F (verticalPoint a t)) = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr (fun T => (heq T).symm))
  exact mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp hz)

/-- The integrand for the weight `(1 - n / x)₊`, with `x^z = exp(z log x)`. -/
noncomputable def smoothedPerronIntegrand (x : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  f z * Complex.exp ((Real.log x : ℂ) * z) / (z * (z + 1))

theorem smoothedPerronIntegrand_eq_cpow {x : ℝ} (hx : 0 < x) (f : ℂ → ℂ) (z : ℂ) :
    smoothedPerronIntegrand x f z = f z * ((x : ℂ) ^ z / (z * (z + 1))) := by
  rw [smoothedPerronIntegrand, Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le, mul_div_assoc]

private theorem differentiableOn_smoothedPerronIntegrand {a b x : ℝ} {f : ℂ → ℂ}
    (ha : 0 < a) (hf : DifferentiableOn ℂ f {z : ℂ | z.re ∈ Icc a b}) :
    DifferentiableOn ℂ (smoothedPerronIntegrand x f) {z : ℂ | z.re ∈ Icc a b} := by
  unfold smoothedPerronIntegrand
  apply (hf.mul (by fun_prop)).div (by fun_prop)
  intro z hz
  have hzre : 0 < z.re := ha.trans_le hz.1
  apply mul_ne_zero
  · intro he
    simp [he] at hzre
  · intro he
    have hh := congrArg Complex.re he
    simp at hh
    linarith

private theorem norm_smoothedPerronIntegrand_le {x q K u t : ℝ} {f : ℂ → ℂ}
    (hx : 0 < x) (hu : 1 / 2 ≤ u) (hq : 1 ≤ q) (hK : 0 ≤ K)
    (hf : ‖f (verticalPoint u t)‖ ≤ K * (1 + Real.log (2 * q) + Real.log (2 + ‖t‖))) :
    ‖smoothedPerronIntegrand x f (verticalPoint u t)‖ ≤
      24 * K * (Real.log (2 * q) + 1) * x ^ u * contourEnvelope t
        := by
  let R : ℝ := 1 + ‖t‖
  let A : ℝ := Real.log (2 * q) + 1
  let z := verticalPoint u t
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (norm_nonneg t)
  have hR : 0 < R := zero_lt_one.trans_le hR1
  have hA : 1 ≤ A := by
    dsimp [A]
    have := Real.log_nonneg (show 1 ≤ 2 * q by linarith)
    linarith
  have hsqrt : 1 ≤ R ^ (1 / 2 : ℝ) := Real.one_le_rpow hR1 (by norm_num)
  have hlog : Real.log (2 + ‖t‖) ≤ 3 * R ^ (1 / 2 : ℝ) := by
    have hRlog : Real.log R ≤ 2 * R ^ (1 / 2 : ℝ) := by
      convert Real.log_le_rpow_div hR.le (show (0 : ℝ) < 1 / 2 by norm_num) using 1
      ring
    have hcompare : Real.log (2 + ‖t‖) ≤ Real.log 2 + Real.log R := by
      rw [← Real.log_mul two_ne_zero hR.ne']
      apply Real.log_le_log (by positivity)
      change 2 + ‖t‖ ≤ 2 * (1 + ‖t‖)
      linarith [norm_nonneg t]
    have hlog₂ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hnum : ‖f z‖ ≤ 4 * K * A * R ^ (1 / 2 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hlog hK
    have h2 := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ K * A by positivity)
    have h3 := mul_le_mul_of_nonneg_right hA
      (show 0 ≤ K * R ^ (1 / 2 : ℝ) by positivity)
    have hf' : ‖f z‖ ≤ K * (A + Real.log (2 + ‖t‖)) := by
      simpa [z, A, add_comm (1 : ℝ)] using hf
    linarith [hf', h1, h2, h3]
  have hzre : (1 / 2 : ℝ) ≤ ‖z‖ := by
    have h := Complex.abs_re_le_norm z
    rw [show z.re = u by simp [z], abs_of_nonneg (by linarith : 0 ≤ u)] at h
    exact hu.trans h
  have hzim : ‖t‖ ≤ ‖z‖ := by
    simpa [z, Real.norm_eq_abs] using Complex.abs_im_le_norm z
  have hzoneRe : (1 : ℝ) ≤ ‖z + 1‖ := by
    have h := Complex.abs_re_le_norm (z + 1)
    rw [show (z + 1).re = u + 1 by simp [z], abs_of_nonneg (by linarith : 0 ≤ u + 1)] at h
    linarith
  have hzoneIm : ‖t‖ ≤ ‖z + 1‖ := by
    simpa [z, Real.norm_eq_abs] using Complex.abs_im_le_norm (z + 1)
  have hden : R ^ 2 / 6 ≤ ‖z‖ * ‖z + 1‖ := by
    have h1 : R / 3 ≤ ‖z‖ := by change (1 + ‖t‖) / 3 ≤ ‖z‖; linarith
    have h2 : R / 2 ≤ ‖z + 1‖ := by change (1 + ‖t‖) / 2 ≤ ‖z + 1‖; linarith
    calc
      _ = (R / 3) * (R / 2) := by ring
      _ ≤ _ := mul_le_mul h1 h2 (by positivity) (norm_nonneg z)
  have hpow :
      ‖Complex.exp ((Real.log x : ℂ) * z)‖ = x ^ u := by
    rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, (show z.re = u by simp [z])]
    exact (Real.rpow_def_of_pos hx _).symm
  change ‖smoothedPerronIntegrand x f z‖ ≤ _
  rw [smoothedPerronIntegrand, norm_div, norm_mul, norm_mul, hpow]
  have hR2 : 0 < R ^ 2 / 6 := by positivity
  calc
    _ ≤ (4 * K * A * R ^ (1 / 2 : ℝ) * x ^ u) / (R ^ 2 / 6) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hnum (by positivity)) hR2 hden
    _ = 24 * K * A * x ^ u * contourEnvelope t := by
      have hexp : R ^ (1 / 2 : ℝ) = contourEnvelope t * R ^ 2 := by
        unfold contourEnvelope
        change R ^ (1 / 2 : ℝ) = R ^ (-(3 / 2) : ℝ) * R ^ 2
        rw [← Real.rpow_two R, ← Real.rpow_add hR]
        norm_num
      rw [hexp]
      field_simp
      ring

/-- Holomorphy and a uniform logarithmic bound imply a uniform estimate on the original
Perron line. The constant is independent of the conductor, cutoff, and holomorphic function. -/
theorem smoothedPerron_shift_and_bound (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (σ x q : ℝ) (f : ℂ → ℂ),
      1 / 2 ≤ σ → σ ≤ 2 → 1 ≤ x → 1 ≤ q →
      DifferentiableOn ℂ f {z : ℂ | z.re ∈ Icc σ 2} →
      (∀ z : ℂ, z.re ∈ Icc σ 2 →
        ‖f z‖ ≤ K * (1 + Real.log (2 * q) + Real.log (2 + ‖z.im‖))) →
      Integrable (fun t : ℝ => smoothedPerronIntegrand x f (verticalPoint 2 t)) ∧
      Integrable (fun t : ℝ => smoothedPerronIntegrand x f (verticalPoint σ t)) ∧
      (∫ t : ℝ, smoothedPerronIntegrand x f (verticalPoint 2 t)) =
        (∫ t : ℝ, smoothedPerronIntegrand x f (verticalPoint σ t)) ∧
      ‖∫ t : ℝ, smoothedPerronIntegrand x f (verticalPoint 2 t)‖ ≤
        C * x ^ σ * (Real.log (2 * q) + 1) := by
  refine ⟨24 * K * (∫ t : ℝ, contourEnvelope t), ?_, ?_⟩
  · exact mul_nonneg (by positivity) (integral_nonneg contourEnvelope_nonneg)
  intro σ x q f hσ hσ₂ hx hq hf hg
  let F := smoothedPerronIntegrand x f
  let A : ℝ := Real.log (2 * q) + 1
  have hA : 0 ≤ A := by
    dsimp [A]
    exact add_nonneg (Real.log_nonneg (by linarith)) zero_le_one
  have hF : DifferentiableOn ℂ F {z : ℂ | z.re ∈ Icc σ 2} :=
    differentiableOn_smoothedPerronIntegrand (by linarith) hf
  have hlocal (u : ℝ) (hu : u ∈ Icc σ 2) (t : ℝ) :
      ‖F (verticalPoint u t)‖ ≤ (24 * K * A * x ^ u) * contourEnvelope t :=
    norm_smoothedPerronIntegrand_le (by linarith) (hσ.trans hu.1) hq hK
      (by simpa using hg (verticalPoint u t) (by simpa using hu))
  have huniform (u : ℝ) (hu : u ∈ Icc σ 2) (t : ℝ) :
      ‖F (verticalPoint u t)‖ ≤ (24 * K * A * x ^ (2 : ℝ)) * contourEnvelope t := by
    refine (hlocal u hu t).trans ?_
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx hu.2) (by positivity))
      (contourEnvelope_nonneg t)
  have hi₂ := integrable_vertical_of_decay hF huniform (u := 2) ⟨hσ₂, le_rfl⟩
  have hiσ := integrable_vertical_of_decay hF huniform (u := σ) ⟨le_rfl, hσ₂⟩
  have hshift := integral_vertical_eq_of_decay hσ₂ hF huniform
  refine ⟨hi₂, hiσ, hshift, ?_⟩
  change ‖∫ t : ℝ, F (verticalPoint 2 t)‖ ≤ _
  rw [hshift]
  calc
    _ ≤ ∫ t : ℝ, ‖F (verticalPoint σ t)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, (24 * K * A * x ^ σ) * contourEnvelope t := by
      exact integral_mono hiσ.norm
        (integrable_contourEnvelope.const_mul _) (hlocal σ ⟨le_rfl, hσ₂⟩)
    _ = 24 * K * (∫ t : ℝ, contourEnvelope t) * x ^ σ * A := by
      rw [integral_const_mul]
      ring

/-- The contour estimate in the normalization used by smoothed Perron inversion. -/
theorem normalizedSmoothedPerron_bound (K : ℝ) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x q : ℝ) (f : ℂ → ℂ),
      1 ≤ x → 1 ≤ q →
      DifferentiableOn ℂ f {z : ℂ | z.re ∈ Icc (11 / 20 : ℝ) 2} →
      (∀ z : ℂ, z.re ∈ Icc (11 / 20 : ℝ) 2 →
        ‖f z‖ ≤ K * (1 + Real.log (2 * q) + Real.log (2 + ‖z.im‖))) →
      ‖(1 / (2 * Real.pi) : ℂ) *
        (∫ t : ℝ, f ((2 : ℂ) + t * I) *
          ((x : ℂ) ^ ((2 : ℂ) + t * I) / (((2 : ℂ) + t * I) * ((2 : ℂ) + t * I + 1))))‖ ≤
        C * x ^ (11 / 20 : ℝ) * (Real.log (2 * q) + 1) := by
  obtain ⟨C, hC, h⟩ := smoothedPerron_shift_and_bound K hK
  let k : ℂ := 1 / (2 * Real.pi)
  refine ⟨‖k‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  intro x q f hx hq hf hg
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hbound := (h (11 / 20) x q f (by norm_num) (by norm_num) hx hq hf hg).2.2.2
  simp_rw [← smoothedPerronIntegrand_eq_cpow hx0, norm_mul]
  change ‖k‖ * ‖∫ t : ℝ, smoothedPerronIntegrand x f (verticalPoint 2 t)‖ ≤ _
  exact (mul_le_mul_of_nonneg_left hbound (norm_nonneg k)).trans_eq (by ring)

end A350577
