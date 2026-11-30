import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# Uniform Dirichlet L-function bounds

The Möbius inverse gives a modulus-independent lower bound to the right of the
critical strip. For nonprincipal characters, periodic cancellation and partial
summation give linear growth in the right half-plane.

The Mellin-transform argument for continuation follows the method of
[`LFunctionGrowth.lean` in `lsernau/grh-lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Analytic/PrimeNumberTheorem/LFunctionGrowth.lean)
(Apache-2.0), specialized here to nonprincipal characters.
-/

namespace A350577

open Asymptotics Complex DirichletCharacter Filter MeasureTheory Set
open scoped ArithmeticFunction.Moebius Topology

private theorem norm_LSeries_le_two {s : ℂ} (hs : 2 ≤ s.re) (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) : ‖LSeries f s‖ ≤ 2 := by
  have hσ : 1 < s.re := lt_of_lt_of_le (by norm_num) hs
  have hsum := Real.summable_one_div_nat_rpow.mpr hσ
  have hbound : ∀ n : ℕ, ‖LSeries.term f s n‖ ≤ 1 / (n : ℝ) ^ s.re := by
    intro n
    rw [LSeries.norm_term_eq]
    split_ifs
    · positivity
    · exact div_le_div_of_nonneg_right (hf n) (by positivity)
  have hnonneg : 0 ≤ s.re * ZetaAsymptotics.termTSum s.re := by
    exact mul_nonneg (by linarith) (tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg _ _)
  have hinv : 1 / (s.re - 1) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  calc
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := tsum_of_norm_bounded hsum.hasSum hbound
    _ = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s.re := by
      rw [hsum.tsum_eq_zero_add]
      simp [Real.zero_rpow (by linarith : s.re ≠ 0)]
    _ ≤ 2 := by linarith [ZetaAsymptotics.zeta_limit_aux1 hσ]

/-- A Dirichlet `L`-function has modulus at least `1/2` on `Re(s) ≥ 2`,
uniformly over all positive moduli and all characters. -/
theorem half_le_norm_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : 2 ≤ s.re) : 1 / 2 ≤ ‖χ.LFunction s‖ := by
  have hσ : 1 < s.re := lt_of_lt_of_le (by norm_num) hs
  have hrec : ‖LSeries (fun n : ℕ ↦ χ n * (μ n : ℂ)) s‖ ≤ 2 := by
    apply norm_LSeries_le_two hs
    intro n
    have hμ : ‖(μ n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    rw [norm_mul]
    exact mul_le_one₀ (χ.norm_le_one _) (norm_nonneg _) hμ
  have hinv : LSeries (fun n : ℕ ↦ χ n) s *
      LSeries (fun n : ℕ ↦ χ n * (μ n : ℂ)) s = 1 :=
    DirichletCharacter.LSeries.mul_mu_eq_one χ hσ
  have hprod := congrArg (fun z : ℂ ↦ ‖z‖) hinv
  rw [norm_mul, norm_one, ← χ.LFunction_eq_LSeries hσ] at hprod
  have hle := mul_le_mul_of_nonneg_left hrec (norm_nonneg (χ.LFunction s))
  linarith

private theorem norm_sum_character_Icc_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)‖ ≤ q := by
  let S (n : ℕ) := ∑ m ∈ Finset.range n, χ ((1 + m : ℕ) : ZMod q)
  have hblock (M : ℕ) : ∑ m ∈ Finset.range q, χ ((1 + (M + m) : ℕ) : ZMod q) = 0 := by
    have heq : (∑ m ∈ Finset.range q, χ ((1 + (M + m) : ℕ) : ZMod q)) =
        ∑ a : ZMod q, χ a := by
      rw [← Equiv.sum_comp (Equiv.addLeft ((1 + M : ℕ) : ZMod q))]
      refine Finset.sum_nbij' (fun m ↦ (m : ZMod q)) ZMod.val (by simp) (by simp [ZMod.val_lt])
        (fun m hm ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp hm))
        (fun a _ ↦ ZMod.natCast_zmod_val a) ?_
      intro m _
      simp
    rw [heq, MulChar.sum_eq_zero_of_ne_one hχ]
  have hperiod : Function.Periodic S q := by
    intro M
    simp only [S, Finset.sum_range_add, add_eq_left]
    exact hblock M
  have hprefix : (∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)) = S n := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    simp [S, add_comm]
  rw [hprefix, ← hperiod.map_mod_nat n]
  calc
    _ ≤ ((n % q : ℕ) : ℝ) := by
      simpa [S] using norm_sum_le_of_le (Finset.range (n % q)) (fun m _ ↦ χ.norm_le_one _)
    _ ≤ (q : ℝ) := by exact_mod_cast (Nat.mod_lt n (NeZero.pos q)).le

private theorem differentiableAt_partialSumIntegral {A : ℝ → ℂ} (hA : Measurable A)
    {C : ℝ} (hbound : ∀ t, 1 < t → ‖A t‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∫ t : ℝ in Ioi 1, A t * (t : ℂ) ^ (-(z + 1))) s := by
  let f : ℝ → ℂ := (Ioi 1).indicator A
  have hnorm (t : ℝ) : ‖f t‖ ≤ |C| := by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · simpa [f, ht] using (hbound t ht).trans (le_abs_self C)
    · simp [f, ht]
  have hloc : LocallyIntegrable f :=
    (locallyIntegrable_const |C|).mono (hA.indicator measurableSet_Ioi).aestronglyMeasurable
      (.of_forall fun t ↦ by simpa [Real.norm_eq_abs] using hnorm t)
  have htop : f =O[atTop] fun t : ℝ ↦ t ^ (-(0 : ℝ)) := by
    apply IsBigO.of_bound |C|
    exact Eventually.of_forall fun t ↦ by simpa using hnorm t
  have hbot : f =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(-s.re - 1)) := by
    refine (isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with t ht
    have hnot : t ∉ Ioi (1 : ℝ) := not_lt_of_ge (show t < 1 from ht).le
    simp [f, hnot]
  have hdiff : DifferentiableAt ℂ (mellin f) (-s) :=
    mellin_differentiableAt_of_isBigO_rpow (hloc.locallyIntegrableOn _) htop
      (by simpa using hs) hbot (by simp)
  have hM (z : ℂ) : mellin f (-z) = ∫ t : ℝ in Ioi 1, A t * (t : ℂ) ^ (-(z + 1)) := by
    rw [mellin, ← inter_eq_right.2 (Ioi_subset_Ioi zero_le_one),
      ← setIntegral_indicator measurableSet_Ioi]
    simp [f, indicator, mul_comm, sub_eq_add_neg, add_comm]
  simp_rw [← hM]
  exact hdiff.comp s differentiableAt_id.neg

private theorem norm_partialSumIntegral_le {A : ℝ → ℂ} {C : ℝ}
    (hbound : ∀ t, 1 < t → ‖A t‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t : ℝ in Ioi 1, A t * (t : ℂ) ^ (-(s + 1))‖ ≤ C / s.re := by
  have he : -(s.re + 1) < -1 := by linarith
  have hdom (t : ℝ) (ht : t ∈ Ioi (1 : ℝ)) :
      ‖A t * (t : ℂ) ^ (-(s + 1))‖ ≤ C * t ^ (-(s.re + 1)) := by
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht), neg_re, add_re, one_re]
    exact mul_le_mul_of_nonneg_right (hbound t ht)
      (Real.rpow_nonneg (zero_lt_one.trans ht).le _)
  calc
    _ ≤ ∫ t in Ioi (1 : ℝ), C * t ^ (-(s.re + 1)) :=
      norm_integral_le_of_norm_le ((integrableOn_Ioi_rpow_of_lt he zero_lt_one).const_mul C)
        (ae_restrict_of_forall_mem measurableSet_Ioi hdom)
    _ = C / s.re := by
      rw [integral_const_mul, integral_Ioi_rpow_of_lt he zero_lt_one, Real.one_rpow, neg_add,
        neg_add_cancel_right, neg_div_neg_eq, mul_one_div]

/-- For a nonprincipal character modulo `q`, the bound in `Re(s) > 0` is
`|L(s, χ)| ≤ |s| q / Re(s)`. -/
theorem norm_LFunction_le_of_nonprincipal {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤ ‖s‖ * ((q : ℝ) / s.re) := by
  let A (t : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ (n : ZMod q)
  let F (z : ℂ) : ℂ := z * ∫ t : ℝ in Ioi 1, A t * (t : ℂ) ^ (-(z + 1))
  have hA : Measurable A :=
    (measurable_of_countable fun n : ℕ ↦ ∑ m ∈ Finset.Icc 1 n, χ (m : ZMod q)).comp
      Nat.measurable_floor
  have hbound (t : ℝ) : ‖A t‖ ≤ (q : ℝ) := norm_sum_character_Icc_le χ hχ _
  have hright (z : ℂ) (hz : 1 < z.re) : χ.LFunction z = F z := by
    rw [χ.LFunction_eq_LSeries hz]
    apply LSeries_eq_mul_integral _ (r := 0) le_rfl (by linarith) (χ.LSeriesSummable_of_one_lt_re hz)
    apply IsBigO.of_bound (q : ℝ)
    exact Eventually.of_forall fun n ↦ by simpa using norm_sum_character_Icc_le χ hχ n
  have hF : AnalyticOnNhd ℂ F {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) (isOpen_re_gt 0)
    exact (differentiableAt_id.mul
      (differentiableAt_partialSumIntegral hA (fun t _ ↦ hbound t) hz)).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ χ.LFunction {z : ℂ | 0 < z.re} :=
    DifferentiableOn.analyticOnNhd
      (fun z _ ↦ (χ.differentiable_LFunction hχ z).differentiableWithinAt) (isOpen_re_gt 0)
  have hnear : χ.LFunction =ᶠ[𝓝 (2 : ℂ)] F :=
    eventually_of_mem ((isOpen_re_gt 1).mem_nhds (by norm_num)) hright
  have heq := hL.eqOn_of_preconnected_of_eventuallyEq hF
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) hnear
  rw [heq hs]
  simp only [F, norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_partialSumIntegral_le (fun t _ ↦ hbound t) hs) (norm_nonneg _)

/-- The linear growth estimate on `Re(s) ≥ 1/2` is uniform in the modulus. -/
theorem norm_LFunction_le_two_mul_of_half_le_re {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖χ.LFunction s‖ ≤ 2 * q * ‖s‖ := by
  have hpos : 0 < s.re := lt_of_lt_of_le (by norm_num) hs
  calc
    _ ≤ ‖s‖ * ((q : ℝ) / s.re) := norm_LFunction_le_of_nonprincipal χ hχ hpos
    _ ≤ ‖s‖ * ((q : ℝ) / (1 / 2)) := by gcongr
    _ = _ := by ring

end A350577
