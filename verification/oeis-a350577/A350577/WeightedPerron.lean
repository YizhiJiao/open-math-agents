/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 Andrew V. Sutherland

Adapted from AndrewVSutherland/schoenfeld-rh-lean at 0e52d7b1 under the Apache License 2.0.
https://github.com/AndrewVSutherland/schoenfeld-rh-lean/tree/0e52d7b1
https://github.com/AndrewVSutherland/schoenfeld-rh-lean/blob/0e52d7b1/LICENSE

Combines the parts of SchoenfeldRH/Lemmas/p6/Perron.lean and
SchoenfeldRH/Explicit/Kernel.lean used by SchoenfeldRH/Explicit/Weighted.lean.
The conditional simplifications use their Lean 4.33.1 names.
-/

import Mathlib

/-!
# Helper lemmas for `SchoenfeldRH.Explicit.Kernel` (prover p6)

A Perron-type formula for the difference `1/(s+a) - 1/(s+b)` on a vertical line, obtained from
Mathlib's Mellin inversion theorem, and some elementary estimates.
-/

open Complex MeasureTheory Set

namespace SchoenfeldRH.Lemmas.p6

lemma norm_lb (z : ℂ) {m : ℝ} (hm1 : m ≤ 1) (hre : m ≤ z.re) :
    m / 2 * (1 + |z.im|) ≤ ‖z‖ := by
  have h1 : z.re ≤ ‖z‖ := Complex.re_le_norm z
  have h2 : |z.im| ≤ ‖z‖ := Complex.abs_im_le_norm z
  have h3 : 0 ≤ |z.im| := abs_nonneg _
  nlinarith

lemma integrable_rpow_shift (e r : ℝ) (hr : 1 < r) :
    Integrable (fun t : ℝ => (1 + |t + e|) ^ (-r)) := by
  have := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := r)
    (by simpa using hr)).comp_add_right e
  simpa [Real.norm_eq_abs] using this

lemma integrable_rpow_sub (e r : ℝ) (hr : 1 < r) :
    Integrable (fun t : ℝ => (1 + |t - e|) ^ (-r)) := by
  have := (integrable_one_add_norm (E := ℝ) (μ := volume) (r := r)
    (by simpa using hr)).comp_sub_right e
  simpa [Real.norm_eq_abs] using this

lemma integral_rpow_sub (e r : ℝ) :
    ∫ t : ℝ, (1 + |t - e|) ^ (-r) = ∫ t : ℝ, (1 + |t|) ^ (-r) :=
  integral_sub_right_eq_self (μ := volume) (fun t : ℝ => (1 + |t|) ^ (-r)) e

lemma inv_sq_le (z : ℂ) {m : ℝ} (hm0 : 0 < m) (hm1 : m ≤ 1) (hre : m ≤ z.re) :
    ‖z‖⁻¹ ^ 2 ≤ (2 / m) ^ 2 * (1 + |z.im|) ^ (-(2:ℝ)) := by
  have hlb := norm_lb z hm1 hre
  have hp : 0 < m / 2 * (1 + |z.im|) := by positivity
  have e1 : (2 / m) ^ 2 * (1 + |z.im|) ^ (-(2:ℝ)) = ((m / 2 * (1 + |z.im|)) ^ 2)⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_two]
    field_simp
  rw [e1, inv_pow]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hp.le hlb 2)

lemma norm_sub_inv_le (u v : ℂ) (hu : u ≠ 0) (hv : v ≠ 0) :
    ‖1 / u - 1 / v‖ ≤ ‖v - u‖ * (‖u‖⁻¹ ^ 2 + ‖v‖⁻¹ ^ 2) := by
  have e : 1 / u - 1 / v = (v - u) * (u⁻¹ * v⁻¹) := by field_simp
  rw [e, norm_mul, norm_mul, norm_inv, norm_inv]
  gcongr
  nlinarith [sq_nonneg (‖u‖⁻¹ - ‖v‖⁻¹)]

lemma integrable_diff {σ : ℝ} {a b : ℂ} (ha : 0 < σ + a.re) (hb : 0 < σ + b.re) :
    Integrable fun t : ℝ => 1 / ((σ : ℂ) + t * I + a) - 1 / ((σ : ℂ) + t * I + b) := by
  set m := min (min (σ + a.re) (σ + b.re)) 1 with hm
  have hm0 : 0 < m := lt_min (lt_min ha hb) one_pos
  have hm1 : m ≤ 1 := min_le_right _ _
  have hma : m ≤ σ + a.re := (min_le_left _ _).trans (min_le_left _ _)
  have hmb : m ≤ σ + b.re := (min_le_left _ _).trans (min_le_right _ _)
  have hG : Integrable fun t : ℝ => ‖b - a‖ * ((2 / m) ^ 2 * (1 + |t + a.im|) ^ (-(2:ℝ)) +
      (2 / m) ^ 2 * (1 + |t + b.im|) ^ (-(2:ℝ))) :=
    (((integrable_rpow_shift a.im 2 one_lt_two).const_mul _).add
      ((integrable_rpow_shift b.im 2 one_lt_two).const_mul _)).const_mul _
  refine hG.mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
  · exact (by fun_prop : Measurable fun t : ℝ =>
      1 / ((σ : ℂ) + t * I + a) - 1 / ((σ : ℂ) + t * I + b)).aestronglyMeasurable
  · have ra : ((σ : ℂ) + t * I + a).re = σ + a.re := by simp
    have rb : ((σ : ℂ) + t * I + b).re = σ + b.re := by simp
    have ia : ((σ : ℂ) + t * I + a).im = t + a.im := by simp
    have ib : ((σ : ℂ) + t * I + b).im = t + b.im := by simp
    have nza : ((σ : ℂ) + t * I + a) ≠ 0 := fun h => by
      have := congrArg Complex.re h; rw [ra] at this; simp at this; linarith
    have nzb : ((σ : ℂ) + t * I + b) ≠ 0 := fun h => by
      have := congrArg Complex.re h; rw [rb] at this; simp at this; linarith
    refine (norm_sub_inv_le _ _ nza nzb).trans ?_
    have e : ((σ : ℂ) + t * I + b) - ((σ : ℂ) + t * I + a) = b - a := by ring
    rw [e]
    gcongr
    · have := inv_sq_le _ hm0 hm1 (by rw [ra]; exact hma); rwa [ia] at this
    · have := inv_sq_le _ hm0 hm1 (by rw [rb]; exact hmb); rwa [ib] at this

lemma mellin_f_eq {a b s : ℂ} (ha : 0 < s.re + a.re) (hb : 0 < s.re + b.re) :
    HasMellin (fun t : ℝ => indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ a) t -
      indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ b) t) s (1 / (s + a) - 1 / (s + b)) := by
  have h1 := hasMellin_cpow_Ioc a ha
  have h2 := hasMellin_cpow_Ioc b hb
  have := hasMellin_sub h1.1 h2.1
  rw [h1.2, h2.2] at this
  exact this

lemma contAt_f {a b : ℂ} {u : ℝ} (hu : 0 < u) :
    ContinuousAt (fun t : ℝ => indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ a) t -
      indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ b) t) u := by
  have hm : 0 < min u 1 := lt_min hu one_pos
  have c1 : ContinuousAt (fun t : ℝ => (t : ℂ) ^ a - (t : ℂ) ^ b) (min u 1) :=
    (continuousAt_ofReal_cpow_const _ _ (Or.inr hm.ne')).sub
      (continuousAt_ofReal_cpow_const _ _ (Or.inr hm.ne'))
  have hg : ContinuousAt (fun t : ℝ => ((min t 1 : ℝ) : ℂ) ^ a - ((min t 1 : ℝ) : ℂ) ^ b) u :=
    c1.comp (f := fun t : ℝ => min t 1) (continuous_id.min continuous_const).continuousAt
  refine hg.congr ?_
  filter_upwards [Ioi_mem_nhds hu] with t ht
  rw [mem_Ioi] at ht
  simp only [indicator, mem_Ioc]
  by_cases h1 : t ≤ 1
  · simp [ht, h1, min_eq_left h1]
  · have : min t 1 = 1 := min_eq_right (le_of_not_ge h1)
    simp [this, h1]

/-- Perron's formula for `1/(s+a) - 1/(s+b)` on the line `Re s = σ`, via Mellin inversion. -/
lemma perron_diff {σ : ℝ} {a b : ℂ} (ha : 0 < σ + a.re) (hb : 0 < σ + b.re) {x : ℝ}
    (hx : 0 < x) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (x : ℂ) ^ ((σ : ℂ) + t * I) *
        (1 / ((σ : ℂ) + t * I + a) - 1 / ((σ : ℂ) + t * I + b))
      = if 1 ≤ x then (x : ℂ) ^ (-a) - (x : ℂ) ^ (-b) else 0 := by
  set f := (fun t : ℝ => indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ a) t -
      indicator (Ioc 0 1) (fun t : ℝ => (t : ℂ) ^ b) t) with hf
  have hM : ∀ s : ℂ, s.re = σ → mellin f s = 1 / (s + a) - 1 / (s + b) := by
    intro s hs
    exact (mellin_f_eq (by rw [hs]; exact ha) (by rw [hs]; exact hb)).2
  have hconv : MellinConvergent f σ :=
    (mellin_f_eq (s := (σ : ℂ)) (by simpa using ha) (by simpa using hb)).1
  have hvert : VerticalIntegrable (mellin f) σ := by
    unfold VerticalIntegrable
    have : (fun y : ℝ => mellin f ((σ : ℂ) + y * I)) =
        fun y : ℝ => 1 / ((σ : ℂ) + y * I + a) - 1 / ((σ : ℂ) + y * I + b) := by
      funext y; exact hM _ (by simp)
    rw [this]; exact integrable_diff ha hb
  have hxi : 0 < x⁻¹ := inv_pos.mpr hx
  have harg : (x : ℂ).arg ≠ Real.pi := by
    rw [arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm
  have key := mellinInv_mellin_eq σ f hxi hconv hvert (contAt_f hxi)
  rw [mellinInv] at key
  have hint : (fun y : ℝ => ((x⁻¹ : ℝ) : ℂ) ^ (-((σ : ℂ) + y * I)) • mellin f ((σ : ℂ) + y * I)) =
      fun t : ℝ => (x : ℂ) ^ ((σ : ℂ) + t * I) *
        (1 / ((σ : ℂ) + t * I + a) - 1 / ((σ : ℂ) + t * I + b)) := by
    funext y
    rw [hM _ (by simp), smul_eq_mul, ofReal_inv, inv_cpow _ _ harg, cpow_neg, inv_inv]
  rw [hint, Complex.real_smul] at key
  have e2 : (((1 / (2 * Real.pi)) : ℝ) : ℂ) = (1 / (2 * Real.pi) : ℂ) := by push_cast; ring
  rw [e2] at key
  rw [key, hf]
  simp only [indicator, mem_Ioc]
  by_cases h1 : 1 ≤ x
  · have : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    simp only [hxi, this, and_self, ite_true, h1]
    rw [ofReal_inv, inv_cpow _ _ harg, inv_cpow _ _ harg, cpow_neg, cpow_neg]
  · have : ¬ x⁻¹ ≤ 1 := by
      rw [not_le] at h1 ⊢; exact (one_lt_inv₀ hx).mpr h1
    simp [this, h1]

end SchoenfeldRH.Lemmas.p6


/-!
# Vertical-line integrals for the kernel `μ y^s / (s (s + μ))`

Statements only were specified; the proofs are to be written from Mathlib.
All integrals are over `s = c + t i`, `t : ℝ`; `(1/2π) ∫ … dt` is `(1/2πi) ∫_{(c)} … ds`.
-/

open Complex MeasureTheory Set

namespace SchoenfeldRH.Explicit

open SchoenfeldRH.Lemmas.p6

lemma integrable_kappa {c μ : ℝ} (hc : 0 < c) (hμ : 1 < c + μ) :
    Integrable fun t : ℝ => 1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ) := by
  have := integrable_diff (σ := c) (a := 0) (b := (μ : ℂ)) (by simpa using hc)
    (by simp only [ofReal_re]; linarith)
  simpa only [add_zero] using this

theorem perron_kernel (y c μ : ℝ) (hy : 0 < y) (hc : 0 < c) (hμ : 1 < c + μ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (y : ℂ) ^ ((c : ℂ) + t * I) *
        (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ))
      = if 1 ≤ y then ((1 - y ^ (-μ) : ℝ) : ℂ) else 0 := by
  have key := perron_diff (σ := c) (a := 0) (b := (μ : ℂ)) (by simpa using hc)
    (by simp only [ofReal_re]; linarith) hy
  simp only [add_zero] at key
  rw [key]
  split_ifs with h
  · rw [neg_zero, cpow_zero, ofReal_sub, ofReal_one, ofReal_cpow hy.le, ofReal_neg]
  · rfl

end SchoenfeldRH.Explicit


/-!
# Perron's formula with the weight `1 - (n/N)^μ` for a Dirichlet series

-/

open Complex MeasureTheory Set Filter

namespace SchoenfeldRH.Explicit

noncomputable def Kmu (c μ y t : ℝ) : ℂ :=
  (y : ℂ) ^ ((c : ℂ) + t * I) * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ))

lemma norm_Kmu {c μ y : ℝ} (hy : 0 < y) (t : ℝ) :
    ‖Kmu c μ y t‖ = y ^ c * ‖1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ)‖ := by
  rw [Kmu, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

lemma integrable_Kmu {c μ : ℝ} (hc : 0 < c) (hμ : 1 < c + μ) {y : ℝ} (hy : 0 < y) :
    Integrable (Kmu c μ y) := by
  have hcont : Continuous fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * I) :=
    Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hy.ne'))
  refine (integrable_kappa hc hμ).bdd_mul (c := y ^ c) hcont.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun t => ?_
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
  simp

lemma integral_Kmu (y c μ : ℝ) (hy : 0 < y) (hc : 0 < c) (hμ : 1 < c + μ) :
    ∫ t : ℝ, Kmu c μ y t = 2 * Real.pi * (if 1 ≤ y then ((1 - y ^ (-μ) : ℝ) : ℂ) else 0) := by
  have h := perron_kernel y c μ hy hc hμ
  rw [← h]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    exact mul_ne_zero two_ne_zero this
  rw [← mul_assoc, mul_one_div_cancel hpi, one_mul]
  rfl

lemma cpow_split {N n : ℕ} (hn : n ≠ 0) (s : ℂ) :
    (N : ℂ) ^ s = ((((N : ℝ) / (n : ℝ) : ℝ)) : ℂ) ^ s * (n : ℂ) ^ s := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [← Complex.ofReal_natCast n, ← Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
  congr 1
  rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hn']
  simp

theorem perron_weighted_mu (a : ℕ → ℂ) (c μ : ℝ) (hc : 0 < c) (hμ : 1 < c + μ)
    (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ c) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Ioo 0 N, a n * ((1 - ((n : ℝ) / N) ^ μ : ℝ) : ℂ)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, LSeries a ((c : ℂ) + t * I) * ((N : ℂ) ^ ((c : ℂ) + t * I)
          * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ))) := by
  set F : ℕ → ℝ → ℂ := fun n t => if n = 0 then 0 else a n * Kmu c μ ((N : ℝ) / n) t with hF
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hpos : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < (N : ℝ) / n := fun n hn =>
    div_pos hNpos (by exact_mod_cast Nat.pos_of_ne_zero hn)
  -- pointwise identity
  have hpt : ∀ t : ℝ, LSeries a ((c : ℂ) + t * I) * ((N : ℂ) ^ ((c : ℂ) + t * I)
          * (1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ))) = ∑' n, F n t := by
    intro t
    rw [LSeries, ← tsum_mul_right]
    congr 1
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    · simp only [hF, if_neg hn, LSeries.term_of_ne_zero hn, Kmu]
      have hns : (n : ℂ) ^ ((c : ℂ) + t * I) ≠ 0 := by
        rw [Ne, Complex.cpow_eq_zero_iff]
        exact fun h => hn (by exact_mod_cast h.1)
      rw [cpow_split (N := N) hn, div_mul_eq_mul_div, div_eq_iff hns]
      ring
  have hint : ∀ n, Integrable (F n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    · simp only [hF, if_neg hn]
      exact (integrable_Kmu hc hμ (hpos n hn)).const_mul _
  set Ik : ℝ := ∫ t : ℝ, ‖1 / ((c : ℂ) + t * I) - 1 / ((c : ℂ) + t * I + μ)‖ with hIk
  have hnorm : ∀ n, ∫ t, ‖F n t‖ = ‖a n‖ / (n : ℝ) ^ c * ((N : ℝ) ^ c * Ik) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF, Real.zero_rpow hc.ne']
    · simp only [hF, if_neg hn, norm_mul, norm_Kmu (hpos n hn)]
      rw [hIk, ← integral_const_mul, ← integral_const_mul]
      congr 1
      funext t
      rw [Real.div_rpow hNpos.le (Nat.cast_nonneg n)]
      ring
  have hsum : Summable fun n => ∫ t, ‖F n t‖ := by
    simp only [hnorm]
    exact ha.mul_right _
  have hkey : ∀ n, (1 / (2 * Real.pi) : ℂ) * ∫ t, F n t
      = if n ∈ Finset.Ioo 0 N then a n * ((1 - ((n : ℝ) / N) ^ μ : ℝ) : ℂ) else 0 := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hF]
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      exact mul_ne_zero two_ne_zero this
    simp only [hF, if_neg hn]
    rw [integral_const_mul, integral_Kmu _ _ _ (hpos n hn) hc hμ]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
    rcases lt_trichotomy n N with h | h | h
    · have hmem : n ∈ Finset.Ioo 0 N := Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero hn, h⟩
      have h1 : 1 ≤ (N : ℝ) / n := by
        rw [le_div_iff₀ hn0, one_mul]; exact_mod_cast (by omega : n ≤ N)
      rw [if_pos h1, if_pos hmem]
      have h2 : ((N : ℝ) / n) ^ (-μ) = ((n : ℝ) / N) ^ μ := by
        rw [Real.rpow_neg (hpos n hn).le, ← Real.inv_rpow (hpos n hn).le, inv_div]
      rw [h2]
      field_simp
    · subst h
      have hmem : n ∉ Finset.Ioo 0 n := by simp
      rw [if_neg hmem, div_self hn0.ne', if_pos le_rfl]
      simp
    · have hmem : n ∉ Finset.Ioo 0 N := by simp; omega
      have h1 : ¬ 1 ≤ (N : ℝ) / n := by
        rw [le_div_iff₀ hn0, one_mul, not_le]; exact_mod_cast h
      rw [if_neg h1, if_neg hmem]
      simp
  rw [funext hpt, ← integral_tsum_of_summable_integral_norm hint hsum, ← tsum_mul_left]
  simp only [hkey]
  rw [tsum_eq_sum (s := Finset.Ioo 0 N)]
  · exact Finset.sum_congr rfl fun n hn => (if_pos hn).symm
  · intro n hn
    exact if_neg hn

end SchoenfeldRH.Explicit
-- stamp: 5
