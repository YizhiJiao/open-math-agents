import OMAStatements.S_oeis_a350577
import Mathlib
import Main

-- OEIS A350577. The GRH import supplies Dirichlet half-plane nonvanishing.

-- A350577.CharacterBounds
section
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
end

-- A350577.CharacterSum
section
/-!
# The Chebyshev sum in the residue class `-1`

The finite character decomposition applies to every positive modulus, including the powers
of two in the prime estimate for OEIS A350577.
-/

namespace A350577

open ArithmeticFunction Finset

/-- The sum of von Mangoldt weights for `1 ≤ n ≤ x` with remainder `q - 1` modulo `q`. -/
noncomputable def chebyshevWeight (x q : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 x).filter (fun n => n % q = q - 1), vonMangoldt n

/-- The sum of von Mangoldt weights twisted by `χ` for `1 ≤ n ≤ x`. -/
noncomputable def twistedChebyshevWeight {q : ℕ} (x : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Icc 1 x, (vonMangoldt n : ℂ) * χ (n : ZMod q)

/-- The natural remainder test describes the class `-1` in `ZMod q`. -/
theorem natCast_eq_neg_one_iff (n : ℕ) {q : ℕ} [NeZero q] :
    (n : ZMod q) = -1 ↔ n % q = q - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne q)
  rw [← (ZMod.val_injective m.succ).eq_iff, ZMod.val_natCast, ZMod.val_neg_one]
  simp

theorem chebyshevWeight_eq_sum_residueClass (x : ℕ) {q : ℕ} [NeZero q] :
    chebyshevWeight x q = ∑ n ∈ Icc 1 x, vonMangoldt.residueClass (-1 : ZMod q) n := by
  rw [chebyshevWeight, sum_filter]
  simp only [vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq,
    natCast_eq_neg_one_iff]

private theorem star_character_neg_one {q : ℕ} (χ : DirichletCharacter ℂ q) :
    star (χ (-1)) = χ (-1) := by
  rcases χ.even_or_odd with heven | hodd
  · change χ (-1) = 1 at heven
    simp [heven]
  · change χ (-1) = -1 at hodd
    simp [hodd]

/-- Character orthogonality for the Chebyshev sum in the class `-1`. -/
theorem totient_mul_chebyshevWeight_eq_characterSum (x : ℕ) {q : ℕ} [NeZero q] :
    (q.totient : ℂ) * (chebyshevWeight x q : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, star (χ (-1)) * twistedChebyshevWeight x χ := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr q.pos_of_neZero).ne'
  rw [chebyshevWeight_eq_sum_residueClass, Complex.ofReal_sum, mul_sum]
  calc
    _ = ∑ n ∈ Icc 1 x, ∑ χ : DirichletCharacter ℂ q,
          star (χ (-1)) * ((vonMangoldt n : ℂ) * χ (n : ZMod q)) := by
      refine sum_congr rfl fun n _ => ?_
      rw [vonMangoldt.residueClass_apply (isUnit_one.neg : IsUnit (-1 : ZMod q)) n,
        ← mul_assoc, mul_inv_cancel₀ hφ, one_mul, ZMod.inv_neg_one]
      simp only [star_character_neg_one, ← mul_assoc, mul_right_comm]
    _ = _ := by
      rw [sum_comm]
      simp only [twistedChebyshevWeight, mul_sum]

/-- The principal character keeps the von Mangoldt weights at integers coprime to `q`. -/
theorem twistedChebyshevWeight_one (x q : ℕ) :
    twistedChebyshevWeight x (1 : DirichletCharacter ℂ q) =
      ∑ n ∈ (Icc 1 x).filter (fun n => n.Coprime q), (vonMangoldt n : ℂ) := by
  rw [twistedChebyshevWeight, sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases h : n.Coprime q
  · rw [if_pos h, MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr h), mul_one]
  · rw [if_neg h, MulChar.map_nonunit _ (h ∘ (ZMod.isUnit_iff_coprime n q).mp), mul_zero]

open scoped Classical in
/-- The principal contribution and the sum over nonprincipal characters. -/
theorem totient_mul_chebyshevWeight_eq_principal_add_nonprincipal (x : ℕ) {q : ℕ}
    [NeZero q] :
    (q.totient : ℂ) * (chebyshevWeight x q : ℂ) =
      (∑ n ∈ (Icc 1 x).filter (fun n => n.Coprime q), (vonMangoldt n : ℂ)) +
        ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q)),
          star (χ (-1)) * twistedChebyshevWeight x χ := by
  classical
  rw [totient_mul_chebyshevWeight_eq_characterSum, Fintype.sum_eq_add_sum_compl 1,
    MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod q)), star_one, one_mul,
    twistedChebyshevWeight_one]

private theorem sum_vonMangoldt_even (x : ℕ) :
    (∑ n ∈ (Icc 1 x).filter (fun n => 2 ∣ n), vonMangoldt n) =
      (Nat.log 2 x : ℝ) * Real.log 2 := by
  by_cases hx : x = 0
  · subst x
    simp
  let powers := (Icc 1 (Nat.log 2 x)).image (fun k : ℕ => 2 ^ k)
  have hsub : powers ⊆ (Icc 1 x).filter (fun n => 2 ∣ n) := by
    intro n hn
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hn
    obtain ⟨hk1, hkx⟩ := mem_Icc.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.succ_le_of_lt (by positivity),
      Nat.pow_le_of_le_log hx hkx⟩,
      dvd_pow_self 2 (by omega)⟩
  calc
    _ = ∑ n ∈ powers, vonMangoldt n := by
      symm
      refine sum_subset hsub fun n hn hnot => ?_
      by_contra hnonzero
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp
        (vonMangoldt_ne_zero_iff.mp hnonzero)
      obtain ⟨hnI, hdvd⟩ := mem_filter.mp hn
      have hp2 : p = 2 := ((Nat.dvd_prime_two_le hp le_rfl).mp
        (Nat.prime_two.dvd_of_dvd_pow hdvd)).symm
      subst p
      exact hnot (mem_image.mpr ⟨k,
        mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le Nat.one_lt_two (mem_Icc.mp hnI).2⟩, rfl⟩)
    _ = ∑ k ∈ Icc 1 (Nat.log 2 x), vonMangoldt (2 ^ k) :=
      sum_image (fun _ _ _ _ h => Nat.pow_right_injective (by decide : 2 ≤ 2) h)
    _ = _ := by
      calc
        _ = ∑ k ∈ Icc 1 (Nat.log 2 x), Real.log 2 := by
          refine sum_congr rfl fun k hk => ?_
          have hk0 := (mem_Icc.mp hk).1
          rw [vonMangoldt_apply_pow (by omega), vonMangoldt_apply_prime Nat.prime_two]
          norm_num
        _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]

/-- For a positive power of two, the principal twist removes exactly the weights of powers of two. -/
theorem twistedChebyshevWeight_one_pow_two (x e : ℕ) (he : e ≠ 0) :
    twistedChebyshevWeight x (1 : DirichletCharacter ℂ (2 ^ e)) =
      ((Chebyshev.psi (x : ℝ) - (Nat.log 2 x : ℝ) * Real.log 2 : ℝ) : ℂ) := by
  have hcoprime (n : ℕ) : n.Coprime (2 ^ e) ↔ ¬ 2 ∣ n := by
    rw [Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero he), Nat.coprime_comm,
      Nat.prime_two.coprime_iff_not_dvd]
  have hI : Ioc 0 x = Icc 1 x := by
    ext n
    simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  rw [twistedChebyshevWeight_one, ← Complex.ofReal_sum, Chebyshev.psi, Nat.floor_natCast, hI]
  congr 1
  simp only [hcoprime]
  rw [← sum_filter_add_sum_filter_not (Icc 1 x) (fun n => 2 ∣ n), sum_vonMangoldt_even]
  exact (add_sub_cancel_left _ _).symm

end A350577
end

-- A350577.ContourShift
section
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
end

-- A350577.ErrorBudget
section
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
end

-- A350577.LogDerivative
section
namespace A350577

open Metric Set

private theorem normalized_log_on_ball {f : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hnz : ∀ z ∈ ball c R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g c = 0 ∧ ∀ z ∈ ball c R,
      HasDerivAt g (logDeriv f z) z ∧ Complex.exp (g z) * f c = f z := by
  have hlog : DifferentiableOn ℂ (logDeriv f) (ball c R) :=
    (hf.deriv isOpen_ball).div hf hnz
  obtain ⟨g, hgc, hg⟩ := hlog.isExactOn_ball.with_val_at c 0
  let F (z : ℂ) := Complex.exp (-g z) * f z
  have hF (z : ℂ) (hz : z ∈ ball c R) : HasDerivAt F 0 z := by
    have h := ((hg z hz).neg.cexp).mul
      ((hf z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hcoeff : Complex.exp ((-g) z) * -logDeriv f z * f z +
        Complex.exp ((-g) z) * deriv f z = 0 := by
      rw [logDeriv_apply]
      field_simp [hnz z hz]
      ring
    rw [hcoeff] at h
    exact h
  have hconst : EqOn F (fun _ => f c) (ball c R) := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball c R).isPreconnected
      (fun z hz => (hF z hz).differentiableAt.differentiableWithinAt)
      (differentiableOn_const (f c)) (fun z hz => ?_) (mem_ball_self hR) ?_
    · rw [(hF z hz).deriv, deriv_const]
    · simp [F, hgc]
  refine ⟨g, hgc, fun z hz => ⟨hg z hz, ?_⟩⟩
  calc
    Complex.exp (g z) * f c = Complex.exp (g z) * (Complex.exp (-g z) * f z) := by
      exact congrArg (Complex.exp (g z) * ·) (hconst hz).symm
    _ = f z := by rw [← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]

/-- Bound the logarithmic derivative on a smaller disk by the logarithm of the ratio
of the upper bound on the large disk to the lower bound at its center. -/
theorem norm_logDeriv_le_of_ball {f : ℂ → ℂ} {c z : ℂ} {r R m M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R) (hm : 0 < m) (hcenter : m ≤ ‖f c‖)
    (hf : DifferentiableOn ℂ f (ball c R)) (hnz : ∀ w ∈ ball c R, f w ≠ 0)
    (hM : ∀ w ∈ ball c R, ‖f w‖ ≤ M) (hz : dist z c ≤ r) :
    ‖logDeriv f z‖ ≤ 8 * (Real.log (M / m) + 1) * R / (R - r) ^ 2 := by
  have hR : 0 < R := hr.trans_lt hrR
  have hmcM : m ≤ M := hcenter.trans (hM c (mem_ball_self hR))
  have hMpos : 0 < M := hm.trans_le hmcM
  let B := Real.log (M / m) + 1
  have hB : 0 < B := by
    have hlog := Real.log_nonneg ((one_le_div hm).2 hmcM)
    dsimp [B]
    linarith
  obtain ⟨g, hgc, hg⟩ := normalized_log_on_ball hR hf hnz
  have hgd : DifferentiableOn ℂ g (ball c R) :=
    fun w hw => (hg w hw).1.differentiableAt.differentiableWithinAt
  have hgre (w : ℂ) (hw : w ∈ ball c R) : (g w).re ≤ B := by
    have hnorm := congrArg norm (hg w hw).2
    rw [norm_mul, Complex.norm_exp] at hnorm
    have hle : Real.exp (g w).re ≤ M / m := by
      apply (le_div_iff₀ hm).2
      exact (mul_le_mul_of_nonneg_left hcenter (Real.exp_pos _).le).trans (hnorm.le.trans (hM w hw))
    have hlog := (Real.le_log_iff_exp_le (div_pos hMpos hm)).2 hle
    dsimp [B]
    linarith
  have htranslate : MapsTo (fun w : ℂ => c + w) (ball 0 R) (ball c R) := by
    intro w hw
    simpa [mem_ball, dist_eq_norm, add_sub_cancel_left] using hw
  have hBorel (w : ℂ) (hw : w ∈ ball c R) :
      ‖g w‖ ≤ 2 * B * dist w c / (R - dist w c) := by
    have hw' : w - c ∈ ball (0 : ℂ) R := by simpa [mem_ball, dist_eq_norm] using hw
    have h := Complex.borelCaratheodory_zero hB
      (hgd.comp ((differentiableOn_const c).add differentiableOn_id) htranslate)
      (fun u hu => hgre (c + u) (htranslate hu)) hR hw' (by simpa using hgc)
    simpa [show c + (w - c) = w by ring, dist_eq_norm] using h
  let δ := (R - r) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hdist (w : ℂ) (hw : w ∈ closedBall z δ) : dist w c ≤ R - δ := by
    have hwz := mem_closedBall.mp hw
    have htri := dist_triangle w z c
    dsimp [δ] at hwz ⊢
    linarith
  have hsub : closedBall z δ ⊆ ball c R := by
    intro w hw
    exact mem_ball.mpr ((hdist w hw).trans_lt (by linarith))
  have hCauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
    (hgd.diffContOnCl_ball hsub) (C := 2 * B * R / δ) (fun w hw => by
      have hwc := hsub (sphere_subset_closedBall hw)
      apply (hBorel w hwc).trans
      have hd := hdist w (sphere_subset_closedBall hw)
      gcongr <;> linarith)
  rw [(hg z (mem_ball.mpr (hz.trans_lt hrR))).1.deriv] at hCauchy
  calc
    ‖logDeriv f z‖ ≤ (2 * B * R / δ) / δ := hCauchy
    _ = 8 * B * R / (R - r) ^ 2 := by
      dsimp [δ]
      field_simp
      ring

end A350577
end

-- A350577.PrimePowerSupport
section
/-!
# Prime powers in the minus-one progression

Up to `2^(5s)`, the residue class `-1` modulo `2^(2s)` contains no higher
prime powers when `s ≥ 2`.
-/

namespace A350577

private theorem four_not_dvd_sq_add_one (a : ℕ) : ¬ 4 ∣ a ^ 2 + 1 := by
  intro h
  have hmod := ((Nat.mod_modEq a 4).pow 2).add_right 1
  change ((a % 4) ^ 2 + 1) % 4 = (a ^ 2 + 1) % 4 at hmod
  rw [Nat.mod_eq_zero_of_dvd h] at hmod
  have ha := Nat.mod_lt a (by decide : 0 < 4)
  interval_cases a % 4 <;> norm_num at hmod

private theorem two_pow_dvd_add_one_of_odd_pow {p k e : ℕ} (hk : Odd k)
    (he : 1 ≤ e) (h : 2 ^ e ∣ p ^ k + 1) : 2 ^ e ∣ p + 1 := by
  have htwo : 2 ∣ p ^ k + 1 := by
    exact (show 2 ∣ 2 ^ e by simpa only [pow_one] using pow_dvd_pow (2 : ℕ) he).trans h
  have hpodd : ¬ 2 ∣ p := by
    intro hp
    have hkpos : 1 ≤ k := by rcases hk with ⟨r, hr⟩; omega
    have hp' : 2 ∣ p ^ k := (hp.trans (show p ∣ p ^ k by
      simpa only [pow_one] using pow_dvd_pow p hkpos))
    have hone : 2 ∣ 1 := (Nat.dvd_add_iff_right hp').mpr htwo
    norm_num at hone
  have hpplus : 2 ∣ p + 1 :=
    Nat.dvd_iff_mod_eq_zero.2 (by have := Nat.two_dvd_ne_zero.1 hpodd; omega)
  have hsum : (2 : ℤ) ∣ (p : ℤ) - (-1) := by
    rw [sub_neg_eq_add]
    exact_mod_cast hpplus
  have hpoddInt : ¬ (2 : ℤ) ∣ (p : ℤ) := by exact_mod_cast hpodd
  have hodd : ¬ (2 : ℤ) ∣ (k : ℤ) := by
    exact_mod_cast hk.not_two_dvd_nat
  -- For odd exponents the geometric factor in the lifting-the-exponent proof is odd.
  have hmult := emultiplicity_pow_sub_pow_of_prime
    (Nat.prime_iff_prime_int.1 Nat.prime_two) hsum hpoddInt hodd
  have hcast (a : ℕ) : emultiplicity (2 : ℤ) (a : ℤ) = emultiplicity 2 a :=
    Int.natCast_emultiplicity 2 a
  have hmultNat : emultiplicity 2 (p ^ k + 1) = emultiplicity 2 (p + 1) := by
    rw [← hcast, ← hcast, Nat.cast_add, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
    simpa only [Nat.cast_two, hk.neg_one_pow, sub_neg_eq_add] using hmult
  exact pow_dvd_iff_le_emultiplicity.2 (hmultNat ▸ pow_dvd_iff_le_emultiplicity.1 h)

private theorem cube_gt_cutoff {s p : ℕ} (hs : 2 ≤ s) (hp : 2 ^ (2 * s) ≤ p + 1) :
    2 ^ (5 * s) < p ^ 3 := by
  let t := s - 2
  have hq : 2 ^ (2 * s) = 16 * 2 ^ (2 * t) := by
    rw [show 2 * s = 4 + 2 * t by dsimp [t]; omega, pow_add]
    rfl
  have hx : 2 ^ (5 * s) = 1024 * 2 ^ (5 * t) := by
    rw [show 5 * s = 10 + 5 * t by dsimp [t]; omega, pow_add]
    rfl
  have hbase : 15 * 2 ^ (2 * t) ≤ p := by
    have hpos : 0 < (2 : ℕ) ^ (2 * t) := by positivity
    omega
  calc
    2 ^ (5 * s) = 1024 * 2 ^ (5 * t) := hx
    _ < 15 ^ 3 * 2 ^ (5 * t) := by
      exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
    _ ≤ 15 ^ 3 * 2 ^ (6 * t) := by
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = (15 * 2 ^ (2 * t)) ^ 3 := by
      rw [mul_pow, ← pow_mul]
      congr 2
      omega
    _ ≤ p ^ 3 := Nat.pow_le_pow_left hbase _

/-- The von Mangoldt weight agrees with the prime weight throughout this progression. -/
theorem vonMangoldt_eq_prime_of_mod_pow_two (s n : ℕ) (hs : 2 ≤ s)
    (hn : n ≤ 2 ^ (5 * s)) (hmod : n % 2 ^ (2 * s) = 2 ^ (2 * s) - 1) :
    ArithmeticFunction.vonMangoldt n = if n.Prime then Real.log (n : ℝ) else 0 := by
  by_cases hp : n.Prime
  · rw [if_pos hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
  rw [if_neg hp, ArithmeticFunction.vonMangoldt_eq_zero_iff]
  intro hpow
  obtain ⟨p, k, hprime, hk, rfl⟩ := (isPrimePow_nat_iff n).1 hpow
  have hq : 1 ≤ (2 : ℕ) ^ (2 * s) := Nat.succ_le_of_lt (by positivity)
  have hd : 2 ^ (2 * s) ∣ p ^ k + 1 := by
    refine ⟨p ^ k / 2 ^ (2 * s) + 1, ?_⟩
    have hdiv := Nat.mod_add_div (p ^ k) (2 ^ (2 * s))
    rw [Nat.mul_add, mul_one]
    omega
  have hkodd : Odd k := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ho
    · have hfour : 4 ∣ 2 ^ (2 * s) := by
        simpa only [show (2 : ℕ) ^ 2 = 4 by decide] using pow_dvd_pow (2 : ℕ) (by omega : 2 ≤ 2 * s)
      have hsquare : p ^ (r + r) = (p ^ r) ^ 2 := by rw [← two_mul, pow_mul']
      rw [hsquare] at hd
      exact (four_not_dvd_sq_add_one (p ^ r) (hfour.trans hd)).elim
    · exact ho
  have hkne : k ≠ 1 := by
    intro heq
    exact hp (by simpa [heq] using hprime)
  have hkge : 3 ≤ k := by rcases hkodd with ⟨r, hr⟩; omega
  have hdp := two_pow_dvd_add_one_of_odd_pow hkodd (by omega : 1 ≤ 2 * s) hd
  have hplen := Nat.le_of_dvd (Nat.succ_pos p) hdp
  exact (not_lt_of_ge (le_trans (Nat.pow_le_pow_right hprime.one_le hkge) hn))
    (cube_gt_cutoff hs hplen)

end A350577
end

-- A350577.WeightedPerron
section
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
end

-- OMAReductions.R_oeis_a350577_R1
section
/-!
# Infinitely many primes with balanced binary suffixes

A350577 asks whether infinitely many primes have at least as many ones as zeros in
every suffix of their ordinary binary expansion. The following argument gives an
affirmative answer using an unconditional theorem on primes in arithmetic progressions.

Fix a positive integer `s`, put `x = 2^(5s)` and `q = 2^(2s)`, and consider primes in
`(x/2, x]` congruent to `-1` modulo `q`. In equation (3.2) of Thorner and Zaman,
take `h = x/2` and the residue `q-1`. The radical of `q` is the fixed integer 2,
so the exceptional-zero exclusion in Section 3.1 applies for all sufficiently large `s`.
Also `h/φ(q) = 8^s = x^(3/5)`, and `3/5 > 7/12 + 1/120`.
The denominator in the exponent of the relative error is
`O(s^(3/4) (log s)^(3/4))`, while `log x` grows linearly in `s`.
Thus the sum of `log p` over these primes is asymptotic to `8^s`. Since each
`log p ≤ 5s log 2`, there are at least `8^s/(10s log 2)` such primes for large `s`.

Every candidate has the form `p = q*m + q-1`, with `0 ≤ m < 2^(3s)`. Its last
`2s` binary digits are ones. Pad the upper block `m` to `3s` bits with leading
zeros. If this block contains at least `s` ones, it contains at most `2s` zeros.
A suffix contained in the tail consists entirely of ones. Every longer suffix
contains the whole tail, hence also has at least as many ones as zeros.

Give a padded upper block with `z` zeros weight `2^z`. Summing over all blocks
gives `3^(3s)`, since a zero contributes weight 2 and a one contributes weight 1.
Each block with fewer than `s` ones has weight at least `4^s`. There are therefore
at most `(27/4)^s` exceptional blocks. Their number divided by the lower bound
for the number of primes tends to zero, since `s*(27/32)^s` tends to zero.
A suitable prime thus exists in `(2^(5s-1), 2^(5s)]` for each sufficiently large
`s`. These intervals are disjoint, proving infinitude.

The formal reduction names the prime estimate `H1` and the combinatorial estimate
`H2`. The lemma `few_low_weight` proves `H2`. The last theorem derives the exact
original statement from `H1` alone. Equation (3.2) supplies `H1` because its
interval is contained in the indexed progression and every prime has positive logarithm.

* [OEIS A350577](https://oeis.org/A350577)
* [J. Thorner and A. Zaman, equation (3.2), p. 7](https://arxiv.org/pdf/2108.10878v2#page=7)
-/

namespace OMA.R_oeis_a350577_R1

open Finset

/-- A lower bound for the logarithmically weighted primes below `2^(5s)` in the
residue class `-1` modulo `2^(2s)`. -/
def H1 : Prop :=
  ∃ S : ℕ, ∀ s : ℕ, S ≤ s →
    (8 : ℝ) ^ s ≤ 2 * ∑ m ∈ (range (2 ^ (3 * s))).filter
        (fun m : ℕ => (2 ^ (2 * s) * m + (2 ^ (2 * s) - 1)).Prime),
      Real.log ((2 ^ (2 * s) * m + (2 ^ (2 * s) - 1) : ℕ) : ℝ)

/-- There are few upper blocks with fewer than `s` ones among their `3s` bits. -/
def H2 : Prop :=
  ∀ s : ℕ, 4 ^ s *
    ((range (2 ^ (3 * s))).filter (fun m : ℕ => (Nat.digits 2 m).count 1 < s)).card ≤ 27 ^ s

private theorem digits_with_low_ones (k m : ℕ) :
    Nat.digits 2 (2 ^ k * m + (2 ^ k - 1)) =
      List.replicate k 1 ++ Nat.digits 2 m := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp : 0 < (2 : ℕ) ^ k := by positivity
    have hstep : 2 ^ (k + 1) * m + (2 ^ (k + 1) - 1) =
        1 + 2 * (2 ^ k * m + (2 ^ k - 1)) := by
      rw [pow_succ', mul_assoc, mul_add]
      omega
    rw [hstep, Nat.digits_add 2 (by decide) 1 _ (by decide) (Or.inl (by decide)),
      ih, List.replicate_succ, List.cons_append]

private theorem count_binary_digits (l : List ℕ) (hb : ∀ d ∈ l, d < 2) :
    l.count 0 + l.count 1 = l.length := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hd : d < 2 := hb d (by simp)
    have hl : ∀ e ∈ l, e < 2 := fun e he => hb e (by simp [he])
    have h : d = 0 ∨ d = 1 := by omega
    have hc := ih hl
    rcases h with rfl | rfl <;> simp <;> omega

theorem good_block (s m : ℕ) (hm : m < 2 ^ (3 * s))
    (hw : s ≤ (Nat.digits 2 m).count 1) :
    OMA.S_oeis_a350577.HasBalancedBinarySuffixes (2 ^ (2 * s) * m + (2 ^ (2 * s) - 1)) := by
  have hlen : (Nat.digits 2 m).length ≤ 3 * s :=
    (Nat.digits_length_le_iff (by decide : 1 < 2) m).mpr hm
  have hcount := count_binary_digits (Nat.digits 2 m)
    (fun d hd => Nat.digits_lt_base (by decide) hd)
  have hzero : (Nat.digits 2 m).count 0 ≤ 2 * s := by omega
  simp only [OMA.S_oeis_a350577.HasBalancedBinarySuffixes, digits_with_low_ones]
  intro k _
  rw [List.take_append]
  simp [List.count_replicate]
  by_cases hk : k ≤ 2 * s
  · simp [Nat.sub_eq_zero_of_le hk]
  · have hz := (List.take_sublist (k - 2 * s) (Nat.digits 2 m)).count_le 0
    rw [min_eq_right (by omega : 2 * s ≤ k)]
    omega

private lemma binary_count_append_bit (m b : ℕ) (hb : b < 2) :
    (Nat.digits 2 (b + 2 * m)).count 1 = (Nat.digits 2 m).count 1 + b := by
  by_cases hz : b ≠ 0 ∨ m ≠ 0
  · rw [Nat.digits_add 2 (by decide) b m hb hz]
    interval_cases b <;> simp
  · have hm : m = 0 := by omega
    have hb0 : b = 0 := by omega
    simp [hm, hb0]

private lemma sum_range_binary_split (w : ℕ) (f : ℕ → ℕ) :
    (∑ m ∈ Finset.range (2 ^ (w + 1)), f m) =
      ∑ m ∈ Finset.range (2 ^ w), (f (0 + 2 * m) + f (1 + 2 * m)) := by
  have split :
      (∑ m ∈ Finset.range (2 ^ (w + 1)), f m) =
        ∑ p ∈ Finset.range (2 ^ w) ×ˢ Finset.range 2, f (p.2 + 2 * p.1) := by
    refine Finset.sum_bij (fun m _ => (m / 2, m % 2)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
      rw [Finset.mem_range, pow_succ] at hm
      omega
    · intro a _ b _ hab
      have hq := congrArg Prod.fst hab
      have hr := congrArg Prod.snd hab
      omega
    · intro p hp
      rcases p with ⟨a, b⟩
      simp only [Finset.mem_product, Finset.mem_range] at hp
      refine ⟨b + 2 * a, Finset.mem_range.mpr ?_, Prod.ext ?_ ?_⟩
      · rw [pow_succ]
        omega
      · simpa using (show (b + 2 * a) / 2 = a by omega)
      · simpa using (show (b + 2 * a) % 2 = b by omega)
    · intro m _
      congr 1
      omega
  rw [split, Finset.sum_product]
  simp [Finset.sum_range_succ]

/-- Give each zero in a width-`w` binary word two choices and each one a single choice. -/
private lemma sum_binary_zero_weights (w : ℕ) :
    (∑ m ∈ Finset.range (2 ^ w), 2 ^ (w - (Nat.digits 2 m).count 1)) = 3 ^ w := by
  induction w with
  | zero => simp
  | succ w ih =>
      rw [sum_range_binary_split, pow_succ]
      calc
        (∑ m ∈ Finset.range (2 ^ w),
          (2 ^ (w + 1 - (Nat.digits 2 (0 + 2 * m)).count 1) +
            2 ^ (w + 1 - (Nat.digits 2 (1 + 2 * m)).count 1))) =
            ∑ m ∈ Finset.range (2 ^ w), 2 ^ (w - (Nat.digits 2 m).count 1) * 3 := by
          refine Finset.sum_congr rfl ?_
          intro m hm
          have hcount : (Nat.digits 2 m).count 1 ≤ w :=
            List.count_le_length.trans
              ((Nat.digits_length_le_iff (by decide : 1 < 2) m).mpr (Finset.mem_range.mp hm))
          rw [binary_count_append_bit m 0 (by decide), binary_count_append_bit m 1 (by decide)]
          simp only [add_zero]
          rw [show w + 1 - (Nat.digits 2 m).count 1 = w - (Nat.digits 2 m).count 1 + 1 by omega,
            show w + 1 - ((Nat.digits 2 m).count 1 + 1) = w - (Nat.digits 2 m).count 1 by omega,
            pow_succ]
          omega
        _ = 3 ^ w * 3 := by rw [← Finset.sum_mul, ih]

theorem few_low_weight (s : ℕ) :
    4 ^ s * ((Finset.range (2 ^ (3 * s))).filter (fun m => (Nat.digits 2 m).count 1 < s)).card ≤
      27 ^ s := by
  let low := (Finset.range (2 ^ (3 * s))).filter (fun m => (Nat.digits 2 m).count 1 < s)
  change 4 ^ s * low.card ≤ 27 ^ s
  calc
    4 ^ s * low.card = ∑ _m ∈ low, 4 ^ s := by simp [mul_comm]
    _ ≤ ∑ m ∈ low, 2 ^ (3 * s - (Nat.digits 2 m).count 1) := by
      refine Finset.sum_le_sum ?_
      intro m hm
      have hlow := (Finset.mem_filter.mp hm).2
      rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ ∑ m ∈ Finset.range (2 ^ (3 * s)), 2 ^ (3 * s - (Nat.digits 2 m).count 1) := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (by intros; exact Nat.zero_le _)
    _ = 27 ^ s := by rw [sum_binary_zero_weights, pow_mul]; rfl

theorem block_value_lt (s m : ℕ) (hm : m < 2 ^ (3 * s)) :
    2 ^ (2 * s) * m + (2 ^ (2 * s) - 1) < 2 ^ (5 * s) := by
  have hpos : 0 < (2 : ℕ) ^ (2 * s) := by positivity
  calc
    _ < 2 ^ (2 * s) * (m + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ 2 ^ (2 * s) * 2 ^ (3 * s) := Nat.mul_le_mul_left _ hm
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem prime_count_lower (s : ℕ)
    (hweight : (8 : ℝ) ^ s ≤ 2 * ∑ m ∈ (range (2 ^ (3 * s))).filter
        (fun m : ℕ => (2 ^ (2 * s) * m + (2 ^ (2 * s) - 1)).Prime),
      Real.log ((2 ^ (2 * s) * m + (2 ^ (2 * s) - 1) : ℕ) : ℝ)) :
    8 ^ s ≤ (10 * s) * ((range (2 ^ (3 * s))).filter
      (fun m : ℕ => (2 ^ (2 * s) * m + (2 ^ (2 * s) - 1)).Prime)).card := by
  let P := (range (2 ^ (3 * s))).filter
    (fun m : ℕ => (2 ^ (2 * s) * m + (2 ^ (2 * s) - 1)).Prime)
  have hlog (m : ℕ) (hm : m ∈ P) :
      Real.log ((2 ^ (2 * s) * m + (2 ^ (2 * s) - 1) : ℕ) : ℝ) ≤ 5 * (s : ℝ) := by
    obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hm
    have hlt := block_value_lt s m (Finset.mem_range.mp hr)
    have hlogtwo : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      _ ≤ Real.log ((2 : ℝ) ^ (5 * s)) :=
        Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hlt.le)
      _ = (5 * s : ℕ) * Real.log 2 := Real.log_pow ..
      _ ≤ _ := by push_cast; nlinarith [mul_nonneg (by positivity : 0 ≤ (s : ℝ)) (sub_nonneg.mpr hlogtwo)]
  have hsum := Finset.sum_le_sum hlog
  change (8 : ℝ) ^ s ≤ 2 * ∑ m ∈ P, _ at hweight
  change 8 ^ s ≤ 10 * s * P.card
  have hreal : (8 : ℝ) ^ s ≤ 10 * (s : ℝ) * (P.card : ℝ) := by
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    linarith
  exact_mod_cast hreal

theorem exponential_gap (s : ℕ) (hs : 64 ≤ s) : 10 * s * 27 ^ s < 32 ^ s := by
  induction s, hs using Nat.le_induction with
  | base => decide
  | succ s hs ih =>
    calc
      10 * (s + 1) * 27 ^ (s + 1) = (10 * (27 * (s + 1))) * 27 ^ s := by rw [pow_succ]; ring
      _ ≤ (10 * (32 * s)) * 27 ^ s :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 10 (show 27 * (s + 1) ≤ 32 * s by omega))
      _ = (10 * s * 27 ^ s) * 32 := by ring
      _ < 32 ^ (s + 1) := by simpa [pow_succ] using Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 32)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a350577.main := by
  rintro ⟨S, hprime⟩ hbad
  apply Set.infinite_of_forall_exists_gt
  intro B
  let s := max S B + 64
  have hB : B < s := by dsimp [s]; omega
  have hS : S ≤ s := by dsimp [s]; omega
  have hs : 64 ≤ s := by dsimp [s]; omega
  let P := (range (2 ^ (3 * s))).filter
    (fun m : ℕ => (2 ^ (2 * s) * m + (2 ^ (2 * s) - 1)).Prime)
  let E := (range (2 ^ (3 * s))).filter (fun m : ℕ => (Nat.digits 2 m).count 1 < s)
  have hP : 8 ^ s ≤ 10 * s * P.card := prime_count_lower s (hprime s hS)
  have hE : 4 ^ s * E.card ≤ 27 ^ s := hbad s
  have hcard : E.card < P.card := by
    by_contra! h
    have hle : 32 ^ s ≤ 10 * s * 27 ^ s := calc
      32 ^ s = 4 ^ s * 8 ^ s := by rw [← mul_pow]; norm_num
      _ ≤ 4 ^ s * (10 * s * P.card) := Nat.mul_le_mul_left _ hP
      _ = 10 * s * (4 ^ s * P.card) := by ring
      _ ≤ 10 * s * (4 ^ s * E.card) := by gcongr
      _ ≤ _ := Nat.mul_le_mul_left _ hE
    exact (Nat.not_le_of_gt (exponential_gap s hs)) hle
  obtain ⟨m, hm, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hm
  have hw : s ≤ (Nat.digits 2 m).count 1 := by
    by_contra! hx
    exact hnot (Finset.mem_filter.mpr ⟨hr, hx⟩)
  refine ⟨_, ⟨hp, good_block s m (Finset.mem_range.mp hr) hw⟩, ?_⟩
  have hh : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
  omega

/-- The published prime estimate suffices on its own. -/
theorem of_prime_estimate (hp : H1) : type_of% @OMA.S_oeis_a350577.main :=
  main hp few_low_weight

end OMA.R_oeis_a350577_R1
end

-- A350577.CharacterLogDerivative
section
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
end

-- A350577.CharacterPerron
section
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
end

-- A350577.ProgressionWeight
section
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
end

-- A350577.SmoothedPrincipal
section
/-!
# Lower bound for the smoothed principal term

Chebyshev's explicit lower bound at equally spaced points gives a lower
bound for the smoothed von Mangoldt sum over odd integers.
-/

namespace A350577

open ArithmeticFunction Finset

/-- The von Mangoldt weight of odd integers with the linear cutoff at `x`. -/
noncomputable def smoothedOddChebyshevWeight (x : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 x).filter Odd, vonMangoldt n * (1 - (n : ℝ) / x)

private noncomputable def oddWeight (x : ℕ) : ℝ :=
  ∑ n ∈ (Icc 1 x).filter Odd, vonMangoldt n

private theorem oddWeight_eq_psi (x : ℕ) :
    oddWeight x = Chebyshev.psi (x : ℝ) - (Nat.log 2 x : ℝ) * Real.log 2 := by
  have h := twistedChebyshevWeight_one_pow_two x 1 one_ne_zero
  rw [twistedChebyshevWeight_one, ← Complex.ofReal_sum, Complex.ofReal_inj] at h
  have hcoprime (n : ℕ) : n.Coprime (2 ^ 1) ↔ Odd n := by
    rw [pow_one, Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd,
      Nat.two_dvd_ne_zero, Nat.odd_iff]
  simpa only [oddWeight, hcoprime] using h

private theorem endpoint_average_le_smoothed (m : ℕ) (hm : 0 < m) :
    (∑ j ∈ range 8, oddWeight (j * m)) / 8 ≤ smoothedOddChebyshevWeight (8 * m) := by
  let points := (Icc 1 (8 * m)).filter Odd
  have heq (j : ℕ) (hj : j ∈ range 8) : oddWeight (j * m) =
      ∑ n ∈ points, if n ≤ j * m then vonMangoldt n else 0 := by
    have hjm := Nat.mul_le_mul_right m (mem_range.mp hj).le
    rw [← sum_filter, oddWeight]
    congr 1
    ext n
    simp only [points, mem_filter, mem_Icc]
    exact ⟨fun ⟨⟨hn₁, hnj⟩, hodd⟩ => ⟨⟨⟨hn₁, hnj.trans hjm⟩, hodd⟩, hnj⟩,
      fun ⟨⟨⟨hn₁, _⟩, hodd⟩, hnj⟩ => ⟨⟨hn₁, hnj⟩, hodd⟩⟩
  rw [sum_congr rfl heq, sum_comm, sum_div]
  change _ ≤ ∑ n ∈ points, vonMangoldt n * (1 - (n : ℝ) / ↑(8 * m))
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hnlo, hnhi⟩ := mem_Icc.mp (mem_filter.mp hn).1
  let b := (n - 1) / m + 1
  let indices := (range 8).filter fun j => n ≤ j * m
  have hb_mul : n ≤ b * m := by
    have h := (Nat.div_lt_iff_lt_mul hm).1 (Nat.lt_succ_self ((n - 1) / m))
    change n - 1 < b * m at h
    omega
  have hb₈ : b ≤ 8 := by
    have h : n - 1 < 8 * m := by omega
    have := (Nat.div_lt_iff_lt_mul hm).2 h
    dsimp [b]
    omega
  have hsub : indices ⊆ Ico b 8 := by
    intro j hj
    obtain ⟨hjlt, hjn⟩ := mem_filter.mp hj
    have h : n - 1 < j * m := by omega
    exact mem_Ico.mpr ⟨(Nat.div_lt_iff_lt_mul hm).2 h, mem_range.mp hjlt⟩
  have hc : indices.card ≤ 8 - b := by
    simpa only [Nat.card_Ico] using card_le_card hsub
  have hc_real : (indices.card : ℝ) + (b : ℝ) ≤ 8 := by
    exact_mod_cast (show indices.card + b ≤ 8 by omega)
  have hdivide : (n : ℝ) / ↑(8 * m) ≤ (b : ℝ) / 8 := by
    have hm₈ : (0 : ℝ) < ((8 * m : ℕ) : ℝ) := by positivity
    apply (div_le_iff₀ hm₈).2
    push_cast
    calc
      (n : ℝ) ≤ (b : ℝ) * (m : ℝ) := by exact_mod_cast hb_mul
      _ = (b : ℝ) / 8 * (8 * (m : ℝ)) := by ring
  have hcount : (∑ j ∈ range 8, if n ≤ j * m then vonMangoldt n else 0) =
      (indices.card : ℝ) * vonMangoldt n := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [hcount, mul_comm (indices.card : ℝ), mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ vonMangoldt_nonneg
  linarith

private theorem cutoff_large (s : ℕ) (hs : 2 ≤ s) : 250 * s ≤ 2 ^ (5 * s) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction r with
  | zero => decide
  | succ r ihr =>
    rw [show 5 * (2 + (r + 1)) = 5 * (2 + r) + 5 by omega, pow_add]
    change 250 * (2 + (r + 1)) ≤ 2 ^ (5 * (2 + r)) * 32
    omega

/-- From `s = 2` onward the odd smoothed sum is at least `0.27` times the cutoff. -/
theorem smoothedOddChebyshevWeight_lower_bound (s : ℕ) (hs : 2 ≤ s) :
    (27 / 100 : ℝ) * (2 : ℝ) ^ (5 * s) ≤ smoothedOddChebyshevWeight (2 ^ (5 * s)) := by
  let m : ℕ := 2 ^ (5 * s - 3)
  have hm : 0 < m := by dsimp [m]; positivity
  have hx : 8 * m = 2 ^ (5 * s) := by
    dsimp [m]
    rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_add, show 3 + (5 * s - 3) = 5 * s by omega]
  have hx_real : (8 : ℝ) * (m : ℝ) = (2 : ℝ) ^ (5 * s) := by exact_mod_cast hx
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hpoint (j : ℕ) (hj : j ∈ range 8) :
      ((j : ℝ) * (m : ℝ) - 10 * (s : ℝ)) * Real.log 2 ≤ oddWeight (j * m) := by
    have hjlt := mem_range.mp hj
    have hj_le : j * m + 1 ≤ 2 ^ (5 * s) := by
      have hmul := Nat.mul_le_mul_right m (show j + 1 ≤ 8 by omega)
      rw [Nat.add_mul, one_mul, hx] at hmul
      omega
    have hj_log : Real.log (((j * m : ℕ) : ℝ) + 1) ≤ 5 * (s : ℝ) * Real.log 2 := by
      calc
        _ ≤ Real.log ((2 : ℝ) ^ (5 * s)) :=
          Real.log_le_log (by positivity) (by exact_mod_cast hj_le)
        _ = _ := by rw [Real.log_pow]; push_cast; ring
    have hj_natlog : Nat.log 2 (j * m) ≤ 5 * s := by
      have h := Nat.log_mono_right (b := 2) (show j * m ≤ 2 ^ (5 * s) by omega)
      simpa only [Nat.log_pow Nat.one_lt_two] using h
    have hcorr : (Nat.log 2 (j * m) : ℝ) * Real.log 2 ≤ 5 * (s : ℝ) * Real.log 2 := by
      apply mul_le_mul_of_nonneg_right _ hlog
      exact_mod_cast hj_natlog
    rw [oddWeight_eq_psi]
    have hpsi := Chebyshev.psi_ge (j * m)
    push_cast at hpsi hj_log ⊢
    linarith only [hpsi, hj_log, hcorr]
  have hsum := sum_le_sum hpoint
  have hsum_j : (∑ j ∈ range 8, (j : ℝ)) = 28 := by norm_num [Finset.sum_range_succ]
  rw [← sum_mul, sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul, card_range,
    hsum_j] at hsum
  simp only [Nat.cast_ofNat] at hsum
  have hlarge : (250 : ℝ) * (s : ℝ) ≤ (2 : ℝ) ^ (5 * s) := by
    exact_mod_cast cutoff_large s hs
  have hlog' : (69 / 100 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hcoeff : (0.27 / 0.69 : ℝ) * (2 : ℝ) ^ (5 * s) ≤
      28 * (m : ℝ) / 8 - 10 * (s : ℝ) := by
    linarith only [hx_real, hlarge]
  have hcoeff_nonneg : 0 ≤ (0.27 / 0.69 : ℝ) * (2 : ℝ) ^ (5 * s) := by positivity
  calc
    _ = ((0.27 / 0.69 : ℝ) * (2 : ℝ) ^ (5 * s)) * (69 / 100 : ℝ) := by ring
    _ ≤ (28 * (m : ℝ) / 8 - 10 * (s : ℝ)) * Real.log 2 :=
      mul_le_mul hcoeff hlog' (by norm_num) (hcoeff_nonneg.trans hcoeff)
    _ ≤ (∑ j ∈ range 8, oddWeight (j * m)) / 8 := by
      calc
        _ = ((28 * (m : ℝ) - 8 * (10 * (s : ℝ))) * Real.log 2) / 8 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hsum (by norm_num)
    _ ≤ smoothedOddChebyshevWeight (2 ^ (5 * s)) := by
      rw [← hx]
      exact endpoint_average_le_smoothed m hm

end A350577
end

-- A350577.SmoothedFourier
section
/-!
# Finite Fourier decomposition with a linear cutoff

Bounds for smoothed twists by nonprincipal characters give a lower bound for the
unsmoothed sum in the class `-1` modulo a positive power of two.
-/

namespace A350577

open ArithmeticFunction Finset

/-- The linearly smoothed von Mangoldt sum twisted by `χ`. -/
noncomputable def smoothedTwist {q : ℕ} (x : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ Ioo 0 x, (vonMangoldt n : ℂ) * χ (n : ZMod q) * ((1 - (n : ℝ) / x : ℝ) : ℂ)

/-- The linearly smoothed von Mangoldt sum in the class `-1` modulo `q`. -/
noncomputable def smoothedChebyshevWeight (x q : ℕ) : ℝ :=
  ∑ n ∈ Ioo 0 x, vonMangoldt.residueClass (-1 : ZMod q) n * (1 - (n : ℝ) / x)

private theorem character_neg_one_properties {q : ℕ} (χ : DirichletCharacter ℂ q) :
    star (χ (-1)) = χ (-1) ∧ ‖star (χ (-1))‖ = 1 := by
  rcases χ.even_or_odd with heven | hodd
  · change χ (-1) = 1 at heven
    simp [heven]
  · change χ (-1) = -1 at hodd
    simp [hodd]

/-- Character orthogonality with the linear cutoff. -/
theorem totient_mul_smoothedChebyshevWeight_eq_characterSum (x : ℕ) {q : ℕ} [NeZero q] :
    (q.totient : ℂ) * (smoothedChebyshevWeight x q : ℂ) =
      ∑ χ : DirichletCharacter ℂ q, star (χ (-1)) * smoothedTwist x χ := by
  have hφ : (q.totient : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr q.pos_of_neZero).ne'
  rw [smoothedChebyshevWeight, Complex.ofReal_sum, mul_sum]
  calc
    _ = ∑ n ∈ Ioo 0 x, ∑ χ : DirichletCharacter ℂ q,
          star (χ (-1)) * ((vonMangoldt n : ℂ) * χ (n : ZMod q) *
            ((1 - (n : ℝ) / x : ℝ) : ℂ)) := by
      refine sum_congr rfl fun n _ => ?_
      have hn : (q.totient : ℂ) * (vonMangoldt.residueClass (-1 : ZMod q) n : ℂ) =
          ∑ χ : DirichletCharacter ℂ q, χ (-1) * χ (n : ZMod q) * vonMangoldt n := by
        rw [vonMangoldt.residueClass_apply (isUnit_one.neg : IsUnit (-1 : ZMod q)) n,
          ← mul_assoc, mul_inv_cancel₀ hφ, one_mul, ZMod.inv_neg_one]
      rw [Complex.ofReal_mul, ← mul_assoc, hn, sum_mul]
      refine sum_congr rfl fun χ _ => ?_
      rw [(character_neg_one_properties χ).1]
      ac_rfl
    _ = _ := by
      rw [sum_comm]
      simp only [smoothedTwist, mul_sum]

private theorem smoothedChebyshevWeight_le (x : ℕ) {q : ℕ} [NeZero q] :
    smoothedChebyshevWeight x q ≤ chebyshevWeight x q := by
  rw [smoothedChebyshevWeight, chebyshevWeight_eq_sum_residueClass]
  calc
    _ ≤ ∑ n ∈ Ioo 0 x, vonMangoldt.residueClass (-1 : ZMod q) n := by
      refine sum_le_sum fun n _ => ?_
      have hw : 1 - (n : ℝ) / x ≤ 1 := sub_le_self _ (by positivity)
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hw (vonMangoldt.residueClass_nonneg (-1 : ZMod q) n)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ =>
        vonMangoldt.residueClass_nonneg (-1 : ZMod q) n
      intro n hn
      obtain ⟨hn0, hnx⟩ := mem_Ioo.mp hn
      exact mem_Icc.mpr ⟨hn0, hnx.le⟩

/-- The principal twist modulo a positive power of two is the smoothed sum over odd integers. -/
theorem smoothedTwist_one_pow_two (x e : ℕ) (he : e ≠ 0) :
    smoothedTwist x (1 : DirichletCharacter ℂ (2 ^ e)) = (smoothedOddChebyshevWeight x : ℂ) := by
  have hunit (n : ℕ) : IsUnit (n : ZMod (2 ^ e)) ↔ Odd n := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero he),
      Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, Nat.two_dvd_ne_zero, Nat.odd_iff]
  rw [smoothedTwist, smoothedOddChebyshevWeight, sum_filter, Complex.ofReal_sum]
  calc
    _ = ∑ n ∈ Ioo 0 x, ((if Odd n then vonMangoldt n * (1 - (n : ℝ) / x) else 0 : ℝ) : ℂ) := by
      refine sum_congr rfl fun n _ => ?_
      by_cases hn : Odd n
      · rw [MulChar.one_apply ((hunit n).mpr hn), mul_one, if_pos hn, Complex.ofReal_mul]
      · rw [MulChar.map_nonunit _ (hn ∘ (hunit n).mp), mul_zero, zero_mul, if_neg hn,
          Complex.ofReal_zero]
    _ = _ := by
      have hsubset : Ioo 0 x ⊆ Icc 1 x := fun n hn =>
        mem_Icc.mpr ⟨(mem_Ioo.mp hn).1, (mem_Ioo.mp hn).2.le⟩
      refine sum_subset hsubset fun n hn hnot => ?_
      obtain ⟨hn0, hnx⟩ := mem_Icc.mp hn
      have hnx' : n = x := by
        by_contra hne
        exact hnot (mem_Ioo.mpr ⟨hn0, lt_of_le_of_ne hnx hne⟩)
      subst n
      have hx : (x : ℝ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
      simp [div_self hx]

/-- Uniform bounds for the nonprincipal smoothed twists control the progression sum. -/
theorem smoothedOddChebyshevWeight_sub_le_totient_mul_chebyshevWeight
    (x e : ℕ) (he : e ≠ 0) {B : ℝ} (hB : 0 ≤ B)
    (hχ : ∀ χ : DirichletCharacter ℂ (2 ^ e), χ ≠ 1 → ‖smoothedTwist x χ‖ ≤ B) :
    smoothedOddChebyshevWeight x - ((2 ^ e : ℕ) : ℝ) * B ≤
      (Nat.totient (2 ^ e) : ℝ) * chebyshevWeight x (2 ^ e) := by
  classical
  let q : ℕ := 2 ^ e
  have : NeZero q := ⟨by dsimp [q]; positivity⟩
  let others : Finset (DirichletCharacter ℂ q) := {1}ᶜ
  have hsplit := totient_mul_smoothedChebyshevWeight_eq_characterSum x (q := q)
  rw [Fintype.sum_eq_add_sum_compl 1, MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod q)),
    star_one, one_mul, show smoothedTwist x (1 : DirichletCharacter ℂ q) =
      (smoothedOddChebyshevWeight x : ℂ) from smoothedTwist_one_pow_two x e he] at hsplit
  have hRe := congrArg Complex.re hsplit
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.add_re, Complex.re_sum] at hRe
  have hcard : others.card ≤ q := by
    calc
      _ ≤ Fintype.card (DirichletCharacter ℂ q) := card_le_univ _
      _ = q.totient := by
        rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      _ ≤ _ := Nat.totient_le q
  have hlow : -(q : ℝ) * B ≤ ∑ χ ∈ others, (star (χ (-1)) * smoothedTwist x χ).re := by
    calc
      _ ≤ (others.card : ℝ) * (-B) := by
        have hc : (others.card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hcard
        simpa only [neg_mul, mul_neg] using neg_le_neg (mul_le_mul_of_nonneg_right hc hB)
      _ = ∑ χ ∈ others, -B := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
        refine sum_le_sum fun χ hmem => ?_
        have hnχ : χ ≠ 1 := by simpa [others] using hmem
        have hbound : ‖star (χ (-1)) * smoothedTwist x χ‖ ≤ B := by
          rw [norm_mul, (character_neg_one_properties χ).2, one_mul]
          exact hχ χ hnχ
        exact (neg_le_neg hbound).trans (abs_le.mp (Complex.abs_re_le_norm _)).1
  calc
    _ ≤ (q.totient : ℝ) * smoothedChebyshevWeight x q := by
      rw [hRe]
      change -(q : ℝ) * B ≤ ∑ χ ∈ ({1}ᶜ : Finset (DirichletCharacter ℂ q)),
        (star (χ (-1)) * smoothedTwist x χ).re at hlow
      change smoothedOddChebyshevWeight x - (q : ℝ) * B ≤ _
      linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left (smoothedChebyshevWeight_le x) (by positivity)

end A350577
end

-- A350577.TwistBound
section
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
end

-- A350577.H1FromNonvanishing
section
/-!
# The H1 prime estimate from the Dirichlet zero-free half-plane

The principal term contributes at least `27x/100`. Summed over all
nonprincipal characters, the shifted Perron integrals eventually cost at most
`x/50` when `x = 2^(5s)` and `q = 2^(2s)`. The resulting lower bound is
`x/(4φ(q))`, the precise bound required by H1.
-/

namespace A350577

open Filter

/-- The only analytic input is right-half-plane nonvanishing for nonprincipal
Dirichlet characters. -/
theorem H1_of_nonvanishing
    (nonvanishing : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ z : ℂ, 1 / 2 < z.re → χ.LFunction z ≠ 0) :
    OMA.R_oeis_a350577_R1.H1 := by
  obtain ⟨C, hC, htwist⟩ := uniform_smoothedTwist_bound nonvanishing
  apply h1_iff_quarter_chebyshev.mpr
  obtain ⟨S, hS⟩ := eventually_atTop.1 (eventual_twist_error C hC)
  refine ⟨max 2 S, ?_⟩
  intro s hs
  have hs2 : 2 ≤ s := by omega
  let x : ℕ := 2 ^ (5 * s)
  let q : ℕ := 2 ^ (2 * s)
  let B : ℝ := C * (x : ℝ) ^ (11 / 20 : ℝ) * (Real.log (2 * (q : ℝ)) + 1)
  have : NeZero q := ⟨by dsimp [q]; positivity⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_pow (2 * s) 2 (by decide))
  have hlog : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hχ (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) : ‖smoothedTwist x χ‖ ≤ B :=
    htwist x q χ hne (Nat.one_le_pow (5 * s) 2 (by decide))
  have hfourier := smoothedOddChebyshevWeight_sub_le_totient_mul_chebyshevWeight
    x (2 * s) (by omega) hB hχ
  have hprincipal := smoothedOddChebyshevWeight_lower_bound s hs2
  have herr : (q : ℝ) * B ≤ (2 : ℝ) ^ (5 * s) / 50 := by
    simpa only [q, B, x, Nat.cast_pow, Nat.cast_ofNat] using hS s (by omega : S ≤ s)
  change smoothedOddChebyshevWeight x - (q : ℝ) * B ≤
    (q.totient : ℝ) * chebyshevWeight x q at hfourier
  change (27 / 100 : ℝ) * (2 : ℝ) ^ (5 * s) ≤ smoothedOddChebyshevWeight x at hprincipal
  change (2 : ℝ) ^ (5 * s) / 4 ≤ (q.totient : ℝ) * chebyshevWeight x q
  linarith

end A350577
end

-- A350577.H1
section
/-!
# The prime estimate for A350577

`Main` is the verified Dirichlet GRH development. Its public half-plane
nonvanishing theorem supplies the input to the contour argument.

* [Compact GRH source, public declarations](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean)
* [Independent verification](https://math.mit.edu/~drew/grh/)
-/

theorem A350577.prime_estimate : OMA.R_oeis_a350577_R1.H1 := by
  apply A350577.H1_of_nonvanishing
  intro q inst χ hχ z hz
  exact LFunction_ne_zero_of_half_lt_re q χ z hz (Or.inl hχ)

theorem OMA.solution : type_of% @OMA.S_oeis_a350577.main :=
  OMA.R_oeis_a350577_R1.of_prime_estimate A350577.prime_estimate
end
