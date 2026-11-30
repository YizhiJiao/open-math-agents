import A350577.CharacterSum
import A350577.SmoothedPrincipal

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
