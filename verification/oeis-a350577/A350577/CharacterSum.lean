import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP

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
