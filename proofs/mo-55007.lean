import OMAStatements.S_mo_55007

/-!
# Complementing alternating Fourier minors

Problem: https://mathoverflow.net/questions/55007
Credit: @YizhiJiao

Jacobi's complementary minor identity turns the complement map on the determinant
basis into evaluation at a complementary tuple of inverse roots, times a sign.
The sign depends only on that tuple, so its cube equals itself.
-/

open scoped BigOperators
namespace OMA.Ribault
open OMA.S_mo_55007

section Common

noncomputable def matrixF (M : ℕ) [NeZero M] : Matrix (ZMod M) (ZMod M) ℂ :=
  fun i j => ZMod.stdAddChar (i * j)

noncomputable def charF {M k : ℕ} [NeZero M] (I : Fin k → ZMod M) :
    AddChar (Fin k → ZMod M) ℂ where
  toFun a := ZMod.stdAddChar (∑ i, I i * a i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by simp [mul_add, Finset.sum_add_distrib, AddChar.map_add_eq_mul]

noncomputable def evalF {M k : ℕ} [NeZero M] (I : Fin k → ZMod M) : R M k →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin k → ZMod M) (charF I).toMonoidHom

end Common

section Basis

private theorem basis_val_sorted {M k : ℕ} [NeZero M] {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard k) (i : Fin k) :
    (sortedExp M k E i).val = E.orderEmbOfFin (Finset.mem_powersetCard.mp hE).2 i := by
  have hcard := (Finset.mem_powersetCard.mp hE).2
  have hi : (i : ℕ) < E.sort.length := by rw [Finset.length_sort, hcard]; exact i.isLt
  have hget : E.sort.getD i 0 = E.orderEmbOfFin hcard i := by
    rw [List.getD_eq_getElem _ _ hi, Finset.orderEmbOfFin_apply]
    rfl
  have hbound : E.orderEmbOfFin hcard i < M :=
    Finset.mem_range.mp ((Finset.mem_powersetCard.mp hE).1 (Finset.orderEmbOfFin_mem E hcard i))
  unfold sortedExp
  rw [hget, ZMod.val_cast_of_lt hbound]

private theorem basis_sorted_injective {M k : ℕ} [NeZero M] {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard k) : Function.Injective (sortedExp M k E) := by
  intro i j hij
  apply (E.orderEmbOfFin (Finset.mem_powersetCard.mp hE).2).injective
  simpa only [basis_val_sorted hE] using congrArg ZMod.val hij

private def basis_exponents {M k : ℕ} (a : Fin k → ZMod M) : Finset ℕ :=
  Finset.univ.image (fun i => (a i).val)

private theorem basis_exponents_sorted {M k : ℕ} [NeZero M] {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard k) (σ : Equiv.Perm (Fin k)) :
    basis_exponents (sortedExp M k E ∘ σ) = E := by
  have hcard := (Finset.mem_powersetCard.mp hE).2
  ext d
  simp only [basis_exponents, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
    basis_val_sorted hE]
  constructor
  · rintro ⟨i, rfl⟩
    exact Finset.orderEmbOfFin_mem E hcard (σ i)
  · intro hd
    let i := (E.orderIsoOfFin hcard).symm ⟨d, hd⟩
    refine ⟨σ.symm i, ?_⟩
    rw [σ.apply_symm_apply]
    exact congrArg Subtype.val ((E.orderIsoOfFin hcard).apply_symm_apply ⟨d, hd⟩)

private theorem basis_orbit_rep {M k : ℕ} [NeZero M] {a : Fin k → ZMod M}
    (ha : Function.Injective a) :
    ∃ E ∈ (Finset.range M).powersetCard k, ∃ σ : Equiv.Perm (Fin k), sortedExp M k E ∘ σ = a := by
  let E := basis_exponents a
  have hcard : E.card = k := by
    change (Finset.univ.image (ZMod.val ∘ a)).card = k
    rw [Finset.card_image_of_injective _ ((ZMod.val_injective M).comp ha),
      Finset.card_univ, Fintype.card_fin]
  have hE : E ∈ (Finset.range M).powersetCard k := by
    refine Finset.mem_powersetCard.mpr ⟨?_, hcard⟩
    intro d hd
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
    exact Finset.mem_range.mpr (ZMod.val_lt _)
  let v : Fin k → E := fun i => ⟨(a i).val, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let τ : Fin k → Fin k := fun i => (E.orderIsoOfFin hcard).symm (v i)
  have hinj : Function.Injective τ := by
    intro i j hij
    exact ha (ZMod.val_injective M (congrArg Subtype.val ((E.orderIsoOfFin hcard).symm.injective hij)))
  let σ : Equiv.Perm (Fin k) := Equiv.ofBijective τ hinj.bijective_of_finite
  refine ⟨E, hE, σ, funext fun i => (ZMod.val_injective M) ?_⟩
  simp only [Function.comp_apply, basis_val_sorted hE]
  exact congrArg Subtype.val ((E.orderIsoOfFin hcard).apply_symm_apply (v i))

private theorem basis_coeff_det {M k : ℕ} {E : Finset ℕ} (a : Fin k → ZMod M) :
    (detPoly M k E).coeff a =
      ∑ σ : Equiv.Perm (Fin k),
        if sortedExp M k E ∘ σ = a then ((Equiv.Perm.sign σ : ℤ) : ℂ) else 0 := by
  classical
  simp only [detPoly, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
    smul_eq_mul]
  apply Finset.sum_congr rfl
  intro σ _
  split <;> simp_all

private theorem basis_det_coeff_at_orbit {M k : ℕ} [NeZero M] {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard k) {a : Fin k → ZMod M}
    (σ : Equiv.Perm (Fin k)) (hσ : sortedExp M k E ∘ σ = a) :
    (detPoly M k E).coeff a = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
  classical
  rw [basis_coeff_det, Finset.sum_eq_single σ]
  · rw [if_pos hσ]
  · intro τ _ hτ
    apply if_neg
    intro he
    apply hτ
    apply Equiv.ext
    intro i
    exact basis_sorted_injective hE (congrFun (he.trans hσ.symm) i)
  · simp

private theorem basis_det_coeff_off_orbit {M k : ℕ} {E : Finset ℕ} {a : Fin k → ZMod M}
    (h : ∀ σ : Equiv.Perm (Fin k), sortedExp M k E ∘ σ ≠ a) :
    (detPoly M k E).coeff a = 0 := by
  classical
  rw [basis_coeff_det]
  exact Finset.sum_eq_zero fun σ _ => if_neg (h σ)

private theorem basis_antisym_coeff_of_repeated {M k : ℕ} {f : R M k} (hf : Antisym M k f)
    {a : Fin k → ZMod M} (ha : ¬ Function.Injective a) : f.coeff a = 0 := by
  obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp ha
  have hfix : a ∘ (Equiv.swap i j) = a := by
    funext l
    change a (Equiv.swap i j l) = a l
    by_cases hli : l = i
    · subst l
      simpa only [Equiv.swap_apply_left] using hij.symm
    by_cases hlj : l = j
    · subst l
      simpa only [Equiv.swap_apply_right] using hij
    rw [Equiv.swap_apply_of_ne_of_ne hli hlj]
  have he := hf (Equiv.swap i j) a
  rw [hfix, Equiv.Perm.sign_swap hne] at he
  have : f.coeff a = -(f.coeff a) := by simpa using he
  linear_combination this / 2

theorem expand_antisym {M k : ℕ} [NeZero M] (f : R M k) (hf : Antisym M k f) :
    f = ∑ E ∈ (Finset.range M).powersetCard k, (f.coeff (sortedExp M k E)) • detPoly M k E := by
  classical
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro a
  simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  by_cases ha : Function.Injective a
  · obtain ⟨E, hE, σ, hσ⟩ := basis_orbit_rep ha
    rw [Finset.sum_eq_single E]
    · rw [basis_det_coeff_at_orbit hE σ hσ, mul_comm]
      exact hσ ▸ hf σ (sortedExp M k E)
    · intro F hF hne
      rw [basis_det_coeff_off_orbit, mul_zero]
      intro τ hτ
      apply hne
      calc
        F = basis_exponents (sortedExp M k F ∘ τ) := (basis_exponents_sorted hF τ).symm
        _ = basis_exponents (sortedExp M k E ∘ σ) := congrArg basis_exponents (hτ.trans hσ.symm)
        _ = E := basis_exponents_sorted hE σ
    · exact fun h => (h hE).elim
  · rw [basis_antisym_coeff_of_repeated hf ha]
    symm
    apply Finset.sum_eq_zero
    intro E hE
    rw [basis_det_coeff_off_orbit, mul_zero]
    intro σ hσ
    exact ha (hσ ▸ (basis_sorted_injective hE).comp σ.injective)

end Basis

section Inject

private theorem charF_sum_eq {M k : ℕ} [NeZero M] (a : Fin k → ZMod M) :
    (∑ I : Fin k → ZMod M, charF I a) =
      if a = 0 then (Fintype.card (Fin k → ZMod M) : ℂ) else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  rw [if_neg ha]
  have hsym (I : Fin k → ZMod M) : charF I a = charF a I := by
    simp only [charF, AddChar.coe_mk, mul_comm]
  simp_rw [hsym]
  apply AddChar.sum_eq_zero_iff_ne_zero.mpr
  intro hzero
  apply ha
  funext j
  let I : Fin k → ZMod M := Pi.single j 1
  have heval : charF a I = 1 := by
    rw [hzero]
    simp
  have hdot : (∑ i, a i * I i) = a j := by
    rw [Finset.sum_eq_single j]
    · simp [I]
    · intro i _ hij
      simp [I, Pi.single_eq_of_ne hij]
    · simp
  change ZMod.stdAddChar (∑ i, a i * I i) = 1 at heval
  rw [hdot, ← (ZMod.stdAddChar (N := M)).map_zero_eq_one] at heval
  exact ZMod.injective_stdAddChar heval

private theorem evalF_sum {M k : ℕ} [NeZero M] (I : Fin k → ZMod M) (f : R M k) :
    evalF I f = ∑ a : Fin k → ZMod M, f.coeff a * charF I a := by
  classical
  rw [evalF, AddMonoidAlgebra.lift_apply']
  exact f.coeff.sum_fintype (fun a b => b * charF I a) (fun _ => zero_mul _)

private theorem evalF_coefficient {M k : ℕ} [NeZero M]
    (f : R M k) (a : Fin k → ZMod M) :
    (∑ I : Fin k → ZMod M, evalF I f * charF I (-a)) =
      f.coeff a * (Fintype.card (Fin k → ZMod M) : ℂ) := by
  classical
  simp only [evalF_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg,
    ← Finset.mul_sum, charF_sum_eq, sub_eq_zero, mul_ite, mul_zero]
  simp

theorem evalF_ext {M k : ℕ} [NeZero M] {f g : R M k}
    (h : ∀ I : Fin k → ZMod M, evalF I f = evalF I g) : f = g := by
  apply AddMonoidAlgebra.coeff_injective
  apply Finsupp.ext
  intro a
  have hsum : (∑ I : Fin k → ZMod M, evalF I f * charF I (-a)) =
      ∑ I : Fin k → ZMod M, evalF I g * charF I (-a) := by simp_rw [h]
  rw [evalF_coefficient, evalF_coefficient] at hsum
  exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hsum

end Inject

section Eval

theorem evalF_detPoly {M k : ℕ} [NeZero M] (I : Fin k → ZMod M) (E : Finset ℕ) :
    evalF I (detPoly M k E) = ((matrixF M).submatrix I (sortedExp M k E)).det := by
  classical
  rw [← Matrix.det_transpose ((matrixF M).submatrix I (sortedExp M k E)),
    Matrix.det_apply', detPoly, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_smul]
  simp only [evalF, AddMonoidAlgebra.lift_single, AddChar.toMonoidHom_apply,
    smul_eq_mul, one_mul, Matrix.transpose_apply, Matrix.submatrix_apply]
  change _ * ZMod.stdAddChar (∑ i, I i * sortedExp M k E (σ i)) =
    _ * ∏ i, ZMod.stdAddChar (I i * sortedExp M k E (σ i))
  congr 1
  let z : Fin k → ZMod M := fun i => I i * sortedExp M k E (σ i)
  change ZMod.stdAddChar (∑ i, z i) = ∏ i, ZMod.stdAddChar (z i)
  generalize (Finset.univ : Finset (Fin k)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, AddChar.map_add_eq_mul, Finset.prod_insert ha, ih]

theorem antisym_triple {M k : ℕ} [NeZero M] {f g h : R M k}
    (hf : Antisym M k f) (hg : Antisym M k g) (hh : Antisym M k h) :
    Antisym M k (f * g * h) := by
  intro σ a
  let e : (Fin k → ZMod M) ≃+ (Fin k → ZMod M) :=
    { toFun := fun x => x ∘ σ.symm
      invFun := fun x => x ∘ σ
      left_inv := by intro x; funext i; simp
      right_inv := by intro x; funext i; simp
      map_add' := fun _ _ => rfl }
  let rename := AddMonoidAlgebra.mapDomainRingEquiv ℂ e
  have coeff_rename (p : R M k) (x : Fin k → ZMod M) :
      (rename p).coeff x = p.coeff (x ∘ σ) := by
    rw [AddMonoidAlgebra.coeff_mapDomainRingEquiv, Finsupp.equivMapDomain_apply]
    rfl
  have rename_of_antisym (p : R M k) (hp : Antisym M k p) :
      rename p = ((Equiv.Perm.sign σ : ℤ) : ℂ) • p := by
    ext x
    rw [coeff_rename, hp σ x, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
  rw [← coeff_rename (f * g * h) a, map_mul, map_mul,
    rename_of_antisym f hf, rename_of_antisym g hg, rename_of_antisym h hh]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;> simp [hsign]

end Eval

section Enum

private theorem sortedExp_val {M k : ℕ} {E : Finset ℕ}
    (hsub : E ⊆ Finset.range M) (hcard : E.card = k) (i : Fin k) :
    (sortedExp M k E i).val = E.orderEmbOfFin hcard i := by
  have hlt : E.orderEmbOfFin hcard i < M :=
    Finset.mem_range.mp (hsub (E.orderEmbOfFin_mem hcard i))
  have hi : (i : ℕ) < (E.sort (· ≤ ·)).length := by
    simp [hcard]
  have hget : (E.sort (· ≤ ·)).getD i.val 0 = E.orderEmbOfFin hcard i := by
    calc
      _ = (E.sort (· ≤ ·))[i.val]'hi := List.getD_eq_getElem _ _ hi
      _ = _ := (Finset.orderEmbOfFin_apply E hcard i).symm
  exact (congrArg (fun a : ℕ => (a : ZMod M).val) hget).trans (ZMod.val_natCast_of_lt hlt)

/-- Enumerate the roots by the increasing exponents in `E`, then those in its complement. -/
noncomputable def enumCols {M N : ℕ} [NeZero M] {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard N) : (Fin N ⊕ Fin (M - N)) ≃ ZMod M := by
  have hsub := (Finset.mem_powersetCard.mp hE).1
  have hcard := (Finset.mem_powersetCard.mp hE).2
  have hcsub : Finset.range M \ E ⊆ Finset.range M := Finset.sdiff_subset
  have hccard : (Finset.range M \ E).card = M - N := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range, hcard]
  let f := Sum.elim (sortedExp M N E) (sortedExp M (M - N) (Finset.range M \ E))
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨?_, ?_⟩)
  · rintro (i | i) (j | j) h
    all_goals have hval := congrArg ZMod.val h
    · change (sortedExp M N E i).val = (sortedExp M N E j).val at hval
      rw [sortedExp_val hsub hcard, sortedExp_val hsub hcard] at hval
      exact congrArg Sum.inl ((E.orderEmbOfFin hcard).injective hval)
    · change (sortedExp M N E i).val = (sortedExp M (M - N) (Finset.range M \ E) j).val at hval
      rw [sortedExp_val hsub hcard, sortedExp_val hcsub hccard] at hval
      exfalso
      exact (Finset.mem_sdiff.mp ((Finset.range M \ E).orderEmbOfFin_mem hccard j)).2
        (hval ▸ E.orderEmbOfFin_mem hcard i)
    · change (sortedExp M (M - N) (Finset.range M \ E) i).val = (sortedExp M N E j).val at hval
      rw [sortedExp_val hcsub hccard, sortedExp_val hsub hcard] at hval
      exfalso
      exact (Finset.mem_sdiff.mp ((Finset.range M \ E).orderEmbOfFin_mem hccard i)).2
        (hval.symm ▸ E.orderEmbOfFin_mem hcard j)
    · change (sortedExp M (M - N) (Finset.range M \ E) i).val =
        (sortedExp M (M - N) (Finset.range M \ E) j).val at hval
      rw [sortedExp_val hcsub hccard, sortedExp_val hcsub hccard] at hval
      exact congrArg Sum.inr (((Finset.range M \ E).orderEmbOfFin hccard).injective hval)
  · have hNM : N ≤ M := by simpa [hcard] using Finset.card_le_card hsub
    simpa [Fintype.card_sum, ZMod.card] using Nat.add_sub_of_le hNM

@[simp] theorem enumCols_inl {M N : ℕ} [NeZero M] {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard N) (i : Fin N) :
    enumCols hE (.inl i) = sortedExp M N E i := rfl

@[simp] theorem enumCols_inr {M N : ℕ} [NeZero M] {E : Finset ℕ}
    (hE : E ∈ (Finset.range M).powersetCard N) (i : Fin (M - N)) :
    enumCols hE (.inr i) = sortedExp M (M - N) (Finset.range M \ E) i := rfl

/-- Extend an injective tuple to an enumeration with that tuple on the right. -/
theorem extend_right {M N : ℕ} [NeZero M] (hNM : N ≤ M) (I : Fin (M - N) → ZMod M)
    (hi : Function.Injective I) : ∃ r : (Fin N ⊕ Fin (M - N)) ≃ ZMod M,
      ∀ i, r (.inr i) = I i := by
  classical
  let e := Equiv.ofInjective I hi
  have hcard : Fintype.card (Set.range I) = M - N := by
    rw [← Fintype.card_congr e, Fintype.card_fin]
  have hcompl : Fintype.card (↥((Set.range I)ᶜ) : Type) = N := by
    rw [Fintype.card_compl_set, ZMod.card, hcard]
    omega
  let left := (Fintype.equivFinOfCardEq hcompl).symm
  refine ⟨(Equiv.sumComm _ _).trans ((Equiv.sumCongr e left).trans (Equiv.Set.sumCompl _)), ?_⟩
  intro i
  rfl

end Enum

section Block

open Matrix

theorem block_compl_det {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G H : Matrix (α ⊕ β) (α ⊕ β) ℂ) (hGH : G * H = 1) :
    (G.submatrix Sum.inr Sum.inr).det = G.det * (H.submatrix Sum.inl Sum.inl).det := by
  have hBlocks := hGH
  rw [← fromBlocks_toBlocks G, ← fromBlocks_toBlocks H, fromBlocks_multiply,
    ← fromBlocks_one, fromBlocks_inj] at hBlocks
  let K := fromBlocks H.toBlocks₁₁ (0 : Matrix α β ℂ) H.toBlocks₂₁ (1 : Matrix β β ℂ)
  have hK : G * K = fromBlocks (1 : Matrix α α ℂ) G.toBlocks₁₂ 0 G.toBlocks₂₂ := by
    rw [← fromBlocks_toBlocks G]
    simp [K, fromBlocks_multiply, hBlocks.1, hBlocks.2.2.1]
  have hDet := congrArg Matrix.det hK
  change (G * K).det = (fromBlocks (1 : Matrix α α ℂ) G.toBlocks₁₂ 0 G.toBlocks₂₂).det at hDet
  change G.toBlocks₂₂.det = G.det * H.toBlocks₁₁.det
  simpa [K, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂] using hDet.symm

end Block

section Fourier

noncomputable def matrixH (M : ℕ) [NeZero M] : Matrix (ZMod M) (ZMod M) ℂ :=
  fun i j => (M : ℂ)⁻¹ * matrixF M (-i) j

theorem fourier_inverse (M : ℕ) [NeZero M] : matrixF M * matrixH M = 1 := by
  ext i j
  have hsum : (∑ k : ZMod M, ZMod.stdAddChar (k * (i - j))) =
      if i - j = 0 then (M : ℂ) else 0 := by
    simpa only [ZMod.card, Nat.cast_ite, Nat.cast_zero] using
      AddChar.sum_mulShift (i - j) (ZMod.isPrimitive_stdAddChar M)
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  calc
    (matrixF M * matrixH M) i j =
        (M : ℂ)⁻¹ * ∑ k : ZMod M, ZMod.stdAddChar (k * (i - j)) := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      change ZMod.stdAddChar (i * k) * ((M : ℂ)⁻¹ * ZMod.stdAddChar ((-k) * j)) = _
      rw [← mul_assoc, mul_comm (ZMod.stdAddChar (i * k)) ((M : ℂ)⁻¹), mul_assoc,
        ← AddChar.map_add_eq_mul]
      congr 2
      ring
    _ = (1 : Matrix (ZMod M) (ZMod M) ℂ) i j := by
      rw [hsum, Matrix.one_apply]
      by_cases h : i = j <;> simp [sub_eq_zero, h, hM]

theorem reindex_fourier_inverse {M : ℕ} [NeZero M] {D : Type*} [Fintype D] [DecidableEq D]
    (c r : D ≃ ZMod M) : (matrixF M).submatrix c r * (matrixH M).submatrix r c = 1 := by
  rw [Matrix.submatrix_mul_equiv, fourier_inverse, Matrix.submatrix_one_equiv]

theorem reindex_fourier_det_ne_zero {M : ℕ} [NeZero M] {D : Type*}
    [Fintype D] [DecidableEq D] (c r : D ≃ ZMod M) : ((matrixF M).submatrix c r).det ≠ 0 := by
  have h := congrArg Matrix.det (reindex_fourier_inverse c r)
  rw [Matrix.det_mul, Matrix.det_one] at h
  intro hzero
  rw [hzero, zero_mul] at h
  exact zero_ne_one h

end Fourier

section Transfer

private noncomputable def referenceOrder {M N : ℕ} [NeZero M] (hn : N ≤ M) :
    (Fin N ⊕ Fin (M - N)) ≃ ZMod M :=
  Fintype.equivOfCardEq (by simp [Fintype.card_sum, ZMod.card]; omega)

/-- A choice of reference ordering absorbs the fixed Fourier determinant and the column signs. -/
noncomputable def scaleF {M N : ℕ} [NeZero M] (hn : N ≤ M) (E : Finset ℕ) : ℂ :=
  if hE : E ∈ (Finset.range M).powersetCard N then
    (M : ℂ) ^ N / ((matrixF M).submatrix (enumCols hE) (referenceOrder hn)).det
  else 1

theorem scaleF_ne_zero {M N : ℕ} [NeZero M] (hn : N ≤ M) (E : Finset ℕ) :
    scaleF hn E ≠ 0 := by
  classical
  unfold scaleF
  split
  · exact div_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (NeZero.ne M)))
      (reindex_fourier_det_ne_zero _ _)
  · exact one_ne_zero

private theorem reindex_right_sign {M : ℕ} [NeZero M] {D : Type*} [Fintype D]
    [DecidableEq D] (c r b : D ≃ ZMod M) :
    ((matrixF M).submatrix c r).det =
      ((Equiv.Perm.sign (r.trans b.symm) : ℤ) : ℂ) * ((matrixF M).submatrix c b).det := by
  have hm : (matrixF M).submatrix c r =
      ((matrixF M).submatrix c b).submatrix id (r.trans b.symm) := by
    ext i j
    simp [Matrix.submatrix_apply]
  rw [hm, Matrix.det_permute']

/-- At a tuple of distinct roots all complementary Fourier minors use one common row sign. -/
theorem transfer_minors {M N : ℕ} [NeZero M] (hn : N ≤ M) (I : Fin (M-N) → ZMod M)
    (hi : Function.Injective I) : ∃ (J : Fin N → ZMod M) (u : ℂ), u ^ 2 = 1 ∧
      ∀ E ∈ (Finset.range M).powersetCard N,
        scaleF hn E * ((matrixF M).submatrix I (sortedExp M (M-N) (Finset.range M \ E))).det =
          u * ((matrixF M).submatrix J (sortedExp M N E)).det := by
  classical
  obtain ⟨r, hr⟩ := extend_right hn I hi
  let b := referenceOrder hn
  let J : Fin N → ZMod M := fun i => -r (Sum.inl i)
  let u : ℂ := (Equiv.Perm.sign (r.trans b.symm) : ℤ)
  refine ⟨J, u, ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign (r.trans b.symm)) with hp | hp <;>
      simp [u, hp]
  intro E hE
  let c := enumCols hE
  let G := (matrixF M).submatrix c r
  let H := (matrixH M).submatrix r c
  let input := (matrixF M).submatrix J (sortedExp M N E)
  let output := (matrixF M).submatrix I (sortedExp M (M-N) (Finset.range M \ E))
  have hbottom : G.submatrix Sum.inr Sum.inr = output.transpose := by
    ext i j
    change matrixF M (enumCols hE (Sum.inr i)) (r (Sum.inr j)) =
      matrixF M (I j) (sortedExp M (M-N) (Finset.range M \ E) i)
    rw [enumCols_inr, hr]
    simp [matrixF, mul_comm]
  have htop : H.submatrix Sum.inl Sum.inl = (M : ℂ)⁻¹ • input := by
    ext i j
    change (M : ℂ)⁻¹ * matrixF M (-r (Sum.inl i)) (enumCols hE (Sum.inl j)) =
      (M : ℂ)⁻¹ * matrixF M (-r (Sum.inl i)) (sortedExp M N E j)
    rw [enumCols_inl]
  have hminor := block_compl_det G H (reindex_fourier_inverse c r)
  rw [hbottom, Matrix.det_transpose, htop, Matrix.det_smul, Fintype.card_fin] at hminor
  have hdet : G.det = u * ((matrixF M).submatrix c b).det := reindex_right_sign c r b
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hnz := reindex_fourier_det_ne_zero c b
  change scaleF hn E * output.det = u * input.det
  rw [hminor, hdet, scaleF, dif_pos hE]
  change (M : ℂ) ^ N / ((matrixF M).submatrix c b).det *
    (u * ((matrixF M).submatrix c b).det * ((M : ℂ)⁻¹ ^ N * input.det)) = _
  rw [inv_pow]
  field_simp

end Transfer

section Final

private theorem eval_expansion {M k : ℕ} [NeZero M] (J : Fin k → ZMod M)
    (f : R M k) (hf : Antisym M k f) :
    evalF J f = ∑ E ∈ (Finset.range M).powersetCard k,
      f.coeff (sortedExp M k E) * ((matrixF M).submatrix J (sortedExp M k E)).det := by
  classical
  have he := congrArg (fun g => evalF J g) (expand_antisym f hf)
  simpa only [map_sum, map_smul, smul_eq_mul, evalF_detPoly] using he

private theorem eval_phi {M N : ℕ} [NeZero M] (hn : N ≤ M) (I : Fin (M-N) → ZMod M)
    (f : R M N) : evalF I (phi M N (scaleF hn) f) =
    ∑ E ∈ (Finset.range M).powersetCard N, f.coeff (sortedExp M N E) *
      (scaleF hn E * ((matrixF M).submatrix I (sortedExp M (M-N) (Finset.range M \ E))).det) := by
  classical
  simp only [phi, map_sum, map_smul, smul_eq_mul, evalF_detPoly]
  apply Finset.sum_congr rfl
  intro E _
  ring

private theorem signed_evaluation {M N : ℕ} [NeZero M] (hn : N ≤ M)
    (I : Fin (M-N) → ZMod M) (hi : Function.Injective I) :
    ∃ (J : Fin N → ZMod M) (u : ℂ), u ^ 2 = 1 ∧
      ∀ f : R M N, Antisym M N f → evalF I (phi M N (scaleF hn) f) = u * evalF J f := by
  obtain ⟨J, u, hu, hm⟩ := transfer_minors hn I hi
  refine ⟨J, u, hu, ?_⟩
  intro f hf
  rw [eval_phi, eval_expansion J f hf, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro E hE
  rw [hm E hE]
  ring

private theorem zero_on_repeat {M N : ℕ} [NeZero M] (hn : N ≤ M)
    (I : Fin (M-N) → ZMod M) (hi : ¬ Function.Injective I) (f : R M N) :
    evalF I (phi M N (scaleF hn) f) = 0 := by
  classical
  obtain ⟨i, j, heq, hne⟩ : ∃ i j, I i = I j ∧ i ≠ j := by
    simpa only [Function.Injective, not_forall, exists_prop] using hi
  rw [eval_phi]
  apply Finset.sum_eq_zero
  intro E _
  have hd : ((matrixF M).submatrix I (sortedExp M (M-N) (Finset.range M \ E))).det = 0 :=
    Matrix.det_zero_of_row_eq hne (by funext k; simp [Matrix.submatrix_apply, heq])
  simp [hd]

end Final

end OMA.Ribault

open OMA.Ribault OMA.S_mo_55007 in
theorem OMA.solution : type_of% @OMA.S_mo_55007.main := by
  classical
  intro M N _ hNM
  let : NeZero M := ⟨by omega⟩
  refine ⟨scaleF hNM.le, scaleF_ne_zero hNM.le, ?_⟩
  intro f g h hf hg hh
  apply evalF_ext
  intro I
  rw [map_mul, map_mul]
  by_cases hi : Function.Injective I
  · obtain ⟨J, u, hu, htr⟩ := signed_evaluation hNM.le I hi
    rw [htr _ (antisym_triple hf hg hh), htr f hf, htr g hg, htr h hh, map_mul, map_mul]
    linear_combination -(u * evalF J f * evalF J g * evalF J h) * hu
  · simp only [zero_on_repeat hNM.le I hi, zero_mul]
