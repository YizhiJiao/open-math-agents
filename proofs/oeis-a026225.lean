import OMAStatements.S_oeis_a026225
import Mathlib

/-!
# OEIS A026225 / A026179: the records of Kimberling's left-right filling sequence A026177

Problem: apart from the initial 1, the record positions of A026177 are exactly the positive
integers that are NOT of the form `3 ^ i * (3 * k + 1)`.

Proof idea (elementary).  Write `A` for the set of numbers `3 ^ i * (3 * k + 1)`.

1. Membership in `A` is governed by residues mod 3:
   `p % 3 = 1` implies `p ∈ A`; `p % 3 = 2` implies `p ∉ A`; and `3 * m ∈ A ↔ m ∈ A`.

2. Every value written by the filling rule is the step number at which it is written.  Define the
   writing time of position `p` by
     `tm p = (2 * p + 1) / 3`  if `p % 3 = 1`,
     `tm p = 2 * p / 3`        if `p % 3 = 0` and `p ∈ A`,
     `tm p = 2 * p`            if `p ∉ A`.
   By induction on the number `N ≥ 1` of processed steps,
     `stage N p = if tm p ≤ N then tm p else 0`.
   Indeed step `n = N + 1` writes at exactly one position `q` with `tm q = n`, and no other
   position has writing time `n`:
   * `n = 2 * m + 1` writes at `3 * m + 1`;
   * `n = 2 * m` writes at `3 * m` when `m ∈ A` (position `m` is already filled) and at `m` when
     `m ∉ A` (position `m` is still empty).

3. Hence `a k = tm k` for `k ≥ 1`.  If `m ∉ A` then `a m = 2 * m` exceeds every earlier
   `a j ≤ 2 * j`, so `m` is a record.  If `m ∈ A` and `m ≠ 1`, then `a m ≤ (2 * m + 1) / 3`, while
   the earlier index `j = m - 2` (when `m % 3 = 1`) or `j = m - 1` (when `m % 3 = 0`) satisfies
   `j % 3 = 2`, so `a j = 2 * j ≥ a m`; thus `m` is not a record.
-/

namespace OMA.P26225

open OMA.S_oeis_a026225

/-- Numbers congruent to 1 mod 3 are of the form `3 ^ i * (3 * k + 1)` (take `i = 0`). -/
theorem inA_of_mod1 (p : ℕ) (h : p % 3 = 1) : InA026225 p :=
  ⟨0, p / 3, by rw [pow_zero, one_mul]; omega⟩

/-- Numbers congruent to 2 mod 3 are never of the form `3 ^ i * (3 * k + 1)`. -/
theorem not_inA_of_mod2 (p : ℕ) (h : p % 3 = 2) : ¬ InA026225 p := by
  rintro ⟨i, k, rfl⟩
  cases i with
  | zero =>
    rw [pow_zero, one_mul] at h
    omega
  | succ i =>
    have h3 : 3 ∣ 3 ^ (i + 1) * (3 * k + 1) :=
      Dvd.dvd.mul_right (dvd_pow_self 3 (Nat.succ_ne_zero i)) _
    obtain ⟨c, hc⟩ := h3
    rw [hc] at h
    omega

/-- Multiplying by 3 preserves and reflects membership. -/
theorem inA_three_mul (m : ℕ) : InA026225 (3 * m) ↔ InA026225 m := by
  constructor
  · rintro ⟨i, k, h⟩
    cases i with
    | zero =>
      rw [pow_zero, one_mul] at h
      omega
    | succ i =>
      refine ⟨i, k, ?_⟩
      have h' : 3 * m = 3 * (3 ^ i * (3 * k + 1)) := by rw [h]; ring
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) h'
  · rintro ⟨i, k, rfl⟩
    exact ⟨i + 1, k, by ring⟩

open Classical in
/-- The step at which position `p` is written; it is also the value written there. -/
noncomputable def tm (p : ℕ) : ℕ :=
  if InA026225 p then (if p % 3 = 1 then (2 * p + 1) / 3 else 2 * p / 3) else 2 * p

/-- The three cases in the definition of `tm`. -/
theorem tm_cases (p : ℕ) :
    (p % 3 = 1 ∧ tm p = (2 * p + 1) / 3) ∨
    (p % 3 = 0 ∧ InA026225 p ∧ tm p = 2 * p / 3) ∨
    (¬ InA026225 p ∧ p % 3 ≠ 1 ∧ tm p = 2 * p) := by
  by_cases h1 : p % 3 = 1
  · left
    refine ⟨h1, ?_⟩
    unfold tm
    rw [if_pos (inA_of_mod1 p h1), if_pos h1]
  · by_cases hA : InA026225 p
    · right; left
      have h2 : p % 3 ≠ 2 := fun h => not_inA_of_mod2 p h hA
      refine ⟨by omega, hA, ?_⟩
      unfold tm
      rw [if_pos hA, if_neg h1]
    · right; right
      refine ⟨hA, h1, ?_⟩
      unfold tm
      rw [if_neg hA]

theorem tm_le (p : ℕ) : tm p ≤ 2 * p := by
  rcases tm_cases p with ⟨_, hT⟩ | ⟨_, _, hT⟩ | ⟨_, _, hT⟩ <;> omega

theorem tm_of_mod2 (p : ℕ) (h : p % 3 = 2) : tm p = 2 * p := by
  rcases tm_cases p with ⟨h1, _⟩ | ⟨h0, _, _⟩ | ⟨_, _, hT⟩ <;> omega

theorem tm_of_not_inA (p : ℕ) (hA : ¬ InA026225 p) : tm p = 2 * p := by
  rcases tm_cases p with ⟨h1, _⟩ | ⟨_, hA', _⟩ | ⟨_, _, hT⟩
  · exact absurd (inA_of_mod1 p h1) hA
  · exact absurd hA' hA
  · exact hT

/-- After step 1 only position 1 is filled. -/
theorem stage_one (p : ℕ) : stage 1 p = if p = 1 then 1 else 0 := by
  simp [stage]

/-- One step of the filling rule preserves the description of the stage by writing times. -/
theorem stage_succ_eq (N : ℕ) (hN : 1 ≤ N)
    (ih : ∀ p, stage N p = if tm p ≤ N then tm p else 0) (p : ℕ) :
    stage (N + 1) p = if tm p ≤ N + 1 then tm p else 0 := by
  have hst : stage (N + 1) = step (stage N) (N + 1) := by
    simp only [stage]
    exact if_neg (by omega)
  rw [hst]
  unfold step
  rcases Nat.mod_two_eq_zero_or_one (N + 1) with h2 | h2
  · -- even step `N + 1 = 2 * m`
    obtain ⟨m, hm⟩ : ∃ m, N + 1 = 2 * m := ⟨(N + 1) / 2, by omega⟩
    have hdiv : (N + 1) / 2 = m := by omega
    have hL : N + 1 - m = m := by omega
    have hR : N + 1 + m = 3 * m := by omega
    rw [hdiv, hL, hR]
    by_cases hAm : InA026225 m
    · -- position `m` is already filled, so the step writes at `3 * m`
      have hcond : stage N m ≠ 0 := by
        rw [ih m]
        rcases tm_cases m with ⟨h1, hT⟩ | ⟨h0, hA, hT⟩ | ⟨hA, h1, hT⟩
        · rw [hT]; split_ifs <;> omega
        · rw [hT]; split_ifs <;> omega
        · exact absurd hAm hA
      rw [if_pos (Or.inr hcond), Function.update_apply, ih p]
      have hA3 : InA026225 (3 * m) := (inA_three_mul m).mpr hAm
      rcases tm_cases p with ⟨h1, hT⟩ | ⟨h0, hA, hT⟩ | ⟨hA, h1, hT⟩
      · rw [hT]; split_ifs <;> omega
      · rw [hT]; split_ifs <;> omega
      · have hp3 : p ≠ 3 * m := fun h => hA (by rw [h]; exact hA3)
        have hpm : p ≠ m := fun h => hA (by rw [h]; exact hAm)
        rw [hT]; split_ifs <;> omega
    · -- position `m` is still empty, so the step writes at `m`
      have hm1 : m % 3 ≠ 1 := fun h => hAm (inA_of_mod1 m h)
      have hcond : stage N m = 0 := by
        rw [ih m, tm_of_not_inA m hAm]
        exact if_neg (by omega)
      have hc : ¬ ((N + 1) % 2 = 1 ∨ stage N m ≠ 0) := by
        rintro (h | h)
        · omega
        · exact h hcond
      rw [if_neg hc, Function.update_apply, ih p]
      rcases tm_cases p with ⟨h1, hT⟩ | ⟨h0, hA, hT⟩ | ⟨hA, h1, hT⟩
      · rw [hT]; split_ifs <;> omega
      · have hpm : p ≠ m := fun h => hAm (by rw [← h]; exact hA)
        have hp3 : p ≠ 3 * m := fun h => hAm ((inA_three_mul m).mp (by rw [← h]; exact hA))
        rw [hT]; split_ifs <;> omega
      · rw [hT]; split_ifs <;> omega
  · -- odd step `N + 1 = 2 * m + 1` writes at `N + 1 + (N + 1) / 2 = 3 * m + 1`
    rw [if_pos (Or.inl h2), Function.update_apply, ih p]
    rcases tm_cases p with ⟨h1, hT⟩ | ⟨h0, hA, hT⟩ | ⟨hA, h1, hT⟩ <;>
      rw [hT] <;> split_ifs <;> omega

/-- The stage after `N ≥ 1` steps: position `p` holds `tm p` once `tm p ≤ N`, and 0 before. -/
theorem stage_eq (N : ℕ) (hN : 1 ≤ N) :
    ∀ p, stage N p = if tm p ≤ N then tm p else 0 := by
  induction N, hN using Nat.le_induction with
  | base =>
    intro p
    rw [stage_one]
    rcases tm_cases p with ⟨h1, hT⟩ | ⟨h0, hA, hT⟩ | ⟨hA, h1, hT⟩ <;>
      rw [hT] <;> split_ifs <;> omega
  | succ N hN ih =>
    intro p
    exact stage_succ_eq N hN ih p

/-- Closed form of A026177. -/
theorem a_eq_tm (k : ℕ) (hk : 1 ≤ k) : a k = tm k := by
  unfold a
  rw [stage_eq (2 * k) (by omega) k, if_pos (tm_le k)]

end OMA.P26225

open OMA.S_oeis_a026225 OMA.P26225

theorem OMA.solution : type_of% @OMA.S_oeis_a026225.main := by
  intro m hm
  unfold OMA.S_oeis_a026225.IsRecord
  constructor
  · rintro ⟨_, hrec⟩
    by_contra hcon
    push_neg at hcon
    obtain ⟨hm1, hA⟩ := hcon
    rcases tm_cases m with ⟨h1, hT⟩ | ⟨h0, _, hT⟩ | ⟨hA', _, _⟩
    · have hj := hrec (m - 2) (by omega) (by omega)
      rw [a_eq_tm (m - 2) (by omega), a_eq_tm m hm, tm_of_mod2 (m - 2) (by omega), hT] at hj
      omega
    · have hj := hrec (m - 1) (by omega) (by omega)
      rw [a_eq_tm (m - 1) (by omega), a_eq_tm m hm, tm_of_mod2 (m - 1) (by omega), hT] at hj
      omega
    · exact hA' hA
  · rintro (rfl | hA)
    · exact ⟨le_refl 1, fun j hj hjlt => by omega⟩
    · refine ⟨hm, fun j hj hjlt => ?_⟩
      rw [a_eq_tm j hj, a_eq_tm m hm, tm_of_not_inA m hA]
      have := tm_le j
      omega
