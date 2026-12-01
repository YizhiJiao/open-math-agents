import OMAStatements.S_oeis_a394227

/-! Split the decimal digit-product problem into a weighted 2-adic sieve and
a cancellation estimate for the nonzero additive characters at powers of three.
The window indexed by k contains exactly the lengths k + 1 through 2k. -/

namespace OMA.R_oeis_a394227_R1

open scoped BigOperators

private theorem digit_product (l : List ℕ)
    (h : ∀ d ∈ l, d = 2 ∨ d = 3 ∨ d = 6) :
    l.prod = 2 ^ l.countP (fun d => d != 3) * 3 ^ l.countP (fun d => d != 2) := by
  induction l with
  | nil => simp
  | cons d l ih =>
    have hl : ∀ a ∈ l, a = 2 ∨ a = 3 ∨ a = 6 :=
      fun a ha => h a (List.mem_cons_of_mem _ ha)
    have hd := h d (List.mem_cons_self ..)
    rcases hd with rfl | rfl | rfl <;>
      simp [ih hl, pow_succ] <;> ring

/-- Character orthogonality gives the exact correction to the weight for
each candidate, including the case with no factors of three. -/
private theorem three_modes (n b : ℕ) :
    (∑ t ∈ (Finset.univ : Finset (ZMod (3 ^ b))).erase 0,
      ZMod.stdAddChar (t * (n : ZMod (3 ^ b)))).re =
        (if (3 : ℕ) ^ b ∣ n then ((3 ^ b : ℕ) : ℝ) else 0) - 1 := by
  let f (t : ZMod (3 ^ b)) : ℂ := ZMod.stdAddChar (t * (n : ZMod (3 ^ b)))
  have split := Finset.sum_erase_add (s := (Finset.univ : Finset (ZMod (3 ^ b))))
    f (Finset.mem_univ (0 : ZMod (3 ^ b)))
  have identity := split.trans
    (AddChar.sum_mulShift (n : ZMod (3 ^ b)) (ZMod.isPrimitive_stdAddChar (3 ^ b)))
  have fzero : f 0 = 1 := by simp [f]
  simp only [fzero, ZMod.natCast_eq_zero_iff, ZMod.card] at identity
  by_cases h : (3 : ℕ) ^ b ∣ n
  · rw [if_pos h] at identity ⊢
    apply eq_sub_of_add_eq
    simpa only [f, Complex.add_re, Complex.one_re, Complex.natCast_re] using
      congrArg Complex.re identity
  · rw [if_neg h] at identity ⊢
    apply eq_sub_of_add_eq
    simpa only [f, Complex.add_re, Complex.one_re, Nat.cast_zero, Complex.zero_re] using
      congrArg Complex.re identity

/-- The 2-adic sieve retains positive weighted mass per length in arbitrarily
large windows. A word with b digits equal to three or six receives weight 3⁻ᵇ. -/
def H1 : Prop :=
  let q (n : ℕ) : ℕ := 3 ^ (Nat.digits 10 n).countP (fun d => d != 2)
  let S (k : ℕ) : Finset ℕ := (Finset.Ico (10 ^ k) (10 ^ (2 * k))).filter fun n : ℕ =>
    (∀ d ∈ Nat.digits 10 n, d = 2 ∨ d = 3 ∨ d = 6) ∧
      2 ^ (Nat.digits 10 n).countP (fun d => d != 3) ∣ n
  ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∃ k ≥ K,
    c * k ≤ ∑ n ∈ S k, 1 / (q n : ℝ)

/-- The negative contribution from the normalized nonzero 3-adic Fourier modes
on the sifted words is sublinear across the same windows. -/
def H2 : Prop :=
  let q (n : ℕ) : ℕ := 3 ^ (Nat.digits 10 n).countP (fun d => d != 2)
  let S (k : ℕ) : Finset ℕ := (Finset.Ico (10 ^ k) (10 ^ (2 * k))).filter fun n : ℕ =>
    (∀ d ∈ Nat.digits 10 n, d = 2 ∨ d = 3 ∨ d = 6) ∧
      2 ^ (Nat.digits 10 n).countP (fun d => d != 3) ∣ n
  let F (n : ℕ) : ℝ := (∑ t ∈ (Finset.univ : Finset (ZMod (q n))).erase 0,
    ZMod.stdAddChar (t * (n : ZMod (q n)))).re / (q n : ℝ)
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, -(ε * k) ≤ ∑ n ∈ S k, F n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a394227.main := by
  let q (n : ℕ) : ℕ := 3 ^ (Nat.digits 10 n).countP (fun d => d != 2)
  let S (k : ℕ) : Finset ℕ := (Finset.Ico (10 ^ k) (10 ^ (2 * k))).filter fun n : ℕ =>
    (∀ d ∈ Nat.digits 10 n, d = 2 ∨ d = 3 ∨ d = 6) ∧
      2 ^ (Nat.digits 10 n).countP (fun d => d != 3) ∣ n
  let F (n : ℕ) : ℝ := (∑ t ∈ (Finset.univ : Finset (ZMod (q n))).erase 0,
    ZMod.stdAddChar (t * (n : ZMod (q n)))).re / (q n : ℝ)
  intro mass cancellation
  unfold H1 at mass
  unfold H2 at cancellation
  change ∃ c : ℝ, 0 < c ∧ ∀ K : ℕ, ∃ k ≥ K, c * k ≤ ∑ n ∈ S k, 1 / (q n : ℝ) at mass
  change ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k ≥ K, -(ε * k) ≤ ∑ n ∈ S k, F n at cancellation
  classical
  obtain ⟨c, hc, lower⟩ := mass
  obtain ⟨K, upper⟩ := cancellation (c / 2) (by positivity)
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨k, hk, hmass⟩ := lower (max K (N + 1))
  have hK : K ≤ k := (le_max_left _ _).trans hk
  have hN : N < k := lt_of_lt_of_le (Nat.lt_succ_self N) ((le_max_right _ _).trans hk)
  have hpos : 0 < (k : ℝ) := by exact_mod_cast (Nat.zero_le N).trans_lt hN
  by_contra! none
  have each (n : ℕ) (hn : n ∈ S k) : F n = -(1 / (q n : ℝ)) := by
    obtain ⟨range, digits, htwo⟩ := Finset.mem_filter.mp hn
    have hlarge : N < n := hN.trans_le ((Nat.lt_pow_self (by decide : 1 < 10)).le.trans
      (Finset.mem_Ico.mp range).1)
    have hthree : ¬ q n ∣ n := by
      intro hdiv
      have hcop : (2 ^ (Nat.digits 10 n).countP (fun d => d != 3)).Coprime (q n) :=
        (by decide : Nat.Coprime 2 3).pow_left _ |>.pow_right _
      have hterm : OMA.S_oeis_a394227.T n :=
        ⟨(Nat.zero_le N).trans_lt hlarge, digits, by
          rw [digit_product _ digits]
          exact hcop.mul_dvd_of_dvd_of_dvd htwo hdiv⟩
      exact (not_lt_of_ge (none n hterm)) hlarge
    dsimp only [F]
    rw [three_modes, if_neg hthree, zero_sub, neg_div]
  have heq : (∑ n ∈ S k, F n) = -(∑ n ∈ S k, 1 / (q n : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl each
  have hu := upper k hK
  rw [heq] at hu
  nlinarith [mul_pos hc hpos]

end OMA.R_oeis_a394227_R1
