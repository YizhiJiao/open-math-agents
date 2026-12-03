import OMAStatements.S_oeis_a401383

-- Reduction of OEIS A401383. Credit: @YizhiJiao.
namespace OMA.R_oeis_a401383_R2

open Function OMA.S_oeis_a401383

/-- Simultaneous prime values for the prefix polynomials in an admissible
residue class. Only one sufficiently large seed in each such class is needed. -/
def H1 : Prop :=
  let f : ℕ → ℕ := fun t => t * (t + 1)
  ∀ k q b : ℕ, q.Prime →
    (∀ j < k, ¬ q ∣ 3 * f^[j + 1] b + 1) →
    ∃ t : ℕ, q < t ∧ t ≡ b [MOD q] ∧
      ∀ j < k, (3 * f^[j + 1] t + 1).Prime

/-- A prime can first divide a candidate at a prescribed stage. This is a
finite modular problem and does not require any candidate to be prime. -/
def H2 : Prop :=
  let f : ℕ → ℕ := fun t => t * (t + 1)
  ∀ k : ℕ, ∃ q b : ℕ, q.Prime ∧ q ∣ 3 * f^[k + 1] b + 1 ∧
    ∀ j < k, ¬ q ∣ 3 * f^[j + 1] b + 1

/-- After a candidate vanishes modulo q, the subsequent candidates satisfy the same congruences as the rational orbit starting at zero, after clearing denominators. -/
lemma orbit_numerators (f : ℕ → ℕ) (hf : ∀ x, f x = x * (x+1)) (d : ℕ) :
    ∃ a D : ℕ, 0 < D ∧ (0 < d → 0 < a) ∧
      ∀ q x : ℕ, q ∣ 3 * x + 1 →
        D * (3 * f^[d] x + 1) ≡ a [MOD q] := by
  induction d with
  | zero =>
    refine ⟨0, 1, by decide, by omega, ?_⟩
    intro q x hx
    simpa using Nat.modEq_zero_iff_dvd.mpr hx
  | succ d ih =>
    obtain ⟨a, D, hD, _, hcoeff⟩ := ih
    refine ⟨a^2 + a*D + D^2, 3*D^2, by positivity, fun _ => by positivity, ?_⟩
    intro q x hx
    have he := hcoeff q x hx
    have h : (D * (3*f^[d] x + 1))^2 + D*(3*f^[d] x + 1)*D + D^2 ≡
        a^2 + a*D + D^2 [MOD q] :=
      ((he.pow 2).add (he.mul_right D)).add_right (D^2)
    rw [Function.iterate_succ_apply', hf]
    convert h using 1
    ring

/-- Choose the seed as a multiple of the first k positive numerators. A prime factor of the last candidate cannot also divide an earlier candidate, since it would then divide the seed and hence divide 1. -/
lemma prime_obstruction (k : ℕ) :
    ∃ q b : ℕ, q.Prime ∧
      q ∣ 3 * (fun x : ℕ => x*(x+1))^[k+1] b + 1 ∧
      ∀ j < k, ¬q ∣ 3 * (fun x : ℕ => x*(x+1))^[j+1] b + 1 := by
  classical
  let f : ℕ → ℕ := fun x => x*(x+1)
  choose a D hD ha hc using orbit_numerators f (fun _ => rfl)
  let b := ∏ i ∈ Finset.range k, a (i+1)
  have hb : 0 < b :=
    Finset.prod_pos fun i _ => ha (i+1) (by omega)
  have hpos : ∀ r, 0 < f^[r] b := by
    intro r
    induction r with
    | zero => exact hb
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact Nat.mul_pos ih (Nat.succ_pos _)
  have hdiv : ∀ r, b ∣ f^[r] b := by
    intro r
    induction r with
    | zero => exact dvd_refl _
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact dvd_mul_of_dvd_left ih _
  let z := 3*f^[k+1] b + 1
  have hz : z ≠ 1 := by
    change 3*f^[k+1] b + 1 ≠ 1
    have := hpos (k+1)
    omega
  obtain ⟨q,hq,hqz⟩ := Nat.exists_prime_and_dvd hz
  refine ⟨q,b,hq,hqz,?_⟩
  intro j hj hprev
  have hcoef := hc (k-j) q (f^[j+1] b) hprev
  have hindex : (k-j)+(j+1) = k+1 := by omega
  rw [← Function.iterate_add_apply, hindex] at hcoef
  have hqa : q ∣ a (k-j) := (hcoef.dvd_iff (dvd_refl q)).mp
    (dvd_mul_of_dvd_right hqz _)
  have hi : k-j-1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hadiv := Finset.dvd_prod_of_mem (fun i : ℕ => a (i+1)) hi
  have heq : k-j-1+1 = k-j := by omega
  rw [heq] at hadiv
  have hqb : q ∣ b := hqa.trans hadiv
  have hmul : q ∣ 3*f^[k+1] b := dvd_mul_of_dvd_right (hqb.trans (hdiv _)) _
  exact hq.not_dvd_one ((Nat.dvd_add_iff_right hmul).mpr hqz)

/-- The modular stopping condition holds unconditionally. -/
theorem terminal_modulus : H2 := prime_obstruction

lemma advance_coordinate (t : ℕ) :
    advance (3 * t + 1) =
      (if (3 * (t * (t + 1)) + 1).Prime then some (3 * (t * (t + 1)) + 1) else none) := by
  unfold advance
  have e : (3 * t + 1) ^ 2 + (3 * t + 1) + 1 = (3 * (t * (t + 1)) + 1) * 3 := by ring
  simp [e]

lemma reaches (k t : ℕ)
    (h : ∀ j < k, (3 * (fun u : ℕ => u * (u + 1))^[j + 1] t + 1).Prime) :
    orbitStep^[k] (some (3 * t + 1)) =
      some (3 * (fun u : ℕ => u * (u + 1))^[k] t + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hp := h k (by omega)
    rw [Function.iterate_succ_apply'] at hp
    rw [Function.iterate_succ_apply' orbitStep, ih (fun j hj => h j (by omega))]
    simp only [orbitStep, Option.bind_some, advance_coordinate, Function.iterate_succ_apply']
    simp [hp]

lemma iter_modEq {t b q : ℕ} (h : t ≡ b [MOD q]) (j : ℕ) :
    (fun u : ℕ => u * (u + 1))^[j] t ≡ (fun u : ℕ => u * (u + 1))^[j] b [MOD q] := by
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ih.mul (ih.add (Nat.ModEq.refl 1))

lemma iter_ge (t k : ℕ) : t ≤ (fun u : ℕ => u * (u + 1))^[k] t := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans ih (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a401383.main := by
  intro hprimes hmod k
  obtain ⟨q, b, hq, hterminal, hprefix⟩ := hmod k
  obtain ⟨t, ht, htb, hprime⟩ := hprimes k q b hq hprefix
  let f : ℕ → ℕ := fun u => u * (u + 1)
  have heq : 3 * f^[k + 1] t + 1 ≡ 3 * f^[k + 1] b + 1 [MOD q] :=
    ((Nat.ModEq.refl 3).mul (iter_modEq htb (k + 1))).add (Nat.ModEq.refl 1)
  have hd : q ∣ 3 * f^[k + 1] t + 1 := (heq.dvd_iff (dvd_refl q)).mpr hterminal
  have hlarge : q < 3 * f^[k + 1] t + 1 := by
    have hu : t ≤ f^[k + 1] t := iter_ge t (k + 1)
    omega
  have hn : ¬ (3 * f^[k + 1] t + 1).Prime := by
    intro hp
    rcases (Nat.dvd_prime hp).mp hd with he | he
    · exact hq.ne_one he
    · omega
  refine ⟨3 * t + 1, 3 * f^[k] t + 1, reaches k t hprime, ?_⟩
  rw [Function.iterate_succ_apply'] at hn
  rw [advance_coordinate, if_neg hn]

/-- Simultaneous primality of the prefix values now suffices for exact termination. -/
theorem of_prime_values (hp : H1) : type_of% @OMA.S_oeis_a401383.main :=
  main hp terminal_modulus

end OMA.R_oeis_a401383_R2
