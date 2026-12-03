import OMAStatements.S_mo_139058
import Mathlib

/-!
# Eventual periodicity of gap growth and normalized displacement

The two hypotheses concern scalar observations of the odd-numbered iterates.
A repeated orbit satisfies both with gap multiplier one. Conversely, if both
observations obey the stated laws, pass to a common period. The upper prime
on this subsequence has geometric successive differences. A nonconstant
increasing sequence of this kind revisits zero modulo one of its own prime
terms, giving a larger composite term. The upper primes on the subsequence
must therefore be constant. Only finitely many smaller primes can accompany
that constant upper prime.

The gap multiplier can be arbitrarily large, and its period and the period
of the normalized displacements can be different. This gives a restriction
on possible escaping orbits without assuming a dyadic growth bound.
-/

namespace OMA.R_mo_139058_R3

open OMA.S_mo_139058

/-- On the odd-numbered iterates, a fixed shift eventually multiplies every
gap by the same positive integer. The multiplier is allowed to exceed one. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    let x := fun n : ℕ => f^[2*n+1] (p,q)
    let d := fun n : ℕ => (x n).2 - (x n).1
    ∃ N P M : ℕ, 0 < P ∧ 0 < M ∧ ∀ n ≥ N, d (n+P) = M * d n

/-- The change in the upper prime over two iterations, measured in units
of the starting gap, is eventually periodic on the odd-numbered iterates. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
    let x := fun n : ℕ => f^[2*n+1] (p,q)
    let slope := fun n : ℕ =>
      (((x (n+1)).2 : ℚ) - (x n).2) / ((x n).2 - (x n).1 : ℕ)
    ∃ N P : ℕ, 0 < P ∧ ∀ n ≥ N, slope (n+P) = slope n

-- The progression calculation and the Dirichlet argument follow the
-- merged reduction mo-139058.R2 and the proof of mo-139058.R1.H1.
theorem reciprocal_class {p q s : ℕ} (hpq : p ≤ q) :
    (s : ℤ) ∈ A p q ↔ s * p ≡ 1 [MOD q - p] := by
  rw [Nat.modEq_iff_dvd, Int.ofNat_sub hpq]
  push_cast
  constructor
  · rintro ⟨m, n, h, hs⟩
    refine ⟨n, ?_⟩
    rw [hs]
    linear_combination -h
  · rintro ⟨n, hn⟩
    exact ⟨s - n, n, by linear_combination -hn, by ring⟩

theorem primes_above {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (N : ℕ) :
    ∃ s > N, s.Prime ∧ (s : ℤ) ∈ A p q := by
  let d := q - p
  let : NeZero d := ⟨Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)⟩
  have hcop : p.Coprime d := (Nat.coprime_sub_self_right hlt.le).mpr
    ((Nat.coprime_primes hp hq).mpr hlt.ne)
  let u := ZMod.unitOfCoprime p hcop
  obtain ⟨s, hs, hprime, hres⟩ := Nat.forall_exists_prime_gt_and_eq_mod u⁻¹.isUnit N
  refine ⟨s, hs, hprime, (reciprocal_class hlt.le).mpr ?_⟩
  apply (ZMod.natCast_eq_natCast_iff (s * p) 1 d).mp
  rw [Nat.cast_mul, Nat.cast_one, hres, ← ZMod.coe_unitOfCoprime p hcop]
  exact Units.inv_mul u

theorem swap_prime_pair (p q : ℕ) : f (p, q) = f (q, p) := by
  have comm (a b : ℕ) : A a b ⊆ A b a := by
    rintro s ⟨m, n, h, rfl⟩
    exact ⟨n, m, by rwa [add_comm], add_comm ..⟩
  have he := Set.Subset.antisymm (comm p q) (comm q p)
  simp only [f, first, second, he]

theorem sorted_image {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    (f (p,q)).1.Prime ∧ (f (p,q)).2.Prime ∧ (f (p,q)).1 < (f (p,q)).2 := by
  obtain ⟨u, _, hu, huA⟩ := primes_above hp hq hlt 0
  obtain ⟨v, hv, hvp, hvA⟩ := primes_above hp hq hlt (first p q)
  have ha : (first p q).Prime ∧ (first p q : ℤ) ∈ A p q :=
    Nat.sInf_mem (show {x : ℕ | x.Prime ∧ (x : ℤ) ∈ A p q}.Nonempty from ⟨u,hu,huA⟩)
  have hb : (second p q).Prime ∧ (second p q : ℤ) ∈ A p q ∧ first p q < second p q :=
    Nat.sInf_mem (show {x : ℕ | x.Prime ∧ (x : ℤ) ∈ A p q ∧ first p q < x}.Nonempty from
      ⟨v,hvp,hvA,hv⟩)
  exact ⟨ha.1,hb.1,hb.2.2⟩

theorem orbit_primes (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (n : ℕ) :
    ((f^[n+1] (p,q)).1).Prime ∧ ((f^[n+1] (p,q)).2).Prime ∧
    (f^[n+1] (p,q)).1 < (f^[n+1] (p,q)).2 := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, Function.iterate_one]
    rcases lt_or_gt_of_ne hne with h | h
    · exact sorted_image hp hq h
    · rw [swap_prime_pair p q]
      exact sorted_image hq hp h
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact sorted_image ih.1 ih.2.1 ih.2.2

theorem gap_shift_mul {d : ℕ → ℕ} {N P M : ℕ}
    (h : ∀ n ≥ N, d (n + P) = M * d n) (j n : ℕ) (hn : N ≤ n) :
    d (n + j * P) = M ^ j * d n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih, pow_succ']
    ring

theorem repeat_shift_mul {g : ℕ → ℚ} {N L : ℕ}
    (h : ∀ n ≥ N, g (n + L) = g n) (j n : ℕ) (hn : N ≤ n) :
    g (n + j * L) = g n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]

theorem common_scale (u d : ℕ → ℕ) (hd : ∀ n, 0 < d n)
    {N P M K L : ℕ} (hgap : ∀ n ≥ N, d (n+P) = M * d n)
    (hmove : ∀ n ≥ K, ((u (n+L+1) : ℚ) - u (n+L)) / d (n+L) =
                          ((u (n+1) : ℚ) - u n) / d n)
    (n : ℕ) (hn : max N K ≤ n) :
    (u (n + L*P + 1) : ℤ) - u (n + L*P) =
      (M^L : ℕ) * ((u (n+1) : ℤ) - u n) := by
  let g (i : ℕ) : ℚ := ((u (i+1):ℚ) - u i) / d i
  have hper : ∀ i ≥ K, g (i+L) = g i := hmove
  have hδ := repeat_shift_mul hper P n (by omega)
  rw [Nat.mul_comm P L] at hδ
  dsimp [g] at hδ
  have hg := gap_shift_mul hgap L n (by omega)
  have hz : (d n : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hd n))
  have hz' : (d (n + L*P) : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (hd _))
  have hcross := (div_eq_div_iff hz' hz).mp hδ
  rw [hg, Nat.cast_mul] at hcross
  have hrat : (u (n+L*P+1):ℚ) - u (n+L*P) =
      ((M^L : ℕ):ℚ) * ((u (n+1):ℚ) - u n) := by
    apply mul_right_cancel₀ hz
    linear_combination hcross
  exact_mod_cast hrat

theorem sampled_increments_scale (u : ℕ → ℕ) (N P M : ℕ)
    (h : ∀ n, N ≤ n →
      (u (n + P + 1) : ℤ) - u (n + P) = (M : ℤ) * ((u (n + 1) : ℤ) - u n))
    (k : ℕ) :
    (u (N + (k + 2) * P) : ℤ) - u (N + (k + 1) * P) =
      (M : ℤ) * ((u (N + (k + 1) * P) : ℤ) - u (N + k * P)) := by
  have block (n : ℕ) (hn : N ≤ n) (j : ℕ) :
      (u (n + P + j) : ℤ) - u (n + P) = (M : ℤ) * ((u (n + j) : ℤ) - u n) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have step := h (n + j) (by omega)
      rw [show n + j + P = n + P + j by omega] at step
      simp only [Nat.add_succ]
      linear_combination ih + step
  rw [show N + (k + 2) * P = N + k * P + P + P by ring,
    show N + (k + 1) * P = N + k * P + P by ring]
  exact block (N + k * P) (by omega) P

/-- A prime-valued sequence with consecutive differences in a positive
geometric progression is constant. In the increasing case, reducing the
associated affine map modulo a large prime term gives a permutation. The
return to zero forces a later, larger prime to be divisible by that term. -/
theorem prime_geometric_differences (v : ℕ → ℕ) (M : ℕ) (hM : 0 < M)
    (hp : ∀ k, (v k).Prime)
    (hd : ∀ k, (v (k+2) : ℤ) - v (k+1) = (M : ℤ) * ((v (k+1) : ℤ) - v k)) :
    ∀ k, v k = v 0 := by
  let g (k : ℕ) := (v (k+1) : ℤ) - v k
  have gs (k : ℕ) : g (k+1) = (M : ℤ) * g k := hd k
  have geom (k : ℕ) : g k = (M : ℤ)^k * g 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [gs, ih, pow_succ]; ring
  have posM (k : ℕ) : (0 : ℤ) < (M : ℤ)^k := pow_pos (by exact_mod_cast hM) k
  rcases lt_trichotomy (g 0) 0 with hneg | hzero | hpos
  · have hanti : StrictAnti v := strictAnti_nat_of_succ_lt fun k => by
      have h := (geom k) ▸ mul_neg_of_pos_of_neg (posM k) hneg
      dsimp [g] at h
      omega
    exact (not_strictAnti_of_wellFoundedLT v hanti).elim
  · intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h := geom k
      rw [hzero, mul_zero] at h
      dsimp [g] at h
      omega
  · have hmono : StrictMono v := strictMono_nat_of_lt_succ fun k => by
      have h := (geom k) ▸ mul_pos (posM k) hpos
      dsimp [g] at h
      omega
    let t := M+1
    let p := v t
    have hlt : M < p := lt_of_lt_of_le (Nat.lt_succ_self M) (hmono.id_le t)
    let : Fact p.Prime := ⟨hp t⟩
    have hMp : (M : ZMod p) ≠ 0 := by
      intro he
      exact (Nat.not_dvd_of_pos_of_lt hM hlt) ((ZMod.natCast_eq_zero_iff M p).mp he)
    let C : ℤ := v 1 - (M : ℤ) * v 0
    have aff (k : ℕ) : (v (k+1) : ℤ) - (M : ℤ) * v k = C := by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hk := hd k
        linear_combination hk + ih
    let f (y : ZMod p) := (M : ZMod p) * y + (C : ZMod p)
    have inj : Function.Injective f := by
      intro x y he
      exact mul_left_cancel₀ hMp (add_right_cancel he)
    have afstep (k : ℕ) : (v (k+1) : ZMod p) = f (v k) := by
      have he : (v (k+1) : ℤ) = (M : ℤ) * v k + C := by linarith [aff k]
      have hcast := congrArg (fun z : ℤ => (z : ZMod p)) he
      simpa [f] using hcast
    have orbit (k : ℕ) : f^[k] 0 = (v (t+k) : ZMod p) := by
      induction k with
      | zero => simpa only [Function.iterate_zero_apply, Nat.add_zero] using (ZMod.natCast_self p).symm
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, afstep]
    obtain ⟨k, hk, hreturn⟩ := inj.mem_periodicPts (0 : ZMod p)
    have hzero' : (v (t+k) : ZMod p) = 0 := (orbit k).symm.trans hreturn.eq
    have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hzero'
    have hlarge : p < v (t+k) := hmono (by omega : t < t+k)
    have hp' := (hp t).two_le
    change 2 ≤ p at hp'
    rcases (hp _).eq_one_or_self_of_dvd p hdiv with he | he <;> omega

theorem main : H1 → H2 → type_of% @OMA.S_mo_139058.main := by
  intro h₁ h₂ p q hp hq hpq
  let x (n : ℕ) := f^[2*n+1] (p,q)
  let d (n : ℕ) := (x n).2 - (x n).1
  let u (n : ℕ) := (x n).2
  have hx (n : ℕ) := orbit_primes p q hp hq hpq (2*n)
  have hprime (n : ℕ) : (u n).Prime := (hx n).2.1
  have hlt (n : ℕ) : (x n).1 < u n := (hx n).2.2
  have hd (n : ℕ) : 0 < d n := Nat.sub_pos_of_lt (hlt n)
  obtain ⟨N,P,M,hP,hM,hgap⟩ := h₁ p q hp hq hpq
  obtain ⟨K,L,hL,hmove⟩ := h₂ p q hp hq hpq
  change ∀ n ≥ N, d (n+P) = M * d n at hgap
  change ∀ n ≥ K, ((u (n+L+1):ℚ) - u (n+L)) / d (n+L) =
                     ((u (n+1):ℚ) - u n) / d n at hmove
  let t := max N K
  let s := L*P
  let v (k : ℕ) := u (t+k*s)
  have hs : 0 < s := Nat.mul_pos hL hP
  have hscaled := common_scale u d hd hgap hmove
  have hsteady : ∀ k, v k = v 0 :=
    prime_geometric_differences v (M^L) (pow_pos hM _) (fun k => hprime _) <|
      sampled_increments_scale u t s (M^L) hscaled
  let lo (k : ℕ) : Fin (v 0) :=
    ⟨(x (t+k*s)).1, (hsteady k) ▸ hlt (t+k*s)⟩
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite lo
  have heq : x (t+i*s) = x (t+j*s) :=
    Prod.ext (congrArg Fin.val he) ((hsteady i).trans (hsteady j).symm)
  have hm : StrictMono (fun i : ℕ => 2*(t+i*s)+1) := by
    intro a b hab
    have : a*s < b*s := Nat.mul_lt_mul_of_pos_right hab hs
    dsimp
    omega
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨_, _, hm hij, heq⟩
  · exact ⟨_, _, hm hji, heq.symm⟩

/-- A repeating orbit satisfies both scalar laws, with gap multiplier one. -/
theorem necessary (h : type_of% @OMA.S_mo_139058.main) : H1 ∧ H2 := by
  have periods (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
      ∃ N P : ℕ, 0 < P ∧ ∀ n ≥ N,
        f^[2 * (n + P) + 1] (p, q) = f^[2 * n + 1] (p, q) := by
    obtain ⟨i, j, hij, he⟩ := h p q hp hq hne
    let P := j - i
    have shift (m : ℕ) (hm : i ≤ m) : f^[m + P] (p, q) = f^[m] (p, q) := by
      have shifted := congrArg (f^[m - i]) he.symm
      simpa only [← Function.iterate_add_apply,
        show m - i + j = m + P by dsimp [P]; omega,
        Nat.sub_add_cancel hm] using shifted
    refine ⟨i, P, by dsimp [P]; omega, ?_⟩
    intro n hn
    rw [show 2 * (n + P) + 1 = (2 * n + 1 + P) + P by ring,
      shift _ (by omega), shift _ (by omega)]
  constructor
  · intro p q hp hq hne
    obtain ⟨N, P, hP, per⟩ := periods p q hp hq hne
    refine ⟨N, P, 1, hP, by decide, ?_⟩
    intro n hn
    simp only [per n hn, one_mul]
  · intro p q hp hq hne
    obtain ⟨N, P, hP, per⟩ := periods p q hp hq hne
    refine ⟨N, P, hP, ?_⟩
    intro n hn
    simp only [show n + P + 1 = n + 1 + P by omega, per (n + 1) (by omega), per n hn]

end OMA.R_mo_139058_R3
