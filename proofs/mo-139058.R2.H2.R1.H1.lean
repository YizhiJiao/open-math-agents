import OMAReductions.R_mo_139058_R2_H2_R1
import Mathlib

/-!
# Eventually periodic lifts force a nonprime upper endpoint

On a fixed parity the modulus grows by a factor of four. An upper endpoint
increases by three or four times the current modulus according to the lift
choice. After an eventual period of length P, corresponding increments
scale by 4^P. Summing over a block of P increments gives geometric
successive differences on a strictly increasing subsequence. Such a
subsequence cannot consist entirely of primes.
-/

namespace OMAProof.Mo139058Periodic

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

theorem periodic_obstruction : OMA.R_mo_139058_R2_H2_R1.H1 := by
  classical
  intro d a hd lifts b _ hper
  obtain ⟨N, P, hP, period⟩ := hper
  let i (k : ℕ) := 2 * k + b
  let D (k : ℕ) := 2 ^ (i k) * d
  let u (k : ℕ) := a (i k) + D k
  let c (k : ℕ) : ℕ := if a (i k + 2) = a (i k) then 3 else 4
  have shift (k s : ℕ) : D (k + s) = 4 ^ s * D k := by
    dsimp [D, i]
    rw [show 2 * (k + s) + b = (2 * k + b) + 2 * s by ring, pow_add, pow_mul]
    ring
  have step (k : ℕ) : u (k + 1) = u k + c k * D k := by
    change a (i (k + 1)) + D (k + 1) = a (i k) + D k + c k * D k
    rw [show i (k + 1) = i k + 2 by dsimp [i]; omega, shift k 1, pow_one]
    by_cases he : a (i k + 2) = a (i k)
    · simp only [c, if_pos he, he]
      omega
    · have hm : a (i k + 2) = a (i k) + D k := (lifts (i k)).resolve_left he
      simp only [c, if_neg he, hm]
  have cp (k : ℕ) (hk : N ≤ k) : c (k + P) = c k := by
    change (if a (i (k + P) + 2) = a (i (k + P)) then 3 else 4) =
      (if a (i k + 2) = a (i k) then 3 else 4)
    simp only [show (a (i (k + P) + 2) = a (i (k + P))) ↔
                       a (i k + 2) = a (i k) from period k hk]
  have diff (k : ℕ) : (u (k + 1) : ℤ) - u k = (c k : ℤ) * D k := by
    rw [step]
    push_cast
    ring
  have scale (k : ℕ) (hk : N ≤ k) :
      (u (k + P + 1) : ℤ) - u (k + P) = ((4 ^ P : ℕ) : ℤ) * (u (k + 1) - (u k : ℤ)) := by
    rw [diff, diff, cp k hk, shift]
    push_cast
    ring
  by_contra! primes
  let v (k : ℕ) := u (N + k * P)
  have steady := prime_geometric_differences v (4 ^ P) (by positivity)
    (fun k => primes (N + k * P)) (sampled_increments_scale u N P (4 ^ P) scale)
  have inc : StrictMono u := strictMono_nat_of_lt_succ fun k => by
    have hD : 0 < D k := Nat.mul_pos (pow_pos (by decide) _) hd
    have hc : 0 < c k := by dsimp [c]; split <;> decide
    rw [step]
    exact Nat.lt_add_of_pos_right (Nat.mul_pos hc hD)
  have hlt : v 0 < v 1 := inc (by simpa using hP)
  exact (ne_of_gt hlt) (steady 1)



end OMAProof.Mo139058Periodic

theorem OMA.solution : OMA.R_mo_139058_R2_H2_R1.H1 :=
  OMAProof.Mo139058Periodic.periodic_obstruction
