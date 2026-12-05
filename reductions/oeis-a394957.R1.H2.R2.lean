import OMAReductions.R_oeis_a394957_R1
import Mathlib

/-!
# Two sporadic collisions in Pascal's triangle

Credit: @YizhiJiao

This file resolves both sporadic local cases listed in Felix Huber's note on OEIS A394957.
If A, B, C, D are four consecutive entries on the increasing half of one
row, then A + D = 2C occurs only at (n, i) = (19, 4).

Put s = n - 2i + 1, so s ≥ 7. Clearing the denominators in the binomial
recurrence gives a cubic in i and s. Reduction modulo s gives s ∣ 36i - 12.
The integer quotient t belongs to [-2, 71]. Substitution gives a quadratic
in s. Only two values of t give a square discriminant, and only t = 11
gives an integral root s ≥ 7. Thus s = 12 and i = 4.

For the second pattern, the sum at offsets 0 and 5 equals the sum at offsets
3 and 4 only at (n, i) = (52, 16). The section on type (3,1,1) gives the
quartic and the modular certificate for this uniqueness result.
-/

namespace OMA.R_oeis_a394957_R1_H2_R2

private theorem squareTable : ∀ j : Fin 74,
    let t : ℤ := (j.val : ℤ) - 2
    Int.sqrt ((672*t + 15120)^2 - 4*(t^2 - 36*t - 1296)*(-29664 - 1296*t)) * Int.sqrt ((672*t + 15120)^2 - 4*(t^2 - 36*t - 1296)*(-29664 - 1296*t)) = ((672*t + 15120)^2 - 4*(t^2 - 36*t - 1296)*(-29664 - 1296*t)) → t = 11 ∨ t = 48 := by
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem solveCubic (i s : ℤ) (hi : 0 ≤ i) (hs : 7 ≤ s)
    (h : s*i^2 + (-s^2 + 18*s - 36)*i - s^3 + 12*s^2 - 29*s + 12 = 0) :
    i = 4 ∧ s = 12 := by
  let t := i^2 + (-s + 18)*i - s^2 + 12*s - 29
  have ht : s*t = 36*i - 12 := by
    dsimp [t]
    linear_combination h
  have his : i < 2*s := by
    by_contra! hbig
    have eqn : s*((i-2*s)*(i+s)+s^2) + (18*s-36)*i + (12*s-29)*s + 12 = 0 := by
      linear_combination h
    have hpos := mul_nonneg (sub_nonneg.mpr hbig) (show 0 ≤ i+s by omega)
    nlinarith only [eqn, mul_nonneg (show 0 ≤ s by omega) (add_nonneg hpos (sq_nonneg s)),
      mul_nonneg (show 0 ≤ 18*s-36 by omega) hi,
      mul_nonneg (show 0 ≤ 12*s-29 by omega) (show 0 ≤ s by omega)]
  have hlo : -2 ≤ t := by
    by_contra! hn
    have hp := mul_nonneg (show 0 ≤ s by omega) (show 0 ≤ -3-t by omega)
    nlinarith only [hp, ht, hi, hs]
  have hhi : t < 72 := by
    by_contra! hn
    have hp := mul_nonneg (show 0 ≤ s by omega) (sub_nonneg.mpr hn)
    nlinarith only [hp, ht, his]
  have q : (t^2 - 36*t - 1296)*s^2 + (672*t+15120)*s - 29664 - 1296*t = 0 := by
    have ht' : t = i^2 + (-s+18)*i - s^2 + 12*s - 29 := rfl
    linear_combination (s*t+36*i-12-36*s+648)*ht - 1296*ht' + 24*h
  have dsq : ∃ z : ℤ, z*z = ((672*t + 15120)^2 - 4*(t^2 - 36*t - 1296)*(-29664 - 1296*t)) := by
    refine ⟨2*(t^2-36*t-1296)*s+(672*t+15120), ?_⟩
    linear_combination 4*(t^2-36*t-1296)*q
  let j : Fin 74 := ⟨(t+2).toNat, by omega⟩
  have hj : (j.val : ℤ) - 2 = t := by dsimp [j]; omega
  have hcases := squareTable j
  dsimp only at hcases
  rw [hj] at hcases
  rcases hcases ((Int.exists_mul_self _).mp dsq) with h11 | h48
  · rw [h11] at q ht
    have hfac : (s-12)*(1571*s-3660) = 0 := by linear_combination -q
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega
  · rw [h48] at q
    have hc : (-144 : ℤ)*((s-2)*(5*s-319)) = 0 := by linear_combination q
    have hfac := (mul_eq_zero.mp hc).resolve_left (by decide)
    rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega

private theorem eBin (n k : ℕ) (hk : k ≤ n) :
    ((n.choose (k+1) : ℕ) : ℤ) * ((k : ℤ)+1) =
      (n.choose k : ℤ) * ((n : ℤ)-k) := by
  rw [← Nat.cast_sub hk]
  exact_mod_cast Nat.choose_succ_right_eq n k

private theorem poly3 (n i : ℕ) (hr : 2*(i+3) ≤ n) (u v : ℤ)
    (hc : (n.choose i : ℤ) + n.choose (i+3) =
      u*n.choose (i+1) + v*n.choose (i+2)) :
    let I : ℤ := i
    let N : ℤ := n
    (I+1)*(I+2)*(I+3) + (N-I)*((N-I-1)*(N-I-2-v*(I+3))-u*(I+2)*(I+3)) = 0 := by
  dsimp only
  let N : ℤ := n
  let I : ℤ := i
  let A : ℤ := n.choose i
  let B : ℤ := n.choose (i+1)
  let C : ℤ := n.choose (i+2)
  let D : ℤ := n.choose (i+3)
  have e0 : B*(I+1) = A*(N-I) := eBin n i (by omega)
  have e1 : C*(I+2) = B*(N-I-1) := by
    simpa [C, B, I, N, Nat.cast_add, sub_sub, add_assoc] using eBin n (i+1) (by omega)
  have e2 : D*(I+3) = C*(N-I-2) := by
    simpa [D, C, I, N, Nat.cast_add, sub_sub, add_assoc] using eBin n (i+2) (by omega)
  change A + D = u*B + v*C at hc
  have eqn : A*((I+1)*(I+2)*(I+3) +
      (N-I)*((N-I-1)*(N-I-2-v*(I+3))-u*(I+2)*(I+3))) = 0 := by
    linear_combination (I+1)*(I+2)*(I+3)*hc - (I+1)*(I+2)*e2 -
      (I+1)*(N-I-2-v*(I+3))*e1 - ((N-I-1)*(N-I-2-v*(I+3))-u*(I+2)*(I+3))*e0
  exact (mul_eq_zero.mp eqn).resolve_left (by dsimp [A]; exact_mod_cast (Nat.choose_pos (show i ≤ n by omega)).ne')

/-- Row 19 starting at column 4 is the only type (2,0,1) collision. -/
theorem type201_iff (n i : ℕ) (hhalf : 2*(i+3) ≤ n) :
    n.choose i + n.choose (i+3) = 2*n.choose (i+2) ↔ n = 19 ∧ i = 4 := by
  constructor
  · intro hc
    have ec : (n.choose i : ℤ)+n.choose (i+3) = 2*n.choose (i+2) := by exact_mod_cast hc
    have h := poly3 n i hhalf 0 2 (by simpa using ec)
    dsimp only at h
    have hn : 2*((i:ℤ)+3) ≤ n := by exact_mod_cast hhalf
    obtain ⟨hI, hs⟩ := solveCubic i ((n:ℤ)-2*i+1) (by positivity)
      (by omega) (by linear_combination -h)
    omega
  · rintro ⟨rfl, rfl⟩
    decide

/-- The reflected asymmetric pattern, type (1,0,2), never occurs on the increasing half. -/
theorem no_type102 (n i : ℕ) (hr : 2*(i+3) ≤ n) :
    n.choose i + n.choose (i+3) ≠ 2*n.choose (i+1) := by
  intro hc
  have ec : (n.choose i : ℤ)+n.choose (i+3) = 2*n.choose (i+1) := by exact_mod_cast hc
  have h := poly3 n i hr 2 0 (by simpa using ec)
  dsimp only at h
  let I : ℤ := i
  let H := (n:ℤ)-2*I-6
  have hh : 0 ≤ H := by dsimp [H,I]; omega
  have hi : 0 ≤ I := by dsimp [I]; positivity
  have key : H^3 + 15*H^2 + 62*H + I^2*(H-1) + I*(3*H^2 + 20*H + 13) + 54 = 0 := by
    dsimp [H,I]; linear_combination h
  by_cases hz : H = 0
  · rw [hz] at key
    have sq : (2*I-13)*(2*I-13) = 385 := by linear_combination -4*key
    have hh := (Int.exists_mul_self 385).mp ⟨_,sq⟩
    revert hh
    decide +kernel
  · have := mul_nonneg (sq_nonneg I) (show 0 ≤ H-1 by omega)
    have hv : 0 ≤ I*(3*H^2 + 20*H + 13) := by positivity
    nlinarith only [key, this, hv, sq_nonneg H, pow_nonneg hh 3, hh]

private theorem symm2 (n i : ℕ) (hr : 2*(i+2) ≤ n)
    (h : n.choose i + n.choose (i+2) = 2*n.choose (i+1)) :
    (n - 2*i - 2)^2 = n+2 := by
  let I : ℤ := i
  let N : ℤ := n
  let A : ℤ := n.choose i
  let B : ℤ := n.choose (i+1)
  let C : ℤ := n.choose (i+2)
  have e0 : B*(I+1) = A*(N-I) := eBin n i (by omega)
  have e1 : C*(I+2) = B*(N-I-1) := by
    simpa [C, B, I, N, Nat.cast_add, sub_sub, add_assoc] using eBin n (i+1) (by omega)
  have hc : A+C = 2*B := by dsimp [A,B,C]; exact_mod_cast h
  have eqn : A*((N-2*I-2)^2 - (N+2)) = 0 := by
    linear_combination (I+1)*(I+2)*hc - (I+1)*e1 - (N-I-1-2*(I+2))*e0
  have hh := (mul_eq_zero.mp eqn).resolve_left (by dsimp [A]; exact_mod_cast (Nat.choose_pos (show i ≤ n by omega)).ne')
  have hcast : ((n-2*i-2 : ℕ) : ℤ) = N-2*I-2 := by dsimp [I,N]; omega
  have he : ((n-2*i-2 : ℕ) : ℤ)^2 = (n:ℤ)+2 := by rw [hcast]; exact sub_eq_zero.mp hh
  exact_mod_cast he

private theorem symm3 (n i : ℕ) (hr : 2*(i+3) ≤ n)
    (h : n.choose i + n.choose (i+3) = n.choose (i+1)+n.choose (i+2)) :
    (n - 2*i - 3)^2 = n+3 := by
  have hc : (n.choose i : ℤ)+n.choose (i+3) = n.choose (i+1)+(n.choose (i+2) : ℤ) := by exact_mod_cast h
  have eqn := poly3 n i hr 1 1 (by simpa using hc)
  dsimp only at eqn
  have hh : ((n:ℤ)+1)*(((n:ℤ)-2*i-3)^2 - ((n:ℤ)+3)) = 0 := by linear_combination eqn
  have hr' := (mul_eq_zero.mp hh).resolve_left (by positivity)
  have hcast : ((n-2*i-3 : ℕ) : ℤ) = (n:ℤ)-2*i-3 := by omega
  have he : ((n-2*i-3 : ℕ) : ℤ)^2 = (n:ℤ)+3 := by rw [hcast]; exact sub_eq_zero.mp hr'
  exact_mod_cast he

/-- All normalized collisions of span at most three fall into two square families or row 19. -/
theorem small_span (n i k l j : ℕ) (hik : i < k) (hkl : k ≤ l) (hlj : l < j)
    (hh : 2*j ≤ n) (hs : j ≤ i+3)
    (eqn : n.choose i + n.choose j = n.choose k + n.choose l) :
    (j = i+2 ∧ n+2 = (n-2*i-2)^2) ∨
    (j = i+3 ∧ k < l ∧ n+3 = (n-2*i-3)^2) ∨
    (n = 19 ∧ i = 4 ∧ k = 6 ∧ l = 6 ∧ j = 7) := by
  by_cases hj : j = i+2
  · subst j
    have hk : k = i+1 := by omega
    have hl : l = i+1 := by omega
    subst k
    subst l
    exact Or.inl ⟨rfl, (symm2 n i hh (by simpa [two_mul] using eqn)).symm⟩
  have hj' : j = i+3 := by omega
  subst j
  by_cases hk : k = i+1
  · subst k
    by_cases hl : l = i+1
    · subst l
      exact False.elim (no_type102 n i hh (by simpa [two_mul] using eqn))
    · have : l = i+2 := by omega
      subst l
      exact Or.inr (Or.inl ⟨rfl, by omega, (symm3 n i hh eqn).symm⟩)
  · have hk' : k = i+2 := by omega
    have hl : l = i+2 := by omega
    subst k
    subst l
    obtain ⟨rfl,rfl⟩ := (type201_iff n i hh).mp (by simpa [two_mul] using eqn)
    exact Or.inr (Or.inr (by decide))


/-!
For the type (3,1,1) collision, put s = n-2i. Clearing the binomial
ratios leaves a quartic equation. The auxiliary integer t below satisfies
a quadratic identity in i and s. For s at least 100 this forces
36000 ≤ t < 203000. Each modular table marks the possible residues of t
on the quartic; repeating and intersecting those bit masks eliminates
the entire interval. The small rectangle contains just (i,s) = (16,20).
-/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 16000000 in
private theorem auxiliarySieve (i s : ℤ)
    (hf : -s*i^3 + (s^2-31*s+72)*i^2 + (2*s^3-33*s^2+62*s+48)*i + s^4-16*s^3+61*s^2-106*s+120 = 0)
    (t : ℕ) (ht : (3*i^4 - 3*i^3*s + 184*i^3 - 6*i^2*s^2 + 8*i^2*s + 2419*i^2 - 3*i*s^3 - 134*i*s^2 + 2388*i*s + 1804*i - 91*s^3 + 1240*s^2 - 2095*s) = (t : ℤ)) (lo : 36000 ≤ t) (hi : t < 203000) : False := by
  let f (i s : ℤ) := -s*i^3 + (s^2-31*s+72)*i^2 + (2*s^3-33*s^2+62*s+48)*i + s^4-16*s^3+61*s^2-106*s+120
  let p (i s : ℤ) := 3*i^4 - 3*i^3*s + 184*i^3 - 6*i^2*s^2 + 8*i^2*s + 2419*i^2 - 3*i*s^3 - 134*i*s^2 + 2388*i*s + 1804*i - 91*s^3 + 1240*s^2 - 2095*s
  change f i s = 0 at hf
  change p i s = (t : ℤ) at ht
  have pass (m mask : ℕ) (hm : 0 < m)
      (cert : ∀ a b : Fin m, (f a.val b.val) % m = 0 →
        mask.testBit ((p a.val b.val % m).toNat) = true) : mask.testBit (t%m) = true := by
    have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
    have hil := Int.emod_nonneg i hm'.ne'
    have hih := Int.emod_lt_of_pos i hm'
    have hsl := Int.emod_nonneg s hm'.ne'
    have hsh := Int.emod_lt_of_pos s hm'
    let a : Fin m := ⟨(i%m).toNat, by omega⟩
    let b : Fin m := ⟨(s%m).toNat, by omega⟩
    have ha : (a.val : ℤ) = i%m := by dsimp [a]; omega
    have hb : (b.val : ℤ) = s%m := by dsimp [b]; omega
    have hF : f a.val b.val ≡ f i s [ZMOD (m : ℤ)] := by
      rw [ha,hb]; dsimp [f]; gcongr <;> exact Int.mod_modEq _ _
    have hP : p a.val b.val ≡ p i s [ZMOD (m : ℤ)] := by
      rw [ha,hb]; dsimp [p]; gcongr <;> exact Int.mod_modEq _ _
    have x := cert a b (by rw [hF.eq,hf]; simp)
    rw [hP.eq,ht] at x
    simpa only [← Int.natCast_emod, Int.toNat_natCast] using x
  let tile (r : ℕ × ℕ) := (r.1+r.1, r.2 ||| (r.2 <<< r.1))
  have keep (r : ℕ × ℕ) (hr : 0 < r.1) (h : r.2.testBit (t%r.1) = true) :
      (tile r).2.testBit (t % (tile r).1) = true := by
    rcases r with ⟨m,v⟩
    dsimp [tile] at *
    let z := t % (m+m)
    have hz : z < m+m := Nat.mod_lt _ (by omega)
    have hz' : z%m = t%m := Nat.mod_mod_of_dvd _ (dvd_add dvd_rfl dvd_rfl)
    change (v ||| (v <<< m)).testBit z = true
    rw [Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases hm : z < m
    · rw [Nat.mod_eq_of_lt hm] at hz'
      simp [hz',h]
    · have hm' : m ≤ z := by omega
      rw [Nat.mod_eq_sub_mod hm',Nat.mod_eq_of_lt (by omega)] at hz'
      simp [hm',hz',h]
  have repeated (k : ℕ) (r : ℕ × ℕ) (hr : 0 < r.1) (htest : r.2.testBit (t%r.1) = true) :
      0 < (tile^[k] r).1 ∧ (tile^[k] r).2.testBit (t%(tile^[k] r).1) = true := by
    induction k with
    | zero => exact ⟨hr,htest⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨add_pos ih.1 ih.1, keep _ ih.1 ih.2⟩
  let rules : List ((ℕ × ℕ) × ℕ) := [((2,1),17),((3,5),17),((7,95),15),((11,1975),15),((17,122491),14),((13,7039),14),((23,5242797),14),((32,1158956308),13),((29,431865451),13),((31,1442477823),13),((19,524275),14),((43,6131365535709),13),((37,117840952287),13),((47,68031370033084),13),((41,1580446245822),13),((59,428619446684406132),12),((53,8086633089071962),12),((67,54744872499730513906),12),((61,2230930919101561593),12),((79,552248563028056352183642),12),((73,6917335642354919233534),12),((71,2247763391942036790736),12),((97,35909054549321118139715504622),12),((109,179371773468932350581284133642862),11),((89,304596125614318422727717263),12),((64,4905621847457154324),12),((113,10046419779866448934039419551191039),11),((131,2716817391746235750407351279879936966585),11)]
  let wheel (r : (ℕ × ℕ) × ℕ) := (tile^[r.2] r.1).2
  have verify (m v k : ℕ) (hm : 0 < m) (hspan : 203000 ≤ (tile^[k] (m,v)).1)
      (cert : ∀ a b : Fin m, (f a.val b.val) % m = 0 →
        v.testBit ((p a.val b.val % m).toNat) = true) : (wheel ((m,v),k)).testBit t = true := by
    have q := (repeated k (m,v) hm (pass m v hm cert)).2
    rw [Nat.mod_eq_of_lt (hi.trans_le hspan)] at q
    exact q
  have test : ∀ r ∈ rules, (wheel r).testBit t = true := by
    intro r hr
    simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact verify 2 1 17 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 3 5 17 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 7 95 15 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 11 1975 15 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 17 122491 14 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 13 7039 14 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 23 5242797 14 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 32 1158956308 13 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 29 431865451 13 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 31 1442477823 13 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 19 524275 14 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 43 6131365535709 13 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 37 117840952287 13 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 47 68031370033084 13 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 41 1580446245822 13 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 59 428619446684406132 12 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 53 8086633089071962 12 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 67 54744872499730513906 12 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 61 2230930919101561593 12 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 79 552248563028056352183642 12 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 73 6917335642354919233534 12 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 71 2247763391942036790736 12 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 97 35909054549321118139715504622 12 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 109 179371773468932350581284133642862 11 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 89 304596125614318422727717263 12 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 64 4905621847457154324 12 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 113 10046419779866448934039419551191039 11 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
    · exact verify 131 2716817391746235750407351279879936966585 11 (by decide) (by decide +kernel) (by dsimp only [f,p]; decide +kernel)
  let mask := rules.foldr (fun r v => wheel r &&& v) (2^203000-1)
  have start : (2^203000-1 : ℕ).testBit t = true := by
    simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hi
  have survive (rs : List ((ℕ × ℕ) × ℕ)) (hh : ∀ r ∈ rs, (wheel r).testBit t = true) :
      (rs.foldr (fun r v => wheel r &&& v) (2^203000-1 : ℕ)).testBit t = true := by
    induction rs with
    | nil => exact start
    | cons r rs ih =>
      simp only [List.foldr_cons,Nat.testBit_and,hh r (by simp),Bool.true_and]
      exact ih (fun a ha => hh a (List.mem_cons_of_mem _ ha))
  have top : mask < 2^36000 := by dsimp only [mask,rules,wheel,tile]; decide +kernel
  have pastLastBit (v a b : ℕ) (hv : v < 2^a) (hab : a ≤ b) : v.testBit b = false :=
    Nat.testBit_eq_false_of_lt (hv.trans_le (Nat.pow_le_pow_right (by decide) hab))
  exact Bool.noConfusion ((pastLastBit mask 36000 t top lo).symm.trans (survive rules test))

private theorem solveSecond (i s : ℤ) (hi : 0 ≤ i) (hs : 10 ≤ s)
    (hf : -s*i^3 + (s^2-31*s+72)*i^2 + (2*s^3-33*s^2+62*s+48)*i + s^4-16*s^3+61*s^2-106*s+120 = 0) : i = 16 ∧ s = 20 := by
  let t := 3*i^4 - 3*i^3*s + 184*i^3 - 6*i^2*s^2 + 8*i^2*s + 2419*i^2 - 3*i*s^3 - 134*i*s^2 + 2388*i*s + 1804*i - 91*s^3 + 1240*s^2 - 2095*s
  have rel : t*s^2 = 3530*s^2-11976*s+25920+18120*i*s+10368*i+15552*i^2 := by
    dsimp [t]
    linear_combination (-3*i*s-91*s-216)*hf
  have h3 : i < 3*s := by
    by_contra! hn
    let x := s-10
    let y := i-3*s
    have hx : 0 ≤ x := by dsimp [x]; omega
    have hy : 0 ≤ y := by dsimp [y]; omega
    have h : 0 < 11*x^4 + 19*x^3*y + 834*x^3 + 8*x^2*y^2 + 789*x^2*y + 17525*x^2 +
        x*y^3 + 191*x*y^2 + 9586*x*y + 144262*x + 10*y^3 + 1038*y^2 + 35912*y + 414000 := by positivity
    dsimp [x,y] at h
    nlinarith only [hf,h]
  by_cases hs' : s < 100
  · have check : ∀ a : Fin 300, ∀ b : Fin 100, 10 ≤ b.val →
        let i : ℤ := a.val
        let s : ℤ := b.val
        (-s*i^3 + (s^2-31*s+72)*i^2 + (2*s^3-33*s^2+62*s+48)*i + s^4-16*s^3+61*s^2-106*s+120) = 0 → i = 16 ∧ s = 20 := by decide +kernel
    let a : Fin 300 := ⟨i.toNat, by omega⟩
    let b : Fin 100 := ⟨s.toNat, by omega⟩
    have ha : (a.val : ℤ) = i := by dsimp [a]; omega
    have hb : (b.val : ℤ) = s := by dsimp [b]; omega
    have hh := check a b (by omega)
    dsimp only at hh
    rw [ha,hb] at hh
    exact hh hf
  have hsi : s < i := by
    by_contra! hn
    have key : s*i^2*(s-i) + 31*s*((s-i)*(s+i)) + 72*i^2 +
        (s^2*(2*s-33)+62*s+48)*i + s^3*(s-47) + s*(61*s-106)+120 = 0 := by
      linear_combination hf
    have hs0 : 0 ≤ s := by omega
    have ha : 0 ≤ s-i := by omega
    have hb : 0 ≤ 2*s-33 := by omega
    have hc : 0 ≤ s-47 := by omega
    have hd : 0 ≤ 61*s-106 := by omega
    have hx : 0 < s*i^2*(s-i) + 31*s*((s-i)*(s+i)) + 72*i^2 +
        (s^2*(2*s-33)+62*s+48)*i + s^3*(s-47) + s*(61*s-106)+120 := by positivity
    omega
  have hs0 : 0 < s := by omega
  have hlo : 36000 ≤ t := by
    have hp : 0 < (1202*s-11976)*s+25920+18120*(i-s)*s+10368*i+15552*(i-s)*(i+s) := by
      have : 0 ≤ i-s := by omega
      have : 0 ≤ 1202*s-11976 := by omega
      positivity
    by_contra! ht
    have hq := mul_nonneg (show 0 ≤ 36000-t by omega) (sq_nonneg s)
    nlinarith only [hp,rel,hq]
  have hhi : t < 203000 := by
    have hp : 0 < (5142*s-22000)*s + (2872*s-25920) + 18120*s*(3*s-i) +
        10368*(3*s-i) + 15552*(3*s-i)*(3*s+i) := by
      have : 0 < 5142*s-22000 := by omega
      have : 0 < 2872*s-25920 := by omega
      have : 0 ≤ 3*s-i := by omega
      positivity
    by_contra! ht
    have hq := mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg s)
    nlinarith only [hp,rel,hq]
  exact (auxiliarySieve i s hf t.toNat (by change t = _; omega) (by omega) (by omega)).elim

/-- Row 52 starting at column 16 is the only type (3,1,1) collision. -/
theorem type311_iff (n i : ℕ) (half : 2*(i+5) ≤ n) :
    n.choose i + n.choose (i+5) = n.choose (i+3)+n.choose (i+4) ↔ n=52 ∧ i=16 := by
  constructor
  · intro h
    let I := (i : ℤ)
    let N := (n : ℤ)
    let S := N-2*I
    let B (k : ℕ) : ℤ := n.choose (i+k)
    have hc : B 0+B 5=B 3+B 4 := by simpa [B] using (show (n.choose i : ℤ)+n.choose (i+5) = n.choose (i+3)+(n.choose (i+4):ℤ) by exact_mod_cast h)
    have E (k : ℕ) (hk : k ≤ 4) : B (k+1)*(I+(k:ℤ)+1) = B k*(N-I-k) := by
      have ee := eBin n (i+k) (by omega)
      simpa [B,I,N,Nat.cast_add,sub_sub,add_assoc] using ee
    have hh : B 0 * ((N+1)*(-S*I^3 + (S^2-31*S+72)*I^2 + (2*S^3-33*S^2+62*S+48)*I + S^4-16*S^3+61*S^2-106*S+120)) = 0 := by
      dsimp only [S]
      linear_combination (I+1)*(I+2)*(I+3)*(I+4)*(I+5)*hc -
        (I+1)*(I+2)*(I+3)*(I+4)*(E 4 (by decide)) -
        (I+1)*(I+2)*(I+3)*(N-I-4-(I+5))*(E 3 (by decide)) -
        (I+1)*(I+2)*((N-I-3)*(N-I-4-(I+5))-(I+4)*(I+5))*(E 2 (by decide)) -
        (I+1)*(N-I-2)*((N-I-3)*(N-I-4-(I+5))-(I+4)*(I+5))*(E 1 (by decide)) -
        (N-I-1)*(N-I-2)*((N-I-3)*(N-I-4-(I+5))-(I+4)*(I+5))*(E 0 (by decide))
    have hn0 : N+1 ≠ 0 := by dsimp [N]; positivity
    have hb0 : B 0 ≠ 0 := by dsimp [B]; simpa using (Nat.choose_pos (show i ≤ n by omega)).ne'
    have he := (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left hb0)).resolve_left hn0
    obtain ⟨hI,hS⟩ := solveSecond I S (by dsimp [I]; positivity) (by dsimp [S,N,I]; omega) he
    dsimp [I,N,S] at hI hS
    omega
  · rintro ⟨rfl,rfl⟩
    have factorialForm (k : ℕ) (h : k ≤ 52) : (52 : ℕ).choose k = (52 : ℕ).factorial / (k.factorial * (52-k).factorial) :=
      Nat.choose_eq_factorial_div_factorial h
    rw [factorialForm 16 (by decide), factorialForm (16+5) (by decide), factorialForm (16+3) (by decide), factorialForm (16+4) (by decide)]
    decide +kernel

private theorem binomStrict {n : ℕ} :
    StrictMonoOn (Nat.choose n) (Set.Iic (n/2)) := by
  intro i hi j hj hij
  change j ≤ n/2 at hj
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    have hs : n.choose j < n.choose (j+1) := by
      have hrec := Nat.choose_succ_right_eq n j
      have hu : j+1 < n-j := by omega
      have hp := Nat.mul_lt_mul_of_pos_left hu (Nat.choose_pos (show j ≤ n by omega))
      exact Nat.lt_of_mul_lt_mul_right (hrec ▸ hp)
    by_cases he : i = j
    · simpa [he] using hs
    · exact (ih hi (by omega) (by omega)).trans hs

/-- An actual equality between nested index pairs follows from the cardinality defect. -/
private theorem collision_exists (n : ℕ)
    (bad : (OMA.S_oeis_a394957.sumset n).card < (n/2+2).choose 2) :
    ∃ i k l j : ℕ, i < k ∧ k ≤ l ∧ l < j ∧ j ≤ n/2 ∧
      n.choose i + n.choose j = n.choose k + n.choose l := by
  rw [← OMA.R_oeis_a394957_R1.dom_card] at bad
  unfold OMA.S_oeis_a394957.sumset at bad
  obtain ⟨⟨a,b⟩,hp,⟨c,d⟩,hq,hne,he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to bad
    (f := fun p : ℕ × ℕ => n.choose p.1 + n.choose p.2) (fun p h => Finset.mem_image_of_mem _ h)
  simp only [Finset.mem_filter,Finset.mem_product,Finset.mem_range] at hp hq
  simp only at he
  have ordered (a b c d : ℕ) (hab : a ≤ b) (hb : b ≤ n/2) (hcd : c ≤ d) (hdb : d ≤ b)
      (hn : (a,b) ≠ (c,d)) (eqn : n.choose a+n.choose b = n.choose c+n.choose d) :
      a < c ∧ d < b := by
    by_cases h : d = b
    · subst d
      have hsame : n.choose a = n.choose c := by omega
      have ac := binomStrict.injOn (hab.trans hb) (hcd.trans hb) hsame
      exact (hn (by rw [ac])).elim
    have hdb' : d < b := by omega
    have db := binomStrict (hdb.trans hb) hb hdb'
    refine ⟨?_, hdb'⟩
    by_contra! hca
    have ca := binomStrict.monotoneOn (hcd.trans (hdb.trans hb)) (hab.trans hb) hca
    omega
  rcases le_total d b with h | h
  · obtain ⟨hac,hdb⟩ := ordered a b c d hp.2 (by omega) hq.2 h hne he
    exact ⟨a,c,d,b,hac,hq.2,hdb,by omega,he⟩
  · obtain ⟨hca,hbd⟩ := ordered c d a b hq.2 (by omega) hp.2 h hne.symm he.symm
    exact ⟨c,a,b,d,hca,hp.2,hbd,by omega,he.symm⟩

/-- Huber's span-four middle-pair square family, also treated in PR #112884.
Applying Pascal's recurrence twice converts this case to the span-two identity
in row n + 2. -/
private theorem midpointFour (n i : ℕ) (hn : 400 < n) (half : i+4 ≤ n/2)
    (eqn : n.choose i + n.choose (i+4) = 2*n.choose (i+2)) :
    ∃ d : ℕ, 4 ≤ d ∧ n+4 = d^2 := by
  have lifted : (n+2).choose (i+2) + (n+2).choose (i+4) = 2*(n+2).choose (i+3) := by
    change n.succ.succ.choose i.succ.succ + n.succ.succ.choose i.succ.succ.succ.succ =
      2*n.succ.succ.choose i.succ.succ.succ
    simp only [Nat.choose_succ_succ]
    norm_num only [Nat.succ_eq_add_one, Nat.add_assoc] at eqn ⊢
    omega
  have square := symm2 (n+2) (i+2) (by omega) lifted
  refine ⟨_, ?_, square.symm⟩
  by_contra! h
  have small : n+2 - 2*(i+2) - 2 ≤ 3 := by omega
  have := Nat.pow_le_pow_left small 2
  omega

/-- The bound from PR #112884: the largest entry in a collision is less than
twice the preceding one. The adjacent binomial ratio then bounds its index. -/
private theorem farBound (n i k l j : ℕ) (hik : i < k) (hkl : k ≤ l) (hlj : l < j)
    (hj : j ≤ n/2) (eqn : n.choose i + n.choose j = n.choose k + n.choose l) :
    n+1 < 3*j := by
  cases j with
  | zero => omega
  | succ t =>
    have ht : t ≤ n/2 := by omega
    have hk : n.choose k ≤ n.choose t :=
      (binomStrict (n := n)).monotoneOn (show k ≤ n/2 by omega) ht (by omega)
    have hl : n.choose l ≤ n.choose t :=
      (binomStrict (n := n)).monotoneOn (show l ≤ n/2 by omega) ht (by omega)
    have hi : 0 < n.choose i := Nat.choose_pos (by omega)
    have lt : n.choose (t+1) < 2*n.choose t := by omega
    have prod := Nat.mul_lt_mul_of_pos_right lt (Nat.succ_pos t)
    rw [Nat.choose_succ_right_eq] at prod
    have strict : n.choose t * (n-t) < n.choose t * (2*(t+1)) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using prod
    have := Nat.lt_of_mul_lt_mul_left strict
    omega

/-- The five remaining span-four shapes on a row above 400. -/
def H1 : Prop := ∀ n i k l : ℕ, 400 < n → i < k → k ≤ l → l < i+4 → i+4 ≤ n/2 →
  ¬ (k = i+2 ∧ l = i+2) → n.choose i + n.choose (i+4) = n.choose k + n.choose l →
  ∃ d : ℕ, 4 ≤ d ∧ (n+4 = d^2 ∨ n+3 = d^2 ∨ n+2 = d^2)

/-- Long spans subject to the upper-index bound, excluding the row-52 shape. -/
def H2 : Prop := ∀ n i k l j : ℕ, 400 < n → i < k → k ≤ l → l < j → j ≤ n/2 →
  i+5 ≤ j → n+1 < 3*j → ¬ (j=i+5 ∧ k=i+3 ∧ l=i+4) →
  n.choose i + n.choose j = n.choose k + n.choose l →
  ∃ d : ℕ, 4 ≤ d ∧ (n+4 = d^2 ∨ n+3 = d^2 ∨ n+2 = d^2)

theorem main : H1 → H2 → OMA.R_oeis_a394957_R1.H2 := by
  intro h1 h2 n hn bad
  obtain ⟨i,k,l,j,hik,hkl,hlj,hj,e⟩ := collision_exists n bad
  right; right; right; right
  by_cases hs : j ≤ i+3
  · rcases small_span n i k l j hik hkl hlj (by omega) hs e with
      ⟨_,hh⟩ | ⟨_,_,hh⟩ | ⟨hn',_⟩
    · refine ⟨_, ?_, Or.inr (Or.inr hh)⟩
      by_contra! hl
      have hlow : n-2*i-2 ≤ 3 := by omega
      have := Nat.pow_le_pow_left hlow 2
      omega
    · refine ⟨_, ?_, Or.inr (Or.inl hh)⟩
      by_contra! hl
      have hlow : n-2*i-3 ≤ 3 := by omega
      have := Nat.pow_le_pow_left hlow 2
      omega
    · omega
  · by_cases span : j = i+4
    · subst j
      by_cases mid : k = i+2 ∧ l = i+2
      · obtain ⟨rfl, rfl⟩ := mid
        obtain ⟨d, hd, square⟩ := midpointFour n i hn hj (by simpa [two_mul] using e)
        exact ⟨d, hd, Or.inl square⟩
      · exact h1 n i k l hn hik hkl hlj hj mid e
    · apply h2 n i k l j hn hik hkl hlj hj (by omega) (farBound n i k l j hik hkl hlj hj e) _ e
      rintro ⟨rfl, rfl, rfl⟩
      have h52 := ((type311_iff n i (by omega)).mp e).1
      omega

end OMA.R_oeis_a394957_R1_H2_R2

