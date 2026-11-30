import A350577.CharacterSum
import Mathlib.Analysis.Complex.ExponentialBounds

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
