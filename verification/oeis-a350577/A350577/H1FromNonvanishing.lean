import A350577.ErrorBudget
import A350577.ProgressionWeight
import A350577.TwistBound

/-!
# The H1 prime estimate from the Dirichlet zero-free half-plane

The principal term contributes at least `27x/100`. Summed over all
nonprincipal characters, the shifted Perron integrals eventually cost at most
`x/50` when `x = 2^(5s)` and `q = 2^(2s)`. The resulting lower bound is
`x/(4φ(q))`, the precise bound required by H1.
-/

namespace A350577

open Filter

/-- The only analytic input is right-half-plane nonvanishing for nonprincipal
Dirichlet characters. -/
theorem H1_of_nonvanishing
    (nonvanishing : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ z : ℂ, 1 / 2 < z.re → χ.LFunction z ≠ 0) :
    OMA.R_oeis_a350577_R1.H1 := by
  obtain ⟨C, hC, htwist⟩ := uniform_smoothedTwist_bound nonvanishing
  apply h1_iff_quarter_chebyshev.mpr
  obtain ⟨S, hS⟩ := eventually_atTop.1 (eventual_twist_error C hC)
  refine ⟨max 2 S, ?_⟩
  intro s hs
  have hs2 : 2 ≤ s := by omega
  let x : ℕ := 2 ^ (5 * s)
  let q : ℕ := 2 ^ (2 * s)
  let B : ℝ := C * (x : ℝ) ^ (11 / 20 : ℝ) * (Real.log (2 * (q : ℝ)) + 1)
  have : NeZero q := ⟨by dsimp [q]; positivity⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.one_le_pow (2 * s) 2 (by decide))
  have hlog : 0 ≤ Real.log (2 * (q : ℝ)) := Real.log_nonneg (by linarith)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hχ (χ : DirichletCharacter ℂ q) (hne : χ ≠ 1) : ‖smoothedTwist x χ‖ ≤ B :=
    htwist x q χ hne (Nat.one_le_pow (5 * s) 2 (by decide))
  have hfourier := smoothedOddChebyshevWeight_sub_le_totient_mul_chebyshevWeight
    x (2 * s) (by omega) hB hχ
  have hprincipal := smoothedOddChebyshevWeight_lower_bound s hs2
  have herr : (q : ℝ) * B ≤ (2 : ℝ) ^ (5 * s) / 50 := by
    simpa only [q, B, x, Nat.cast_pow, Nat.cast_ofNat] using hS s (by omega : S ≤ s)
  change smoothedOddChebyshevWeight x - (q : ℝ) * B ≤
    (q.totient : ℝ) * chebyshevWeight x q at hfourier
  change (27 / 100 : ℝ) * (2 : ℝ) ^ (5 * s) ≤ smoothedOddChebyshevWeight x at hprincipal
  change (2 : ℝ) ^ (5 * s) / 4 ≤ (q.totient : ℝ) * chebyshevWeight x q
  linarith

end A350577
