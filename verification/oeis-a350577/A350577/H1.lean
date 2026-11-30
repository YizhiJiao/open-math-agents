import A350577.H1FromNonvanishing
import Main

/-!
# The prime estimate for A350577

`Main` is the verified Dirichlet GRH development. Its public half-plane
nonvanishing theorem supplies the input to the contour argument.

* [Compact GRH source, public declarations](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean)
* [Independent verification](https://math.mit.edu/~drew/grh/)
-/

theorem A350577.prime_estimate : OMA.R_oeis_a350577_R1.H1 := by
  apply A350577.H1_of_nonvanishing
  intro q inst χ hχ z hz
  exact LFunction_ne_zero_of_half_lt_re q χ z hz (Or.inl hχ)

theorem OMA.solution : type_of% @OMA.S_oeis_a350577.main :=
  OMA.R_oeis_a350577_R1.of_prime_estimate A350577.prime_estimate
