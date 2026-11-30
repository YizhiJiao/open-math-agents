# Infinitely many primes with balanced binary suffixes

OEIS A350577 asks whether infinitely many primes have at least as many ones as zeros in every suffix of their binary expansion. This repository contains a complete Lean proof. [OEIS A350577](https://oeis.org/A350577)

The entry point proves the prime-counting estimate `A350577.prime_estimate : OMA.R_oeis_a350577_R1.H1` and the exact catalog statement `OMA.solution : type_of% @OMA.S_oeis_a350577.main`. Both declarations have no hypotheses. Their axiom audits list only `propext`, `Classical.choice`, and `Quot.sound`. [Proof entry point](A350577/H1.lean#L14) · [Single-file proof](proofs/oeis-a350577.lean) · [Kernel audit](verification/lean-kernel.log)

The formal proof uses the verified Dirichlet GRH theorem that a nonprincipal Dirichlet $L$-function has no zero at any point with real part greater than 1/2. The one-page written proof gives a second argument using equation (3.2) of Thorner and Zaman. [GRH declaration](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact/src/Main.lean#L8) · [Written proof (PDF)](proof.pdf) · [Thorner and Zaman, p. 7](https://arxiv.org/pdf/2108.10878v2#page=7)

## Mathematical argument

Put $x=2^{5s}$ and $q=2^{2s}$. For $s\ge 2$, a prime power up to $x$
that is congruent to $-1$ modulo $q$ must itself be prime. The H1 bound is
therefore equivalent to a von Mangoldt weight of at least $x/(4\varphi(q))$
in the progression. The proof uses character orthogonality and the weight
$1-n/x$. The principal character contributes at least $27x/100$.

For a nonprincipal character, the zero-free half-plane and a disk estimate
for the logarithmic derivative justify shifting the weighted Perron integral
to real part $11/20$. Each twist contributes at most
$Cx^{11/20}(1+\log(2q))$ in absolute value, with $C$ independent of the
character, the modulus and the cutoff. There are at most $q$ characters.
Since $2/5+11/20=19/20<1$, their total error is eventually at most $x/50$.
This leaves $27x/100-x/50=x/4$ before division by $\varphi(q)$, proving H1.
The previously verified binary counting argument then proves infinitude.

## Reproduce the verification

Use Lean 4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`,
and the compact GRH source at `72fead102f663d5c7a407964a13dc0cf9d977207`.
The compact cache branch at `5ba920829cb7286b51f4d233b493f5b1287bf51b`
has the same Lean source tree `b834f80c6399db99d54ce171ba541c4a95a4f90f`.
Its documentation describes how to restore and verify the compiled library.
[Cache instructions](https://github.com/leanprover-community/riemann-hypothesis/blob/5ba920829cb7286b51f4d233b493f5b1287bf51b/CACHE.md)
· [Independently checked public theorem](https://math.mit.edu/~drew/shortgrh/)

From this directory, run the following with Python 3
and the paths to that toolchain and restored project.

```text
python A350577/verify.py --lean PATH_TO_LEAN --packages GRH_PROJECT/.lake/packages --grh-lib GRH_PROJECT/.lake/build/lib/lean --oma-repo upstream --build-dir build
```

The script checks the two original Git blobs, builds the
modules, checks the exact target types, and inspects the axioms of the imported
nonvanishing theorem, H1 and the original result. It also combines the application
into one Lean file and independently checks that file. The resulting
`verification.json` identifies the toolchain, sources, compiled GRH entry point,
and exported file by hash.

## Left to Solve submission

The upstream checker accepted the reduction in PR #128151. The full proof imports the GRH library as `Main`. Left to Solve’s submission checker permits only Mathlib imports after the assigned first import and rejects this file at the import check. The independent Lean verification above includes that dependency. [Original PR](https://github.com/lefttosolve2/open-math-agents/pull/128151) · [Upstream reduction check](https://github.com/lefttosolve2/open-math-agents/actions/runs/46331475149) · [Full-proof site precheck](verification/website-precheck.json)

The original statement and reduction are included at their verified Git blob hashes. [Verification record](verification/lean-kernel.json) · [Source credits](NOTICE) · [License](LICENSE)
