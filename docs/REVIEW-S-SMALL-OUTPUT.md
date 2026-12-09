# Audit note: the small-coordinate output estimate

This is an audit of [S-SMALL-OUTPUT.md](S-SMALL-OUTPUT.md), not a proof of the
estimate.  The document gives a paper-level proof of

```text
||P_(0,rho] T_N P_[1/2,B]|| / S(N)
  << sqrt(B) (sqrt(rho) + N^(-1/4) (log N)^2).
```

## Checked interfaces

The Lean declarations named in the proof exist:

- `original_residual_compression_zero_on_half_line`
  ([LiLiuOneSided.lean](../lean/paper/src/LiLiuOneSided.lean));
- `appendixBand_original_representation` and
  `original_residual_trace_inner`
  ([LiLiuBandThreshold.lean](../lean/paper/src/LiLiuBandThreshold.lean));
- `residual_matrix_green_load`
  ([WeightedGreenWindow.lean](../lean/paper/src/WeightedGreenWindow.lean));
- `lambdaSum` ([Identity.lean](../lean/paper/src/Identity.lean)).

These are the correct interfaces for passing from the Riesz density to the
original Hardy operator and for the arithmetic-minus-model expansion.

## Paper-level steps that still need independent checking

1. **Input reduction.**  The subtraction of a bump `chi` of integral one and
   the claim that the difference is invisible to `T_N` rely on the half-line
   compression theorem.  The support and normalization of `chi` should be
   checked against the theorem's hypotheses.
2. **Output approximation.**  The density `d` is approximated by a compactly
   supported smooth function and corrected by a bump of small mass.  The
   constants in the `W_N`-energy estimate need a line-by-line check.
3. **Sieve lemma.**  The "two linear forms" upper-bound sieve is the largest
   unformalized input.  In particular, the lower bound for `G(z)`, the
   `O(z^8)` error, and the choice `z=H^{1/16}` should be checked for
   uniformity in `k` and `N`.
4. **Prime-power counting.**  The count of `m` and `kN+s m` that are proper
   prime powers is asserted with derivative/root estimates; this needs an
   explicit enumeration argument.
5. **Final decomposition.**  The document itself ends by saying the two
   global estimates are still unproved.  This block is therefore not a proof
   of (S), only a reduction of one compact block.

## Verdict

The note is a credible paper-level reduction, and its Lean interfaces are
real.  It is not formalized, and the sieve/prime-power estimates are the
first places to audit before spending Lean time.  A useful next deliverable
is a standalone lemma statement for the sieve input with all constants
explicit.
