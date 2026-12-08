# h6 block calibration for the fitted smooth window

Baseline: commit 0221ae2 (after fixing the legacy GFun endpoint jumps).

The reference h6 positive control (N=194, alpha=0.06, beta=1/8, T=40,
dt=0.0125) matches the arithmetic side to 1.14e-7, so the h6 pipeline itself
is validated on the reference windows.

This note records the same check for the fitted smooth f and the explicit g
supported in (0.9,1), with J_f(g)=0.

## Arithmetic P block

For N=194 and this pair of separated windows, the positive shifts are outside
the support; the only surviving coprime negative shifts are (m,N-m)=(3,191) and
(13,181). With the frozen fitted coefficients,

    Theta_P = 0.00018751783893*g(191/194) + 0.00001036076345*g(181/194)
            = -2.920754112031854e-06.

This reproduces the previously reported arithmetic rhs -2.9207541123689333e-06
to 3e-16, so the single-shift range and sign are not the source of the
mismatch.

## h6 parts

Using h6.lib.bilinear(..., return_parts=True) on the same f,g:

| block | value |
|---|---:|
| Theta_P | -2.920754112e-06 |
| h6 P | +6.197454384e-07 |
| P - Theta_P | +3.540499550e-06 |
| h6 D | -2.695765791e-06 |
| h6 K | +5.664779543e-06 |
| h6 lhs | +8.980290772e-06 |

For separated supports and J_f(g)=0 the target is P=Theta_P, D=0, K=0.
None of the three is zero at this precision. The P discrepancy (3.54e-6) is
larger than the total arithmetic value, and D/K are of the same order.

## Interpretation

- The h6 positive control rules out a generic h6 sign/normalization error.
- The custom f is a sum of five real bumps with negative coefficients; the
  custom g is g0 - c*g1 with c chosen to make J_f(g)=0. The discrepancy is
  specific to this pair.
- Next: feed the same f,g through h6's dense dense_M path and compare P,D,K with
  bilinear; if they agree, inspect whether the custom g meets the theorem's
  support/zero-moment hypotheses.

## Scope

Numerical calibration record, not a Lean proof. No matrices were rebuilt.
