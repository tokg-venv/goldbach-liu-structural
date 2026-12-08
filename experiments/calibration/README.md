# h6 block calibration for the fitted smooth window

Baseline: commit 5aa1a77 (after fixing the legacy GFun endpoint jumps).

The reference h6 positive control matches its arithmetic side to 1.14e-7. This
note records the same check for the fitted smooth f and the explicit g
supported in (0.9,1), with J_f(g)=0.

## Exact calibration inputs

The executable definitions are in [windows.py](windows.py):

    f       = the five-bump frozen window from experiments/smooth_window
    f support = [1e-4, 0.1]

    g0(u) = bump(u; 0.9, 1.0)
    g1(u) = bump(u; 0.9, 0.95)
    c     = J_f(g0) / J_f(g1)
    g     = g0 - c*g1
    V_h(u) = sqrt(u)*(h(u)/2 - u*h'(u))

With the recorded integration settings:

    c = 2.119859617483785
    J_f(g) = 1.55e-20
    g(191/194) = 0.026001696426
    g(181/194) = -0.752505969722

The arithmetic P block is

    Theta_P = 0.00018751783893*g(191/194)
            + 0.00001036076345*g(181/194)
            = -2.920754424681425e-06.

This matches the previous arithmetic rhs to about 3e-13; the remaining
difference is the numerical choice of c/J quadrature, not a range/sign error.

## Riesz norm retention on the finite t grid

Full squared norms: ||v_f||^2 = 1.9743643965e-4,
||v_g||^2 = 128.8214859605.  Finite retention is dt*sum|v|^2 divided by the
full norm.

| T | f retention | actual g retention |
|---:|---:|---:|
| 20 | 99.448% | 0.036% |
| 40 | 99.986% | 0.974% |
| 80 | 99.9999% | 16.874% |
| 160 | 100.0000% | 74.959% |
| 320 | 100.0000% | 99.020% |
| 640 | 100.0000% | 99.987% |

The actual g is much more high-frequency than the generic upper-bound profile:
at T=40 it keeps only 0.97% of its Riesz norm.  Therefore the previous T=40
block table was measuring a strongly truncated g, not a failure of the
continuous identity.

## P block versus Theta_P

The P block is computed directly from the 48 odd characters; no dense_M is
used.

| T | P | P - Theta_P |
|---:|---:|---:|
| 20 | -1.3852868e-05 | -1.0932114e-05 |
| 40 | +6.1974427e-07 | +3.5404987e-06 |
| 80 | +1.2614444e-04 | +1.2906520e-04 |
| 160 | +1.5467173e-05 | +1.8387928e-05 |
| 320 | -1.1855113e-06 | +1.7352431e-06 |
| 640 | -2.3849909e-06 | +5.3576350e-07 |

The T=40 table in the earlier note was therefore dominated by g-tail
truncation.  At T=640, where g keeps 99.987% of its norm, P-Theta has fallen to
5.36e-7 and is still moving.  At T=40, halving dt from 0.0125 to 0.00625 changes
P-Theta only from 3.5405e-6 to 3.5083e-6, so the dt step is not the main cause
at that T.

## Status

- The arithmetic Theta_P and the two surviving shifts are confirmed.
- The P-block disagreement at T=40 is explained by the finite-t tail of this
  particular g; it is not yet evidence against the continuous identity.
- A larger T (or an analytic tail correction) is required before interpreting
  D and K residuals.
- The exact g definition, c, J_f(g), and norm-retention script are now recorded.

This is a numerical calibration record, not a Lean proof.
