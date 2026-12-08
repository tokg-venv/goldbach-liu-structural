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

The first rows above used the old default Hurwitz prefix 64.  At t=640 that
prefix is not accurate: the pointwise L'/L error reaches O(24) on the same
grid.  The corrected scan uses prefix 384 and 768, Riesz quadrature with 1600
panels, T=320/480/640:

| T | P (prefix 768) | P - Theta_P | prefix 384 vs 768 | g retention |
|---:|---:|---:|---:|---:|
| 320 | -1.185511689e-06 | +1.735242735e-06 | 7.6e-18 | 99.020% |
| 480 | -2.720523591e-06 | +2.002308338e-07 | 2.2e-18 | 99.910% |
| 640 | -2.910553876e-06 | **+1.020054837e-08** | 8.3e-18 | 99.987% |

At T=640, prefix 384/768 and panel 400/1600 give differences of 8.3e-18 and
2.5e-14 respectively, so the high-frequency evaluation is stable.  The
corrected P640 residual is 1.02e-8, not the previous 5.36e-7; the previous value
was contaminated by the short Hurwitz prefix.

The T=40 table in the earlier note was dominated by g-tail truncation.  At
T=40, halving dt from 0.0125 to 0.00625 changes P-Theta only from 3.5405e-6 to
3.5083e-6, so the dt step is not the main cause at that T.

## K block with the (2.12) factor formula

The K contribution is computed from

    K_N(s, zbar) = S(N) (pi/N)^w P_N(w) zeta(1-w) X1(s) X1(zbar),
    w = s + zbar,
    X1(u) = Gamma(3/4-u/2)/Gamma(3/4+u/2),

with X1 evaluated from a loggamma difference, P_N from num_core.logPN_batch
(the exp1 tail), and the Toeplitz product FFT-based at large T.  The T=40
direct and FFT values agree exactly.

| T | K_T (X=3e4 for T>=320) |
|---:|---:|
| 40 | +5.664780757e-06 |
| 320 | -4.881949120e-06 |
| 480 | +5.546069879e-07 |
| 640 | +2.013606463e-09 |

The T=40 value is the independent small-T regression: the old h6 K and the
factor formula agree to 1.2e-12.  At T=320 the X variation 1e4 -> 3e4 changes K
by only 1.7e-12, so the exp1 prime-tail model is not the limiting error there.
K_T decreases to 2.5e-9 at T=640, consistent with the separated-support/zero-
model target.

## Status

- The arithmetic Theta_P and the two surviving shifts are confirmed.
- The P-block disagreement at T=40 is explained by the finite-t tail of this
  particular g; the corrected high-T value is 1.02e-8.
- The high-frequency Hurwitz prefix and Riesz panel count are now controlled;
  T=1280 is not needed yet for the P block.
- K is now evaluated by the stable (2.12) factor formula:
  T=640 gives K=2.0e-9, and the X variation at T=320 is 3.5e-17.
- Next is D, using the same high-T vectors and checking that its absolute
  residual goes to zero.
- The exact g definition, c, J_f(g), and the high-T scans are recorded in
  [high_t_p_scan.py](high_t_p_scan.py), [k_t_scan.py](k_t_scan.py), and their
  CSV files.

This is a numerical calibration record, not a Lean proof.

## Regression baseline

The N=194 frozen-window calibration is now a regression target.
[dk_regression_baseline.csv](data/dk_regression_baseline.csv) records the
independent D scan and the corrected-FFT K values at T=40/320/480/640.  At
T=640 the total residual is 1.1233e-8, i.e. 0.385% of |Theta_P|.

