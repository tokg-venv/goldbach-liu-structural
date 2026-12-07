# Old bump, fitted smooth window, and Green comparison

Baseline: commit f856022 / cfb862c.

The crossing experiment showed that the two leading output directions have
overlap 0.725, but the fixed bump in experiments/fixed_window was nearly
orthogonal to them.  This directory measures that directly and tries to fit a
real smooth f on (0,1/2) using only 90014 and 90026, then tests 40022.

## Physical window convention

For a real window f supported in (0,1/2):

    V_f(u) = sqrt(u) (f(u)/2 - u f'(u)),

    c_N(tau) proportional to V_f(e^{-tau}/N) / sqrt(W_N(tau)),

    W_N(tau) = e^{2 alpha tau} + e^{2 beta tau}.

The coefficient vector is normalized in the target admissible basis before
computing overlaps or scores.

## 1. Old fixed bump

The old bump is f(u)=bump(Nu,N/20,N/10), support [1/20,1/10].  Its normalized
output vector is almost orthogonal to the leading three singular directions:

| N | projection on first 3 output directions | zero-K value | own value | ratio |
|---:|---:|---:|---:|---:|
| 90014 | 0.0790 | 0.01203 | 0.14777 | 8.14% |
| 90026 | 0.0708 | 0.01286 | 0.13870 | 9.27% |
| 40022 | 0.0778 | 0.01547 | 0.16602 | 9.32% |

So the weak Green score of the old bump is explained by the bump itself being
nearly orthogonal to the leading output subspace, not only by the restricted
input support.

## 2. Fitted smooth f

Basis supports (all inside (0,0.1), so the single-shift Green formula applies):

    (1e-4,1e-3), (1e-3,0.01), (0.01,0.03), (0.03,0.06), (0.06,0.1).

The five coefficients were selected on 90014 and 90026 by a deterministic
random search plus a local refinement, maximizing min(zero-K ratio) on the two
training moduli.  They were frozen before evaluating 40022.

Coefficients:

    0.98784, 0.15437692, -0.01777036, -0.00404215, -0.00279045

Results with the same discrete zero-K score:

| N | role | projection on first 3 directions | zero-K value | own value | ratio |
|---:|---|---:|---:|---:|---:|
| 90014 | train | 0.1230 | 0.02635 | 0.14777 | 17.83% |
| 90026 | train | 0.1945 | 0.02473 | 0.13870 | 17.83% |
| 40022 | held-out test | 0.1764 | 0.04118 | 0.16602 | 24.80% |

The held-out modulus does not degrade: it is actually 24.8%, higher than both
training ratios.  But this is still far from the 75% cross-transport reference.
A real smooth f supported below 0.1N can capture only part of the leading
complex output subspace; this is a statement about this small bump basis, not a
no-go theorem for all smooth windows.

## 3. Green comparison

For the same fitted f, the single-shift Green optimum with g in [1/2,1] and
zero model moment gives:

| N | Q_green / S | discrete fitted / S | Green / discrete |
|---:|---:|---:|---:|
| 90014 | 0.0002267 | 0.026346 | 0.860% |
| 90026 | 0.0006279 | 0.024728 | 2.539% |

This is much smaller, but it is not an apples-to-apples comparison: Green
restricts g to [1/2,1] and uses the single-shift arithmetic identity, whereas
the discrete reference allows the full A=2 input band.  It does show that the
present single-shift Green optimization loses most of the signal; a fair Green
comparison needs multi-shift terms or a wider g support.

## Files

- smooth_window.py -- old bump, fit, and Green comparison;
- data/smooth_window.csv -- old bump and fitted-window rows;
- data/green_compare.csv -- Green values;
- data/summary.json -- frozen coefficients and supports.

Run:

    .venv/bin/python experiments/smooth_window/smooth_window.py

## Caveats

- Numerical experiment, not a Lean proof.
- f is real and compactly supported; the leading singular vectors are complex.
  The small real basis may be insufficient, and that is a possible explanation
  for the gap to 75%.
- 40022 is a genuine held-out test for the frozen coefficients; it was not used
  in the fit.
