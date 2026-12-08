# Frozen smooth f: free versus K-eliminated Green optimum

Baseline: commit 0491291.

Fixed f: the five frozen bump coefficients (support u in [1e-4, 0.1]).
g is a P1-FEM/profile on the physical interval (1/2, B). For every cell the
same Green energy norm is used, and both columns are divided by S(N).

- free: optimize the full signed matrix element Theta_P - Theta_K over g.
- K-elim: impose the single constraint sum_k S(kN) J_k(f,g)=0, then optimize.

The model row is built directly from the fixed f values; it is not a per-k
constraint. Kmax = ceil(0.1+B)-1.

Data: [fixed_window_scan.csv](data/fixed_window_scan.csv).

## Results

| N | B | free | K-elim | K-elim/free |
|---:|---:|---:|---:|---:|
| 40022 | 1.00 | 1.939385e-3 | 3.631660e-4 | 0.187 |
| 40022 | 1.20 | 2.428665e-3 | 1.304132e-3 | 0.537 |
| 40022 | 1.89 | 2.758476e-3 | 1.729373e-3 | 0.627 |
| 40022 | 2.20 | 7.211628e-3 | 6.937737e-3 | 0.962 |
| 40022 | 4.20 | 1.994321e-2 | 1.984262e-2 | 0.995 |
| 90014 | 1.00 | 1.359793e-3 | 2.247013e-4 | 0.165 |
| 90014 | 1.20 | 6.889411e-3 | 6.135362e-3 | 0.891 |
| 90014 | 1.89 | 9.339964e-3 | 8.969458e-3 | 0.960 |
| 90014 | 2.20 | 1.017517e-2 | 9.770682e-3 | 0.960 |
| 90014 | 4.20 | 1.395767e-2 | 1.365304e-2 | 0.978 |
| 90026 | 1.00 | 1.831392e-3 | 6.272654e-4 | 0.343 |
| 90026 | 1.20 | 3.467026e-3 | 2.733962e-3 | 0.789 |
| 90026 | 1.89 | 4.406916e-3 | 3.728936e-3 | 0.846 |
| 90026 | 2.20 | 9.333780e-3 | 9.100191e-3 | 0.975 |
| 90026 | 4.20 | 1.564755e-2 | 1.547828e-2 | 0.989 |

At B=1, K-elim reproduces the old Green comparison for the same f:
90014 gives 2.247013e-4 versus the old 2.26684e-4; 90026 gives 6.272654e-4
versus 6.27898e-4. (The small difference is the different g discretisation.)

## Reading

- At B=1 the K constraint is expensive: K-elim/free is 0.165 (90014), 0.187
  (40022), 0.343 (90026). The narrow-window weakness is therefore not only the
  narrow support; enforcing the single K constraint suppresses the optimum by
  a factor of 3 to 6.
- The first support expansion B=1 -> 1.2 already gives a large gain, especially
  for 90014 (K-elim 2.25e-4 -> 6.14e-3). B=1.2 -> 1.89 adds less; the second
  group B>=2.2 adds another large step for 40022/90026.
- Once B>=2.2, free and K-elim agree to 4-6%, so the single K constraint is
  almost free on the wider class. At B=4.2 the optimum is still only 1.4-2.0%
  of S, far below the old discrete 2.6%/2.5%, so support up to 4.2 alone does
  not recover the discrete reference.
- Both columns increase with B, as expected from zero extension.

## Suggested next step

The B=1 -> 1.2 gain points at the first Lambda(m)Lambda(N-m) block. For the
best g at B=1.2, print the signed contribution of each shift group; that will
show whether one k dominates or several small terms add up. The free/K-elim gap
also belongs to the same table: it is large only in the narrow B=1 cell.

This is a numerical scan, not a Lean proof.
