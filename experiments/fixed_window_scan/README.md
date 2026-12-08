# Frozen smooth f: free versus K-eliminated Green optimum

Baseline: commit a26775b.

Fixed f: the five frozen bump coefficients (support u in [1e-4, 0.1]).
g is a P1-FEM/profile on (1/2, B).  The same Green energy norm is used for both
columns, and both are divided by S(N).

- free: optimize the full signed matrix element Theta_P - Theta_K, i.e.
  use Car + Cmd.
- K-elim: impose the single constraint sum_k S(kN) J_k(f,g)=0, i.e. project
  Car onto the orthogonal complement of Cmd.

Data: [fixed_window_scan.csv](data/fixed_window_scan.csv).

## Results

| N | B | free | K-elim | K-elim/free |
|---:|---:|---:|---:|---:|
| 40022 | 1.00 | 3.886313e-4 | 3.631660e-4 | 0.9345 |
| 40022 | 1.20 | 1.363972e-3 | 1.304132e-3 | 0.9561 |
| 40022 | 1.89 | 1.756513e-3 | 1.729373e-3 | 0.9845 |
| 40022 | 2.20 | 6.976523e-3 | 6.937737e-3 | 0.9944 |
| 40022 | 4.20 | 1.987407e-2 | 1.984262e-2 | 0.9984 |
| 90014 | 1.00 | 3.409057e-4 | 2.247013e-4 | 0.6591 |
| 90014 | 1.20 | 6.203942e-3 | 6.135362e-3 | 0.9889 |
| 90014 | 1.89 | 8.977634e-3 | 8.969458e-3 | 0.9991 |
| 90014 | 2.20 | 9.778626e-3 | 9.770682e-3 | 0.9992 |
| 90014 | 4.20 | 1.365324e-2 | 1.365304e-2 | 1.0000 |
| 90026 | 1.00 | 6.392449e-4 | 6.272654e-4 | 0.9813 |
| 90026 | 1.20 | 2.735187e-3 | 2.733962e-3 | 0.9996 |
| 90026 | 1.89 | 3.731102e-3 | 3.728936e-3 | 0.9994 |
| 90026 | 2.20 | 9.107757e-3 | 9.100191e-3 | 0.9992 |
| 90026 | 4.20 | 1.548738e-2 | 1.547828e-2 | 0.9994 |

At B=1 the K-elim column reproduces the old Green comparison for the same f:
90014 gives 2.247013e-4 versus the old 2.26684e-4; 90026 gives 6.272654e-4
versus 6.27898e-4.  The small difference is the different g discretisation.

## Reading

- The earlier claim that K elimination costs 3-6x at B=1 was based on using
  Car only for the free value.  With the full operator Car+Cmd the true loss is:
  90014 34%, 40022 6.6%, 90026 1.9%.  Only 90014 has a significant narrow-
  window K cost.
- At B=1.2 the ratios are 0.956 (40022), 0.989 (90014), 1.000 (90026); by
  B=2.2 all are at least 0.994.  The single K constraint is nearly free on the
  wider class.
- The first support expansion B=1 -> 1.2 still gives a large gain:
  90014 K-elim 2.25e-4 -> 6.14e-3, 40022 3.63e-4 -> 1.30e-3,
  90026 6.27e-4 -> 2.73e-3.
- B=1.89 -> 2.2 adds the second shift group: 40022 and 90026 both make a large
  step; 90014 is already close to its B=2.2 value at B=1.89.
- B=4.2 is still increasing, not flat.  The free values 1.99e-2, 1.37e-2,
  1.55e-2 remain below the old discrete 2.6%/2.5%, so support expansion alone
  does not yet recover the discrete reference.

## Next

See [README_B82.md](README_B82.md): at fixed f and B=8.2 the new-moduli scan
gives Q_N/S = 0.0253, 0.0090, 0.0326, 0.0067, 0.0057, 0.0088, 0.0054 on
20010/30030/40022/50050/60060/75000/100002, and the dominant shift is not
universal (k=1,4,2,6, ... depending on N).

This is a numerical scan, not a Lean proof.
