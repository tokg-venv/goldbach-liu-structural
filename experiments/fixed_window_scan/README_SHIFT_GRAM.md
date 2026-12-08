# Shift Gram matrix and K-projection cross terms

Baseline: commit ed35e1e; frozen f, B=8.2, eight shift groups.

For each modulus, the eight group functionals are restricted to the subspace
sum_k S(kN)J_k=0.  G_ij is their Gram matrix in the Green norm.  With
q=Q_N/S(N), q^2 = 1^T G 1.

- cross_pre: sum_{i != j} of the Gram entries before imposing the constraint.
- cross_correction: the change from projecting onto the constraint subspace.
- cross_post: value after projection; the reported fraction is
  (q^2-tr G)/q^2 = cross_post/q^2.

Data: [shift_gram.csv](data/shift_gram.csv).

## Cross-term table

| N | q | cross_pre | correction | cross_post | cross fraction |
|---:|---:|---:|---:|---:|---:|
| 30030 | 9.001455e-3 | +1.715496e-7 | -7.705e-10 | +1.707792e-7 | +13.93% |
| 60060 | 5.711734e-3 | -3.841313e-7 | +4.281e-10 | -3.837032e-7 | -68.92% |
| 40022 | 3.261791e-2 | +5.776082e-7 | -1.596e-9 | +5.760117e-7 | +51.16% |
| 100002 | 5.412310e-3 | -1.742955e-7 | +1.486e-10 | -1.741469e-7 | -83.63% |

The cross fractions reproduce the supplied Gram values.  The projection
correction is only 0.09%-0.45% of the pre-projection cross term.  Therefore the
30030 -> 60060 sign flip is almost entirely a property of the signed sources
themselves, not of the zero-K projection.

## Analytic formula check

With H(x)=int_{1/2}^x W_N(t)^-1 dt and

    formula_pre = sum_{i<j} (int H dmu_i)(int (H(B)-H) dmu_j)/H(B),

the numerical cross_pre is

    cross_pre = 4 pi * formula_pre

for all four moduli (formula/pre = 0.07957; pair correlation 0.9999999).
The factor 4 pi is the common normalization of the Riesz representative.

## Moments

Full values are in the CSV.  Here A_k=int H dmu_k and
B_k=int (H(B)-H) dmu_k.

| N | k | A_k | B_k |
|---:|---:|---:|---:|
| 30030 | 1 | -2.704e-4 | -7.267e-5 |
| 30030 | 2 | +4.997e-4 | +2.359e-5 |
| 30030 | 3 | -9.025e-4 | -1.551e-5 |
| 30030 | 4 | -1.806e-3 | -1.452e-5 |
| 30030 | 5 | +1.520e-5 | +7.205e-8 |
| 30030 | 6 | -7.645e-4 | -1.575e-6 |
| 30030 | 7 | -1.149e-3 | -9.922e-7 |
| 30030 | 8 | +1.412e-3 | +1.623e-7 |
| 60060 | 1 | +1.509e-4 | +4.079e-5 |
| 60060 | 2 | -9.252e-4 | -4.371e-5 |
| 60060 | 3 | -6.829e-5 | -1.266e-6 |
| 60060 | 4 | -3.853e-4 | -3.180e-6 |
| 60060 | 5 | +1.711e-3 | +7.158e-6 |
| 60060 | 6 | -8.140e-4 | -1.683e-6 |
| 60060 | 7 | +7.572e-4 | +6.757e-7 |
| 60060 | 8 | +1.028e-3 | +1.214e-7 |

The sign change is already visible in the first two B moments: B1,B2 are
(-7.3e-5,+2.4e-5) for 30030 but (+4.1e-5,-4.4e-5) for 60060.

## Dominant pairs

The largest formula_pre pair terms are:

- 30030: (3,4) +2.97e-8, (2,3) -1.75e-8, (2,4) -1.64e-8,
  (1,2) -1.44e-8, (1,3) +0.95e-8; sum +1.365e-8.
- 60060: (2,5) -1.59e-8, (1,2) -1.59e-8, (2,4) +0.71e-8,
  (5,6) -0.69e-8, (4,5) -0.66e-8; sum -3.06e-8.
- 40022: (2,3) +1.73e-8, (5,6) +0.97e-8, (3,5) +0.81e-8,
  (3,6) +0.67e-8; sum +4.60e-8.

For 30030 the positive total is a near-cancellation of several sizeable pairs,
not one dominant pair.  For 60060 two negative terms, (2,5) and (1,2), already
carry most of the sign.  These are the first analytic objects to estimate.

## Scope

This is finite-element/frozen-window evidence, not a proof of the asymptotic
S hypothesis.  No high-T matrix was rebuilt.
