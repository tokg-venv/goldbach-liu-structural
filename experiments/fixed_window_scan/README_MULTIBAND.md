# Multi-band cumulative-source lower bound: first implementation

Fixed output window: the fitted five-bump f.  Input bands are the disjoint
intervals [1,2), [2,4), ..., [64,128) in the physical variable u.  For each
band the cumulative source masses of the shift groups are used on the gaps
between supports; the same two-parameter least-squares bound as in the
calibrated gap bound is applied.

This is a first numerical implementation of disproof route 3.  It is not yet
the sharp multi-band inequality from the handoff.  The initial K=0 band
[0.5,1) contributes zero by itself (its only gap has F=0), and the K=1,2
bands are nearly zero because the free constant a can absorb an almost
constant cumulative source.  The larger bands are the informative ones.

## Current output

F_k is the normalized cumulative arithmetic-minus-model mass (divided by
S(N)); the handoff-style column is
`sum_b (1/K_b) sum_{K_b<=k<2K_b} |F_k/k|^2`.

| N | q_multiband | handoff-style M |
|---:|---:|---:|
| 30030 | 4.0237e-3 | 2.9373e-7 |
| 60060 | 3.0769e-3 | 7.4849e-8 |
| 120120 | 1.7807e-3 | 1.9793e-7 |
| 240240 | 1.6908e-3 | 8.0626e-8 |

Per-band values are in [multiband_accumulation.csv](data/multiband_accumulation.csv).

## Reading

- All four sampled values are positive, but the sequence is not monotone:
  it drops at 60060, rebounds at 120120, and drops again at 240240.
- The K=4,8,16,32,64 bands dominate; K=0,1,2 are essentially zero.
- With only four moduli, this neither establishes a uniform positive
  subsequence nor proves decay.  It is a finite diagnostic, not the handoff
  inequality.

## Next corrections

1. Add the exact handoff normalization and constant for
   `(1/K_b) sum |F_k/k|^2`, including the singular-series factor.
2. Extend the band grid to the `N^A` range used in the handoff.
3. Add more moduli on a predeclared doubling family before drawing any
   asymptotic conclusion.

This is a numerical prototype, not a proof.
