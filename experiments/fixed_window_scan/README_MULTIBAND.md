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

| N | q_multiband | handoff-style M |
|---:|---:|---:|
| 30030 | 4.0237e-3 | 7.7037e-6 |
| 60060 | 3.0769e-3 | 1.9631e-6 |
| 120120 | 1.7807e-3 | 5.1911e-6 |
| 240240 | 1.6908e-3 | 2.1146e-6 |

The handoff column is the uncentered diagnostic
`sum_b (1/K_b) sum_{K_b<=k<2K_b} |F_k/k|^2`, with the same cumulative
masses.  It is not yet normalized by S(N), so it is only a shape diagnostic.

Per-band values are in [multiband_accumulation.csv](data/multiband_accumulation.csv).
The run does not prove a positive limsup and does not include the full
normalization of the handoff inequality.

## Next corrections

1. Include the [0.5,1) initial gap / zero prefix so the first band is not
   absorbed by the constant.
2. Match the handoff normalization and constant in
   `(1/K_b) sum |F_k/k|^2`, including the singular-series normalization.
3. Extend the band grid to the `N^A` range used in the handoff.

This is a numerical prototype, not a proof.
