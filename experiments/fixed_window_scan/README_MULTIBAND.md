# Multi-band cumulative-source lower bound: first implementation

Fixed output window: the fitted five-bump f.  Input bands are the disjoint
intervals [1,2), [2,4), ..., [64,128) in the physical variable u.  For each
band the cumulative source masses of the eight/fewer shift groups are used
on the gaps between supports; the same two-parameter least-squares bound as
in the calibrated gap bound is applied.

This is a first numerical implementation of disproof route 3.  It is not yet
the sharp multi-band inequality from the handoff, and the K=1,2 bands are
nearly zero because the free constant a can absorb an almost constant
cumulative source.  The larger bands are the informative ones.

## Current output

| N | q_multiband |
|---:|---:|
| 30030 | 4.0237e-3 |
| 60060 | 3.0769e-3 |
| 120120 | 1.7807e-3 |
| 240240 | 1.6908e-3 |

Per-band values are in [multiband_accumulation.csv](data/multiband_accumulation.csv).
The run does not yet include the full `F_k/k` normalization from the handoff
and does not prove a positive limsup.

## Next corrections

1. Include the [0.5,1) initial gap / zero prefix so the first band is not
   absorbed by the constant.
2. Match the handoff normalization `(1/K_b) sum |F_k/k|^2`, not only the
   gap-only least-squares score.
3. Extend the band grid to the `N^A` range used in the handoff.

This is a numerical prototype, not a proof.
