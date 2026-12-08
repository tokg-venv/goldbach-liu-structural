# Joining the eight shift windows

The output is the second bump, with $B=8.2$ and $N=30030\cdot2^j$
for $j=10,11,12$. Each shift's two branches and middle gap are first
joined to form $H_k=[k-0.01,k+0.01]$, for $k=1,\ldots,8$.
The separated input support is $\bigcup_k H_k$. The connected support
also includes the seven cross-shift gaps, giving $C=[0.99,8.01]$.
The full window $[1/2,8.2]$ adds the two outer intervals.

## Certified scores

Scores are normalized by $\mathfrak S(N)$. Intervals in the three
score columns are in units of $10^{-4}$. The last two columns are
score ratios against the full window, with common normalization
cancelled before division.

| j | N | Separated | Connected | Full | Separated / full | Connected / full |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 30750720 | (0.16601307, 0.20163886) | (0.99777733, 1.05076211) | (1.07865939, 1.12156638) | 14.89–18.60% | 89.44–96.90% |
| 11 | 61501440 | (0.13706261, 0.17218386) | (2.03621124, 2.09620095) | (2.12928359, 2.17526105) | 6.34–8.05% | 94.10–97.94% |
| 12 | 123002880 | (0.10476202, 0.14033000) | (2.75126646, 2.79625590) | (2.85320278, 2.88964916) | 3.65–4.90% | 95.71–97.50% |

## Attribution of the squared score

Write $g(u)=\sqrt u\,\psi(u)$, $d\omega=du/W_N(u)$, and
$v=2\pi/\|v_f\|^2$. The cumulative signed load $F$ is already
divided by $\mathfrak S(N)$. For an interval $I$ let
$\bar F_I=\int_I F\,d\omega/\omega(I)$.
The optimal derivative on each connected support component is
proportional to $(\bar F_I-F)/W_N$. Thus the separated score uses
eight independent centers, and the connected score uses one.

Let $\mathcal P$ be the partition of $C$ into its eight shift
windows and seven gaps. The primitive is constant on each gap, so
the exact difference of squared scores is

$$
q_C^2-q_{\rm sep}^2
=v\sum_{I\in\mathcal P}\omega(I)(\bar F_I-\bar F_C)^2
=\frac{v}{\omega(C)}\sum_{I<J}\omega(I)\omega(J)(\bar F_I-\bar F_J)^2 .
$$

| j | Mean differences / connected squared score | Gap terms / added squared score | Largest gap term |
|---:|---:|---:|---|
| 10 | 95.96–97.48% | 93.69–96.10% | between k=5 and k=6 |
| 11 | 99.29–99.57% | 96.51–97.34% | between k=3 and k=4 |
| 12 | 99.74–99.86% | 97.40–97.77% | between k=5 and k=6 |

The gap terms here use the connected-window center. Each such term
is $\omega(G)(\bar F_G-\bar F_C)^2$ times $v$. On a gap after shift
$k$, $\bar F_G$ is the sum of the preceding signed shift masses.
The remaining added squared score is from recentering the eight
shift windows. Applying the same partition formula to the full
window includes the two outer gaps.

## Continuous certification

The script uses the exact arithmetic atom positions and the
[midpoint-model error bounds](README_BUMP2_CONTINUOUS_CERTIFICATE.md).
Exact-mass transport is bounded by at most half of a model panel's
mass at each point, as in the [joined branch certificate](README_BUMP2_JOINED_BRANCHES.md).
The reciprocal-weight moments are integrated at exact rational
breakpoints. On each shift window, the weighted $L^2$ error
divided by the square root of the interval weight bounds the error
of the local mean. The offset from earlier windows is enclosed
using their total midpoint mass errors. On each gap, transport
vanishes and only the cumulative midpoint mass errors enter the
primitive enclosure.

The connected and full squared norms are each enclosed two ways,
by their global centered moments and by the within/between
decomposition. Their reported intervals use the intersection.
Independent P1 solves for all nine optimizations lie inside the
continuous intervals. A second run with twice as many model panels
and the prime-product cutoff raised to 400000 gave consistent
intervals and the same ordering.

These are finite-modulus certificates for the fixed output bump.
The plateau values identify particular signed cumulative shift
masses for further analytic estimates.

[Summary and energy fractions](data/bump2_cross_shift_gap_comparison.csv) ·
[Certified means and squared contributions by region](data/bump2_cross_shift_gap_regions.csv) ·
[Gap-only derivative and fixed-pair witnesses](README_BUMP2_GAP_PAIR.md)

Run with NumPy and python-flint 0.8.0 installed.

    OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/certify_bump2_cross_shift_gaps.py
