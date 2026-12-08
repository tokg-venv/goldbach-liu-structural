# Joining the two input branches of one shift

The output is the second bump and $B=8.2$. The test uses
$(j,k)=(10,5),(11,3),(12,5)$ from the higher-shift scan. Let
$J_-,J_+$ be the two [isolated branch intervals](README_BUMP2_ISOLATED_BRANCH.md).
Let $G$ be the middle gap and $H=J_-\cup G\cup J_+$ their convex hull.
Both support choices lie in $H$, away from all other shifts.
The arithmetic and model loads of those shifts vanish on these
inputs, so both scores give lower bounds for the full operator.

## Certified comparisons

All scores are normalized by $\mathfrak S(N)$. The score intervals
are given in units of $10^{-6}$. The baseline is the continuous
optimum for the same output on the full input interval $[1/2,8.2]$.

| j | k | Best single branch | Two disjoint branches | Joined branches | Full input window | Joined / full |
|---:|---:|---:|---:|---:|---:|---:|
| 10 | 5 | (2.359566, 2.580222) | (3.057272, 3.373865) | (3.900781, 4.224919) | (104.424561, 115.638843) | 3.37–4.05% |
| 11 | 3 | (3.378830, 3.845407) | (4.097628, 4.773045) | (6.473689, 7.157866) | (209.493298, 220.984113) | 2.92–3.42% |
| 12 | 5 | (3.613714, 3.831032) | (3.830453, 4.111883) | (5.686118, 6.002777) | (281.358584, 292.936145) | 1.94–2.14% |

Joining strictly increases the score over the disconnected support
at all three points. The increment due to joining, divided by the
loss from the full window to the better single branch, is at most
1.49%. The joined support itself retains at most 4.05% of the full
score. The gain in this middle interval accounts for only a small
part of the missing full-window score in the tested examples.

## Where the extra squared norm comes from

Use $g(u)=\sqrt u\,\psi(u)$ and $d\omega=du/W_N(u)$.
The signed primitive $F$ includes both branches of shift $k$ and
is already divided by $\mathfrak S(N)$. Put $v=2\pi/\|v_f\|^2$ and
let $\bar F_I$ denote the $\omega$-weighted mean on $I$.
The disconnected derivative must have zero integral on each
branch separately. The connected derivative only has zero integral
on the hull. The two exact optimizations therefore give

$$
q_{\rm disc}^2=v\sum_{I=J_-,J_+}\int_I(F-\bar F_I)^2\,d\omega,
\qquad
q_{\rm joined}^2=v\int_H(F-\bar F_H)^2\,d\omega.
$$

The disconnected score is also $\sqrt{q_-^2+q_+^2}$ by the energy
direct sum. On $G$ the primitive is constant. Splitting the joined
variance about the means of the three intervals gives

$$
q_{\rm joined}^2-q_{\rm disc}^2
= v\sum_{I=J_-,G,J_+}\omega(I)(\bar F_I-\bar F_H)^2.
$$

This separates the integral actually on the gap from the change of
centering on the two branches. The gap term is at most 0.17%,
3.09%, and 2.60% of the added squared score at j=10,11,12.
The branch centering terms supply the rest of the increase.

## Continuous bounds

The single-branch and full-window enclosures are read from the
[isolated branch certificate CSV](data/bump2_isolated_branch_comparison.csv).
For the joined support the script integrates the step primitive and
its square over $H$ at exact rational jump positions. It uses the
same midpoint model as the [isolated-branch certificate](README_BUMP2_ISOLATED_BRANCH.md).
The transport error is supported on the two branches. The midpoint
mass error is bounded on the entire hull. Their weighted $L^2$ bounds
enclose the continuous centered norm by the distance-to-constants
inequality.

To enclose the gap term, the primitive on $G$ is the total mass of
the left branch. Model transport leaves that mass unchanged. Its
error is bounded by the midpoint mass error on the left branch.
The mean over $H$ has error at most the weighted $L^2$ error divided
by $\sqrt{\omega(H)}$. These estimates and exact interval weights
give the gap term's enclosure.

Independent P1 solves on the hull are enclosed at all three points.
A run with twice as many midpoint panels and a prime cutoff of
400000 gave consistent enclosures at all three points.
The results give finite support comparisons and a precise variance
decomposition. A proof of S still requires a uniform upper bound
over negative-frequency inputs. A counterexample still requires a
uniformly positive full-operator lower bound on an unbounded
sequence.

[Certified comparisons and error bounds](data/bump2_joined_branch_comparison.csv)

The [cross-shift comparison](README_BUMP2_CROSS_SHIFT_GAPS.md) joins
the eight shift windows and measures the gain from their larger gaps.

Run with NumPy and python-flint 0.8.0 installed.

    OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/certify_bump2_joined_branches.py
