# First-shift reverse-triangle bound for bump 2

Fix the second output bump, supported on `I=[0.001,0.01]`, and optimize
the input on `[1/2,8.2]). Each score uses the arithmetic and model loads
for the same selection of shifts. The input is optimized separately
for `{1}`, `{2,...,8}` and `{1,...,8}`.

## The ten-point sequence

The table uses `N=30030*2^j`. Scores are divided by the singular series
and given in units of `1e-3`.

| j | N | q1 | q2:8 | q1 - q2:8 | q_full |
|---:|---:|---:|---:|---:|---:|
| 0 | 30030 | 0.967974 | 4.627709 | -3.659735 | 4.972928 |
| 1 | 60060 | 5.146283 | 9.885871 | -4.739587 | 12.795556 |
| 2 | 120120 | 3.071653 | 7.582688 | -4.511035 | 9.017395 |
| 3 | 240240 | 4.034397 | 3.400003 | +0.634395 | 4.120562 |
| 4 | 480480 | 0.383291 | 0.868921 | -0.485630 | 0.965658 |
| 5 | 960960 | 0.344951 | 0.967291 | -0.622340 | 0.953998 |
| 6 | 1921920 | 2.436668 | 1.327017 | +1.109650 | 2.954784 |
| 7 | 3843840 | 0.364245 | 0.994323 | -0.630078 | 0.937587 |
| 8 | 7687680 | 0.529528 | 0.331688 | +0.197839 | 0.655778 |
| 9 | 15375360 | 0.460784 | 0.287139 | +0.173646 | 0.618550 |

The signed difference is positive at four points. The positive values
at the two final points are both below the earlier peak at `j=6`.
The computed sign tests cover this finite sample.

The script computes the P1 dual norms from cumulative nodal loads and
the inverse edge conductances, then checks all three scores against
a direct banded solve. Refining from 4001 to 8001 fine grid nodes
preserved all ten signs and changed the signed differences by at most
`9.50e-7` in absolute value. For a continuous lower bound, a certified lower
bound on the first score and a certified upper bound on the remaining
score would suffice. The tabulated difference is a floating-point
difference of P1 dual norms.

The [continuous certificate at j=6,8,9](README_BUMP2_CONTINUOUS_CERTIFICATE.md)
gives strict one-sided score bounds with model integration and rounding
errors enclosed.

[Full-precision CSV](data/bump2_reverse_triangle.csv) ·
[Scan script](bump2_reverse_triangle.py)

```sh
OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/bump2_reverse_triangle.py
```

## Extension to j=10,11,12

The output bump, input interval and discretization stay fixed. Scores
are again divided by the singular series. The floating-point values
are in units of $10^{-4}$.

| j | N | q1 | q2:8 | q1 - q2:8 | q_full |
|---:|---:|---:|---:|---:|---:|
| 10 | 30750720 | 0.177650 | 1.054854 | -0.877204 | 1.099989 |
| 11 | 61501440 | 0.197092 | 2.201794 | -2.004702 | 2.152098 |
| 12 | 123002880 | 0.100836 | 2.865190 | -2.764354 | 2.871321 |

The first-shift gap is negative at all three points. The same
continuous certificate, with 8192 midpoint panels per model branch
and a prime-product cutoff of 200000, verifies these signs.

| j | Strict lower bound on q1 - q2:8 | Strict upper bound on q1 - q2:8 |
|---:|---:|---:|
| 10 | -0.000094520486 | -0.000080787144 |
| 11 | -0.000207482979 | -0.000193420340 |
| 12 | -0.000283357157 | -0.000269459233 |

The upper column is the certified upper endpoint for q1 minus the
certified lower endpoint for q2:8. Its negative gives a strict
lower bound for the **full** continuous score by the reverse
triangle inequality with shifts 2–8 as the larger term. These full
score lower bounds increase over the three new points. The test
remains finite and covers a single output window.

The P1 scan and the certificate share a Boolean prime sieve and a
sparse table of nonprime prime powers. This keeps the sieve memory
below 1 GB at the largest modulus. The P1 scan reproduces the
previous scores at $j=9$ and the certificate reproduces the previous
CSV at $j=6,8,9$.

[Extension scan](data/bump2_reverse_triangle_extension.csv) ·
[Continuous bounds](data/bump2_reverse_triangle_extension_certificate.csv) ·
[Higher-shift contributions and certified deletion](README_BUMP2_REST_ABLATION.md)

    OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/bump2_reverse_triangle.py --from-j 10 --doublings 12 --output experiments/fixed_window_scan/data/bump2_reverse_triangle_extension.csv
    OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/certify_bump2_reverse_triangle.py --j 10 11 12 --output experiments/fixed_window_scan/data/bump2_reverse_triangle_extension_certificate.csv

## Exact weighted prime-pair discrepancy

Let `f` be bump 2, `g(u)=sqrt(u) psi(u)`, and set
`a=1/2`, `B=8.2`, `alpha=1/log(N)`, `beta=1/8`.
For $x_m=m/N$ and $k=1,\ldots,8$, define the two discrepancy measures
on $I$ by

$$
dE_{k,\pm,N}(x)=
\frac{1}{N}\!
\sum_{\substack{x_m\in I\\(m,N)=1}}
\Lambda(m)\Lambda(kN\pm m)\,d\delta_{x_m}(x)
-\mathfrak S(kN)\,dx .
$$

For each branch take the pushforward under $x\mapsto k\pm x$ after
multiplication by $f(x)\sqrt{k\pm x}$. The positive-branch pushforward
minus the negative-branch pushforward is the signed load measure
$\mu_{k,N}$ acting on $\psi$. Equivalently its action is

$$
L_{k,N}(\psi)=
\int_I f(x)\Bigl[
\sqrt{k+x}\,\psi(k+x)\,dE_{k,+,N}(x)
-\sqrt{k-x}\,\psi(k-x)\,dE_{k,-,N}(x)
\Bigr].
$$

For a set of shifts $D$, let $F_{D,N}(t)=(\sum_{k\in D}\mu_{k,N})([a,t])$.
The weighted Dirichlet energy of the input is
$(2\pi)^{-1}\int_a^B W_N(t)|\psi'(t)|^2\,dt$, with
$W_N(t)=t^3/((Nt)^{-2\alpha}+(Nt)^{-2\beta})$.
Integration by parts gives the dual action $-\int_a^B F_{D,N}\psi'$.
The zero endpoints give the derivative constraint $\int_a^B\psi'=0$.
Thus the exact continuous optimization is

$$
R_{D,N}^2 =
\min_{c\in\mathbb R}\int_a^B |F_{D,N}(t)-c|^2\,\frac{dt}{W_N(t)},
\qquad
q_D(N)=\frac{\sqrt{2\pi}}{\|v_f\|\,\mathfrak S(N)} R_{D,N}.
$$

The minimizing constant is the reciprocal-weighted mean of $F_{D,N}$.
The optimal derivative is proportional to
$-(F_{D,N}-c)/W_N$. Since the weight is positive on the fixed compact
interval and the loads are finite signed measures, smooth compactly
supported inputs are dense in this energy norm and attain the same
supremum by approximation. For $D=\{2,\ldots,8\}$ the signed
cumulative loads are summed before taking the norm.

## What the infinite-subsequence argument requires

Along the doubling sequence each $\mathfrak S(kN)$ is constant.
The weight $W_N$ tends uniformly to $e^2t^3$ on the input interval.
The output norm likewise tends to a positive constant by its
fixed-window integral formula. The candidate estimate is therefore a
fixed positive gap between the weighted residual norms
$R_{\{1\},N}$ and $R_{\{2,\ldots,8\},N}$ on an unbounded
subsequence. A lower bound on the first norm and an upper bound on the
second with fixed separation would prove it.

In particular, a uniform prefix asymptotic
$\sup_{s\in I}|E_{1,\pm,N}([0.001,s])|=o(1)$ for both branches
would imply $q_1(N)\to0$ on that sequence. To see this, integrate each
branch against its prefix error and the derivative of
$f(x)\sqrt{1\pm x}\,\psi(1\pm x)$. The $L^1(I)$ norm of the
derivative is bounded by a fixed constant times the input energy norm,
using the zero endpoint and the uniform lower bound on $W_N$.
Thus a persistent positive gap would require a first-shift prefix
discrepancy bounded away from zero in at least one branch along a
subsequence. It would also have to survive the signed pushforwards
and dominate the remaining norm. This isolates the missing
pointwise two-prime correlation estimate on the prescribed lacunary
family. A small exceptional set in a density-one theorem can still
contain that family.

The continuous reverse triangle inequality gives
$q_{\rm full}\ge q_1-q_{2:8}$.
A uniform positive lower bound on an infinite even subsequence would
therefore give a full-window witness. For smooth approximants the
[Green-load matrix identity](../../lean/paper/src/WeightedGreenWindow.lean)
and the
[original trace identity](../../lean/paper/src/LiLiuBandThreshold.lean)
connect that witness to the original Hardy operator. In the
coordinate $u=e^{-\tau}/N$, the input support $u\ge 1/2$ gives
$\tau\le-\log(N/2)$, so it falls under the
[negative-frequency test for S](../../lean/paper/src/LiLiuOneSided.lean).
The analytic gap estimate is the remaining step.
