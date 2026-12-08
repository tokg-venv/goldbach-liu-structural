# Screening fixed complementary divisor pairs

Use the [reweighted localized sum](README_BUMP2_COFACTOR_REWEIGHTING.md)
with $c_1=c_2=0$, and denote its full value by $B_N^\psi$ and
the contribution of one ordered pair by $Q_{a,b}(N)$. Use
$N=30030\cdot2^j$, $R=\lfloor N^{3/7}\rfloor$ and
$\kappa=1/175$. The smooth cutoff $\psi(ab/N^{1-\kappa})$
equals one at argument at most $1/2$ and zero at argument at
least one. On the transition interval, put $t=2ab/N^{1-\kappa}-1$
and use $e^{-1/(1-t)}/(e^{-1/t}+e^{-1/(1-t)})$.

The scan evaluates every ordered $(a,b)$ with $17\le a,b\le256$,
$(a,b)=1$ and $(ab,30030)=1$, for $j=0,\ldots,19$. This is a
screen of 2256 pairs. The total $B_N^\psi$ includes all pairs
allowed by the smooth cutoff, including those outside the
screen. Rank the entries by mean square on $j=8,\ldots,15$.
Exponents $16,\ldots,19$ are held out. They are the available
beginning of the next late block, rather than a full block
$16\le j<32$.

## Ranking and cancellation on the held-out points

For a candidate $Q=Q_{a,b}$ and an averaging block $I$, set

$$
D=\mathbb E_I Q^2,\qquad C=\mathbb E_I[Q(B^\psi-Q)],\qquad
M=\mathbb E_I (B^\psi)^2.
$$

Here $M=D+2C+\mathbb E_I(B^\psi-Q)^2$, so $C$ measures the
signed cross term with the **entire** remainder. By Cauchy–Schwarz,

$$
M\ge \frac{|\mathbb E_I[B^\psi Q]|^2}{D}
  =\frac{|D+C|^2}{D}\qquad(D>0).
$$

Uniformly positive $D$ and $|D+C|/D$ on infinitely many full
late blocks would suffice for a positive lower bound for
the fixed witness along an infinite subsequence. This test
allows $C<0$ as long as the projection does not disappear.

| Training rank | $(a,b)$ | $D$ on $j=8$–$15$ | $D$ on $j=16$–$19$ | $C$ on $j=16$–$19$ |
|---:|---:|---:|---:|---:|
| 1 | $(17,41)$ | $1.58350\times10^{-11}$ | $2.52258\times10^{-14}$ | $+2.04319\times10^{-12}$ |
| 2 | $(23,19)$ | $8.20295\times10^{-12}$ | $1.06402\times10^{-14}$ | $+5.73486\times10^{-13}$ |
| 3 | $(37,17)$ | $7.13350\times10^{-12}$ | $9.45806\times10^{-15}$ | $+1.77027\times10^{-12}$ |
| 4 | $(23,47)$ | $7.00169\times10^{-12}$ | $1.30033\times10^{-14}$ | $+1.66155\times10^{-12}$ |
| 5 | $(17,31)$ | $5.63887\times10^{-12}$ | $2.21299\times10^{-14}$ | $+1.96932\times10^{-12}$ |

The full [ranking CSV](data/bump2_fixed_cofactor_ranking.csv)
contains all 2256 candidates and the projection bound for each.
The [pointwise CSV](data/bump2_fixed_cofactor_top_points.csv)
contains the full sequence and the cross term for the top five.

The training winner $(17,41)$ loses a factor of about $628$
in mean square on the held-out points and moves to rank 56
by held-out mean square. Its cross term is negative on the
training block, $-1.64442\times10^{-10}$, and positive on the
held-out block. On the latter block the projection bound is
$1.69602\times10^{-10}$ and the full mean square is
$3.87363\times10^{-10}$. This finite projection lower bound
coexists with a shrinking contribution from the fixed pair.
Even the largest held-out mean square among the 2256 pairs,
$7.23387\times10^{-14}$ for $(23,41)$, is well below the
training mean square of $(17,41)$.

## Finite comparison with the direct witness

The asymptotic equivalence of $B_N^\psi$ and $\mathcal A_N$
does not give a small numerical error at the scanned values.
The [direct holdout CSV](data/bump2_fixed_cofactor_direct_holdout.csv)
computes $\mathcal A_N$ from the two von Mangoldt weights,
including prime powers, with the same singular-series midpoint.

| $j$ | $Q_{17,41}$ | Reweighted total $B_N^\psi$ | Direct total $\mathcal A_N$ |
|---:|---:|---:|---:|
| 16 | $-2.73099\times10^{-7}$ | $-3.07185\times10^{-5}$ | $+1.39298\times10^{-5}$ |
| 17 | $+1.09340\times10^{-9}$ | $-5.03574\times10^{-7}$ | $-3.62583\times10^{-5}$ |
| 18 | $-5.92878\times10^{-8}$ | $+2.31557\times10^{-5}$ | $+1.47419\times10^{-5}$ |
| 19 | $-1.51010\times10^{-7}$ | $-8.32982\times10^{-6}$ | $-5.62716\times10^{-6}$ |

With the exact-witness remainder $\mathcal A_N-Q$ in place
of $B_N^\psi-Q$, the held-out cross term changes from
$+2.04319\times10^{-12}$ to $-9.92258\times10^{-13}$.
The direct full mean square is $4.39424\times10^{-10}$ and
the direct projection bound is $3.70712\times10^{-11}$.
Thus the finite sign of the cross term depends on whether
the asymptotic replacement error is included in the remainder.

The [frozen small-group comparison](README_BUMP2_COFACTOR_PROJECTION.md)
uses the training shortlist to select a three-pair direction
and measures its direct holdout projection against this
single-pair result.

## What remains for a fixed pair

For any fixed admissible $a,b$, the long-divisor conditions
and the smooth cutoff are automatic throughout the bump
support for sufficiently large $N$. In one branch, the two
Möbius arguments are then exactly

$$
\ell=\ell_0+bt,\qquad r=\frac{kN+sa\ell_0}{b}+sa t,
\qquad \ell_0\equiv-skN a^{-1}\pmod b.
$$

For the leading candidate $(17,41)$ this gives
$\ell_0\equiv-30sk\,2^j\pmod {41}$. The residue is periodic in
$j$ with period dividing 20, but the right-hand offset still
grows with $N$. Passing to a fixed exponent residue class
therefore gives two Möbius forms with a moving offset, not a
fixed-shift correlation. The diagonal in the individual sample
positions is $O_{a,b}(N^{-1})$ in $Q_{a,b}(N)^2$, since there
are $O_{a,b}(N)$ positions with weights $O_{a,b}(1/N)$. It
does not furnish a uniform lower bound for $D$.

For comparison, one can prove **decay** of the fixed-pair mean
square on a dense family, even with the seed in a fixed
arithmetic progression. Extend the fixed-pair formula to
$N=M_0v$ with the fixed unit condition $(m,M_0)=1$ and a fixed
normalizing singular series $\mathfrak S(M_0)$, so it agrees
with the dyadic family. On the dense average over $v$, split
into classes $v\bmod b$, writing $v=bw+v_0$. In the square
the four arguments have linear parts

$$
b t,\quad kM_0 w+sa t,\quad b t',\quad k'M_0 w+s'a t'.
$$

They are pairwise nonproportional, including after splitting
$t,t'$ into the finitely many classes needed for the unit
conditions. The generalized von Neumann bound and the
vanishing Gowers norms of the Möbius function therefore give
an $o(1)$ mean square. The latter follows from
[Green–Tao orthogonality to nilsequences](https://arxiv.org/abs/0807.1736)
and [the inverse theorem](https://arxiv.org/abs/1009.3998).
The smooth normalized weights are included by uniform step
approximation in the scaled variables; the factors $\mu$ are
bounded. The sparse restriction $v=2^j$ is outside this
dense estimate.

Thus a positive late-block mean square for a fixed pair, and
nonvanishing of its projection against the **changing** full
sum, are distinct estimates on the dyadic family. The signs
of the finite cross terms do not give either estimate on an
infinite sequence of blocks.

## Reproduction and checks

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  experiments/fixed_window_scan/analyze_bump2_parity_extension.cpp \
  -o /tmp/goldbach-cofactor-pairs
/tmp/goldbach-cofactor-pairs --cofactor-pairs > /tmp/goldbach-cofactor-pairs.csv
/tmp/goldbach-cofactor-pairs --prime-pairs > /tmp/goldbach-cofactor-primes.csv
python3 experiments/fixed_window_scan/summarize_bump2_cofactor_pairs.py \
  /tmp/goldbach-cofactor-pairs.csv --prime-pairs /tmp/goldbach-cofactor-primes.csv
```

An independent CRT/affine-progression sieve verifies the
$(17,41)$ term counts at $j=8,12,16,17,18,19$ and the signed
values to within $2.2\times10^{-22}$. Changing the segment
size at $j=17$ reproduces every count and all signed values
to within $10^{-21}$. The no-flag mode continues to reproduce
the archived $j=15$ output. As a check on the separate direct
mode, $\mathcal A_{N_{12}}=3.082714444309515\times10^{-4}$
falls in the previously certified interval in the
[symmetric-witness data](data/bump2_symmetric_witness.csv).
