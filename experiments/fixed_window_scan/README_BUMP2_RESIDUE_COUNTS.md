# How many samples carry the Möbius discrepancy?

This is the $ab\le N$ block of the
[complementary-divisor split](README_BUMP2_DIVISOR_BLOCKS.md), with
$N=30030\cdot2^j$, $R=\lfloor N^{2/5}\rfloor$ and the fixed symmetric
witness. For a branch with shift $k$ and sign $s$, write
$m=a\ell$ and $kN+s m=br$. Count a sample if both divisibilities,
$(m,N)=1$, the open output support, and $ab\le N$ hold. Only
pairs $\ell,r>R$ with nonzero Möbius factors enter the sum.

## Only zero and one sample are possible

Put $P=\ell r$. The original divisibilities and coprimality imply
$(\ell,r)=1$ since $\gcd(m,kN+s m)=1$. The congruences therefore
fix one residue modulo $P$. Moreover,

$$
m(kN+s m)\le NP,
\qquad kN+s m>N.
$$

The second inequality uses $2\le k\le5$ and $0<m<0.01N$.
It follows that $0<m<P$. A pair has at most one sample in a
branch, at every exponent. Buckets two through five are identically
zero. The representatives of the two signs sum to the odd number
$P$ for any pair with $(\ell r,30030)=1$ and $(\ell,r)=1$.
Neither representative is zero, since $r>R$ and $(r,kN)=1$.
Because $m$ must be odd, a pair can contribute to at most one
of the two signs for each $k$.

For the continuous density, let $I_s(\ell,r)$ be the subinterval
of the output support where $\ell\le Nx$, $r\le N(k+s x)$
and $x(k+s x)\le P/N$. It may be empty. The continuous term for
one pair is

$$
\frac{\varphi(30030)}{30030\,\mathfrak S(N)}
\frac{\mu(\ell)\mu(r)\log(\ell/R)\log(r/R)}{P}
\int_{I_s(\ell,r)} h_k(x)\,dx.
$$

Even a branch with zero samples can have nonzero continuous density.

## Results

The table combines $k=2,3,4,5$ and uses the outer sign $s$. The
zero-sample discrepancy is the negative of that bucket's density.

| $j$ | Zero-sample discrepancy | One-sample discrepancy | Occupied pairs summed across branches and shifts |
|---:|---:|---:|---:|
| 0 | $-2.73312\times10^{-8}$ | $-9.43587\times10^{-5}$ | 695 |
| 1 | $+1.43547\times10^{-8}$ | $-6.82889\times10^{-4}$ | 1,493 |
| 2 | $-5.22359\times10^{-9}$ | $+1.47947\times10^{-3}$ | 3,354 |
| 3 | $-5.39558\times10^{-9}$ | $-5.70542\times10^{-4}$ | 7,050 |
| 4 | $-2.21077\times10^{-8}$ | $+1.06227\times10^{-5}$ | 15,509 |
| 5 | $-1.63686\times10^{-8}$ | $-3.57825\times10^{-4}$ | 33,476 |
| 6 | $+2.00179\times10^{-8}$ | $-1.09445\times10^{-3}$ | 74,402 |
| 7 | $+8.13206\times10^{-9}$ | $-2.50774\times10^{-4}$ | 166,450 |
| 8 | $+5.22984\times10^{-9}$ | $-1.27930\times10^{-4}$ | 367,631 |
| 9 | $+6.24860\times10^{-9}$ | $+2.25978\times10^{-4}$ | 803,125 |
| 10 | $-1.04517\times10^{-8}$ | $-5.86106\times10^{-5}$ | 1,755,214 |
| 11 | $-1.14698\times10^{-9}$ | $+6.37733\times10^{-5}$ | 3,783,729 |
| 12 | $-3.59596\times10^{-9}$ | $+1.49410\times10^{-4}$ | 8,159,324 |

The zero-sample net is at most 0.21% of the one-sample net in
absolute value on these points. In the three late cases the
zero-sample density in an individual branch can be much larger than
its net across signs, so the branch subtraction matters. The raw
one-sample discrepancies are below in units of $10^{-5}$.
Each cell is ordered as $(+,-)$ and still needs the outer branch
subtraction.

| $j$ | $k=2$ | $k=3$ | $k=4$ | $k=5$ |
|---:|---:|---:|---:|---:|
| 10 | $(-0.162, 2.362)$ | $(5.809, 4.056)$ | $(8.399, 5.429)$ | $(-2.689, 5.370)$ |
| 11 | $(4.368,-1.033)$ | $(2.221,-3.110)$ | $(-8.112,-3.123)$ | $(-0.749,-1.384)$ |
| 12 | $(-0.103, 1.703)$ | $(0.081,-0.805)$ | $(1.840,-4.636)$ | $(8.292,-1.093)$ |

At $j=10$ the two $k=5$ branches reinforce a negative net. At
$j=11$ the two branches of each of $k=2,3$ reinforce the positive
net and $k=4$ offsets it. At $j=12$ the $k=5$ positive branch and
the $k=4$ negative branch supply the largest same-sign contributions.
Each shift $k=2,3,4,5$ is largest in at least one backscan row.

## Computing the zero-sample term and checking the data

The [C++ script](analyze_bump2_residue_counts.cpp) enumerates the
occupied bucket by divisor lists at each integer $m$. For the full
continuous term, it first integrates the unrestricted rectangle
$R<\ell\le Nx$, $R<r\le N(k+s x)$. It uses Möbius inversion on
$(\ell,r)$ and sweeps the integer endpoints of the two weighted
divisor sums for each shared divisor. Then it subtracts the
$ab>N$ continuous term, whose complementary product constraint
gives $P<0.01(k+0.01)N$ and permits direct enumeration. Subtracting
the density of occupied pairs from the full $ab\le N$ density
gives the zero-sample density, with no need to enumerate each
unoccupied pair individually.

The [CSV](data/bump2_residue_counts.csv) has 624 rows, one per
exponent, shift, sign and bucket. `actual` and `density` are raw
branch values in the same normalization. `discrepancy` is their
difference. The `occupied_pairs` field is blank for bucket zero,
whose weighted contribution is computed by subtraction. The
script uses Simpson panels and cubic Hermite interpolation of the
antiderivative of $h_k$, with the same singular-series midpoint
as the earlier experiments.

All 104 actual branch values reproduce the archived $ab\le N$
values within $5.1\times10^{-17}$. An independent pairwise calculation
for $j=0$ reproduces the full and occupied continuous densities
within $2\times10^{-17}$. Increasing the quadrature resolution from
4096 to 8192 panels at $j=10,11,12$ changes the individual bucket
densities by at most $1.0\times10^{-18}$. These are numerical checks.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  experiments/fixed_window_scan/analyze_bump2_residue_counts.cpp \
  -o /tmp/goldbach-bump2-residue-counts
/tmp/goldbach-bump2-residue-counts > experiments/fixed_window_scan/data/bump2_residue_counts.csv
```

## What remains for an infinite family

With $t$ the representative of $kN\ell^{-1}\pmod r$ in
$\{1,\ldots,r-1\}$, the negative branch candidate is $\ell t$
and the positive one is $\ell(r-t)$. Since $r$ and $\ell$ are odd,
the only potentially admissible branch has sign $(-1)^t$.
The remaining filters check $(m,N)=1$, the output support and
$m(kN+s m)\le NP$. Thus the one-sample actual term is exactly a
weighted parity statistic of modular inverses on the growing
set of divisor pairs, with weights containing $\mu(\ell)\mu(r)$.
For a fixed pair, $t$ follows doubling modulo $r$ as $j$ grows,
but eventually the pair is excluded by $\ell,r>R$. The sign
therefore cannot be propagated to the full family by following a
fixed pair.

The earlier continuous-density estimate bounds the **sum** of the
two buckets' densities by every prescribed inverse logarithmic
power, for each branch. A proof using the observed one-sample
discrepancy dominance would still need a positive lower bound
for its signed magnitude along an infinite dyadic subsequence,
and upper bounds for the zero-sample discrepancy and the $ab>N$
remainder on that subsequence. One can instead study the **actual**
one-sample parity statistic, summing both density buckets together.
Then a lower bound for the statistic with a margin over $ab>N$
would suffice, without a separate estimate for the zero-sample
bucket. The sampled ratios do not supply these asymptotic bounds.
The [four-cell decomposition](README_BUMP2_INVERSE_PARITY.md)
measures the joint imbalance and bounds its absolute weight scale.
