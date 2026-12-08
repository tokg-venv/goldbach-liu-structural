# Splitting the double Möbius remainder by the complementary divisors

Use the [long-divisor representation](README_BUMP2_DIVISOR_REDUCTION.md)
of the fixed symmetric witness. Fix $N=30030\cdot2^j$ and
$R=\lfloor N^{2/5}\rfloor$. In a branch of shift $k$ and sign
$s\in\{+1,-1\}$, write $m=a\ell$ and $kN+s m=br$, where
$\ell,r>R$. Let $B^{\le}_{k,s}$ and $B^{>}_{k,s}$ be the normalized
branch sums for $ab\le N$ and $ab>N$, respectively, **before**
multiplication by $s$. The net value for a shift in either block is
$B_{k,+}-B_{k,-}$.

## Results

The table gives totals across all four shifts, with the branch signs
included. The absolute mass is the sum of absolute values of the
individual weighted Möbius terms in $ab>N$, across both branches.

| $j$ | $ab\le N$ | $ab>N$ | Absolute mass of $ab>N$ | Largest net shift in $ab\le N$ |
|---:|---:|---:|---:|---:|
| 0 | $-9.43645\times10^{-5}$ | 0 | 0 | 2 |
| 1 | $-6.82841\times10^{-4}$ | 0 | 0 | 3 |
| 2 | $+1.47946\times10^{-3}$ | 0 | 0 | 4 |
| 3 | $-5.70522\times10^{-4}$ | 0 | 0 | 5 |
| 4 | $+1.05896\times10^{-5}$ | 0 | 0 | 4 |
| 5 | $-3.57825\times10^{-4}$ | 0 | 0 | 4 |
| 6 | $-1.09445\times10^{-3}$ | 0 | 0 | 5 |
| 7 | $-2.50771\times10^{-4}$ | 0 | 0 | 2 |
| 8 | $-1.27933\times10^{-4}$ | 0 | 0 | 5 |
| 9 | $+2.25981\times10^{-4}$ | $-2.82411\times10^{-12}$ | $3.76120\times10^{-12}$ | 2 |
| 10 | $-5.86241\times10^{-5}$ | $-2.98574\times10^{-11}$ | $1.34911\times10^{-10}$ | 5 |
| 11 | $+6.37733\times10^{-5}$ | $-7.06642\times10^{-12}$ | $1.14629\times10^{-9}$ | 2 |
| 12 | $+1.49404\times10^{-4}$ | $-3.78457\times10^{-10}$ | $6.19782\times10^{-9}$ | 5 |

Here are the net shift contributions in $ab\le N$ for the three
late points, in units of $10^{-5}$.

| $j$ | $k=2$ | $k=3$ | $k=4$ | $k=5$ |
|---:|---:|---:|---:|---:|
| 10 | $-2.524$ | $+1.753$ | $+2.969$ | $-8.060$ |
| 11 | $+5.401$ | $+5.331$ | $-4.989$ | $+0.635$ |
| 12 | $-1.806$ | $+0.886$ | $+6.476$ | $+9.385$ |

At $j=10$, the $k=5$ branches are $(-2.686,+5.373)\times10^{-5}$
before taking the branch difference. At $j=11$ the $k=2$ branches
are $(+4.369,-1.032)\times10^{-5}$ and the $k=3$ branches are
$(+2.222,-3.108)\times10^{-5}$. At $j=12$ the $k=5$ branches
are $(+8.294,-1.091)\times10^{-5}$, and the negative branch of
$k=4$, with raw value $-4.635\times10^{-5}$, reinforces that net
contribution. The leading shift changes in the backscan. As a
separate check on isolation, the margin between the largest net
shift magnitude and the sum of the other three magnitudes is
positive at seven of the thirteen points. For $j=10,11,12$ it is
respectively $+8.14\times10^{-6}$, $-5.55\times10^{-5}$ and
$+2.16\times10^{-6}$. In particular, the small $ab>N$ sum alone
does not furnish a stable single-shift lower bound.

## Enumeration and finite verification

With $m_{\max}=\lfloor (N-1)/100\rfloor$, membership in $ab>N$
requires the integer inequality

$$
N\ell r < m(kN+s m)\le m_{\max}(kN+s m_{\max}).
$$

Thus the block is empty whenever
$N(R+1)^2\ge m_{\max}(kN+s m_{\max})$. This applies to all
branches at $j=0,\ldots,6$ and to $k=2$ at each of the three
late points. At $j=7,8$ the condition still leaves both $k=5$
branches possible, but the enumeration finds no terms in either.
In the $x=m/N$ coordinate the necessary condition
is $x(k+s x)>(R+1)^2/N$. Its right hand side is asymptotic to
$N^{-1/5}$, so it becomes less restrictive along the family.

The [script](analyze_bump2_divisor_blocks.py) enumerates the allowed
$(\ell,r)$ for $ab>N$ and solves the two divisibility conditions by
CRT. It computes the full branch by the previous residual identity
and obtains $ab\le N$ by subtraction. The [CSV](data/bump2_divisor_blocks.csv)
contains all 104 branch rows, with the outer sign in a separate column.
Summing them with signs reproduces the archived double remainder
within $10^{-13}$ at every point. Independent enumeration by lists
of divisors at each integer location agreed on all 24 late branch
counts and on their $ab>N$ sums within $5\times10^{-24}$. These
comparisons use floating-point weights and the prior midpoint
normalization.

```sh
OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/analyze_bump2_divisor_blocks.py
```

## What the continuous congruence average can explain

For either block, replace the count over each progression in $m$
by its continuous density. This contribution is
$O_A((\log N)^{-A})$ for every fixed $A$, for each $k,s$ separately.
To see this, put $M_0=30030$ and
$w_R(d)=\mu(d)\log(d/R)/d$. For fixed $x$ the resulting inner sum,
apart from the common constant $\varphi(M_0)/(M_0\mathfrak S(N))$,
is

$$
\sum_{\substack{R<\ell\le Nx,\ R<r\le N(k+s x)\\
                (\ell,r)=1,\ (\ell r,M_0)=1\\
                \ell r\ \diamond\ Nx(k+s x)}}w_R(\ell)w_R(r),
$$

where $\diamond$ means $\ge$ for $ab\le N$ and $<$ for $ab>N$.
Integrate this sum against $h_k(x)\,dx$. The density follows from
one allowed residue modulo $\ell r$ and the $\varphi(M_0)$ unit
residues modulo $M_0$.

Expand $(\ell,r)=1$ by Möbius inversion over shared divisors $d$.
The portion $d>D$ is $O((\log N)^4/D)$ by absolute harmonic sums
on multiples of $d$. Choose $D=(\log N)^{A+6}$. For $d\le D$ write
$\ell=du$, $r=dv$. Nonzero terms have $d$ squarefree,
$(d,M_0)=1$, and $(uv,dM_0)=1$. For each $u,x$, the $v$ range is
an interval above $R/d$. Uniformly for $q\le M_0D$ and $y\ge R/D$,
the prime number theorem for $\mu$ gives

$$
\sum_{v\le y,\ (v,q)=1}\mu(v)\ll_{A,C}y(\log y)^{-C}
$$

for arbitrarily large fixed $C$. Indeed
$\mu(v)\mathbf 1_{(v,q)=1}=\sum_{b\mid v,\,p\mid b\,\Rightarrow\,p\mid q}\mu(v/b)$.
For $b\le\sqrt y$, apply the usual Möbius sum bound and use
$\sum_b 1/b=\prod_{p\mid q}(1-1/p)^{-1}\le q$ over the permitted
$b$. The larger $b$ cost at most
$y^{3/4}\prod_{p\mid q}(1-p^{-1/2})^{-1}\le y^{3/4}q^2$.
Partial summation in $v$ with weight $\log(dv/R)/v$ gives
$O_{A,C}((\log N)^{2-C})$ uniformly in the interval. Summing the
outer harmonic weights and $d^{-2}$, then integrating in $x$,
proves the stated logarithmic saving.

Consequently a nonvanishing limit superior must come from the
discrepancy between actual residue-class samples and these
continuous densities. In the observed leading block $ab\le N$,
each fixed $(\ell,r)$ has $\ell r\ge0.001(2-0.001)N$, since
$x\ge0.001$ and $k\ge2$. There are at most five eligible sample
locations in a window of length $0.009N$ before enforcing the
coprimality filter. Averaging in one residue class therefore
cannot replace a bound on the sum of the discrepancies across
the growing set of pairs.

A sufficient remaining estimate is a lower bound $\delta>0$ for
$|\sum_k(B^{\le}_{k,+}-B^{\le}_{k,-})|$ along an unbounded
subsequence of the prescribed family, with
$|\sum_k(B^{>}_{k,+}-B^{>}_{k,-})|\le\delta/2$ along the same
subsequence. The asymptotic divisor reduction would then transfer
this to $\mathcal A_N$ and the fixed witness bound would refute S.
The finite data and the continuous-density estimate leave this
discrepancy bound open.
