# Inverse parity and the sign of the Möbius product

Work in the $ab\le N$ block of the [single-sample decomposition](README_BUMP2_RESIDUE_COUNTS.md),
on $N=30030\cdot2^j$ with $R=\lfloor N^{2/5}\rfloor$. At a sample
write $m=a\ell$, $kN+s m=br$. Put $t=kN\ell^{-1}\bmod r$ in
$1,\ldots,r-1$, $\epsilon=(-1)^t$ and $\sigma=\mu(\ell)\mu(r)$.
An occupied pair has $s=\epsilon$. The four cells classified by
$(\epsilon,\sigma)$ have signs $+,-,-,+$ in order
$(\text{even},+),(\text{even},-),(\text{odd},+),(\text{odd},-)$,
because every actual term has a positive magnitude and sign
$\epsilon\sigma$.

## The four weights

The numbers below are the signed actual weights, in units of
$10^{-3}$. The [group CSV](data/bump2_inverse_parity.csv) also gives
the continuous-density subtraction, the resulting signed discrepancy,
and the number of occupied pairs in each cell.

| $j$ | $k$ | Even, $\mu\mu=+1$ | Even, $\mu\mu=-1$ | Odd, $\mu\mu=+1$ | Odd, $\mu\mu=-1$ |
|---:|---:|---:|---:|---:|---:|
| 10 | 2 | $+9.533891$ | $-9.535497$ | $-9.548166$ | $+9.524533$ |
| 10 | 3 | $+12.421786$ | $-12.363679$ | $-12.405090$ | $+12.364509$ |
| 10 | 4 | $+14.921145$ | $-14.837137$ | $-14.914136$ | $+14.859814$ |
| 10 | 5 | $+17.140537$ | $-17.167402$ | $-17.187098$ | $+17.133366$ |
| 11 | 2 | $+11.300041$ | $-11.256350$ | $-11.261834$ | $+11.272154$ |
| 11 | 3 | $+14.631778$ | $-14.609554$ | $-14.590950$ | $+14.622034$ |
| 11 | 4 | $+17.500732$ | $-17.581836$ | $-17.520002$ | $+17.551213$ |
| 11 | 5 | $+20.199043$ | $-20.206514$ | $-20.199120$ | $+20.212937$ |
| 12 | 2 | $+13.219372$ | $-13.220395$ | $-13.222609$ | $+13.205569$ |
| 12 | 3 | $+17.104956$ | $-17.104132$ | $-17.087281$ | $+17.095318$ |
| 12 | 4 | $+20.530146$ | $-20.511736$ | $-20.493111$ | $+20.539459$ |
| 12 | 5 | $+23.657967$ | $-23.575031$ | $-23.606835$ | $+23.617746$ |

Within each parity, consider the difference between the two
Möbius signs, with the outer branch sign included. At $j=10$,
$k=5$ gets $-2.68649\times10^{-5}$ from its even cell pair and
$-5.37317\times10^{-5}$ from its odd cell pair. At $j=11$,
$k=2$ gets $(+4.36914,+1.03203)\times10^{-5}$ and $k=3$ gets
$(+2.22234,+3.10844)\times10^{-5}$ from the two parities. At
$j=12$, $k=5$ gets $(+8.29361,+1.09113)\times10^{-5}$ and $k=4$
gets $(+1.84108,+4.63485)\times10^{-5}$. Thus the reinforcing
imbalances vary by shift and parity. They are differences of
large cells with closely matched magnitudes.

## Backscan and the required correlation

Let $L_N$ be the sum of the absolute weights and $A_N^{\le}$ the
signed actual sum. With expectation taken under the probability
measure given by those absolute weights divided by $L_N$,

$$
A_N^{\le}=L_N\mathbb E[\epsilon\sigma]
 =L_N\mathbb E[\epsilon]\mathbb E[\sigma]
   +L_N\operatorname{Cov}(\epsilon,\sigma).
$$

The first summand is what independent signs with the measured
marginals would give. In the three late samples its absolute value
is below $0.04\%$ of the net. The signed statistic is therefore
almost entirely the joint deviation from those marginals at
these points.

| $j$ | $L_N$ | $A_N^{\le}$ | $\mathbb E[\epsilon\sigma]$ | $L_N\mathbb E[\epsilon]\mathbb E[\sigma]$ | Absolute mass of $ab>N$ |
|---:|---:|---:|---:|---:|---:|
| 10 | $0.215858$ | $-5.86241\times10^{-5}$ | $-2.71587\times10^{-4}$ | $-2.07138\times10^{-8}$ | $1.34911\times10^{-10}$ |
| 11 | $0.254516$ | $+6.37733\times10^{-5}$ | $+2.50567\times10^{-4}$ | $-2.38332\times10^{-8}$ | $1.14629\times10^{-9}$ |
| 12 | $0.297792$ | $+1.49404\times10^{-4}$ | $+5.01707\times10^{-4}$ | $+9.91212\times10^{-9}$ | $6.19782\times10^{-9}$ |

The [summary CSV](data/bump2_inverse_parity_summary.csv) covers
$j=0,\ldots,12$. The magnitude $|A_N^{\le}|$ exceeds even the
absolute mass of the $ab>N$ terms at all thirteen points. The
smallest sampled margin is $1.05896\times10^{-5}$ at $j=4$.
This is a comparison of numerical values on the sampled sequence.

There is an unconditional size bound for $L_N$ itself. In fact,
the positive mass for each fixed $k,s$ separately lies between
constant multiples of $(\log N)^2$ and $(\log N)^4$ for all
sufficiently large $N$ in the family. For the lower bound, take
$a=b=1$, restrict $m/N$ to a fixed closed interval inside the
bump support, and require both $m$ and $kN+s m$ to be squarefree.
If that integer interval has length $H$, there are
$(\varphi(30030)/30030)H+O(1)$ coprime candidates. A removed
square factor must come from a prime $p\ge17$. The two removal
conditions together exclude at most

$$
2H\sum_{n\ge17}n^{-2}+O(\sqrt N)\le H/8+O(\sqrt N),
$$

by counting each congruence modulo $p^2$ and using that both
arguments are $O(N)$. Since $\varphi(30030)/30030>1/8$, a positive
proportion survives. Each has a weight bounded below by a positive
constant times $(\log N)^2/(N\mathfrak S(N))$, since the two
arguments are comparable with $N$ and $R=N^{2/5}+O(1)$.

For the upper bound, each sample weight is $O((\log N)^2/N)$.
The count of all pairs per $m$ is at most $\tau(m)\tau(kN+s m)$,
where $\tau$ counts positive divisors. Split each divisor sum at
the square root and count the ensuing pairs of divisibility
conditions by CRT. Their moduli are coprime whenever they are
compatible with $(m,N)=1$, since $\gcd(m,kN+s m)=1$. A modulus
pair $(d,e)$ contributes $O(N/(de)+1)$, and there are $O(N)$
pairs of moduli up to the two square roots. The harmonic sum
gives $O(N(\log N)^2)$ before multiplying by the maximum weight.

It follows that an inverse-square logarithmic lower bound for
$|\mathbb E[\epsilon\sigma]|$ on an infinite subsequence would
give a uniform positive lower bound for $|A_N^{\le}|$ there.
An inverse-fourth-power logarithmic lower bound is necessary for
such an approach. For the original witness one must also control
the other block, for example by proving that its signed magnitude
is $o(1)$ on the same subsequence.

## A restriction on consecutive exponents

For a fixed $k,\ell,r$, put $P=\ell r$ and follow an occupied
sample $m$ from $N$ to $2N$. The same-branch representative is
$2m\bmod P$. If $2m<P$, it is even. If $2m>P$, its rescaled
position is at most $x^2/2<0.001$, where $x=m/N$, since
$P\ge m(k+s x)\ge m(2-x)$. Equality $2m=P$ is impossible for odd
$P$. Thus any occupied sample at both exponents must change
branches, reversing its signed weight.

In fact for $k=4,5$ the same pair cannot occur at consecutive
exponents in either branch. In the branch-change case the second
candidate is $m'=P-2m$, so $m'/P+2m/P=1$. Both ratios are at most
$1/(k-0.01)$ by the $ab\le N$ inequality at their own scales. This
would give $1\le3/(k-0.01)$, a contradiction for $k=4,5$.
Consequently even the late dominant shifts cannot carry their
signal forward by retaining the same pairs. A bound for the signed
correlation of the changing pairs along the prescribed family
remains open.

The [dyadic extension](README_BUMP2_DYADIC_PARITY_EXTENSION.md)
continues the scaled correlation and reverse-triangle test through
$j=19$ and records the signed cancellation in the high block.
The [parity lower-bound analysis](README_BUMP2_DYADIC_LOWER_BOUND.md)
checks which inverse cycles can reflect and whether reflected
phases can both occupy the actual bump window.

## Reproduction

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  experiments/fixed_window_scan/analyze_bump2_residue_counts.cpp \
  -o /tmp/goldbach-bump2-residue-counts
/tmp/goldbach-bump2-residue-counts --parity \
  > experiments/fixed_window_scan/data/bump2_inverse_parity.csv
python3 experiments/fixed_window_scan/summarize_bump2_inverse_parity.py \
  > experiments/fixed_window_scan/data/bump2_inverse_parity_summary.csv
```

The two Möbius groups in each branch reconstruct the previous
occupied count exactly and its signed weight and signed
discrepancy within $10^{-14}$ at all 104 branches. Independent
factorization and modular inversion for $j=0,\ldots,3$ reproduce
all 64 group counts and weights within $5\times10^{-16}$ for the
weights. The original no-flag mode reproduces the archived output
for $j=0,1,2$ byte for byte.
