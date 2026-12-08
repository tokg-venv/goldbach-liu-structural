# Extending the inverse-parity test through exponent 19

Fix the same bump and shifts $k=2,3,4,5$ as in the
[inverse-parity experiment](README_BUMP2_INVERSE_PARITY.md), on
$N=30030\cdot2^j$ with $R=\lfloor N^{2/5}\rfloor$. Define

$$
D_j=(\log N)^2\mathbb E[\epsilon\sigma]
    =(\log N)^2 A_N^{\le}/L_N,
\qquad M_j^{>}=\sum_{ab>N}|\text{weighted term}|.
$$

Here $A_N^{\le}$ is the signed actual low-block sum, $L_N$ is its
absolute mass, and $M_j^{>}$ includes the absolute value of each
individual term of the high block before summation. Thus
$|A_N^{\le}|-M_j^{>}$ is the reverse-triangle margin for the full
double remainder.

## Comparison by exponent parity through exponent 15

The [comparison CSV](data/bump2_dyadic_parity_comparison.csv) joins
the archived $j=0,\ldots,12$ and the extension through $j=19$.
The logarithm in $D_j$ is natural.

### Even exponents

| $j$ | $D_j$ | $A_N^{\le}$ | $M_j^{>}$ |
|---:|---:|---:|---:|
| 0 | $-0.561532$ | $-9.43645\times10^{-5}$ | 0 |
| 2 | $+5.295664$ | $+1.47946\times10^{-3}$ | 0 |
| 4 | $+0.027260$ | $+1.05896\times10^{-5}$ | 0 |
| 6 | $-2.247639$ | $-1.09445\times10^{-3}$ | 0 |
| 8 | $-0.212785$ | $-1.27933\times10^{-4}$ | 0 |
| 10 | $-0.080734$ | $-5.86241\times10^{-5}$ | $1.34911\times10^{-10}$ |
| 12 | $+0.174088$ | $+1.49404\times10^{-4}$ | $6.19782\times10^{-9}$ |
| 14 | $-0.012823$ | $-1.27957\times10^{-5}$ | $6.95914\times10^{-8}$ |

The latest three even points alternate signs. The new even point
has the smallest $|D_j|$ among the even samples. The smallest
even margin is $1.05896\times10^{-5}$ at $j=4$.

### Odd exponents

| $j$ | $D_j$ | $A_N^{\le}$ | $M_j^{>}$ |
|---:|---:|---:|---:|
| 1 | $-3.203824$ | $-6.82841\times10^{-4}$ | 0 |
| 3 | $-1.695298$ | $-5.70522\times10^{-4}$ | 0 |
| 5 | $-0.822814$ | $-3.57825\times10^{-4}$ | 0 |
| 7 | $-0.461984$ | $-2.50771\times10^{-4}$ | 0 |
| 9 | $+0.340835$ | $+2.25981\times10^{-4}$ | $3.76120\times10^{-12}$ |
| 11 | $+0.080595$ | $+6.37733\times10^{-5}$ | $1.14629\times10^{-9}$ |
| 13 | $+0.041251$ | $+3.82412\times10^{-5}$ | $2.35539\times10^{-8}$ |
| 15 | $+0.018547$ | $+1.98585\times10^{-5}$ | $1.65787\times10^{-7}$ |

Both $D_j$ and $A_N^{\le}$ decrease at every sampled odd step
from $j=9$ to $j=15$. The smallest odd $|D_j|$ and the smallest
odd margin, $1.96927\times10^{-5}$, occur at $j=15$.

All sixteen sampled margins are positive. At the three new
points $|A_N^{\le}|/M_j^{>}$ is approximately $1624$, $184$ and
$120$, respectively. The odd tail retains a positive sign but
its measured scaled correlation and margin shrink as the high
mass grows. The sampled even tail also reaches a smaller
scaled magnitude. A uniform asymptotic lower bound for either
parity requires more than these finite comparisons. In
particular, one sufficient condition would be an eventual
positive lower bound on $|D_j|$ along an unbounded subset of a
parity, combined with a margin over the high block on that
subset. The data leave that condition open.

## Exponents 16 through 19 and cancellation in the high block

Write $H_j$ for the signed net of the $ab>N$ block, including
the branch sign. The reverse-triangle margin uses $M_j^{>}$,
whereas the full double remainder is $A_N^{\le}+H_j$.

| $j$ | $D_j$ | $A_N^{\le}$ | $H_j$ | $M_j^{>}$ | $\lvert H_j\rvert/M_j^{>}$ |
|---:|---:|---:|---:|---:|---:|
| 16 | $+0.00758638$ | $+8.69141\times10^{-6}$ | $+3.47642\times10^{-10}$ | $3.63249\times10^{-7}$ | $0.0957\%$ |
| 17 | $-0.01253659$ | $-1.53279\times10^{-5}$ | $-1.99953\times10^{-9}$ | $7.03574\times10^{-7}$ | $0.2842\%$ |
| 18 | $+0.02380450$ | $+3.09843\times10^{-5}$ | $+2.59063\times10^{-10}$ | $1.26911\times10^{-6}$ | $0.0204\%$ |
| 19 | $-0.00442965$ | $-6.12473\times10^{-6}$ | $+2.33691\times10^{-9}$ | $2.16499\times10^{-6}$ | $0.1079\%$ |

The odd tail flips sign between $j=15$ and $j=17$ and remains
negative at $j=19$. Its sampled $|D_j|$ and $|A_N^{\le}|$ still
decrease at each odd step from $j=9$ to $j=19$. The even
samples rebound from $j=16$ to $j=18$ in both magnitudes.
On all twenty samples the reverse-triangle margin is positive.
The smallest sampled margin is $3.95974\times10^{-6}$ at $j=19$.

The high-block absolute mass increases at every step in the new
range and reaches $35.35\%$ of $|A_N^{\le}|$ at $j=19$.
The signed net does not show the same trend. At $j=19$ it is
only $0.0382\%$ of $|A_N^{\le}|$. Summing the absolute values of
the eight **branch nets** instead gives $5.09739\times10^{-9}$,
only $0.2354\%$ of the high-block absolute mass. Thus most of the
observed high-block cancellation is already present within its
individual branches. This explains the gap between the numerical
reverse-triangle margin and the full signed remainder at this
point. A uniform lower bound on an infinite subsequence, or a
uniform estimate on the high-block cancellation, remains open.

## Segmented enumeration and checks

At $j=15$, $N=984023040$ and $kN\pm m$ can exceed the unsigned
32-bit range. The [extension program](analyze_bump2_parity_extension.cpp)
works on intervals of $m$ and $kN\pm m$ with 64-bit arithmetic.
It factors each interval using the primes up to its square root,
then enumerates squarefree divisors $\ell,r>R$ at each admissible
location. The two complementary divisors determine the block by
the exact test $ab\le N$.
At $j=19$ the largest factorization argument is nearly $7.89\times10^{10}$,
so the prime table is sized from the maximum argument rather than
from the cutoff in the singular series. The cutoff check uses
128-bit integer arithmetic for the inequalities
$R^5\le N^2<(R+1)^5$.
Absolute masses and signed sums are
accumulated separately, with the same window and singular-series
midpoint as the archived code. The [branch CSV](data/bump2_parity_extension.csv)
records the raw branches before application of the outer branch
sign.

- At the 24 overlapping branches for $j=10,11,12$, all counts
  agree with the archives. The low nets agree within
  $8.3\times10^{-19}$ and the low absolute masses within
  $8.6\times10^{-15}$. The high nets and absolute masses agree
  within $3.9\times10^{-23}$.
- Independent CRT enumeration checks all 24 new high-block
  counts, signed sums and absolute masses. The largest difference
  in absolute mass is under $4.0\times10^{-23}$.
- Rerunning $j=15$ with a segment of 131071 entries instead of
  262144 reproduces all eight rows at the CSV precision.
- The extended executable reproduces all eight archived $j=15$
  rows byte for byte. Independent CRT enumeration agrees on the
  term counts in all 32 high-block branches for $j=16,\ldots,19$;
  the maximum net and absolute-mass discrepancies are below
  $8.3\times10^{-25}$ and $5.3\times10^{-23}$, respectively.
- Independently evaluating $E_R=\Lambda-L_R$ by a segmented
  prime sieve and short-divisor sums gives the full double remainder
  in each of the eight $j=19$ branches within $4.8\times10^{-20}$
  of the sum of the two recorded blocks.

These checks use the existing floating-point normalization. The
positive margins are numerical, and the infinite-subsequence
question remains open.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Wpedantic \
  experiments/fixed_window_scan/analyze_bump2_parity_extension.cpp \
  -o /tmp/goldbach-bump2-parity-extension
/tmp/goldbach-bump2-parity-extension > experiments/fixed_window_scan/data/bump2_parity_extension.csv
python3 experiments/fixed_window_scan/compare_bump2_dyadic_parity.py \
  > experiments/fixed_window_scan/data/bump2_dyadic_parity_comparison.csv
```
