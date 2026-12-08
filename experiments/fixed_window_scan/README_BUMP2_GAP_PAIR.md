# Gap-derivative witnesses and a fixed pair

The output is bump 2 and $B=8.2$. The seven gaps are
$G_k=[k+0.01,k+0.99]$ for $k=1,\ldots,7$. The input is
$g(u)=\sqrt u\,\psi(u)$, with $\psi'$ zero off the seven gaps
and $\psi$ zero at the two outer endpoints of $[0.99,8.01]$.
In particular, $\psi$ can be a nonzero constant on a shift window.
The full signed arithmetic minus model load is retained.

Let $P_k$ be the cumulative load on $G_k$ divided by
$\mathfrak S(N)$, and $w_k=\int_{G_k}du/W_N(u)$. The optimal
derivative is proportional to $(\bar P-P_k)/W_N$ on $G_k$,
where $\bar P=\sum w_kP_k/\sum w_k$. Its integral is zero.
Integration by parts, followed by the weighted variance identity,
gives the exact normalized optimum

$$
q_{\rm gap}^2
=\frac{2\pi}{\|v_f\|^2}
 \frac{\sum_{i<j}w_i w_j(P_j-P_i)^2}{\sum_k w_k}.
$$

The script also encloses the same optimum via the direct centered
variance. The two outer endpoints impose only one common
zero-integral constraint on the derivative. Smooth derivatives
supported in the gap interiors approximate the optimizer in the
energy norm, with that constraint preserved by subtracting a
small smooth correction of integral one. Thus the score gives a
lower bound for the full Hardy operator via the existing
[negative-frequency criterion](../../lean/paper/src/LiLiuOneSided.lean).

## Certified scores and the fixed-pair backscan

At j=10,11,12 the cumulative load and weight intervals come from
the [cross-shift region certificates](data/bump2_cross_shift_gap_regions.csv).
The comparison is to the full input window with the same output.
The last column is the largest of the 21 individual squared-score
terms. Its lower endpoint exceeds all of the other upper endpoints
at each of the three points.

| j | Seven-gap score, units of 1e-4 | Fraction of full score | Largest pair |
|---:|---:|---:|---|
| 10 | (0.9764319, 0.9870278) | 87.05–91.51% | (1,5) |
| 11 | (2.0199000, 2.0367608) | 92.85–95.66% | (1,3) |
| 12 | (2.7273104, 2.7473027) | 94.38–96.29% | (1,5) |

Select one pair by maximizing the minimum certified lower endpoint
of its contribution at j=10,11,12. This selects $(G_1,G_5)$.
The backscan covers every j from 0 to 12 with that pair fixed.
For j=0 through 9 the code recomputes normalized shift masses
by interval arithmetic. The exact arithmetic atoms are unchanged;
the total midpoint mass error of the preceding branches bounds
the error in each plateau.

If only those two gaps can carry the derivative, the exact optimum
has denominator $w_i+w_j$ in place of $\sum_k w_k$ and only one
pair in the numerator. This gives a separate two-gap witness,
while the pair's entry in the 21-term table uses the seven-gap
denominator. The two-gap score ranges across the sampled moduli
from about $3.72\times10^{-5}$ at j=9 to $3.45\times10^{-3}$ at j=2.
At j=12 it is $(1.6246797,1.6357220)\times10^{-4}$.
The signed difference changes sign repeatedly. The finite values
exhibit neither monotone decay nor an asymptotic floor.

## Explicit reduction for the analytic estimate

For $N=30030\cdot2^j$ the chosen pair is the sum of the normalized
signed masses from shifts $k=2,\ldots,5$. Let $E_k^\pm(x)$ be the
normalized cumulative prime-pair count on $[0.001,x]$ after
subtracting its model density, as in the
[weighted prime-pair definition](README_BUMP2_REVERSE_TRIANGLE.md#exact-weighted-prime-pair-discrepancy).
Write

$$
A_k(x)=\frac{\sqrt{k+x}+\sqrt{k-x}}2,\qquad
B_k(x)=\frac{x}{\sqrt{k+x}+\sqrt{k-x}}.
$$

Integration by parts in the physical output variable gives

$$
P_5-P_1=-\sum_{k=2}^5\int_I
 \left[(f A_k)'(E_k^+-E_k^-)+(f B_k)'(E_k^++E_k^-)\right]\,dx ,
\qquad I=[0.001,0.01].
$$

The model cancels exactly in $E_k^+-E_k^-$. The second term
is still centered by the sum of the two model densities.
Since $\|f'\|_1=2$, $0\le f\le1$, and $b=0.01$, useful uniform
coefficient bounds are

$$
\|(fA_k)'\|_1\le 2\sqrt k+\frac{b^2}{8(k-b)^{3/2}},
\qquad
\|(fB_k)'\|_1\le\frac{3b}{2\sqrt{k-b}} .
$$

For the first bound use $A_k\le\sqrt k$ and
$|A_k'(x)|\le x/(4(k-b)^{3/2})$. For the second use that $B_k$
is increasing and $B_k(b)\le b/(2\sqrt{k-b})$.
The script also encloses the two actual finite count terms for
$j=10,11,12$. At these points the common centered term has
absolute value below $2.90\times10^{-7}$, while the signed
count term has absolute value above $8.06\times10^{-5}$.
Their sum independently agrees with the archived plateau difference.

An explicit uniform conversion to an operator witness follows
from $W_N(u)^{-1}\ge c_- u^{-3}$ on the seven gaps, where
$c_-=e^{-2}8^{-2/\log 30030}$. Let
$w_i^0=\int_{G_i}u^{-3}\,du$. The function $xy/(x+y)$ increases
in both positive arguments, and
$\|v_f\|^2\le e^2J/(2\pi)$ with
$J=(0.009)(1/2+16(0.01)/0.009)^2$ by the bump derivative bound.
Consequently on the entire doubling family

$$
q_{\{1,5\}}(N)\ \ge\
\frac{2\pi}{e\sqrt J}
\sqrt{c_-\frac{w_1^0w_5^0}{w_1^0+w_5^0}}\,
|P_5-P_1|
\ \ge\ 0.03075\,|P_5-P_1|.
$$

The seven weights and the output normalization also have positive
finite limits on this family. By the finite sum identity,
$\limsup q_{\rm gap}>0$ is equivalent to
$\limsup|P_j-P_i|>0$ for some fixed pair among the 21.
A uniformly nonzero weighted signed count integral on an unbounded
subsequence, with a strictly smaller common centered error, would
therefore yield a counterexample to S via this fixed-window route.
Conversely, uniform vanishing of both branch prefix errors at the
applicable fixed shifts forces each plateau difference and the
seven-gap score to vanish. The outstanding arithmetic step is
such a two-prime estimate along the specified family. The finite
certificates do not determine that estimate or the truth of S.

[Scores and backscan](data/bump2_gap_derivative_scores.csv) ·
[All 21 pair terms per modulus](data/bump2_gap_derivative_pairs.csv) ·
[Signed and common count terms](data/bump2_gap_fixed_pair_channels.csv) ·
[Fixed symmetric input with exact model cancellation](README_BUMP2_SYMMETRIC_WITNESS.md)

Run with NumPy and python-flint 0.8.0 installed.

    OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/certify_bump2_gap_pair.py
