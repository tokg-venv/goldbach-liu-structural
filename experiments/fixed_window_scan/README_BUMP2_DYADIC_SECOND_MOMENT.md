# A second-moment test for the fixed symmetric witness

Let $N_j=30030\cdot2^j$, and let $\mathcal A_N$ be the
[normalized fixed-witness pairing](README_BUMP2_SYMMETRIC_WITNESS.md).
For a cutoff $R$ in the range of the
[divisor reduction](README_BUMP2_DIVISOR_REDUCTION.md), let
$B_N(R)$ and $H_N(R)$ denote the signed double Möbius remainder
with $ab\le N$ and $ab>N$, respectively. Then

$$
\mathcal A_N=B_N(R)+H_N(R)+O_A((\log N)^{-A}).
$$

The numerical experiments use $R=\lfloor N^{2/5}\rfloor$.
The cutoff is a parameter in this decomposition of the same
pairing. The second-moment calculation below applies at this
cutoff and at $R_\eta=\lfloor N^{2/5+\eta}\rfloor$ with fixed
$0<\eta<1/10$. The higher cutoff admits control of the full high
block.

## What a second-moment lower bound would give

On the late block $J\le j<2J$, the triangle inequality for
the root mean square norm gives

$$
\left(\frac1J\sum_{J\le j<2J}|\mathcal A_{N_j}|^2\right)^{1/2}
\ge
\left(\frac1J\sum_{J\le j<2J}|B_{N_j}|^2\right)^{1/2}
-\left(\frac1J\sum_{J\le j<2J}|H_{N_j}|^2\right)^{1/2}-o(1).
$$

A positive limit superior for the low-block mean square, with
vanishing high-block mean square, would supply one uniformly
nonzero point in each of infinitely many late blocks. At least
one parity would contain infinitely many of those points. A zero
block mean square could still allow nonzero points on a
zero-density subsequence.

Write a low-block sample as $i=(k,s,m,\ell,r)$ with
$u=kN+s m$, $m=a\ell$ and $u=br$. Its signed normalized
weight $b_i$ includes $s\mu(\ell)\mu(r)$ and satisfies
$|b_i|\ll (\log N)^2/N$. The square is the sum of $b_i b_{i'}$
over pairs of samples at the **same** $N$. The following terms
are negligible, even after taking absolute values.

- **The diagonal.** The [absolute-weight bound](README_BUMP2_INVERSE_PARITY.md)
  $\sum_i|b_i|\ll(\log N)^4$ gives
  $\sum_i b_i^2\ll (\log N)^6/N$.
- **A shared input or output integer.** For fixed $m$ the
  number of choices is at most
  $\sum_{k,s}\tau(m)\tau(kN+s m)\ll_\varepsilon N^\varepsilon$.
  The same estimate holds at fixed $u$ by summing over the
  eight branches. Squaring the absolute totals within each
  class and summing gives $O_\varepsilon(N^{-1+\varepsilon})$.
- **A shared divisor.** For each $\ell>R$, there are $O(N/\ell)$
  values of $m$ and $O_\varepsilon(N^\varepsilon)$ choices of $r$
  per branch and $m$. The absolute total at this $\ell$ is
  $O_\varepsilon(N^\varepsilon/\ell)$, with logarithms absorbed.
  Squaring and summing over $\ell>R$ gives
  $O_\varepsilon(N^\varepsilon/R)$ with a rescaled $\varepsilon$.
  For fixed $r$, count the $m$ in one residue class modulo $r$
  within the window. The bound also covers a divisor that occurs
  as $\ell$ in one sample and $r$ in the other, by squaring the
  sum of its two absolute totals.

One can also discard $|m-m'|\le N^{1-\delta}$ at cost
$O_{\varepsilon,\delta}(N^{-\delta+\varepsilon})$ for fixed
$0<\delta<1$. For each integer $m$ use the same bound on its
absolute total and the totals at the $O(N^{1-\delta})$ nearby
integers. Thus any constant mean-square lower bound must come
from correlations between different divisor pairs and sample
positions. These terms carry products of four Möbius signs and
both branch signs. Discarding the signs gives a polylogarithmic
upper bound and provides no lower bound for their signed sum.

For orientation, the means of squares in the
[archived scan](data/bump2_dyadic_parity_comparison.csv) at
$R=\lfloor N^{2/5}\rfloor$ are as follows. $M^{>}_j$ is the sum
of absolute weights of individual high-block terms.

| Exponents | Mean $B_N^2$ | Mean $H_N^2$ | Mean $(M^{>}_j)^2$ |
|---|---:|---:|---:|
| 0–3 | $7.47369\times10^{-7}$ | 0 | 0 |
| 4–7 | $3.47212\times10^{-7}$ | 0 | 0 |
| 8–11 | $1.87345\times10^{-8}$ | $2.37344\times10^{-22}$ | $3.33050\times10^{-19}$ |
| 12–15 | $6.08551\times10^{-9}$ | $2.37165\times10^{-18}$ | $8.23035\times10^{-15}$ |
| 16–19 | $3.27006\times10^{-10}$ | $2.41181\times10^{-18}$ | $1.73120\times10^{-12}$ |

The numerical dominance of the low-block second moment is
compatible with both means tending to zero.

## High block with small divisor product

Put $P=\ell r$, $x=m/N$ and $F(x)=x(k+s x)$. In a high branch,
$P<N F(x)<0.051N$, and $F'(x)>1.9$ on the bump support.
For each pair, count the admissible real interval in its CRT
progression modulo $P$, including the fixed unit restriction
modulo 30030. A progression count on a subinterval differs
from its density by $O(1)$, and partial summation costs a
bounded factor because the window has bounded total variation.
This leaves an $O(1)$ weighted discrepancy before the factor
$1/N$ and the two logarithmic weights.

For $P\le Y$ there are $O(Y\log N)$ pairs. Thus the total
high-block discrepancy on those pairs is
$O(Y(\log N)^3/N)$. The
[signed continuous-density estimate](README_BUMP2_DIVISOR_BLOCKS.md)
remains $O_A((\log N)^{-A})$ with the additional product cutoff.
For fixed $x,\ell$ it imposes another upper bound on the
interval of $r$ in the Möbius inversion proof. The same proof
allows lower bounds of fixed power size on both divisors and
restrictions to dyadic rectangles, uniformly up to logarithmic
factors in the number of rectangles. The signed contribution
from $P\le N^{1-\kappa}$ tends to zero for any fixed $\kappa>0$.

## High block with both divisors above $N^{2/5+\eta}$

There is a power-saving discrepancy estimate in this more
balanced region. The signed density then gives

$$
H_N(R_\eta)=O_{\eta,A}((\log N)^{-A})\qquad(A>0).
$$

Use the single-frequency case of
[Bettin and Chandee, Theorem 1](https://arxiv.org/abs/1502.00769).
Put $\kappa=\eta/1000$ and $\delta=N^{-\kappa}$. In dyadic
rectangles of scales $U,V$ for $\ell,r$, write $Q=UV$. Those
with maximum product at most $N^{1-\kappa}$ were handled above.
The other relevant rectangles have $Q\gg N^{1-\kappa}$,
$Q\ll N$, and $U+V\ll N^{3/5-\eta}$, since both divisors exceed
$N^{2/5+\eta}$ and $P=O(N)$. The latter bound also holds in
the smoothing band used next. In this range $\ell,r=o(N)$,
so $\ell\le Nx$ and $r\le N(k+s x)$ hold throughout the bump
support for sufficiently large $N$.

Replace $P/N<F(x)$ by a smooth step across a band of width
$\delta$. Majorize the error by a smooth nonnegative cutoff
supported in $|F(x)-P/N|\le O(\delta)$ and use absolute
divisor coefficients for it. Both windows have the form
$h_k(x)\chi_\delta(F(x)-y)$ with $y=P/N$ and $i$th
derivatives of the step or band cutoff bounded by
$O_i(\delta^{-i})$. The continuous density of the band with
absolute coefficients is $O(\delta(\log N)^4)$, since $F'>1.9$
and the two harmonic divisor sums contribute at most two
further logarithms. It suffices to control the discrete minus
continuous sum for these two smoothed windows.

Restrict the coefficients to $(\ell r,30030)=1$, as required
by the unit condition on $m$. Include $(m,30030)=1$ by summing over $d\mid30030$ with
coefficient $\mu(d)$. For $d\mid m$ write $m=d\ell a$, where
$a\equiv -s kN\overline{d\ell}\pmod r$. Poisson summation gives
the continuous density at frequency zero and, for $h\ne0$, the
following normalized factor and phase, up to fixed constants,
with $e(t)=e^{2\pi i t}$.

$$
\frac{1}{dP}\,\Phi_h(P/N)\,e\left(-\frac{s kNh\overline{d\ell}}{r}\right),
\qquad
\Phi_h(y)=\int h_k(x)\chi_\delta(F(x)-y)
                         e\left(-\frac{h x}{d y}\right)\,dx.
$$

For $|h|>N^{4\kappa}$, three integrations by parts in $x$ give
$|\Phi_h(y)|\ll N^{3\kappa}|h|^{-3}$ using $y\ll1$. The
tail on each rectangle is $O(N^{-5\kappa}(\log N)^2)$
by absolute summation. For $1\le |h|\le N^{4\kappa}$ and
$y\gg N^{-\kappa}$, up to two derivatives in $y$ cost at most
$O(N^{12\kappa})$, since a phase derivative costs
$O(|h|y^{-2})$. In the scaled variables $\ell/U,r/V$,
two-dimensional partial summation for the weight
$\Phi_h(P/N)/(dP)$ therefore costs $O(N^{12\kappa}/Q)$
times the maximum of the unweighted inverse sums over partial
rectangles.

Bettin–Chandee applies with inverse variable $d\ell$, modulus
variable $r$, and integer phase parameter $-s kNh$. The fixed
multiples of $d$ and the partial-rectangle restrictions are
allowed in the arbitrary coefficients. The product of the
two coefficient $\ell^2$ norms is $O(Q^{1/2}(\log N)^2)$.
After the factor $1/Q$, the bound apart from logarithms and
$N^\varepsilon$ is

$$
\left(1+\frac{|h|N}{Q}\right)^{1/2}
\left(Q^{-3/20}(U+V)^{1/4}+Q^{-1/8}(U+V)^{1/8}\right).
$$

The first factor costs $O(N^{5\kappa/2})$. The two terms in
parentheses are $O(N^{-\eta/4+3\kappa/20})$ and
$O(N^{-1/20-\eta/8+\kappa/8})$. Both still save a power after
paying $N^{12\kappa}$ for derivatives and $N^{4\kappa}$ for the
number of frequencies, since $\kappa=\eta/1000$ and
$\varepsilon$ can be arbitrarily small. The number of
rectangles is logarithmic. The nonzero frequencies, small
product error and smoothing band all give power savings. The
signed continuous-density estimate then proves the claimed
inverse-logarithmic savings for the full high block at $R_\eta$.

At the original cutoff $\lfloor N^{2/5}\rfloor$ the same proof
removes the part with both divisors above $N^{2/5+\eta}$,
using its original logarithmic weights. Together with the
small-product bound, this leaves only
$\min(\ell,r)<N^{2/5+\eta}$ with $P>N^{1-\kappa}$.
The first Bettin–Chandee exponent becomes critical there at
$Q\asymp N$, $U+V\asymp N^{3/5}$. This argument gives no
saving for the whole high block at the original cutoff.

## Remaining lower bound

Using $R_\eta$ in the decomposition preserves the fixed witness
and gives $\mathcal A_N=B_N(R_\eta)+O_{\eta,A}((\log N)^{-A})$.
A positive limit superior of the late-block mean square of
$B_N(R_\eta)$ would therefore suffice for an infinite subsequence
in at least one parity. The diagonal and shared-coordinate
estimates leave the signed off-diagonal correlation to control.
They provide no positive lower bound for it.

The [low-block localization](README_BUMP2_DYADIC_LOW_LOCALIZATION.md)
further restricts the complementary divisors and proves a
zero second moment for the corresponding dense shift average.
