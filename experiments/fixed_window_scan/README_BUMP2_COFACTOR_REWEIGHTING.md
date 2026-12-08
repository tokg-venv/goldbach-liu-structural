# Reweighting the short complementary divisors

Use $N=30030\cdot2^j$, the raised cutoff
$R=\lfloor N^{2/5+\eta}\rfloor$ and the smooth cutoff
$\psi(ab/N^{1-\kappa})$ of the
[low-block localization](README_BUMP2_DYADIC_LOW_LOCALIZATION.md),
with $0<\eta<1/10$ and $\kappa=\eta/5$. For $m=a\ell$ and
$kN+sm=br$, one can replace the log factors of the long-divisor
remainder by log factors on the complementary divisors.
In fact, uniformly for real $c_1,c_2$ with
$|c_1|+|c_2|\ll\log N$, the following representation holds:

$$
\mathcal A_N=\frac{1}{N\mathfrak S(N)}
\sum_{k=2}^{5}\sum_{s=\pm1} s
\sum_{\substack{m=a\ell,\ kN+sm=br\\(m,N)=1,\ \ell,r>R}}
h_k(m/N)\,\psi(ab/N^{1-\kappa})\,
\mu(\ell)\mu(r)(\log a-c_1)(\log b-c_2)
+O_{\eta,A}((\log N)^{-A}).
$$

Taking $c_1=c_2=0$ makes every term with $a=1$ or $b=1$ zero
in this representation. The unit and coprimality conditions
then imply $a,b\ge17$ and $ab\ge17\cdot19$. This is a
reweighting of the signed sum, rather than a claim that the
$a=1$ or $b=1$ contributions under the original weights vanish
separately.

## Branchwise cancellation with one unweighted short divisor sum

Write $M_0=30030$, $U_R(n)=\sum_{d\mid n,d\le R}\mu(d)$ and
$L_R(n)=\sum_{d\mid n,d\le R}\mu(d)\log(R/d)$. The needed
arithmetic input is uniform cancellation of the coprime
harmonic Möbius sum

$$
\sum_{n\le Y,\,(n,q)=1}\frac{\mu(n)}{n}
\ll_{A,C}(\log Y)^{-A}\qquad(q\le Y^C)
$$

for any fixed $A,C>0$. For the proof write
$\mu(n)\mathbf 1_{(n,q)=1}$ as the convolution of $\mu$ with
the indicator of integers supported on primes dividing $q$.
For the unweighted sum up to $Y$, split the convolution
variable $b$ at $\sqrt Y$. On the smaller part the ordinary
Möbius sum bound saves an arbitrary power of $\log Y$, and
$\sum_b b^{-1}\le\prod_{p\mid q}(1-1/p)^{-1}\ll_C\log Y$.
For the larger part, after taking absolute values and dividing
by $Y$, the cost is
$\ll Y^{-1/4}\prod_{p\mid q}(1-p^{-1/2})^{-1}
\ll_\varepsilon Y^{-1/4}q^\varepsilon$. The last bound follows
by comparing each factor for a sufficiently large prime with
$p^\varepsilon$ and absorbing the finitely many remaining
primes into a constant. Take $\varepsilon<1/(8C)$. This gives
$\sum_{n\le Y,(n,q)=1}\mu(n)\ll_{A,C}Y(\log Y)^{-A}$.
For fixed $q$ the full convergent harmonic sum is zero by the
Euler product for $\zeta(s)^{-1}\prod_{p\mid q}(1-p^{-s})^{-1}$
as $s\downarrow1$. Partial summation bounds its tail uniformly
as above, since $q\le Z^C$ also holds for every $Z\ge Y$.

In a single branch $n=kN+sm$ with $(m,N)=1$, let
$\mathcal T_v(F,G)$ be the normalized sum of $v(m/N)F(m)G(n)$.
The smooth $v$ is supported in the fixed bump interval and
may have derivative norms of polylogarithmic size in $N$.
Then each of

$$
\mathcal T_v(U_R,\Lambda),\quad \mathcal T_v(\Lambda,U_R),\quad
\mathcal T_v(U_R,L_R),\quad \mathcal T_v(L_R,U_R),\quad
\mathcal T_v(U_R,U_R)
$$

is $O_{\eta,A}((\log N)^{-A})$. In particular, this holds
before taking the difference between the two branch signs.

For the prime–divisor terms, expand $U_R$ and apply maximal
Bombieri–Vinogradov exactly as in the
[truncated divisor reduction](README_BUMP2_DIVISOR_REDUCTION.md).
The main term involves $\sum_{d\le R,(d,M_0)=1}\mu(d)/\varphi(d)$.
Use $d/\varphi(d)=\sum_{c\mid d}\mu^2(c)/\varphi(c)$ to write
this as

$$
\sum_{c\le R,\,(c,M_0)=1}\frac{\mu(c)}{c\varphi(c)}
\sum_{e\le R/c,\,(e,cM_0)=1}\frac{\mu(e)}e.
$$

For $c\le\sqrt R$ the harmonic bound applies uniformly to the
inner sum. The outer coefficients are absolutely summable.
For $c>\sqrt R$ the elementary bound $1/\varphi(c)\ll
\log(2c)/c$ and the inner harmonic majorant $O(\log R)$
give a power saving. Thus the principal part tends to zero
in each branch with any inverse-logarithmic saving.

For two divisor sums, $d,e\le R$ are coprime to $M_0$ and their
compatibility condition is $(d,e)=1$, since $kN$ has the same
prime factors as $M_0$. Poisson summation in the compatible
progressions, of modulus at most $M_0R^2$, gives power-small
errors as in the earlier reduction. In the density main term,
the factor from $U_R$ gives an inner sum
$\sum_{d\le R,(d,eM_0)=1}\mu(d)/d$. The uniform harmonic bound
applies since $eM_0\le R^2$ for large $R$. Summing over $e$
costs at most two powers of $\log R$, including any log weight
from $L_R$.

## Changing the long-divisor weights

For $n>1$, define
$G_R^{(c)}(n)=\sum_{d\mid n,d>R}\mu(d)(\log(n/d)-c)$.
Since $\sum_{d\mid n}\mu(d)=0$, the identity for the old
remainder $E_R=\Lambda-L_R$ is

$$
E_R(n)-G_R^{(c)}(n)=[\log(n/R)-c]U_R(n).
$$

In each branch, expand the product of the two remainders
using this identity. The added terms all contain $U_R$ and
can be treated by the branchwise bounds above after expanding
$E_R=\Lambda-L_R$. Absorb the multipliers $\log(n/R)-c$ into
the smooth weight. On the support they are $\log(N/R)-c$
plus either $\log x$ or $\log(k+s x)$, with uniformly smooth
bounded latter terms.

The [localization proof](README_BUMP2_DYADIC_LOW_LOCALIZATION.md)
then applies with the new weights. To see this, expand
$\log a-c_1=\log(N/\ell)-c_1+\log x$ and
$\log b-c_2=\log(N/r)-c_2+\log(k+s x)$. Each of the four terms
has the same smooth window up to fixed smooth factors, and
its divisor coefficients have size $O(\log N)$ in each
variable. These are exactly the norms used in the nonzero
Poisson-frequency estimate. In the zero-frequency estimate,
the extra logarithms of divisor size have at most
polylogarithmic supremum and total variation on the range, so
the same Möbius partial summation gives the stated error.

Changing $c_1,c_2$ leaves the signed sum invariant to this
precision. Choosing $c_1=\log a_0$ or $c_2=\log b_0$ allows
any one designated row or column of the complementary-divisor
labels to be made zero. As another consequence, the three
sums with weights $1$, $\log a$ and $\log b$ in place of
$\log a\log b$ are each $O_{\eta,A}((\log N)^{-A})$, by taking
differences at $(c_1,c_2)=(0,0),(1,0),(0,1),(1,1)$. The
surviving quantity is a joint log-weighted correlation.

## Grouping the square by complementary pairs

Use $c_1=c_2=0$ and let $Q_{a,b}(N)$ be the total over all
shifts and signs at a fixed complementary pair in the new
localized sum. The weight per sample is
$O(\log a\log b/N)$, including normalization. For each branch,
$(a,b)=1$ implies that the allowed $m$ lie in one residue class
modulo $ab$. The bump interval has length $O(N)$, and the
cutoff requires $ab<N^{1-\kappa}$. Consequently

$$
|Q_{a,b}(N)|\ll \frac{\log a\log b}{ab}
$$

uniformly in $N$. Squaring this majorant gives a summable
sequence over all complementary pairs. Hence the diagonal in
the complementary-pair labels, $\sum_{a,b}|Q_{a,b}(N)|^2$,
has a tail $O((\log H)^2/H)$ outside $a,b\le H$, uniformly in
$N$, by summing each of the two one-variable tails. A positive
late-block mean square for that diagonal would imply a
positive late-block mean square for some fixed pair $(a,b)$.
Conversely, if the late-block mean square tends to zero for
every fixed pair, the whole complementary-pair diagonal tends
to zero in that average. These statements follow by truncating
the summable majorant and applying the finite pigeonhole
principle.

Each fixed pair still contains the two moving affine Möbius
arguments from the previous localization. Moreover the full
second moment has the cross products between different
complementary-pair labels. The reweighting changes its late-block
mean by $O_{\eta,A}(J^{-A})$ for every fixed $A$, since the
original and reweighted sums are $O((\log N)^4)$ by the same
absolute-weight bound. A positive diagonal in the complementary
labels does not supply a lower bound unless the cross products
are controlled. The conversion to complement logs and the
uniform diagonal tail leave those correlations open.

The [fixed-pair scan](README_BUMP2_FIXED_COFACTOR_SCAN.md)
ranks small complementary pairs and measures their projection
against the rest of the full sum on held-out exponents.
