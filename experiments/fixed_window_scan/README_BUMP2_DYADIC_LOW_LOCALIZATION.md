# Localizing the low-block second moment by complementary divisors

Let $N_j=30030\cdot2^j$. Write $B_N(R)$ for the signed $ab\le N$
block from the [second-moment analysis](README_BUMP2_DYADIC_SECOND_MOMENT.md).
Fix $0<\eta<1/10$, set $R_\eta=\lfloor N^{2/5+\eta}\rfloor$ and
put $\kappa=\eta/5$. In this note the cutoff $R_\eta$ is an
analytic decomposition parameter for the same witness
$\mathcal A_N$.

The new restriction is that the part of the double Möbius
remainder with complementary divisors near $ab=N$ can also be
removed. More precisely, take a smooth nonincreasing $\psi$
equal to one on $[0,1/2]$ and zero on $[1,\infty)$. Insert
$\psi(ab/N^{1-\kappa})$ in the double Möbius remainder at
$R_\eta$, and call the resulting signed sum $B_N^\psi$. Then

$$
B_N(R_\eta)=B_N^\psi+O_{\eta,A}((\log N)^{-A})\qquad(A>0).
$$

In particular the remaining complementary moduli satisfy
$ab<N^{1-\kappa}$.

## The discarded part

As in the earlier reduction write $m=a\ell$, $kN+s m=br$,
$P=\ell r$, $x=m/N$, $y=P/N$ and $F(x)=x(k+s x)$.
The complementary weight is $1-\psi(N^\kappa F(x)/y)$ since
$ab=NF(x)/y$. On its support $P\ll N^{1+\kappa}$. Since
$\ell,r>R_\eta$, both divisors are $\ll N^{3/5-\eta+\kappa}$,
which is $o(N)$. Thus the real conditions $\ell\le Nx$ and
$r\le N(k+s x)$ hold throughout the fixed bump support for
sufficiently large $N$.

Put $G(x,y)=h_k(x)(1-\psi(N^\kappa F(x)/y))$. Every fixed
mixed derivative $\partial_x^i(y\partial_y)^jG$ is uniformly
bounded. In fact $F$ is bounded away from zero on the support
of $h_k$, and derivatives hitting $\psi$ vanish unless
$N^\kappa F(x)/y$ lies in its fixed transition interval.

For the unit condition modulo 30030, use Möbius inversion over
$d\mid30030$ as in the [high-block proof](README_BUMP2_DYADIC_SECOND_MOMENT.md).
With $m=d\ell a$ and $a\equiv-skN\overline{d\ell}\pmod r$,
Poisson summation gives the following nonzero-frequency
weight and phase, before the divisor coefficients and fixed
normalizing constants.

$$
\frac{1}{dP}\,\Phi_h(P/N)\,e\!\left(-\frac{s k N h\overline{d\ell}}{r}\right),
\qquad
\Phi_h(y)=\int G(x,y)e\!\left(-\frac{hx}{dy}\right)dx.
$$

For $i\le2$ and any fixed $b>0$,

$$
\big|(y\partial_y)^i\Phi_h(y)\big|
\ll_{i,b}(1+|h|/y)^{-b}.
$$

To see this, differentiating the phase up to $i$ times gives a
polynomial in $hx/y$ of degree at most $i$. For $|h|/y>1$,
integrate by parts in $x$ at least $i+b$ times, using the
uniform derivative bounds on $G$. For $|h|/y\le1$, use the
bounded support and bound the resulting factors directly.

On a dyadic rectangle of sizes $U,V$ and $Q=UV$, apply
two-dimensional partial summation to the displayed weight.
Since $P\asymp Q$, the derivative bound costs at most
$Q^{-1}(1+|h|N/Q)^{-b}$ times the supremum of partial-rectangle
inverse sums. Use the single-frequency case of
[Bettin–Chandee, Theorem 1](https://arxiv.org/abs/1502.00769)
with variables $d\ell,r$ and parameter $-skNh$. The coefficient
$\ell^2$ norms have product $O(Q^{1/2}(\log N)^2)$. The
bound for all nonzero frequencies on the rectangle is thus

$$
\ll_{\varepsilon,b} N^\varepsilon(\log N)^2
\left[Q^{-3/20}(U+V)^{1/4}+Q^{-1/8}(U+V)^{1/8}\right]
\sum_{h\ne0}(1+|h|N/Q)^{-b+1/2}.
$$

For $b>3/2$, the sum is $O_b(Q/N)$ by the integral test,
also when $Q<N$. A rectangle contributing to this cutoff has
$Q\ll N^{1+\kappa}$ and $U+V\ll N^{3/5-\eta+\kappa}$. Thus,
apart from $N^\varepsilon$ and logarithms, the two terms after
the frequency sum are bounded by

$$
N^{-\eta/4+11\kappa/10},\qquad
N^{-1/20-\eta/8+\kappa}.
$$

Both exponents are negative for $\kappa=\eta/5$ and
$0<\eta<1/10$. Summing over the dyadic rectangles saves a
power of $N$ for the discrete minus continuous density.

The zero-frequency contribution has the same coprime-divisor
density as in the [previous estimate](README_BUMP2_DIVISOR_BLOCKS.md),
with the extra weight $1-\psi(N^\kappa F(x)/y)$. For fixed
$x,\ell$ the weight has uniformly bounded variation as a
function of $r$, so the same uniform Möbius partial summation
gives $O_{\eta,A}((\log N)^{-A})$. This controls the discarded
part of the full double remainder. Its difference from
$B_N(R_\eta)$ is the already controlled high block, and every
term of $B_N^\psi$ has $ab\le N$ for large $N$. This proves
the localization of $B_N(R_\eta)$.

## What the remaining second moment contains

For fixed $k,s,a,b$, the inner sum in $B_N^\psi$ has the
relation $br=kN+sa\ell$. The coprimality condition implies
$(a,b)=1$, so on solving the congruence one can write

$$
\ell=\ell_0+bt,\qquad r=r_0+sat.
$$

The nominal bump window for $t$ has length $0.009N/(ab)$,
at least a constant times $N^\kappa$ on the remaining support.
The cutoff $\ell,r>R_\eta$ can shorten this window. The
signed weights include $\mu(\ell_0+bt)\mu(r_0+sat)$ and the
two logarithmic factors. The offsets and the contributing
pairs $(a,b)$ depend on $N_j$. In the late-block averages the
replacement of $B_N(R_\eta)$ by $B_N^\psi$ changes the second
moment by $o(1)$, using the absolute-weight bound
$O((\log N)^4)$ and taking $A>4$ in the localization error.
The lower bound consequently needs correlations between
different instances of these moving linear forms. The
diagonal and shared-coordinate bounds already dispose of the
pairs where the two samples coincide or share a divisor.

## Dense averages give a zero second moment

There is a useful unconditional comparison for a dense family.
Let $\mathcal D_X$ be the multiples of 30030 in $[X,2X]$,
and extend the same prime-pair definition of $\mathcal A_N$
to all $N\in\mathcal D_X$. Then

$$
\frac{1}{|\mathcal D_X|}\sum_{N\in\mathcal D_X}|\mathcal A_N|^2=o(1).
$$

Here is why the usual average over the shift does not supply a
positive second-moment term. Uniformly in $N$, removing the
restriction $(m,N)=1$ changes the normalized prime pairing
by $O((\log N)^2/N)$. The weighted von Mangoldt terms it
removes are powers of primes dividing $N$. In the fixed
proportional interval for $m$, their total $\Lambda$ weight is
$O(\sum_{p\mid N}\log p)=O(\log N)$, and the other von Mangoldt
factor is $O(\log N)$. Also the even Goldbach singular series is
bounded below by a positive constant, so it suffices to show
the dense mean square tends to zero with the singular-series
division omitted.

Write $N=30030v$ and expand the mean square in shifts $k,k'$,
branch signs $s,s'$ and variables $(v,m,m')$. The four forms are

$$
m,\quad k\,30030v+s m,\quad m',\quad k'\,30030v+s'm'.
$$

Their linear parts are pairwise nonproportional. The
[Green–Tao linear-forms theorem](https://arxiv.org/abs/math/0606088),
with the inverse theorem of
[Green–Tao–Ziegler](https://arxiv.org/abs/1009.3998), applies
to the dense average in these three variables. To include the
smooth weight $(X/N)^2h_k(m/N)h_{k'}(m'/N)$, approximate it
uniformly by step functions on finitely many boxes in the
scaled variables. The unweighted theorem on the containing
boxes bounds the errors by a constant times the uniform
approximation error, since the product of the four von Mangoldt
factors is nonnegative. All four arguments are positive on the
region in question.

For any prime $p$ and any fixed $v$ modulo $p$, the forbidden
residues of $m$ are $0$ and $-sk\,30030v$, which coincide
exactly when $p\mid k\,30030v$. Their number is independent
of $s$. The same holds for $m'$ and $s'$, and the two variables
are independent when averaging the local factor at fixed $v$.
The local products and the archimedean weight are therefore
independent of both branch signs. Summing the main terms
with the factors $ss'$ cancels them, leaving $o(1)$ for the
dense square average.

The dyadic restriction $v=2^j$ is outside this linear-forms
average. In particular this dense $o(1)$ estimate cannot
control the contribution of a prescribed lacunary family.
On that family, write $U_{k,s}(N)$ for the normalized prime
branch before its outer sign. If the late-block mean square
of $\mathcal A_N$ is at least $c>0$ on infinitely many blocks,
at least one fixed pair of branches must have its block average of
$U_{k,s}(N_j)U_{k',s'}(N_j)$ differ from the product of the two
Hardy–Littlewood main terms by at least $c/64$ on infinitely
many of those blocks. This follows by expanding the square,
subtracting the canceling main terms and using the pigeonhole
principle on the 64 branch pairs. The needed positive late-block
second moment for $B_{N_j}^\psi$ remains unproved.

The [complementary-divisor reweighting](README_BUMP2_COFACTOR_REWEIGHTING.md)
removes the cofactor-one rows from an equivalent signed sum
and bounds the tails of its complementary-pair diagonal.
