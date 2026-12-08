# A circle-method reduction for the symmetric witness

This note studies the signed count $\mathcal A_N$ of the
[fixed symmetric Hardy witness](README_BUMP2_SYMMETRIC_WITNESS.md)
on $N=30030\cdot2^j$. The major-arc main terms cancel on each
individual arc. Siegel–Walfisz excludes the logarithmic-denominator
major arcs unconditionally. Under Dirichlet GRH the excluded
major-arc range is larger. In both cases the unproved part is a signed
minor-arc correlation along the prescribed doubling family.

## Exact Fourier identity

Write $e(t)=e^{2\pi i t}$, $h_k(x)=f(x)A_k(x)$, and let $\chi$ be
a fixed even smooth function supported in $[-1/4,1/4]$ and equal
to one on $[-0.01,0.01]$. For $2\le k\le 5$ put

$$
U_{k,N}(\theta)=\sum_{(m,N)=1}\Lambda(m)h_k(m/N)e(m\theta),
\qquad
V_{k,N}(\theta)=\sum_{n\ge1}\Lambda(n)
   \chi((n-kN)/N)e((n-kN)\theta).
$$

The first polynomial is supported at positive indices. The second
is centered on $kN$ and has both positive and negative indices.
By Fourier orthogonality,

$$
\mathcal A_N=\frac1{N\mathfrak S(N)}
\sum_{k=2}^5\int_{\mathbb R/\mathbb Z}
 V_{k,N}(\theta)\bigl(U_{k,N}(-\theta)-U_{k,N}(\theta)\bigr)\,d\theta .
$$

Indeed the two products select $n=kN+m$ and $n=kN-m$ respectively.
On the support of $h_k$, the additional cutoff equals one at either
position.

## Cancellation on each major arc

Let $2\le P$ and $2P^2<N$. For each reduced $r/q$ with $q\le P$ take
the arc $\theta=r/q+\beta$, $|\beta|\le P/(qN)$, modulo one.
The arcs are disjoint since the distance between distinct reduced
fractions with denominators $q,s$ is at least $1/(qs)$ and the
sum of their radii is $P(q+s)/(qsN)<1/(qs)$. Denote the union by
$\mathfrak M_N(P)$ and its complement by $\mathfrak m_N(P)$.

Put $y=N\beta$, $d_q=\mu(q)/\varphi(q)$, and use the Fourier
integrals with positive sign

$$
H_k(y)=\int h_k(x)e(yx)\,dx,\qquad
C(y)=\int\chi(x)e(yx)\,dx .
$$

The principal approximations on this arc are

$$
U_{k,N}(\pm\theta)\ \leadsto\ N d_q H_k(\pm y),
\qquad
V_{k,N}(\theta)\ \leadsto\ N d_q e(-kNr/q) C(y).
$$

These follow by partial summation from the rational prime-sum
main term $d_q X$. For the centered polynomial the factor
$e(-kN\beta)$ is absorbed by translating the integral; the phase
left over is $e(-kNr/q)$. Removing the coprimality restriction in
the principal approximation for $U$ changes it by a bounded
amount along this family. The only removed von Mangoldt terms are
powers of the fixed primes dividing 30030, and for each such
prime only a bounded number of powers lie in
$[0.001N,0.01N]$.

The product of the two principal approximations is a constant
in $y$ times $C(y)[H_k(-y)-H_k(y)]$. This is odd in $y$, so its
integral over the symmetric arc is exactly zero. This cancellation
holds before summing over fractions or shifts.

### Unconditional error for logarithmic denominators

For fixed $D,A>0$ take $P=(\log N)^D$. Siegel–Walfisz and partial
summation give errors $O_{D,L}(N(\log N)^{-L})$ in each displayed
approximation, for arbitrary fixed $L$. For this purpose one first
sums the progression estimate over the at most $q$ reduced classes.
Partial summation for the smooth test factors costs at most
$O(1+N|\beta|)$, and the logarithmic losses are absorbed by
choosing the original Siegel–Walfisz exponent sufficiently large.
The excluded prime powers and the primes dividing $q$ are also
within this error.

Each polynomial is $O(N)$ on the major arcs. Their union has
measure at most $2P^2/N$, since
$\sum_{q\le P}\varphi(q)/q\le P$. Summing the product errors and
dividing by $N\mathfrak S(N)$ therefore gives

$$
\mathcal A_N^{\rm maj}\bigl((\log N)^D\bigr)
=O_{D,A}\bigl((\log N)^{-A}\bigr)
$$

for every fixed $A$. The singular series is a positive constant
on the doubling family.

### A larger zero-main-term region under Dirichlet GRH

Use the standard GRH estimate for a twisted prime sum,
$\sum_{n\le X}\Lambda(n)\xi(n)=\mathbf 1_{\xi=\xi_0}X+
O(\sqrt X\log^2(qX))$ for a character $\xi$ modulo $q$.
On the group of units modulo $q$, the character expansion of
$e(rn/q)$ has a coefficient vector of squared $\ell^2$ norm one
by finite Parseval. Cauchy–Schwarz bounds its $\ell^1$ norm by
$\sqrt{\varphi(q)}$. The principal coefficient is $d_q$.
Off the group of units the remaining von Mangoldt terms are
prime powers with bases dividing $q$, contributing
$O(\log^2 N)$ for $X\ll N$ and $q\le P$. This gives

$$
\sum_{n\le X}\Lambda(n)e(rn/q)
=d_q X+O(\sqrt{qN}\log^2 N)
\qquad (X\ll N).
$$

After partial summation the errors in $U$ and $V$ on the arc
are both $O(\sqrt{qN}(1+|y|)\log^2 N)$. Smoothness gives a
bound $O_K(N(1+|y|)^{-K}/\varphi(q))$ for each principal term.
For $K>2$, one principal term times one error integrates on a
single arc to $O(\sqrt{qN}\log^2 N/\varphi(q))$. The sum over
the $\varphi(q)$ arcs of each order and all $q\le P$, after
normalization, is $O(P^{3/2}N^{-1/2}\log^2 N)$.

The product of the two errors integrates on one arc to
$O(P^3 q^{-2}\log^4 N)$, since
$\int_{-P/q}^{P/q}(1+|y|)^2\,dy\ll(P/q)^3$.
The normalized sum is $O(P^3N^{-1}\log^5 N)$.
Thus under the stated GRH estimate,

$$
\left|\mathcal A_N^{\rm maj}(P)\right|
\ll \frac{P^{3/2}\log^2 N}{\sqrt N}
     +\frac{P^3\log^5 N}{N}.
$$

For $P=N^{1/3-\eta}$, fixed $0<\eta<1/3$, this is
$O_\eta(N^{-3\eta/2}\log^5 N)$.

## The remaining minor-arc estimate

The two arc sets are invariant under $\theta\mapsto-\theta$.
For these real-coefficient polynomials put $U^o=\operatorname{Im}U$
and $V^o=\operatorname{Im}V$. The real part of $V$ is even,
so its product with $U^o$ integrates to zero on the minor arcs.
The exact minor-arc part is therefore

$$
\mathcal A_N^{\rm min}(P)=
\frac{2}{N\mathfrak S(N)}
\sum_{k=2}^5\int_{\mathfrak m_N(P)}U_{k,N}^o(\theta)V_{k,N}^o(\theta)\,d\theta .
$$

A sufficient estimate for a counterexample along the specified
family is a fixed positive absolute lower bound for this normalized
signed sum on an unbounded subsequence. The major-arc estimates show
that this is also necessary for this particular witness, for
either of the above cutoffs in its stated setting. Both signs of
the correlation are acceptable. The four correlations must be
combined with their signs.

Individual size bounds fall short of controlling the integral.
Parseval and $\sum_{n\ll N}\Lambda(n)^2\ll N\log N$ give
$O(\log N)$ after a direct Cauchy–Schwarz estimate and normalization.
Even the usual Vaughan pointwise bound on each minor-arc prime
sum, combined with the other factor's $L^2$ bound, yields only
$O((N^{1/2}/\sqrt P+N^{3/10})\log^{9/2}N)$. Here Dirichlet
approximation puts the relevant denominator between $P$ and
$\lceil N/P\rceil$, and the smooth weights are handled by partial
summation. Neither estimate supplies the signed correlation.
The unresolved step is this two-prime estimate on the specified
lacunary family.

### Comparison with the weighted prime-pair prediction

For each fixed $k$, the weighted Hardy–Littlewood prime-pair
asymptotics for sum $kN$ and difference $kN$ would both give

$$
\frac1N\sum_{(m,N)=1}\Lambda(m)h_k(m/N)\Lambda(kN\pm m)
=\mathfrak S(kN)\int h_k(x)\,dx+o(1).
$$

The two shifts have the same local factors: the residue classes
excluded modulo a prime $p$ are $0$ and $\mp kN$, which coincide
exactly when $p$ divides $kN$. For these four shifts $kN$ and $N$
have the same prime divisors, so $\mathfrak S(kN)=\mathfrak S(N)$.
The weight and its effective integration range agree for both
signs. The additional restriction
$(m,N)=1$ only removes $O(\log N)$ from the unnormalized sums by
the prime-power observation above. Consequently these conjectural
asymptotics along the doubling family would imply
$\mathcal A_N\to0$. A positive limsup for the fixed witness
would imply a persistent signed deviation from this prediction.
Decay of this witness alone would leave the full operator norm
undetermined.

The prime-sum inputs are standard forms of Siegel–Walfisz, the
explicit-formula bound under Dirichlet GRH, and Vaughan's bound
for prime exponential sums. See Davenport, *Multiplicative Number
Theory*, 3rd ed., for primes in progressions and the GRH estimate,
and Vaughan, *The Hardy–Littlewood Method*, 2nd ed., for prime
exponential sums.
