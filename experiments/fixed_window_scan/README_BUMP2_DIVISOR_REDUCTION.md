# Truncated divisors in the symmetric prime-pair count

The [fixed symmetric witness](README_BUMP2_SYMMETRIC_WITNESS.md)
reduces one route to refuting S to the nonvanishing of $\mathcal A_N$
on $N=30030\cdot2^j$. In addition to the
[circle-method reduction](README_BUMP2_CIRCLE_METHOD.md), there is an
unconditional reduction in terms of divisor size. A divisor truncation
of either prime variable at length $N^{1/2-\eta}$ contributes
less than any fixed inverse power of $\log N$ to the signed count.
This leaves a correlation with long-divisor remainders in both variables.

## The signed form

Put $h_k(x)=f(x)A_k(x)$ as in the symmetric witness. For arithmetic
functions $F,G$ define

$$
\mathcal C_N(F,G)=\frac{1}{N\mathfrak S(N)}
\sum_{k=2}^{5}\sum_{(m,N)=1}
  h_k(m/N)F(m)[G(kN+m)-G(kN-m)].
$$

Thus $\mathcal A_N=\mathcal C_N(\Lambda,\Lambda)$. Let

$$
L_R(n)=\sum_{d\mid n,\,d\le R}\mu(d)\log(R/d),\qquad
E_R(n)=\Lambda(n)-L_R(n).
$$

For each fixed $0<\eta<1/2$ take $R=\lfloor N^{1/2-\eta}\rfloor$.
For every fixed $A>0$,

$$
\mathcal A_N=\mathcal C_N(E_R,E_R)+O_{\eta,A}((\log N)^{-A}).
$$

The constants may depend on the fixed windows. The result applies
termwise in $k$ and requires no hypothesis on Dirichlet $L$-functions.

## One truncated divisor sum

Write $M_0=30030$. For $2\le k\le5$, $N$ and $kN$ have the same
prime divisors, and $(m,N)=1$ implies $(kN\pm m,N)=1$.
In $\mathcal C_N(\Lambda,L_R)$, expanding $L_R$ gives residues
$m\equiv\mp kN\pmod d$. Terms with $(d,M_0)>1$ are forbidden by
$(m,N)=1$. For the other $d$ the two residues are reduced. The
progression main term, after smoothing, is
$N\int h_k(x)\,dx/\varphi(d)$ in both cases.

In $\mathcal C_N(L_R,\Lambda)$, the condition $d\mid m$ becomes
$n\equiv kN\pmod d$ for $n=kN\pm m$. For $(d,M_0)=1$ this is again
a reduced residue. The two smooth functions $h_k((n-kN)/N)$ and
$h_k((kN-n)/N)$ have the same integral. Hence the progression main
terms cancel here as well.

In either calculation one may restore the von Mangoldt terms removed
by the coprimality condition on the prime variable at a cost $O(1)$
per modulus. The only restored terms are powers of primes dividing
$M_0$, and the weights are supported in fixed proportional intervals
bounded away from zero. Summing this cost with the divisor coefficients
costs $O(R\log R/N)$ after normalization.

For all the other errors use the ordinary maximal Bombieri–Vinogradov
theorem for the von Mangoldt function. With $X=6N$, put

$$
\Delta_X(d)=\max_{(a,d)=1}\max_{0\le y\le X}
   \left|\sum_{n\le y,\ n\equiv a\ (d)}\Lambda(n)
       -\frac{y}{\varphi(d)}\right|.
$$

For every $C>0$ the sum of $\Delta_X(d)$ for
$d\le X^{1/2}/(\log X)^{B(C)}$ is $O_C(X/(\log X)^C)$ for
suitable $B(C)$. The smoothing costs a bounded factor by partial
summation because the total variations of the rescaled and reflected
weights stay bounded. Multiplying by $\log R$ bounds the effect of
the divisor coefficients. Taking $C>A+1$ therefore gives

$$
\mathcal C_N(\Lambda,L_R),\ \mathcal C_N(L_R,\Lambda)
=O_{\eta,A}((\log N)^{-A}).
$$

## Two truncated divisor sums

Expand the two sums over $d,e\le R$. Both $d$ and $e$ must be
coprime to $M_0$. For each unit $u$ modulo $M_0$, the conditions

$$
m\equiv 0\pmod d,\qquad m\equiv\mp kN\pmod e,\qquad
m\equiv u\pmod {M_0}
$$

are compatible for both signs exactly when $(d,e)\mid kN$.
Each compatible triple determines one residue modulo
$Q=M_0\operatorname{lcm}(d,e)$. Poisson summation in that residue
class gives the same main term $(N/Q)\int h_k(x)\,dx$ for both signs.
For fixed $L>1$, the remainder for each sign is
$O_L((N/Q)(Q/N)^L)$ by the rapid Fourier decay of $h_k$.
Summing over the fixed number of $u$ and at most $R^2$ pairs, with
$Q\le M_0R^2$, gives

$$
\big|\mathcal C_N(L_R,L_R)\big|
\ll_L (\log R)^2(R^2/N)^L.
$$

The singular series is a positive constant along the family. The
last bound is smaller than any fixed inverse power of $N$ at the
chosen cutoff, by taking $L$ large. The claimed reduction follows
by bilinearity. For a specified logarithmic saving $A$, one can also
take $R=\lfloor\sqrt N/(\log N)^B\rfloor$ with $B$ sufficiently
large in terms of $A$. The mixed terms use the corresponding
Bombieri–Vinogradov range, and the Poisson bound gives the same
logarithmic saving by increasing $L$.

## The remaining Möbius correlation

For $n>1$ the exact identity
$\Lambda(n)=\sum_{d\mid n}\mu(d)\log(R/d)$ follows from the
ordinary divisor identity for $\Lambda$ and $\sum_{d\mid n}\mu(d)=0$.
Consequently

$$
E_R(n)=-\sum_{d\mid n,\,d>R}\mu(d)\log(d/R).
$$

Writing $m=a\ell$ and $kN\pm m=br$, the remaining normalized
correlation is exactly

$$
\frac{1}{N\mathfrak S(N)}
\sum_{k=2}^5\sum_{\varepsilon\in\{-1,1\}}\varepsilon
\sum_{\substack{br=kN+\varepsilon a\ell\\
                \ell,r>R,\ (a\ell,N)=1}}
h_k(a\ell/N)\,\mu(\ell)\mu(r)\log(\ell/R)\log(r/R).
$$

The variables $a,b,\ell,r$ in the inner sum are positive integers.
The weight restricts $a<0.01N/R$ and $b<5.01N/R$. Also
$(a\ell,br)=1$ because their common divisors divide $kN$.
For each fixed $a,b$ the admissible $m$ form one progression
modulo $ab$ before the fixed coprimality filter. In progression
coordinates the Möbius factors are evaluated at two linear forms
of slopes $b$ and $\pm a$ on an interval of length $O(N/(ab))$.
When $ab\ge N$, there is at most one lattice point in the output
support. The desired estimate concerns the growing set of coefficient
pairs and the signed sum of the two branches.

This reduction gives an equivalent asymptotic target for this
particular witness. A positive absolute limsup for the remaining
Möbius sum would transmit through the $0.33750$ Hardy norm bound.
The progression estimates above give no such lower bound.
The [complementary-divisor split](README_BUMP2_DIVISOR_BLOCKS.md)
breaks down the remaining correlation by $ab\le N$ versus $ab>N$
and isolates its discrete residue-class discrepancy.

## Finite check on the original doubling family

[The diagnostic](analyze_bump2_divisors.py) computes all three
truncated terms and the double remainder in the
[committed CSV](data/bump2_divisor_terms.csv). It uses the second bump
and the same $k=2,3,4,5$ as the fixed witness, for $j=0,\ldots,12$.
For $R=\lfloor N^{1/4}\rfloor$ and $R=\lfloor N^{2/5}\rfloor$
the double remainder has the same sign as the full count in all
26 comparisons. Its ratio to the full count varies substantially.
Ratios above one occur because the other terms have signs.

| $j$ | $\mathcal A_N$ | $\mathcal C_N(E_R,E_R)/\mathcal A_N$ at $N^{1/4}$ | at $N^{2/5}$ |
|---:|---:|---:|---:|
| 10 | $-1.42430\times10^{-4}$ | 0.6632 | 0.4116 |
| 11 | $+8.07833\times10^{-5}$ | 1.1558 | 0.7894 |
| 12 | $+3.08271\times10^{-4}$ | 0.7570 | 0.4846 |

The CSV uses floating-point evaluation and the midpoint of the
singular-series enclosure. The script checks the full count against
the archived interval certificate for every $j$ and separately checks
the bilinear reconstruction at both cutoffs. Independent trial
factorization, including evaluation of the explicit long-divisor
sum, agrees for $j=0,1,2$ at both cutoffs within $5\times10^{-17}$.
The asymptotic error bound is independent of these checks and gives
no certified numerical error at the sampled moduli.

```sh
OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/analyze_bump2_divisors.py
```

The standard prime-distribution input is the maximal form of the
Bombieri–Vinogradov theorem for $\Lambda$, as in Davenport,
*Multiplicative Number Theory*, 3rd ed.
