# Continuous Green certificate for the fixed second bump

The output is the second bump on $[1/1000,1/100]$ and the input
interval is $[1/2,41/5]$. The scores are divided by $\mathfrak S(N)$.
The lower bound for $q_1$ and the upper bound for $q_{2:8}$ are for
the continuous Dirichlet dual norms on the entire input interval.

| j | N | Strict lower bound on q1 | Strict upper bound on q2:8 | Strict lower bound on q1 - q2:8 |
|---:|---:|---:|---:|---:|
| 6 | 1921920 | 0.002427725587 | 0.001333758723 | 0.001093966864 |
| 8 | 7687680 | 0.000524430526 | 0.000335516124 | 0.000188914402 |
| 9 | 15375360 | 0.000455962449 | 0.000290762319 | 0.000165200130 |

All three margins are positive after the errors below. By the reverse
triangle inequality, each margin is also a lower bound on the full
continuous score for this output bump at that modulus. The three
certificates are finite-modulus results.

## Integer arithmetic and the singular series

The [continuous Green formula](README_BUMP2_REVERSE_TRIANGLE.md#exact-weighted-prime-pair-discrepancy)
expresses each score using a centered cumulative load. The script
divides the load by $\mathfrak S(N)$ at the outset. The even numbers
$kN$, $1\le k\le8$, all have odd prime divisors $\{3,5,7,11,13\}$, so
the normalized model coefficient is exactly one for every shift.

An integer sieve enumerates primes and prime powers. Each arithmetic
atom uses its exact rational location $(kN\pm m)/N$ and an interval
mass computed using Arb logarithms and exponentials. For the singular
series, the finite twin-prime product goes up to $P=200000$. Its
remaining product is in $[1-1/(P-1),1]$, since
$\sum_{p>P}(p-1)^{-2}\le\sum_{n\ge P}n^{-2}\le 1/(P-1)$ and
$\prod (1-a_i)\ge1-\sum a_i$ for $0\le a_i\le1$.

## Error from model integration and moving the model mass

Write $x=a+Lt$ for $a=1/1000$, $L=9/1000$, and $t\in[0,1]$.
The bump is $b(t)=\exp(4-y)$ with $y=1/(t(1-t))$ on the interior.
The normalized model density on a branch has magnitude
$L b(t)\sqrt{k\pm x}$ in this coordinate. Let $n=8192$ be the
number of equal panels per branch. The step surrogate uses a midpoint
atom in each panel, with mass given by the midpoint rule. The
arithmetic atoms keep their original positions.

For exact-mass lumping, the cumulative primitive can change inside a
model panel by at most its mass, which is bounded by $3L/n$.
The panels in the input coordinate are disjoint up to endpoints.
If $U_D$ is the union of their supports for a shift selection $D$,
the corresponding weighted $L^2$ error is at most

$$
E_{\rm move}(D)=\frac{3L}{n}\sqrt{\int_{U_D}\frac{du}{W_N(u)}} .
$$

For the midpoint rule, $\lvert y'\rvert\le y^2$ and
$\lvert y''\rvert\le2y^2+2y^3$. As $y\ge4$,
$e^{4-y}y^r\le4^r$ for $r=2,3,4$, so
$\lvert b'\rvert\le16$ and $\lvert b''\rvert\le416$.
On each branch $\sqrt{k\pm x}<3$, and its first and second
$t$ derivatives are bounded in magnitude by $L$ and $L^2$.
Consequently the second derivative of $b(t)\sqrt{k\pm x}$ is bounded
by $3\cdot416+32L+L^2<1250$. The midpoint mass error per panel is at
most $1250L/(24n^3)$. Summing these absolute errors bounds the
remaining error in the cumulative primitive by a constant at every
point. Its weighted $L^2$ bound is

$$
E_{\rm mid}(D)=\frac{2|D|\cdot1250L}{24n^2}
                \sqrt{\int_{1/2}^{41/5}\frac{du}{W_N(u)}} .
$$

## Continuous norm and normalization

All event coordinates lie on a common rational grid. The script
integrates the step primitive $F^\star$ exactly in subdivision
geometry by enclosing the three moments
$M_i=\int (F^\star)^i\,du/W_N$ for $i=0,1,2$. Every interval weight
uses the elementary antiderivative of $1/W_N$. The centered step
norm is $\sqrt{M_2-M_1^2/M_0}$. Distance to the subspace of constants
is 1-Lipschitz in the weighted $L^2$ norm, so adding and subtracting
$E_{\rm move}+E_{\rm mid}$ encloses the exact continuous centered norm.

For the output norm, let $\kappa_N(x)=((Nx)^{-2\alpha}+(Nx)^{-2\beta})^{-1}$.
Interval ranges of
$\kappa_N(a+Lt)\lvert b(t)/2-(a+Lt)b'(t)/L\rvert^2$
bound the integral panel by panel. On the first and last panels,
$y\ge n$ gives $0\le b(t)\le e^{4-n}$ and
$\lvert b'(t)\rvert\le n^2e^{4-n}$. Including the factor $L/(2\pi)$
gives the enclosure of $\|v_f\|^2$. Multiplying the centered norm by
$\sqrt{2\pi}/\|v_f\|$ gives the continuous score because the load was
already divided by $\mathfrak S(N)$.

The ball arithmetic uses 128-bit working precision. The output
decimals are rounded strictly outwards. The last margin in the table
is the exact decimal subtraction of the two printed one-sided bounds.
A second calculation with 4096 panels and a prime cutoff of 100000
also gives positive margins at all three moduli.

[CSV with score bounds, model errors, and normalization intervals](data/bump2_reverse_triangle_certificate.csv)

[Certification script](certify_bump2_reverse_triangle.py)

To reproduce with NumPy and python-flint 0.8.0 installed:

    OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/certify_bump2_reverse_triangle.py
