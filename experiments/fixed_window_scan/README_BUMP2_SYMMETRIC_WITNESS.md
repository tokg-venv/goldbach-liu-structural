# A fixed symmetric input with exact model cancellation

Fix the second output bump $f$ on $[0.001,0.01]$, and keep the
input inside $[1/2,8.2]$. Write $g(u)=\sqrt u\,\psi(u)$. For
$k=2,3,4,5$ prescribe

$$
H_k=[k-0.01,k+0.01],\qquad
g(u)=\frac{\sqrt u+\sqrt{2k-u}}2 \quad (u\in H_k).
$$

Set $\psi$ to zero outside $[1.01,5.99]$. On each gap between
the prescribed pieces, including the two end ramps, interpolate
between the endpoint values $\psi(a),\psi(b)$ by

$$
\psi(u)=\psi(a)+[\psi(b)-\psi(a)]
     \frac{\int_a^u t^{-3}\,dt}{\int_a^b t^{-3}\,dt}.
$$

The exponent and endpoints are fixed for the entire doubling
sequence. The weight $u^{-3}$ is proportional to the limiting
reciprocal Dirichlet weight. This gives a continuous piecewise
smooth input in $H^1_0$. At each ramp junction one can smooth
the derivative by blending the two smooth extensions in a
shrinking collar on the gap side, preserving the prescribed
shift windows exactly. The two expressions agree at the
junction, so the cutoff derivative times their difference is
bounded on a set of shrinking measure. This gives smooth
compactly supported approximants converging in the energy norm,
with the same values on all active shift windows and on the
inactive load supports.

## Exact model cancellation and the arithmetic target

On the output support one has $g(k+x)=g(k-x)=A_k(x)$ for
$k=2,\ldots,5$, where
$A_k(x)=(\sqrt{k+x}+\sqrt{k-x})/2$. On the other shift
branches both values are zero. Hence each continuous model
integral $\int f(x)[g(k+x)-g(k-x)]\,dx$ vanishes. This holds
for the smooth approximants as well.

The [window matrix identity](../../lean/paper/src/WeightedGreenWindow.lean)
then gives the following normalized pairing for the actual Hardy
operator, using the
[trace identity](../../lean/paper/src/LiLiuBandThreshold.lean)
and passing to the energy limit:

$$
\mathcal A_N=\frac{1}{N\mathfrak S(N)}
\sum_{k=2}^5\ \sum_{(m,N)=1}
\Lambda(m) f(m/N) A_k(m/N)
\bigl[\Lambda(kN+m)-\Lambda(kN-m)\bigr].
$$

This is precisely the signed count term from the
[fixed gap-pair experiment](README_BUMP2_GAP_PAIR.md).
The input support is on the negative angular-frequency tail
under $u=e^{-\tau}/N$. The normalized operator norm tested on
that tail is at least
$|\mathcal A_N|/(\|v_f\|\|v_g\|)$.

For both compact supports the Hardy weight multiplier
$\kappa_N(u)=((Nu)^{-2\alpha}+(Nu)^{-2\beta})^{-1}$ tends uniformly
to $e^2$ on the doubling sequence. Both window norms thus
have finite positive limits. In particular,
$\limsup |\mathcal A_N|>0$ is equivalent to a positive limsup
for the normalized score of this particular witness.

There is also a concrete upper reduction. Let $D_{k,N}(x)$
be the prefix difference between the normalized plus and
minus prime-pair counts in the output window. Integration by
parts gives $\mathcal A_N=-\sum_{k=2}^5\int_I(fA_k)'D_{k,N}$,
where $I=[0.001,0.01]$. Uniform vanishing of these signed
prefix differences would imply decay of this witness. A
positive limsup requires a persistent weighted two-prime
difference on the specified family. For example, a positive
limsup of the means $J^{-1}\sum_{j<J}|\mathcal A_{30030\cdot2^j}|^2$
would suffice, since finitely many exceptional values contribute
zero in the limit. That arithmetic step remains open.
The [circle-method reduction](README_BUMP2_CIRCLE_METHOD.md) isolates
the signed minor-arc correlation and gives the ranges where the
major-arc contribution tends to zero.
The [divisor reduction](README_BUMP2_DIVISOR_REDUCTION.md) removes
truncated divisor terms from either prime variable using
Bombieri–Vinogradov and identifies the remaining Möbius correlation.

## Norm certificates and thirteen-point results

The script encloses the two norms by interval arithmetic. For
$\|v_g\|^2$, the integral divided by $2\pi$ is the sum of

- $(k^2/4)\int_{H_k} \kappa_N(u)/(2k-u)\,du$ on each shift window;
- $s^2\int_a^b\kappa_N(u)u^{-3}\,du$ on a gap with
  $\psi'(u)=s u^{-3}$.

Both positive measures have exact antiderivatives. Bounds for
the increasing multiplier $\kappa_N$ at panel endpoints enclose
each integral. The fixed output norm uses the earlier interval
formula. The exact normalized signed sum uses the integer sieve,
Arb logarithms and the enclosed singular series.

For a uniform conversion replace $\kappa_N$ in the output norm
by $e^2$, and in the input norm by
$e^2 6^{2/\log 30030}$. Both are upper bounds on their respective
supports for every exponent in the doubling family. The resulting
bound is

$$
\frac{|\mathcal A_N|}{\|v_f\|\|v_g\|}
\ge 0.33750\,|\mathcal A_N| .
$$

The absolute signed counts and normalized scores have positive
lower bounds at all thirteen sampled moduli. At j=10,11,12 the
normalized scores are respectively
$(7.8746,7.9302)\times10^{-5}$,
$(4.3526,4.3893)\times10^{-5}$, and
$(1.6262,1.6362)\times10^{-4}$, with displayed endpoints
rounded outwards. Across the thirteen points, the certified ratio
to the earlier two-gap score is enclosed by 98.48% and 101.38%.
Independent quadrature for both Hardy norms and a second run
with twice as many integration panels and a prime cutoff of
400000 agreed with the enclosures.
These finite bounds leave the asymptotic question for S open.

[Certified counts and norms](data/bump2_symmetric_witness.csv)

Run with NumPy and python-flint 0.8.0 installed.

    OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/certify_bump2_symmetric_witness.py
