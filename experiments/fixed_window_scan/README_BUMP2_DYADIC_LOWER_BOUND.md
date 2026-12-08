# Trying for lower bounds on the two exponent parities

Write $N_j=30030\cdot2^j$ and let $\mathcal A_{N_j}$ be the
[fixed symmetric witness](README_BUMP2_SYMMETRIC_WITNESS.md).
For $p\in\{0,1\}$, a lower bound on all sufficiently large
members of one parity is $\liminf_{h\to\infty}|\mathcal A_{N_{2h+p}}|>0$.
A lower bound on some infinite subsequence within that parity is
$\limsup_{h\to\infty}|\mathcal A_{N_{2h+p}}|>0$. The latter on
either parity would already suffice for this route to refuting S.
The [scan through $j=19$](README_BUMP2_DYADIC_PARITY_EXTENSION.md)
gives finite margins. This note checks whether the exact inverse
recurrence gives a way to propagate them.

## The inverse orbit on a fixed exponent parity

As in the [single-sample analysis](README_BUMP2_RESIDUE_COUNTS.md),
write $m=a\ell$ and $kN+s m=br$ for a pair in $ab\le N$, with
$\ell,r>\lfloor N^{2/5}\rfloor$. The nonzero Möbius weights require
squarefree $\ell,r$. Also $(\ell,r)=1$ and $(\ell r,30030)=1$.
For a fixed pair and shift, put

$$
t_j\equiv k N_j\ell^{-1}\pmod r,\qquad 1\le t_j<r.
$$

It is a unit modulo $r$. On an exponent parity, $t_{j+2}\equiv
4t_j\pmod r$. Reflection $t\mapsto r-t$ changes its parity,
so it pairs opposite signs in the unweighted orbit whenever
$-1\in\langle4\rangle$ modulo $r$.

The exact criterion for this reflection can be stated in terms
of the orders at the prime factors of $r$. For $q\mid r$ prime,
write $d_q=\operatorname{ord}_q(2)$ and $\nu_q=v_2(d_q)$.
Then $-1\in\langle2\rangle$ modulo $r$ exactly when the $\nu_q$
are all equal to a common positive $\nu$. Indeed an exponent
giving $-1$ must be $d_q/2\pmod{d_q}$ at every $q$, which fixes
its $2$-adic valuation to $\nu_q-1$. Conversely, if the valuations
agree, half of $\operatorname{lcm}_{q\mid r} d_q$ is such an exponent.
An even exponent exists exactly when the common $\nu$ is at least
two. For $\nu=1$ the reflection swaps the two exponent parities.
For incompatible valuations the reflection is absent altogether.

For example, start from $t_0\equiv 2\cdot30030\,\pmod r$ as in
the residue formula with $k=2$ and $\ell\equiv1\pmod r$. The
unweighted parity sign sums around the even and odd cycles are
$(-3,3)$ modulo 19, $(-3,-3)$ modulo 23, and $(0,0)$ modulo 29.
These examples use the residue recurrence alone, without the
window and divisor cutoff. A direct cycle check for 944 squarefree
moduli coprime to 30030 below 5000 matches the order criterion.

## Reflection cannot pair occupied samples

For the actual statistic the negative branch candidate is
$\ell t_j$, and the positive branch candidate is $\ell(r-t_j)$.
Only the odd one can be occupied. A reflection exchanges the
branch signs and keeps this odd integer $m$ unchanged. A return
to the same phase also keeps it unchanged. If either happens
after a positive lag $d$, then $r\mid 2^d-1$ or $r\mid 2^d+1$,
because $t_j$ is a unit. Hence $2^d\ge r-1$. If the first
occurrence is in the bump window, the reflected or repeated
sample at the later exponent satisfies

$$
\frac{m}{N_{j+d}} < \frac{0.01}{r-1} < 0.001,
$$

since $r>\lfloor N_j^{2/5}\rfloor\ge61$. This is outside the
bump. Every class $\{t,r-t\}$ for a fixed pair and $k$ can
therefore be occupied at most once as $j$ varies. An exact balance
around an unweighted cycle supplies no pairing of the occupied
samples, even before the moving cutoff is taken into account.

There is a separate restriction for $k=5$ on one exponent parity.
Suppose a fixed pair is occupied at $j$ and $j+2$, and write
$P=\ell r$, $y=m/P$, $p_0=P/N_j$. The first low-block inequality
gives $y\le 1/(5-0.01)$, so $4m<P$. The same branch at $j+2$
would give even $4m$, so the only candidate is in the opposite
branch, with $y'=1-4y$. If the first branch were positive and
the second negative, the low-block constraints would give

$$
1-5y\ge p_0 y^2,
\qquad 5y'-1\le \frac{p_0}{4}(y')^2.
$$

But $5y'-1=4(1-5y)$. This forces $4y\le y'$, hence $y'\ge1/2$,
contradicting $y'\le 1/(5-0.01)$. Thus for $k=5$ repeat
occupancy at consecutive points of one exponent parity can only
go from the negative branch to the positive branch. In particular
no pair can be occupied at three consecutive points of one parity
for that shift.

## How much absolute mass can have the reflection?

Restrict to $a=b=1$ in a fixed branch, so $\ell=m$ and
$r=kN+s m$. If $r$ contains a prime $q\equiv3\pmod4$, then
$-1$ is not a square modulo $q$ and therefore cannot be in
$\langle4\rangle$ modulo $r$. For each fixed finite set of
such primes coprime to 30030, avoidance of all of them costs
the product of their factors $1-1/q$ in the density of $r$ in
its moving interval, up to $O(1)$ with the set fixed. Since
$\sum_{q\equiv3\ (4)}1/q$ over primes diverges, first letting
$N$ grow and then enlarging the set shows that only $o(N)$
values in this interval can have the reflection. Each diagonal
term has weight $O((\log N)^2/N)$, so the reflection-compatible
portion of this diagonal absolute mass is $o((\log N)^2)$.
The [squarefree-pair bound](README_BUMP2_INVERSE_PARITY.md)
gives $\gg(\log N)^2$ for the entire diagonal absolute mass.
This comparison concerns absolute mass; it leaves the joint
signed correlation undetermined.

## The remaining prime-pair estimate

Use the notation $h_k=fA_k$ and define the normalized prime
branch $U_{k,s}(N)$ by including the two $\Lambda$ weights and
$h_k(m/N)$ and dividing by $N\mathfrak S(N)$. The predicted
main term in either branch is $\int h_k(x)\,dx$. The two signs
have the same local factors, as in the
[circle-method calculation](README_BUMP2_CIRCLE_METHOD.md).
Restricting both arguments to primes in this comparison changes
each $U_{k,s}$ by $O(N^{-1/2}(\log N)^2)$: there are
$O(\sqrt N)$ nonprime prime powers below $6N$, and either
argument specifies at most one $m$ in a branch.

Consequently, if $|\mathcal A_{N_j}|\ge c$ infinitely often
on one parity, at least one of the eight branches must have
$|U_{k,s}(N_j)-\int h_k|\ge c/8$ infinitely often on that
parity. This follows from the triangle inequality after
subtracting the common predicted main terms. A uniform eventual
lower bound would force such a deviation in at least one fixed
branch with positive upper density among the exponents of that
parity. In the other direction, the usual weighted Hardy–Littlewood
predictions along these families would give $\mathcal A_{N_j}\to0$
on both parities for this witness.

Thus a proof of either positive lower-bound target needs
nonvanishing of a signed weighted two-prime discrepancy on a
sparse prescribed family. The fixed-residue calculations above
give neither that nonvanishing nor a limit for the full signed
sum. Both parity lower-bound questions remain open for this route.

The [late-block second-moment analysis](README_BUMP2_DYADIC_SECOND_MOMENT.md)
separates the negligible shared-coordinate terms and controls the
high block at a slightly higher divisor cutoff.
