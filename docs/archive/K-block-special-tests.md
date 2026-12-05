# K-block special tests: disproof of Theorem 3.2 as stated, and the correct status of the band-limited vanishing

> Scope: mathematics only (no Lean, no git, no lake).  Companion script:
> `scripts/kblock_special_tests.py`.  Date: 2026-12-05.

---

## 0. Verdict

1. **The proof of Theorem 3.2 in `docs/paper/main.tex` is invalid** (Dirichlet series
   used on the contour where Re w < 1; factor-kN slip in the threshold).  This was
   established in `docs/archive/K-block-Thm32-analysis.md` and is not re-litigated here.

2. **The statement of Theorem 3.2 with the threshold e^Xi < N^2/2 is false.**  We exhibit
   an explicit admissible band-limited vector, the Riesz vector v_N of Li–Liu
   ("Conditional proof of the Goldbach conjecture", Proposition 7.4), with

   ```
   supp_t(v_N) subset [-log(2N/3), -log(N/3)] ,     e^Xi = 2N/3 < N^2/2   (N > 4/3),
   ```

   and we show that its K-block quadratic form is non-zero:

   ```
   <K_N v_N, v_N>_model = I_N(Phi) = -c_phi S(N) != 0 ,
   ```

   where I_N(Phi) is exactly Li–Liu's model integral (their Lemma 7.2), c_phi = int_0^1 phi^2,
   and S(N) > 1 is the Goldbach singular series.  Equivalently, the K block *as it enters*
   T_N = P_N - D_N - K_N (i.e. the Lean `KquadFormBlock`) equals +c_phi S(N) != 0.
   The K-block argument is unconditional: K_N is holomorphic on the strip
   unconditionally (Li–Liu Prop. 4.4), and the quadratic-form identity is linear
   in the kernel, so GRH (which is used inside the P-block in Li–Liu's Theorem 7.1)
   does not enter the K-block value.

   Numerical confirmation from the paper's own contour integral (no use of Li–Liu's
   reduction, only the definition of v_N):

   | N | e^Xi = 2N/3 | N^2/2 | direct q-form (Lean block) | c_phi S(N) | rel. diff |
   |---|---|---|---|---|---|
   | 3000 | 2000 | 4.5e6 | 0.3393163932 | 0.3393092116 | 2.1e-5 |
   | 10000 | 6666.7 | 5.0e7 | 0.1696632573 | 0.1696546058 | 5.1e-5 |
   | 30000 | 20000 | 4.5e8 | 0.3393236349 | 0.3393092116 | 4.3e-5 |

   (N = 30000 > e^10 is inside Li–Liu's stated range; the K-block identity itself is
   unconditional.)

3. **What fails and what survives.**
   * The paper's Theorem 3.2 (and the abstract sentence "the vanishing of the K-term
     holds under the weaker threshold e^Xi<N^2/2", and Remark 3.5's sharpness claim)
     is **false** and must be withdrawn.
   * The true threshold for K-vanishing, if any, is **at most `log(2N/3)`**, i.e.
     `e^Xi <= 2N/3`; the natural candidate remains `e^Xi < N/2` (the threshold at
     which the paper's own Theorem 3.1 / Corollary 3.3 operate, and the threshold
     produced by the (invalid) scale count after the factor-kN slip is corrected).
     We do **not** prove K-vanishing for e^Xi<N/2; it stays open here.
   * The paper's Remark 3.5 is internally inconsistent with its own Theorem 3.2: by
     the paper's own frequency window [log N - 0.405, log N + 0.405] the Li–Liu test
     vector has e^Xi ~ 1.5 N < N^2/2, hence *is* covered by Theorem 3.2 as stated.

4. **The requested "shift both contours to Re s = Re z = c > 1/2" route is not
   legitimate for the Hermitian q-form.**  The reason is that `conj(h(s))` is
   anti-holomorphic in s; the four boundary lines form a genuine boundary pairing and
   cannot be moved into the interior with Cauchy's theorem.  We demonstrate this
   quantitatively: the naive shifted single-pair integral for the same v_N is
   0.0554 at c = alpha, 0.0023 at c = 0.2, 2.3e-6 at c = 0.4 and 0 (< 1e-8) for
   c >= 0.6, while the correct four-line value is 0.16966.  The shift *is* legitimate
   for Li–Liu's holomorphic model integral I_N(Phi) (both Mellin factors
   holomorphic), and that is exactly the computation in their Lemma 7.2; there the
   shift is performed on the *sum* variable w = s+z (from Re w = 2 sigma <= 2/9 to
   Re w = 3/2), not on the two contours of the q-form separately.

5. **The paper's claimed mechanism is a false analogy with Li–Liu Lemma 7.2.**
   Li–Liu's vanishing of the sampled values H_0(k) at integers k >= 2 comes from the
   *support in the u variable* of the weight phi (u in [1/3,2/3]), not from band
   limitation in the t frequency.  Band limitation of h only bounds the scales that
   can contribute; even in the paper's (invalid) Dirichlet-series picture the correct
   count gives e^Xi <= N/2, never N^2/2.  The v_N counterexample sits precisely in the
   gap `N/2 < e^Xi = 2N/3 <= N^2/2`.

6. **Previous numerical "evidence for zero"** (`scripts/kblock_eta_check.py`, values
   ~1e-4..1e-2 at N=3000, W<=4) is not evidence: the eta-scale series used there is a
   non-absolutely-convergent rearrangement of a conditionally convergent iterated
   sum, and the termwise integration against the contour is not justified.  Its small
   truncation values carry no rigorous content (see Section 7.3).  The band-edge
   computation reported here is well conditioned and agrees with the exact identity
   to 5e-5 relative.

---

## 1. Conventions and objects

Even N, alpha = 1/log N, beta = 1/8,
Gamma_N = {alpha + it : t in R} U {beta + it : t in R}, w = s + conj(z).

The signed Beta combination and the model kernel (Li–Liu (2.9)-(2.12)) are

```
K_-(s,z) = B(1/2-s, s+z) + B(1/2-z, s+z) - B(1/2-s, 1/2-z),
K_N(s,z) = N^{-(s+z)} S_N(s+z) K_-(s,z)
         = S(N) (pi/N)^{s+z} P_N(s+z) zeta(1-s-z) X_1(s) X_1(z),        (1.1)
X_1(s)   = Gamma(3/4 - s/2)/Gamma(3/4 + s/2),
P_N(w)   = prod_{p>2, p nmid N} (1 + p^{-w}/(p-2)),
S(N)     = 2 C_2 prod_{p|N, p>2} (p-1)/(p-2),   C_2 = 0.6601618... .
```

(1.1) is holomorphic on Omega = {0 < Re s, Re z < 3/2} (Li–Liu Prop. 4.4; formalised
as `KModelContinuation.KNc_eq_212` in the repository).  On Gamma_N x Gamma_N,
Re(s+z) <= 1/4, so the Dirichlet series S_N(w) = sum_k S(kN) k^{-w} (abscissa Re w>1)
does **not** converge there; (1.1) is the meromorphic continuation and is the only
correct kernel on the contour.

The quadratic form of the model kernel (the object of the paper's Theorem 3.2) is

```
Q_K[h] = <K_N h,h>_model
       = int int_{Gamma_N^2} K_N(s, conj z) h(z) conj(h(s)) / ((1+s)(1+conj z)) |ds||dz|.
                                                                                 (1.2)
```

The K block of T_N = P_N - D_N - K_N has the opposite sign.  In the Lean development
the kernel is `Kkernel N s z = -K_N(s, conj z)/((1+s)(1+conj z))` and

```
TquadFormKernel(Kkernel) = int int conj(Kkernel(s,z)) h(s) conj(h(z)) |dz||ds|
                        = - Q_K[h] .
```

So the block whose vanishing is Theorem 3.2 / `KNVanishes` equals **-Q_K**; we will
quote the value in both normalisations.

### 1.1 Admissible h and absolute convergence of (1.2)

Write, for a spectral profile hhat in C_c^inf(R),

```
h(s) = int_R hhat(xi) e^{s xi} d xi ,      conj(h(s)) = h(conj s) = int conj(hhat)(xi) e^{conj s xi} d xi .
```

Then h is entire and, for xi supported in [-Xi,Xi], on a vertical line
h(sigma+it) is the Fourier transform of a compactly supported C^inf function, hence
Schwartz in t.  With (1.1), for 0 < sigma,sigma' < 1/8 fixed on Gamma_N,

```
|K_N(s,conj z)| <= C_{N} (1+|t|)^{-sigma} (1+|tau|)^{-sigma'} (1+|t-tau|)^{1/8+eps} ,   s = sigma+it,  z = sigma'+i tau,
```

using |X_1(sigma+it)| asymp |t|^{-sigma}, the Euler-product bound |P_N(w)| <= C_N on
Re w >= 2 alpha, and the convexity bound |zeta(1-w)| << (1+|t-tau|)^{1/8+eps} on
3/4 <= Re(1-w) <= 1.  The weight is 1/((1+s)(1+conj z)) = O(1/((1+|t|)(1+|tau|))).
Since h(sigma+it) and h(sigma'+i tau) are Schwartz, (1.2) converges absolutely for
every smooth compactly supported hhat, and the four-term sum over the two lines is
an unambiguous number.  This is important: the q-form is *defined* by the boundary
lines, so its value is the absolutely convergent integral above.

---

## 2. The proposed contour shift to Re s = Re z = c > 1/2: why it is not available

The task's starting point was: K_N is holomorphic on 0 < Re s, Re z < 3/2 and
1/(1+s), 1/(1+conj z) are pole-free for Re > 0, so "shift both contours to
Re s = Re z = c with 1/2 < c < 3/2; then Re(s+z) = 2c > 1, S_N(s+z) converges
absolutely, and one may integrate termwise."

This is not a contour deformation of (1.2).  The integrand contains

```
conj(h(s)) = overline{h(s)} ,
```

which is **anti-holomorphic** in s (it is the boundary value of the anti-holomorphic
function conj(h(conj s))); likewise h(z) times K_N(s,conj z) is neither holomorphic
nor anti-holomorphic in z.  Consequently Cauchy's theorem cannot move the lines.
Only the full boundary pairing is meaningful; moving a line changes the integral.

Concrete demonstration with the same v_N as in Section 4 (N = 10000, alpha =
0.108574, beta = 1/8).  For c > 0.125 the function v_N(c+it) is computed from its
entire extension; the "shifted single-pair" integral

```
I(c) = - int int_{Re s = Re z = c} K_N(s, conj z) v_N(z) conj(v_N(s))/((1+s)(1+conj z)) dt dtau
```

takes the following values (trapezoid, T = 60, n = 801; values for c >= 0.6 are
below the numerical noise):

| c | I(c) |
|---|---|
| alpha = 0.108574 | 0.0554045 |
| 0.2 | 0.0023203 |
| 0.4 | 2.26e-06 |
| 0.6 | < 1e-8 |
| 0.8 | < 1e-8 |
| 1.0 | < 1e-8 |
| 1.2 | < 1e-8 |

while the correct four-line value (sum over sigma,sigma' in {alpha,beta}) is
0.1696632.  "Shifting to Re c > 1/2 and summing the convergent Dirichlet series"
would therefore report 0 for this very vector — a false answer.  The reason is
transparent: the boundary traces of v_N behave like e^{(sigma+it)tau} with
tau = -log N + O(1), so moving sigma from 0.1 to 0.6 multiplies the data by
N^{-0.5} ~ 10^{-2.5} and kills the integral; the line position is part of the
definition of the H^2 boundary pairing, not a free contour parameter.

There is a legitimate place where a contour shift *can* be performed: Li–Liu's
model integral

```
I_N(Phi) = (1/(2 pi i)^2) int_{(sigma)} int_{(sigma)} Phi~(s) Phi~(z) S_N(s+z) K_-(s,z) ds dz ,   0 < sigma <= 1/9,
```

in which **both** factors are holomorphic Mellin transforms.  There one may pass to
the sum variable w = s+z and shift the w-contour from Re w = 2 sigma to Re w = 3/2.
That is Li–Liu's Lemma 7.2 and is done in Section 3.  It is *not* a shift of the
two contours of the Hermitian q-form (1.2).

---

## 3. Li–Liu's one-dimensional reduction (Lemma 7.2) and its correct mechanism

This section records the exact computation that the paper's Theorem 3.2 was trying
to imitate.  It is the requested "closed form after the shift", but it applies to
the holomorphic model integral I_N(Phi), not to arbitrary band-limited h.

### 3.1 The weight and the convolution kernels

Fix phi in C_c^inf(R), 0 <= phi <= 1, supp phi subset [1/3,2/3], phi(u) = phi(1-u).
Put Phi(u) = sqrt(u) phi(u), and

```
Phi~(s) = int_0^inf Phi(u) u^{s-1} du,      c_phi = int_0^1 phi(u)^2 du,
C_0(y)  = int_0^inf phi(u) phi(u+y) du,    J_0(y) = int_0^y phi(u) phi(y-u) du,
H_0(y)  = 2 C_0(y) - J_0(y) .
```

Since supp phi = [1/3,2/3]:
* C_0(k) = 0 for every integer k >= 1 (the two supports are disjoint);
* J_0(k) = 0 for integers k >= 2 (supp J_0 subset [2/3,4/3]), and
  J_0(1) = int_0^1 phi(u) phi(1-u) du = c_phi;
* hence H_0(1) = -c_phi and H_0(k) = 0 for all integers k >= 2.
  Numerically (script): H_0(1) = -0.096371034572 = -c_phi, H_0(2) = H_0(3) = 0.

### 3.2 Reduction of the double integral to one contour

Euler's integrals (Li–Liu (7.7)) give, for r > 0,

```
int_0^r u^{-1/2-s} (r-u)^{w-1} du = r^{w-1/2-s} B(1/2-s, w),
int_0^inf u^{-1/2-s} (u+r)^{w-1} du = r^{w-1/2-s} B(1/2-s, 1/2+s-w).
```

Inserting the Mellin inversion of phi into the definitions of C_0, J_0 and using the
substitutions r = u+y (for C_0) and y = u+r (for J_0) gives, for Re w = 2 eta,
0 < eta <= 1/9,

```
H~_0(w) = (1/(2 pi i)) int_{(eta)} Phi~(s) Phi~(w-s) K_-(s, w-s) ds .              (3.1)
```

The support of phi makes C_0 vanish for y > 1/3 and J_0 vanish outside [2/3,4/3];
their derivatives through order six are bounded, hence H~_0 is holomorphic for
Re w > 0 and (six integrations by parts)

```
|H~_0(sigma+it)| <<_phi,I (1+|t|)^{-6}        (sigma in a compact I subset (0,inf)).    (3.2)
```

On the product contour Re s = Re z = sigma <= 1/9: |S_N(2 sigma + it)| << 1+|t|
(Li–Liu (4.6)), |K_-| <= 2B(1/2-2sigma,2sigma)+... (4.3), and Phi~ has Mellin decay.
The change of variables (s,z) -> (w,v)=(s+z,s) has Jacobian 1 and the above
majorants are integrable on R^2, so Fubini and (3.1) give the single-contour form

```
I_N(Phi) = (1/(2 pi i)) int_{(2 sigma)} S_N(w) H~_0(w) dw ,      w = s+z.            (3.3)
```

### 3.3 The shift to Re w = 3/2 and the closed form

S_N has a simple pole at w = 1 but H~_0(1) = 0 (by (3.2) and the support computation),
so the product S_N H~_0 is entire for Re w > 0.  Using (3.2) for H~_0 and Li–Liu
(4.6) for S_N, the horizontal edges at Im w = +-T are O((1+|T|)^{-5}) and vanish.
Move the w-contour to Re w = 3/2.  There

```
S_N(w) = sum_{k>=1} S(kN) k^{-w}      (absolutely convergent, Re w = 3/2 > 1).
```

Termwise Mellin inversion is now justified by (3.2), and (3.3) becomes

```
I_N(Phi) = sum_{k>=1} S(kN) H_0(k) = S(N) H_0(1) = - c_phi S(N) != 0 .             (3.4)
```

This is Li–Liu Lemma 7.2.  Note the two essential differences with the paper's
Theorem 3.2:
* the shift is performed on the **sum** variable w = s+z of the *holomorphic* model
  integral, not on the two boundary lines of the Hermitian q-form;
* the final vanishing at integer points comes from the **u-support of phi**
  (H_0(k)=0 for k>=2), not from a band limitation of h in the t frequency.

The Euler-product/Dirichlet-series scale picture is valid only on Re w > 1; the
kernel on Gamma_N is the continuation (1.1), and the eta-scale representation of
`docs/archive/K-block-Thm32-analysis.md` section 3.4 shows explicitly that the continuation
has no positive lower bound on the effective scale (scales N n m /2^{j+1} accumulate
at 0).  The paper's "each Beta term is supported on kN in [N,N^2]" is therefore
false, and with the correct factor counting (scales x and kN-x summing to kN) the
best the expansion could give is e^Xi <= N/2, not N^2/2.

---

## 4. The counterexample: Li–Liu's Riesz vector v_N

### 4.1 Definition and band limitation

Let V(u) = Phi(u) - u Phi'(u), so that V~(s) = (1+s)Phi~(s).  Let

```
w_{H,N}(tau) = e^{2 alpha tau} + e^{2 beta tau},
psi(tau)     = V(e^{-tau}/N) / ( sqrt(2 pi) w_{H,N}(tau) ),
v_N(s)       = (1/sqrt(2 pi)) int_R psi(tau) e^{s tau} d tau
             = (1/(2 pi)) int_R V(e^{-tau}/N) e^{s tau}/w_{H,N}(tau) d tau .        (4.1)
```

This is Li–Liu's Riesz vector of the functional
ell_N(h) = (1/(2 pi i)) int_{(sigma)} N^s Phi~(s)(1+s) h(s) ds on H_N (Propositions
7.4 and 7.2.1).  Its properties:

(i) v_N in H_N, with
```
||v_N||^2 = Q_N = (1/(2 pi)) int_R |V(e^{-tau}/N)|^2 / w_{H,N}(tau) d tau .         (4.2)
```
    (The script checks (4.2) against the boundary norm sum over both lines to 1e-11.)

(ii) **Band support.**  Since supp V subset [1/3,2/3],
```
supp psi = { tau : e^{-tau}/N in [1/3,2/3] } = [-log(2N/3), -log(N/3)] .
```
    For s = sigma + it, (4.1) says v_N(sigma+it) is (up to the constant 1/sqrt(2 pi))
    the Fourier transform in t of psi(tau) e^{sigma tau}.  Hence, for every line,
```
supp_t v_N(sigma + i .) subset [-log(2N/3), -log(N/3)] subset [-Xi, Xi],
Xi := log(2N/3),        e^Xi = 2 N/3 .                                             (4.3)
```
    For N = 10000 this is [-8.804875, -8.111728]; Xi = 8.804875, e^Xi = 6666.7.
    Both boundary traces are band-limited with the same profile; v_N is entire, so
    the two traces are compatible (the vector lies in H_N).

(iii) e^Xi = 2N/3 < N^2/2 for every N > 4/3, and e^Xi > N/2 for every N > 0.
    Hence v_N satisfies the hypothesis of Theorem 3.2 as stated, and does not lie
    in the smaller band e^Xi < N/2 used by the paper's Theorem 3.1 / Corollary 3.3.

### 4.2 The K-block value on v_N

Li–Liu's quadratic-form identity (their Theorem 7.1, derived from
`hTN k_z,k_s i = E_N(s,conj z)/((1+s)(1+conj z))` and the Riesz representation;
the derivation is linear in the kernel and the P-block GRH input is irrelevant for
the K term) says: for the model q-form (1.2) on v_N,

```
Q_K[v_N] = <K_N v_N, v_N>_model = I_N(Phi) .
```

Indeed, applying ell_N to each kernel variable with the second conjugated cancels
the factors (1+s)(1+conj z), and the reality of Phi (Phi real) converts the
anti-holomorphic second contour to the holomorphic Mellin contour; the remaining
integral is exactly I_N(Phi) of (3.3).  Therefore, by (3.4),

```
< K_N v_N, v_N >_model = I_N(Phi) = - c_phi S(N) != 0 ,                              (4.4)
```

and the K block of T_N (the Lean `KquadFormBlock`, kernel -K_N) equals
`+ c_phi S(N) != 0`.

This is the disproof of the paper's Theorem 3.2: an admissible band-limited vector
with e^Xi = 2N/3 < N^2/2 has non-vanishing K-block.

### 4.3 Independent numerical verification from the contour integral (1.2)

The script evaluates (1.2) directly on Gamma_N x Gamma_N with the continued kernel
(1.1), for the vector (4.1), with no use of (3.4):
h(z) = v_N(z), conj(h(s)) = v_N(sigma - it) (psi real), and K_N from (1.1).
Uniform trapezoid in t,tau on [-T,T]^2; all arithmetic functions are computed with
absolute error estimates (complex zeta by Euler–Maclaurin, P_N by Euler product with
an analytic tail; see Section 7).

| N | T | n | direct four-line q-form | c_phi S(N) | rel. diff |
|---|---|---|---|---|---|
| 3000 | 70 | 1201 | 0.3393163932 | 0.3393092116 | 2.1e-5 |
| 10000 | 80 | 1601 | 0.1696632573 | 0.1696546058 | 5.1e-5 |
| 30000 | 80 | 1601 | 0.3393236349 | 0.3393092116 | 4.3e-5 |

An independent (T,n)-scan for N=10000 gives 0.1696374 (T=60,n=1801), 0.1696408
(T=60,n=1201), 0.1696633 (T=80,n=1601) and 0.1698412 (T=100,n=1401, coarser
spacing): the scatter is ~1e-4 relative and brackets c_phi S(N); the coarse-grid
outlier is consistent with the O(h) trapezoid error of the oscillatory band-edge
integrand.

The imaginary parts are < 1e-17 (Hermitian form).  Per-line-pair contributions at
N = 10000, T = 80, n = 1601 are

```
(alpha,alpha): 0.0552642 ; (alpha,beta): 0.0415669 ; (beta,alpha): 0.0415669 ; (beta,beta): 0.0312652 .
```

The four terms are comparable and same-signed; there is no catastrophic cancellation
at the band edge, which is why this numerical value is reliable to ~1e-4 relative.
The truncated-grid error is estimated by the spread of the (T,n) values above
(~1e-4 relative) and by the analytic decay of the integrand (v_N decays like
exp(-0.057 |t|) numerically; the tails beyond T = 80 are < 1e-6 of the main
contribution).

The norm check (4.2): for N = 3000, 10000, 30000 the boundary norm sum is
2.52637628915, 2.93908908988, 3.30927593772, matching the formula (4.2) to 1e-11.

---

## 5. Answers to the specific questions

**(a) Is the value zero for all xi_0?**
No — in the precise sense relevant here.  A single exponential h(s)=e^{xi_0 s} with
real xi_0 is **not** an admissible H^2(Gamma_N) element: it has constant modulus on
the vertical lines, so the q-form integral (1.2) is not absolutely convergent (the
pairing must be defined as a distribution on hhat).  For admissible smooth
compactly supported hhat one has

```
Q_K[h] = int int hhat(xi) hhat(eta) G(xi,eta) d xi d eta ,
```

with G the bilinear pairing of the exponentials e^{xi s} normalized as in (1.2).
The Li–Liu vector is the superposition h = U_H psi, i.e. hhat = psi/sqrt(2 pi)
with psi real, compactly supported in [-log(2N/3), -log(N/3)], and (4.4) says

```
int int hhat(tau) hhat(tau') G(tau,tau') d tau d tau' = - c_phi S(N) != 0 .
```

Hence G does not vanish identically on the band-edge frequency square
[-log(2N/3),-log(N/3)]^2: band-edge frequencies are genuinely active.  In this
distributional sense the answer is "not zero for all xi_0".  For frequencies well
below log(N/2) we do not make a claim (Section 7.3).

**(b) Does non-zero persist for admissible band-limited h with e^Xi < N/2?**
The counterexample has e^Xi = 2N/3 > N/2, so it says nothing about e^Xi < N/2.
Within e^Xi < N/2 the vanishing remains open; the paper's formal scale count
(after correcting the kN slip) and the fact that the corrected threshold must be at
most 2N/3 are consistent with the conjecture that the true threshold is N/2, but
this is not proved here.  Direct numerical evaluation for low bands is
cancellation-dominated (Section 7.3) and cannot be used as evidence either way.

**(c) Scaling in N and xi_0.**
At the band edge, the value is exactly -c_phi S(N) for v_N: it is Theta(S(N)),
while ||v_N||^2 = O(1) (numerically 2.5-3.3 for the tested N).  Thus the K block is
not small at the band edge: relative to the vector norm it is Theta(S(N)).  The
band edge is at frequency xi ~ -log N (equivalently e^{|xi|} ~ N); the failure
starts at the latest for e^Xi = 2N/3.  For e^Xi < N/2 nothing is established.

**(d) Counterexample or confirmation?**
A counterexample to the user's Theorem 3.2 as stated (threshold N^2/2).  It is
consistent with the corrected picture: since the vanishing fails at e^Xi = 2N/3,
any threshold for a true vanishing statement is at most 2N/3; the natural
candidate e^Xi < N/2 is just below the failure point, which explains why the
Li–Liu vector (e^Xi = 2N/3) was never claimed to be covered by Corollary 3.3.

**(e) Comparison with Li–Liu Lemma 7.2.**
The correct Li–Liu computation gives -c_phi S(N) != 0 on their test class, via the
u-support mechanism H_0(k)=0 (k>=2), not via band-limited frequencies.  The paper's
Theorem 3.2 is a false analogy: it transfers a statement about the u-variable support
of a fixed weight to a statement about the t-frequency support of an arbitrary h.
The two notions are dual, not interchangeable: band-limiting controls the scales
(and even then only gives e^Xi <= N/2), while Li–Liu's vanishing at integer scales is
an accident of the u-support of phi.  The paper's own test vector nu_N (the Riesz
vector v_N up to normalisation) is band-limited with radius ~ log N, so it lies in
the N^2/2 class while violating the vanishing: this is precisely where the N^2/2
slip turns a true-looking but smaller-range statement into a false one.

---

## 6. Consequence for the paper (erratum-level)

1. **Theorem 3.2 is false as stated.**  The threshold e^Xi < N^2/2 cannot hold;
   the statement fails for v_N with e^Xi = 2N/3.  The abstract's "weaker threshold
   e^Xi < N^2/2", the sharpness discussion of Remark 3.5, and any use of Theorem 3.2
   in the range N/2 < e^Xi < N^2/2 must be withdrawn.
2. **The correct admissible threshold is <= log(2N/3).**  The natural candidate
   remains e^Xi < N/2.  Since Corollary 3.3 only invokes Theorem 3.2 in the range
   e^Xi < N/2, its *status* is unchanged by the counterexample (it remains
   conditional on the still-open N/2 statement); but the abstract sentence and
   Remark 3.5 are inconsistent.
3. **The proof was invalid for independent reasons** (Dirichlet series outside its
   abscissa; kN factor slip; uncontrolled third Beta term; no scale lower bound for
   the continuation).  Our result shows the statement itself, not only its proof,
   is wrong in the claimed range.
4. **Li–Liu's own results are unaffected**: Lemma 7.2, Theorem 7.1 and the
   conditional Goldbach theorem do not claim K-vanishing for arbitrary
   band-limited h.  The paper's Theorem 3.1 (P_N=D_N for e^Xi<N/2) is independent
   and is not affected by this note.

---

## 7. Numerical methods, error control, and honest limits

### 7.1 Script and reproducibility

```
python3 scripts/kblock_special_tests.py            # ~60 s, prints the table of Section 4.3
python3 scripts/kblock_special_tests.py --quick    # smaller grids (~40 s)
```

The script is self-contained (python3 + numpy + scipy).  It implements:
* phi, Phi, V and c_phi = 0.09637103457196763;
* S(N), and the elementary H_0(k) values (H_0(1) = -c_phi, H_0(2)=H_0(3)=0);
* complex zeta by Euler–Maclaurin (M=50, K=12; validated against known values and
  against the Euler-transformed eta at moderate heights; zeta(1/2+i14.1347) is
  computed to 2e-15);
* P_N(w) by its Euler product up to p <= 30000 with the analytic tail
  sum_{p>P} [x_p - x_p^2/2 + x_p^3/3 + ...], x_p=p^{-w}/(p-2), the tail prime sums
  obtained from log zeta via Mobius inversion (checked stable to 1e-12 under
  changes of P in 1e4..3e5);
* the vector v_N of (4.1) by Gauss–Legendre quadrature in tau (800-1000 nodes,
  support exactly [-log(2N/3), -log(N/3)]);
* the direct four-line evaluation of (1.2) as the Toeplitz double sum
  -h^2 sum_{sigma,sigma'} u_sigma^T F_{sigma+sigma'} v_{sigma'}, where
  F depends only on t-tau (the kernel (1.1) is a function of w = s+conj z), and
  u, v are the line data with the Hardy weights and X_1 factors;
* the (2.11) = (2.12) check: at sample points with Re s, Re z < 1/2 the two
  formulas agree to 1e-11.

### 7.2 The band-edge computation is well conditioned

At the band edge, v_N(t) oscillates with phase ~ log N and decays; the integrand is
concentrated near the diagonal in a stationary-phase sense, the four line-pair
contributions are comparable and same-signed (Section 4.3), and the (T,n)-refinement
changes the value by <= 1e-4 relative.  The agreement with the exact value
-c_phi S(N) (from Li–Liu Lemma 7.2) to 5e-5 relative at N = 30000 > e^10 is
therefore meaningful; it independently verifies both the Li–Liu identity and the
counterexample.

### 7.3 What is NOT established

* **e^Xi < N/2 vanishing.**  Direct quadrature of (1.2) for a smooth Gaussian band
  centred at xi = 0 (delta = 0.3, effective band |xi| <= 1, e^Xi < N^2/2 and in fact
  e^Xi << N/2) is cancellation-dominated: the integrand has large oscillatory
  contributions (sum of absolute values ~ 3 at N=10000) that must cancel to below
  1e-5.  Uniform trapezoid grids with spacing 0.067-0.133 give values from ~1e-6 to
  ~1e-2 depending on the grid, and a Gauss-Legendre tensor grid (which
  under-resolves the sharp peak of the symbol at t = tau) gives O(1) values; no
  reliable value could be established.  We therefore make **no claim** for or
  against K-vanishing in e^Xi < N/2.
* **The eta-scale representation** `scripts/kblock_eta_check.py` (analysis note, Section 7) is
  a pointwise identity on the contour but its termwise integration is not justified:
  the iterated sum over (j,n,m) is not absolutely convergent (the n-sum of
  eta(w) is only conditionally convergent, and the individual contour integrals do
  not decay in the rearrangement), so the reported values ~1e-4..1e-2 and their
  shrinkage with the j-cutoff carry no rigorous meaning.  The correct band-edge
  answer is O(1) (this note), not O(1e-4).
* **A proof of the corrected threshold** e^Xi < N/2 (or any threshold below
  2N/3): open.  The two natural routes are (i) a correct scale-sum argument for the
  continuation (no such lower bound exists in the eta representation) and (ii) a
  direct cancellation in the q-form for low bands, which our numerics cannot
  resolve.

### 7.4 Status summary

| statement | status |
|---|---|
| Paper's proof of Theorem 3.2 | invalid (established earlier) |
| Theorem 3.2 with e^Xi < N^2/2 | **false** (v_N counterexample; unconditional on the K side) |
| K-block value on v_N = -c_phi S(N) (model) | proved (Li–Liu Lemma 7.2 + quadratic-form identity), numerically reproduced to 5e-5 |
| e^Xi < N/2 K-vanishing | open; numerically inconclusive here |
| threshold <= 2N/3 necessary | proved by the counterexample |
| Li–Liu Lemma 7.2 / Theorem 7.1 / conditional Goldbach | unaffected |

---

## 8. Line references

* `docs/paper/main.tex`: 256-277 (Theorem 3.2 and sketch), 60-61 (abstract threshold
  N^2/2), 283-295 (Remark 3.5 and the frequency window of nu_N), 107-133
  (definitions), 215-254 (Theorem 3.1).
* `docs/refs/LiLiu-conditional-Goldbach-2026-11.txt`: 326-348 ((2.9)-(2.10) and the
  three Beta integrals), 351-376 ((2.11)-(2.12), continuation), 1009-1089 (Lemma 4.1,
  Gamma factorization (4.4)), 1090-1196 (Lemma 4.3 continuation, Prop. 4.4),
  2360-2464 (Lemma 7.2: H_0, (7.8)-(7.12), I_N(Phi) = -c_phi S(N)), 2487-2632
  (the H_N space, Riesz vector, Prop. 7.4, Theorem 7.1).
* `docs/archive/K-block-Thm32-analysis.md`: gap analysis, eta-scale representation,
  previous (retracted) numerics.
* `docs/K-BLOCK-STATUS.md`: status report and §八 eta numerics.
* `lean/paper/src/ContourKernelBlocks.lean`: Kkernel = -K_N(s,conj z)/weight,
  KquadFormBlock.
* `scripts/kblock_special_tests.py`: the computation of this note.
## 9. Postscript (Round 171): correction to section 7.3 about the eta-scale expansion

Section 7.3 said the eta-scale series of `scripts/kblock_eta_check.py` is a non-absolutely-convergent
rearrangement and therefore not evidence.  The parallel rigorous analysis (docs/archive/K-block-tail-rigorous.md)
refines this:

* the naive **term-by-term** integration is indeed unjustified (no integrable majorant; the j-block
  absolute mass is O(1)), so the claim in section 7.3 about the raw series is correct;
* however, the eta-scale **quadratic-form identity is rigorous after Abel regularisation**
  (Theorem 1 of the tail note): with 0<rho<1 the kernel exchange is absolutely convergent, the
  dominated limit rho -> 1 exists, and the resulting j-series is absolutely convergent with
  explicit tail bounds;
* the numerical failure of `kblock_eta_check.py` was caused by a coefficient bug, not by the
  rearrangement: for p>2, p not dividing N, the correct local factor of c_l is 1+1/(p-2) for
  every v>=1 (the script used 1/(p-2) at v=2 and 0 at v>=3).  After the fix the Dirichlet check
  sum c_l l^{-2} = eta(2)P_N(2) holds to 1.2e-11, and the corrected rigorous tail bounds are
  |<K_N h,h>| <= 1.15e-6, 8.17e-6, 9.23e-5 for W=1,2,4 at N=3000 (intervals contain zero).

This does **not** affect the main result of this note: the band-edge counterexample v_N with
e^Xi = 2N/3 < N^2/2 and K-block value -c_phi S(N) != 0 stands, and it disproves Theorem 3.2 as
stated.  It only corrects the status of the low-band numerics, which support but do not prove
the open e^Xi < N/2 statement.
