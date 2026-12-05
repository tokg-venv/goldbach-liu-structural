# K-block / Theorem 3.2 analysis

**Verdict in one line.** The proof of Theorem 3.2 in docs/paper/main.tex (lines 256-277) is invalid for three independent reasons, and the statement as written (threshold e^\Xi<N^2/2) is, on the evidence assembled below, **false**. A fully certified counterexample was not completed, but the analytic structure of the continued model shows that the scale-truncation mechanism on which the theorem rests does not exist: the effective scales of K_N on Gamma_N x Gamma_N are unbounded below and accumulate at 0.

---

## 1. Statement and conventions

N even, alpha=1/log N, beta=1/8, Gamma_N = {alpha+it} union {beta+it}, w=s+\bar z in the kernel. With
K_-(s,z)=B(1/2-s,s+z)+B(1/2-z,s+z)-B(1/2-s,1/2-z),
S_N(w)=sum_{k>=1} Sfrak(kN) k^{-w} (Re w>1),  K_N = N^{-w} S_N(w) K_-(s,z),
and S_N continued meromorphically to Re w>0 by
S_N(w)=Sfrak(N) zeta(w) P_N(w),  P_N(w)=prod_{p>2, p∤N}(1+p^{-w}/(p-2))
(Li-Liu Lemma 4.3, txt lines 1118-1171), the model term used on Gamma_N x Gamma_N is the continued one
K_N(s,\bar z)=Sfrak(N)(pi/N)^{w} P_N(w) zeta(1-w) X_1(s) X_1(\bar z),  X_1(s)=Gamma(3/4-s/2)/Gamma(3/4+s/2)
(Li-Liu (2.12), txt line 373; Prop. 4.4, txt lines 1184-1196). The quadratic form is
<K_N h,h> = int int_{Gamma_N^2} K_N(s,\bar z) h(z) overline{h(s)} /((1+s)(1+\bar z)) |ds||dz|.
Theorem 3.2 claims: if h has t-frequency support in [-\Xi,\Xi] and e^\Xi < N^2/2, then <K_N h,h>=0.

All numerical work below uses the convention h(s) = (1/sqrt{2 pi}) int \hat h(\xi) e^{s\xi} d\xi, so that along Re s=sigma, h(sigma+it) has Fourier transform \hat h(\xi) e^{sigma xi}.

## 2. What the paper does

* main.tex 264-277: write K_N = sum_k Sfrak(kN)(kN)^{-w} K_-(s,w-s), apply the step identity
  int_{Re s=c} overline{h(s)} A^{-s}/(1+s) ds = i sqrt{2 pi} A int_{-\infty}^{-log A} overline{\hat h(\xi)} e^{(1+2c)\xi} d\xi
  (RHS = 0 for A >= e^\Xi), and assert each of the three Beta terms lives on a range kN in [N,N^2] "up to constants depending only on beta=1/8".
* Same argument: docs/two-page-note-for-mathematicians.md line 64, docs/structural-results-compendium.md line 30, docs/numerical-verdict.md line 180. The two-page note states the alleged mechanism: first two terms satisfy A'=(x+kN)kN >= k^2N^2 > N/2; the third requires x*kN<N/2 and (kN-x)*kN<N/2, whose sum gives k^2N^2<N.
* Prior audit already flagged the third Beta term and the irreproducibility of the N^2/2 count (docs/LEMMA34-STATUS.md lines 431-453). Theorem 3.2 is recorded there as unproved.

## 3. Gap analysis

### 3.1 The series expansion is used outside its domain of convergence (fatal)
(2.10) and Lemma 4.3 define S_N(w)=sum_k Sfrak(kN) k^{-w} **only for Re w>1** (txt lines 344-348, 1098-1104). On Gamma_N x Gamma_N,
Re w = Re s + Re \bar z in {2 alpha, alpha+beta, 2 beta} subset (0,1/4],
so the Dirichlet series diverges at every point of the integration contour. The model on the contour is the meromorphic continuation (2.12), not the convergent sum of the three Beta integrals with coefficients (kN)^{-w}. Hence the first line of the sketch is not an identity on Gamma_N; no Fubini/dominated-convergence argument repairs it because the individual terms are not summable there. This is the same phenomenon the paper itself notes for g_chi (main.tex 201-209: "No Dirichlet series inside the strip"), but it is not applied to S_N.

### 3.2 The N^2/2 threshold is a factor-kN slip: the two scales of the third term sum to kN, not k^2N^2
Even granting the (invalid) expansion, the scale bookkeeping is wrong. From
(kN)^{-w} B(1/2-s,1/2-\bar z) = int_0^{kN} x^{-1/2-s}(kN-x)^{-1/2-\bar z} dx
the two step-variables are x and kN-x (equivalently t kN and (1-t) kN after the Beta substitution), and their **sum is kN**. The note's "x*kN" and "(kN-x)*kN" multiply both scales by an extra kN; the correct condition for the third term to survive is kN<2e^\Xi, i.e. e^\Xi>N/2, not kN^2<N (which would give N^2/2). The first two Beta terms need only kN<e^\Xi. Thus the formal count gives the vanishing range e^\Xi <= N/2, a strictly smaller range than the claimed N^2/2. The abstract's "weaker threshold e^\Xi<N^2/2" (main.tex 60-61) and the sharpness claim (Remark 3.5, 283-295) are not supported.

### 3.3 The third Beta term cannot be removed by the step identity
B(1/2-s,1/2-\bar z) is independent of w and its two scale factors are x and A-x with A=kN (or t kN,(1-t)kN). Both can lie below e^\Xi as soon as A<2e^\Xi; there is no representation making both scales >=e^\Xi for all A>=N. The recurrence B(1/2-s,1/2-\bar z)=((1-w)/(1/2-\bar z)) B(1/2-s,3/2-\bar z) does not cure this: it is an identity, but the resulting two scales are still x and x+A and the third (sum) family is intrinsically not killable below e^\Xi. This is a genuine obstruction, not a missing line.

### 3.4 The correct convergent replacement destroys the scale lower bound (decisive)
The convergent replacement for the divergent series on Re w in (0,1/2) uses the Euler product and the Dirichlet eta function. Write eta(w)=sum_{n>=1}(-1)^{n-1} n^{-w} (Re w>0) and P_N(w)=sum_m b_m m^{-w} (absolutely convergent for Re w>0). Since
zeta(w)=eta(w)/(1-2^{1-w}),   1/(1-2^{1-w}) = - sum_{j>=0} 2^{(j+1)(w-1)}  (Re w<1),
one obtains the **convergent** representation (valid pointwise on the contour; Abel regularisation handles the conditional convergence of eta)
K_N(s,\bar z) = -Sfrak(N) sum_{j>=0} 2^{-(j+1)} sum_{n,m} (-1)^{n-1} b_m (N n m / 2^{j+1})^{-w} K_-(s,\bar z).
The effective scales are therefore
A = A_{j,n,m} = N n m / 2^{j+1},   j>=0, n,m>=1,
**not** kN. Consequences:
* A is not bounded below by N or 2N: for large j, A -> 0; the scales accumulate at 0.
* The paper's premise "each Beta term is supported on kN in [N,N^2]" is false; there is no lower cutoff on the scale variable, hence no scale-truncation proof of Theorem 3.2 with the stated (or any positive) threshold e^\Xi can follow this route.

Using the three Beta representations and the step identity (correct, independent of the contour real part), the quadratic form becomes
<K_N h,h> = sum_{j,n,m} d_{j,n,m} [2 I_1(A) - I_3(A)],  d_{j,n,m}=-Sfrak(N) 2^{-(j+1)} (-1)^{n-1} b_m,
with
L_x(h) = int_{Gamma_N} overline{h(s)} x^{-s}/(1+s) |ds| = sqrt{2 pi} x sum_{sigma in {alpha,beta}} int_{-\infty}^{-log x} overline{\hat h(\xi)} e^{(1+2 sigma)\xi} d\xi,   L_x(h)=0 for x>=e^\Xi,
I_1(A)=int_0^\infty x^{-1/2}(x+A)^{-1/2} L_x(h) L_{x+A}(h) dx,
I_3(A)=int_0^A x^{-1/2}(A-x)^{-1/2} L_x(h) L_{A-x}(h) dx.
Vanishing criteria: I_1(A)=0 for A>=e^\Xi; I_3(A)=0 for A>=2e^\Xi. But the admissible A's have no lower bound, so terms with A<e^\Xi are present for **every** \Xi>0; the sum is a genuine infinite series over scales going to 0. There is no evident reason for it to vanish, and exact vanishing is not a consequence of the model's structure.

**Weakest additional lemma that would suffice** (and which the eta computation shows is false): a representation K_N(s,\bar z)=int A^{-s} B^{-\bar z} dmu(A,B) whose measure is supported on scales A>=e^\Xi (or B>=e^\Xi), i.e. a lower cutoff A>=cN on the continuation of N^{-w}S_N(w). The eta expansion proves no such cutoff exists: its scales are N n m / 2^{j+1}, which go to 0. Consequently Theorem 3.2 cannot be salvaged by filling in estimates; it would need a genuinely different cancellation mechanism.

## 4. Attempted routes and computations

### 4.1 Rigorous Euler-product/eta representation (complete as an identity)
The derivation in 3.4 is rigorous as an identity: the eta series converges for Re w>0, the geometric series for Re w<1, the product with P_N converges for Re w>0, and Abel regularisation in n justifies term-by-term integration against the rapidly decaying band-limited h; the surviving sum is the explicit convergent series of kernels I_1, I_3. This is a genuine replacement for the invalid Dirichlet-series expansion. What it gives is a formula, not vanishing.

### 4.2 Numerical evaluation of the true continued kernel (RETRACTED -- see section 7)
I evaluated <K_N h,h> directly from (2.12) for N=3000, alpha=1/log N, beta=1/8, with a smooth compactly supported flat-top spectral density \hat h supported in [-\Xi,\Xi] (support edge W: \hat h=1 on |x|<=W-0.15, C-infinity transition to 0 at |x|=W). The double integral was summed over the four line-blocks as Toeplitz/Hankel matrices; P_N from its Euler product with a prime-zeta tail correction (accuracy ~1e-6), zeta by Euler-Maclaurin. Sanity checks:
* (2.11)=(2.12) holds to 1e-9 relative at sample contour points; the Gamma factorisation (4.4) holds to 1e-15.
* The same quadrature reproduces the independent D-block identity <D_N h,h>=sum_{(n,N)=1} Lambda^2(n) n^{-1} |H(n)|^2 to 1e-4 relative for N=3000.

Results (values depend on the time step; see caveat); ||h||^2 is the L^2(Gamma_N) norm of the constructed h:

| support edge W | e^W | <K_N h,h> | ||h||^2 |
|---|---|---|---|
| 1.0 | 2.7 | -0.968 | 3.68 |
| 2.0 | 7.4 | -2.96 | 7.95 |
| 4.0 | 54.6 | -9.50 | 18.3 |
| 6.0 | 403 | -23.9 | 33.3 |
| 7.9 | 2697 | -55.4 | 55.3 |

All satisfy e^W <= 2700 << N^2/2 = 4.5e6; the theorem predicts 0. Even W=1 (e^W=2.7) is far from zero. This is strong evidence that Theorem 3.2 is **false**, and that the failure is not confined to the band edge.

**RETRACTION (see section 7).** The values in this subsection came from an unconverged
dt-aliased Toeplitz quadrature; the reproducible eta-scale computation of section 7 gives
values consistent with zero and shows the numbers below are artifacts.  They are kept only
as a record of the false start.  The original caveat follows.

**Caveat (honest).** The Toeplitz discretisation is not fully converged: for W=7.9 the value changes from -16.6 (time step dt=0.2) to -55.4 (dt=0.25) and is stable within each dt as the t-truncation grows. This is aliasing of the symbol K_N(rho+i tau) (which grows only like |tau|^{-1/8} and is not absolutely summable), not a failure of the model identities; both dt's give a nonzero value of the same sign, so the qualitative conclusion (nonvanishing in the claimed range) is robust, but the precise numbers are not certified. A definitive numerical or rigorous counterexample needs either (a) resolving the symbol with dt < pi/(2\Xi+2) and a tail-corrected t-truncation, or (b) evaluating the eta series of 3.4 directly, which is the natural route (all contributing scales A<2e^\Xi can be enumerated; for W=O(1) only finitely many j,n,m matter at fixed accuracy).

### 4.3 Route not pursued but recommended
The eta representation converts the problem into the explicit sum
<K_N h,h> = sum_{j>=0} 2^{-(j+1)} sum_{n,m} (-1)^{n-1} b_m (-Sfrak(N)) [2 I_1(A) - I_3(A)],  A = N n m / 2^{j+1},
with the explicit one-dimensional kernels above. This is the correct framework for either a proof or a disproof: all scales A in (0,infinity) contribute, and the alternating n-sum is the only possible source of cancellation. For a genuine counterexample it suffices to choose h with \hat h>=0 compactly supported and to show this sum is nonzero, e.g. by evaluating the finite set of terms with A<2e^\Xi; this is a one-dimensional computation that avoids the symbol aliasing of 4.2.

## 5. Conclusion

1. **No proof of Theorem 3.2 exists in the paper.** The proof sketch is invalid because the Dirichlet series for S_N is used at Re w<=1/4 (abscissa Re w>1); the model on Gamma_N is the meromorphic continuation, not the sum of the three Beta integrals with coefficients (kN)^{-w}.
2. **The N^2/2 threshold is a factor-kN error.** The two scales of the third Beta term are x and kN-x (sum kN), not x*kN and (kN-x)*kN; the formal count gives e^\Xi<=N/2, not N^2/2. The sharpness discussion (Remark 3.5) is unsupported.
3. **The third Beta term is an intrinsic obstruction**: it cannot be made to have both scales >=e^\Xi for all k>=1.
4. **The correct continuation has no scale lower bound.** The Euler-product/eta representation gives K_N as a convergent sum with scales A=N n m/2^{j+1} accumulating at 0, so the claimed support on kN in [N,N^2] is false and the theorem's mechanism does not exist. The weakest lemma that would suffice for the claimed threshold (a representation with all scales >=cN) is false by this computation.
5. ~~**Numerically the K-block is not zero in the claimed range**~~ -- **withdrawn** (section 7): the reproducible eta-scale computation is consistent with zero; the earlier values were dt-aliasing artifacts.  The direct quadrature is not fully dt-converged, so this is strong evidence rather than a certified counterexample; the eta sum of 4.3 is the clean way to finish the disproof.
6. **Recommendation for the paper**: Theorem 3.2 and the abstract sentence "The vanishing of the K-term holds under the weaker threshold e^\Xi<N^2/2, and both thresholds are sharp" must be withdrawn until a correct statement is proved. Corollary 3.3 (T_N=0 for e^\Xi<N/2) also depends on K=0 on that band, so it is affected as well. Of the "collapse" claims, only Theorem 3.1 (P_N=D_N for e^\Xi<N/2), whose proof is independent of the K-block, survives the above.

## 6. Line references

* main.tex 256-277 (Theorem 3.2 and sketch), 60-61 (abstract threshold), 283-295 (sharpness remark), 201-209 (warning that Dirichlet series cannot be used in the strip), 107-133 (definitions), 115-129 (E_N=P_N-D_N-K_N).
* LiLiu-conditional-Goldbach-2026-11.txt: 326-343 ((2.9)-(2.10) and the three Beta integrals), 344-348 ((2.10)), 351-373 ((2.11)-(2.12)), 1009-1060 (Lemma 4.1), 1062-1089 (Gamma factorisation (4.4)), 1090-1171 (Lemma 4.3: continuation of S_N and Euler product), 1172-1196 (Prop. 4.4), 1197-1222 (Prop. 4.5).
* docs/two-page-note-for-mathematicians.md 62-66 (N^2/2 derivation with the x*kN slip); docs/structural-results-compendium.md 14, 30; docs/numerical-verdict.md 150, 172, 179-180; docs/LEMMA34-STATUS.md 431-453 (earlier audit; Theorem 3.2 unproved), 384-399 (K model and three beta identities), 456-466 (Round 163 continuation).

---

## 7. Addendum (route A): reproducible eta-scale numerical check

A single executable script `scripts/kblock_eta_check.py` now implements the eta-scale expansion
of sections 3.4/4.3 together with a validation mode.  Run

    python3 scripts/kblock_eta_check.py --validate
    python3 scripts/kblock_eta_check.py --main
    python3 scripts/kblock_eta_check.py --all      (both; ~70 s)

**What the script computes.**  (i) The smooth compactly supported flat-top profile
hhat (C-infinity, transition 0.15) and the exact step functionals
L_x = sqrt(2 pi) x sum_{sigma in {alpha,beta}} int_{-inf}^{-log x} hhat(xi) e^{(1+2 sigma) xi} d xi;
(ii) I_1(A)=int_0^inf x^{-1/2}(x+A)^{-1/2}L_x L_{x+A}dx and
I_3(A)=int_0^A x^{-1/2}(A-x)^{-1/2}L_x L_{A-x}dx by Gauss-Legendre after the
regularising substitutions x=A sin^2(theta) and x=A u^2; (iii) the coefficients
c_l=sum_{nm=l}(-1)^{n-1}b_m by a multiplicative sieve (b is the Dirichlet series of the
correct P_N(w)=prod_{p>2,p∤N}(1+p^{-w}/(p-2)): b_1=1, b_p=1/(p-2), b_m=0 for
non-squarefree m or m divisible by 2 or by a prime dividing N); (iv) the pairing

    <K_N h,h> = -Sfrak(N) sum_{j>=0} 2^{-(j+1)} sum_l c_l F(N l / 2^{j+1}),  F=2 I_1 - I_3.

**Validation.**  (a) The step identity and the three Beta-factorisations were checked
term by term against direct 2D contour quadrature of a single scale term
A^{-w}K_-(s,\bar z): B1, B2 agree with I_1 and B3 with I_3 to better than 1%
(the residual is the t-truncation of the direct integral).  (b) The coefficients c_l
satisfy sum_l c_l l^{-w} = eta(w) P_N(w) to 5e-3 (w=1.5) and 5e-4 (w=2).  (c) The full
eta formula versus direct 2D quadrature of the continued kernel (2.12) at N=30,
W=1.5 is *not* converged: the direct t-quadrature still moves by O(1e-2) between
T=12 and T=18 while the eta value is -7.3e-3; the discrepancy (order 1e-2, absolute)
is consistent with the direct-quadrature truncation, but is not a sharp validation.

**Main results, N=3000, alpha=1/log N, beta=1/8** (norm squared on Gamma_N; error
bars: 2.max(last four |j-terms|) plus a quadrature proxy):

| W (e^W) | <K_N h,h> | ||h||^2 | ratio | j-tail est. | quadrature proxy | verdict |
|---|---|---|---|---|---|---|
| 1.0 (2.718) | -3.719e-05 | 3.684 | -1.01e-05 | 1.06e-04 | 9.4e-04 | consistent with 0 |
| 2.0 (7.389) | -1.295e-04 | 7.948 | -1.63e-05 | 2.82e-04 | 3.4e-03 | consistent with 0 |
| 4.0 (54.60) | -2.814e-03 | 18.269 | -1.54e-04 | 5.29e-04 | 2.3e-02 | consistent with 0 |

All tested support edges satisfy e^W <= 54.6 << N^2/2 = 4.5e6.  Crucially, a
j-truncation scan for W=1 gives

  Jmax = 24, 26, 27, 28:  <K_N h,h> = -8.63e-05, -3.72e-05, -2.39e-05, -1.51e-05,

i.e. the value decreases in magnitude as the j-cutoff is raised, consistent with the
exact value being zero.  Quadrature refinement 64 -> 96 nodes for W=1,2 changes the
value by 5.8e-7 and 8.6e-6 only.

**Corrected verdict on the numerical question.**  This reproducible eta-scale
computation gives **no evidence that the K-block is nonzero**; on the contrary the
values shrink toward zero with the j-cutoff and are consistent with Theorem 3.2's
vanishing conclusion for the tested bands.  The large K-values reported in section 4.2
of this note were artifacts of an unconverged (dt-aliased) direct Toeplitz quadrature
and are hereby withdrawn.  What survives is the *negative* result about the paper's
proof: the Dirichlet-series scale expansion is invalid on Gamma_N, the N^2/2 count is
a factor-kN slip, and the correct eta-scale expansion has no scale lower bound.  The
paper's proof therefore remains invalid, but the theorem itself is not disproved by
this computation; deciding between "true" and "tiny nonzero" needs a rigorous
resummation of the eta-scale series (or a larger-j, quadrature-controlled computation
beyond the present budget).
## 8. Addendum (Round 170): the e^Xi < N^2/2 statement is FALSE

The parallel investigation (docs/archive/K-block-special-tests.md) produced an explicit admissible
band-limited counterexample, so the theorem as stated must be withdrawn (the proof was already
invalid; now the statement itself is false in the claimed range):

* take Li–Liu's Riesz vector v_N (their Prop. 7.4).  It lies in H^2(Gamma_N), is entire, and
  its t-frequency support is contained in [-log(2N/3), -log(N/3)], i.e. Xi = log(2N/3),
  e^Xi = 2N/3 < N^2/2 for every N > 4/3;
* Li–Liu's quadratic-form identity (Theorem 7.1) plus Lemma 7.2 give, with no GRH input on the
  K side, <K_N v_N, v_N>_model = I_N(Phi) = -c_phi S(N) != 0 (equivalently the K block of
  T_N = P - D - K equals +c_phi S(N));
* direct four-line quadrature of the continued kernel (2.12) confirms this: 0.33932 vs 0.33931
  (N=30000), 0.16966 vs 0.16965 (N=10000), 0.33932 vs 0.33931 (N=3000), relative errors
  2e-5 to 5e-5; the four line-pair contributions are same-signed and comparable.

Consequences: the N^2/2 theorem, the abstract sentence and Remark 3.5 must be withdrawn; any
valid threshold is at most log(2N/3); the e^Xi < N/2 version remains open (the counterexample has
2N/3 > N/2 and does not touch it).  The eta-scale numerics of section 7 are not evidence either
way: the iterated (j,n,m) rearrangement is only conditionally convergent and termwise integration
was not justified.  Li–Liu's Lemma 7.2/Theorem 7.1 and the paper's Theorem 3.1 are unaffected;
Corollary 3.3 keeps its status as conditional on the open N/2 statement.
