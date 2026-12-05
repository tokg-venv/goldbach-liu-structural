# K-block at the correct threshold, II: self-contained proof after adversarial review

**Status: research note (mathematics).** Date 2026-12-05.
This note **supersedes** `docs/archive/K-block-N2-attack.md` (v1). It repairs the points
raised in `docs/archive/K-block-referee-report.md`; the mathematical conclusions are
unchanged (and in two places strengthened: the sharpness theorem and the passage to the
paper's `H^2` class are now proved, not asserted).

Companion script: **`scripts/kblock_n2_closed_form.py`** (numpy only; revised: sections
[A]–[G], including a complex-`hhat` (sesquilinear) check and the `v_N` eta-scale check;
`--quick` ≈ 27 s, full ≈ 38 s).  Inputs used: `docs/archive/K-block-tail-rigorous.md`
(eta-scale identity and summatory bounds, cited), `docs/archive/K-block-special-tests.md`
(`v_N` counterexample to `N^2/2`), `scripts/kblock_tail_rigorous.py` (profile/FFT/
coefficient machinery; its `I3`/`Ffun` are correct — see §8.1).

---

## 0. Verdict and list of repairs relative to v1

**Verdict.**  For every `Xi>0` and every band-limited `h` with `hhat in L^2([-Xi,Xi])`
(equivalently every band-limited element of `H^2(Gamma_N)`; this includes all complex
`hhat in C_c^inf([-Xi,Xi])`), the continued model K-block has the exact closed form

```
<K_N h,h>_model = sum_{k>=1} Sfrak(kN) F_h(kN),                            (0.1)
```

where `F_h(A)` is the **sesquilinear single-scale q-form** defined in §1 (a real
`C^inf` function of `A`, supported in `[0,2e^Xi]`, with `int F_h = 0`).  Consequently

```
e^Xi <= N/2   ==>   <K_N h,h>_model = 0      for every band-limited h,      (0.2)
```

and the threshold `N/2` is **sharp**: for every `e^Xi > N/2` there is a smooth band
profile with non-zero K-block (Theorem 2, proved in §6 for all `Xi>log(N/2)`).  This
settles the question left open in `docs/K-BLOCK-STATUS.md`: the `e^Xi<N/2` statement is
**true**, with a complete proof (modulo the standard external input Lemma A).

**Repairs relative to v1** (referee's minimal list, §13 of the report):

| # | Referee item | Where fixed |
|---|---|---|
| R1 | T1 false for complex `hhat`: the displayed `F` is bilinear, not sesquilinear. | §1 (definitions), Prop. 1, and all lemmas restated for `F_h`; §8.3 numerical check. |
| R2 | Lemma A(iii): wrong majorant (`L_j log L_j`) is not summable; wrong bound with alternating `eta_eps`. | §2: uniform Abel bound `C_1 log(eL_j)(sup|F_h|+TV(F_h))` (summable), positive convolution bound `eta_eps^+(sigma)`, `N^{-w}` added to kernel. |
| R3 | `Ftilde` is not entire (`F_h(0)!=0`: simple pole at `w=0`); `F not in C_c^inf(0,inf)`; growth estimates not written. | §3: `F_h in C_c^inf([0,inf))`, `Ftilde_h` holomorphic on `Re w>0` with rapid decay there; `P_N` and `zeta` estimates written out. |
| R4 | Theorem 2 (sharpness) was numerical only. | §6: rigorous two-case proof (lower-edge concentration for `N/2<e^Xi<N`; exact `v_N` for `e^Xi>=2N/3`), with `2N/3<N`. |
| R5 | Passage to band-limited `H^2(Gamma_N)` asserted with a false "kernel bounded" parenthetical. | §5: Hilbert–Schmidt estimate for the K-kernel + continuity of both sides + density. |
| R6 | Stale `I3/Ffun` "bug" note; `F(2.5)` typo; "0.1% agreement" is extrapolated; §6.2 table/script mismatch. | §8 (numerics section), script docstring, and §8.7 erratum. |

The rest of this note is self-contained; no reference to v1 is needed.

---

## 1. Setup; the sesquilinear single-scale q-form `F_h`

`N` even, `alpha = 1/log N`, `beta = 1/8`, `Gamma_N = {alpha+it} U {beta+it}`,
`w = s + conj z`, and (Li--Liu (2.9)–(2.12))

```
K_-(s,z) = B(1/2-s,s+z) + B(1/2-z,s+z) - B(1/2-s,1/2-z),
S_N(w)   = sum_k Sfrak(kN) k^{-w}   (Re w>1)  = Sfrak(N) zeta(w) P_N(w),
P_N(w)   = prod_{p>2, p nmid N}(1 + p^{-w}/(p-2)),
K_N(s,z) = N^{-w} S_N(w) K_-(s,z)
         = Sfrak(N)(pi/N)^w P_N(w) zeta(1-w) X_1(s) X_1(z),
X_1(s)   = Gamma((3/2-s)/2)/Gamma((3/2+s)/2).
```

On `Gamma_N^2` we have `0<Re w<=1/4`; `K_N` there is the meromorphic continuation
(2.12).  The model q-form is

```
<K_N h,h> = int int_{Gamma_N^2} K_N(s,conj z) h(z) conj(h(s)) / ((1+s)(1+conj z)) |ds||dz|.  (1.1)
```

**Test class.** `h(s) = (1/sqrt(2 pi)) int_{-Xi}^{Xi} hhat(xi) e^{s xi} d xi`, with
`hhat in C_c^inf([-Xi,Xi])` **complex** (or, for the extension in §5,
`hhat in L^2([-Xi,Xi])`); then `h` is entire of exponential type `Xi`, and on each
line `h(sigma+it)` is the Fourier transform of `hhat(xi)e^{sigma xi}`.

**The two line functionals.**  For `x>0` put

```
L^+_x := sqrt(2 pi) x sum_{sigma in {alpha,beta}} int_{-Xi}^{min(Xi,-log x)} hhat(xi) e^{(1+2 sigma)xi} d xi,
L^-_x := conj(L^+_x) = sqrt(2 pi) x sum_{sigma} int_{-Xi}^{min(Xi,-log x)} conj(hhat(xi)) e^{(1+2 sigma)xi} d xi.
```

`L^+` is linear in `h`, `L^-` is antilinear.  They are produced by the two contour
integrations: for every line `Re s = sigma`,
```
int_R conj(h(sigma+it)) x^{-sigma-it}/(1+sigma+it) dt = sqrt(2 pi) x int_{-Xi}^{min(Xi,-log x)} conj(hhat(xi)) e^{(1+2 sigma)xi} d xi,
```
and the conjugate identity gives `L^+`; summing over `sigma in {alpha,beta}` produces
`L^±`.  In particular `L^±_x = 0` for `x >= e^Xi` and `L^±_x = O(x)` as `x -> 0`.
(For real `hhat` one has `L^+ = L^- = L`, the real functional of the tail note.)

**Definition (sesquilinear single-scale q-form).**  For `A>0` define

```
I_1^h(A) := int_0^inf x^{-1/2}(x+A)^{-1/2} L^-_x L^+_{x+A} dx,
I_3^h(A) := int_0^A   x^{-1/2}(A-x)^{-1/2} L^-_x L^+_{A-x} dx,
F_h(A)   := I_1^h(A) + conj(I_1^h(A)) - I_3^h(A)
          = 2 Re I_1^h(A) - I_3^h(A).
```

**Proposition 1 (properties of `F_h`).**
(a) `F_h(A)` is the q-form of the single scale `A^{-w}K_-`:
`F_h(A) = int int A^{-(s+conj z)} K_-(s,conj z) h(z)conj(h(s))/((1+s)(1+conj z)) |ds||dz|`.
(b) `F_h` is real-valued; `F_h in C^inf([0,infinity))`; `supp F_h subset [0,2e^Xi]`;
`F_h` is flat at `A=2e^Xi`; `F_h(0) = 2 int_0^{e^Xi} |L^-_x|^2/x dx > 0` for `h!=0`.
(c) `int_0^inf F_h(A) dA = 0`.
(d) `F_h` is invariant under `hhat -> e^{i phi} hhat` (Hermitian q-form), i.e.
`F_{e^{i phi}h} = F_h`.  The bilinear expression `2 I_1 - I_3` with `L^-` in both
slots (the v1 definition) is instead multiplied by `e^{-2 i phi}`; this is the exact
sense in which v1 was false for complex `hhat`.

*Proof of (a).*  Insert the Beta representations and the two Euler integrals
```
A^{-w}B(1/2-s,w)          = int_0^inf x^{-1/2-s}(x+A)^{-1/2-conj z} dx,
A^{-w}B(1/2-conj z,w)     = int_0^inf y^{-1/2-conj z}(y+A)^{-1/2-s} dy,
A^{-w}B(1/2-s,1/2-conj z) = int_0^A   x^{-1/2-s}(A-x)^{-1/2-conj z} dx.
```
The first term contributes `int_0^inf x^{-1/2}[int conj(h(s))x^{-s}/(1+s)dt][int h(z)(x+A)^{-conj z}/(1+conj z)du]dx
= I_1^h(A)`; the second contributes its conjugate; the third contributes `-I_3^h(A)`.
`square`

*Proof of (b).*  `I_3^h` is real because `I_3^h(A) = int_0^A f(x)L^-_x conj(L^-_{A-x})dx` and
`x -> A-x` together with `f(A-x)=f(x)` turns the conjugate into the same integral.
Thus `F_h` is real.  Smoothness in `A` follows by differentiating under the integrals
(the weights are integrable; `L^±` are `C^inf` and `O(x)` at `0`).  Since
`L^±_{x+A}=0` for `x+A>=e^Xi`, `I_1^h(A)=0` for `A>=e^Xi`; since `I_3^h` needs
`x<e^Xi` and `A-x<e^Xi`, it vanishes for `A>=2e^Xi` (empty intersection), including the
endpoint.  Flatness at `2e^Xi` follows from the flatness of `L` at `e^Xi` (the latter
from `hhat in C_c^inf`).  Finally `I_3^h(0)=0` and `I_1^h(0)=int |L^-_x|^2/x dx>0`.
`square`

*Proof of (c).*  Let `W(x):=x^{-1/2}L^-_x`, `W^+(y):=x^{-1/2}L^+_y`; `int_0^inf |W(x)W^+(y)|dxdy
= (int|W|)^2 < infinity` because `|L^±_x| <= Cx` and `supp L^± subset [0,e^Xi]`.
Fubini and the changes of variables `y=x+A` (for `I_1`) and `A=x+y` (for `I_3`) give
```
int I_1^h dA = int int_{x<y} W(x) W^+(y) dxdy,
int conj(I_1^h) dA = int int_{y<x} W(x)W^+(y)dxdy   (conjugate + symmetry),
int I_3^h dA = int int_{x,y>=0} W(x)W^+(y)dxdy = |J|^2,    J := int_0^{e^Xi} W(x) dx.
```
The diagonal is null, so the first two sum to `|J|^2`, and `int F_h = |J|^2 - |J|^2 = 0`.
`square`

*Proof of (d).*  If `hhat -> e^{i phi} hhat` then `L^+ -> e^{i phi}L^+`, `L^- -> e^{-i phi}L^-`;
the products `L^-_x L^+_y` are invariant, hence so are `I_1^h, I_3^h, F_h`.  The bilinear
expression `2 int W(x)W(x+A) - int W(x)W(A-x)` uses `L^-` in both slots, so it acquires
`e^{-2 i phi}`.  `square`

*Remark 1.1.*  For real `hhat`, `L^+=L^-=L` is real and `F_h = 2I_1 - I_3` is exactly the
`F` of the tail note.  All numerical values for real profiles in the tail note, in v1 and
in §8 are values of `F_h`.  The q-form is Hermitian, `<K_N (e^{i phi}h), e^{i phi}h> =
<K_N h,h>`; Prop. 1(d) is the pointwise-in-`A` counterpart of this.

---

## 2. Lemma A: the eta-scale identity (with the corrected, uniform Abel bound)

Let `eta(w) = sum_{n>=1}(-1)^{n-1}n^{-w}` (`Re w>0`), and let `c_l` be the
multiplicative coefficients with local factors `c_{2^v}=-1`, `c_{p^v}=+1` for odd `p|N`,
`c_{p^v}=1+1/(p-2)` for odd `p nmid N` (`v>=1`), so that
`sum_l c_l l^{-w} = eta(w)P_N(w)` (`Re w>0`); let `b_m` be the coefficients of `P_N`,
`B(L)=sum_{m<=L}b_m`.

**Lemma A.**  For `hhat in C_c^inf([-Xi,Xi])` (complex), with `F_h` as in §1,

```
<K_N h,h> = - Sfrak(N) sum_{j>=0} 2^{-(j+1)} inner_j,     inner_j = sum_{l>=1} c_l F_h(N l/2^{j+1}).   (A.1)
```

The `j`-series converges absolutely, and with `L_j = floor(2e^Xi 2^{j+1}/N)`,

```
|inner_j| <= C_1 log(e L_j) (sup|F_h| + TV(F_h)),      C_1 = 4,                              (A.2)
```

so `|sum_{j>J} 2^{-(j+1)}inner_j| <= C_1(sup|F_h|+TV(F_h)) 2^{-(J+1)}[(J+3)log 2 + 1 + log(2e^Xi/N)]`
(tail note Theorem 3).

*Proof.*  We re-derive it, filling the Fubini gap of the tail note's proof and fixing the
two incorrect displays of v1.

**Step 1 — Abel regularisation.**  For `eps>0` put
`eta_eps(w) = sum_{n>=1}(-1)^{n-1}n^{-w}e^{-eps n}`, `eta_eps^+(sigma)=sum_{n>=1}e^{-eps n}n^{-sigma}`,
`c_l^{(eps)} = sum_{nm=l}(-1)^{n-1}e^{-eps n}b_m`.
Then `sum_l c_l^{(eps)}l^{-w} = eta_eps(w)P_N(w)`, and for every `sigma>0`
```
sum_l |c_l^{(eps)}| l^{-sigma} <= sum_l l^{-sigma} sum_{nm=l} e^{-eps n} b_m
  = eta_eps^+(sigma) P_N(sigma) < infinity.                                           (A.3)
```
(Here `P_N(sigma)=sum_m b_m m^{-sigma}=prod_{p>2,p nmid N}(1+p^{-sigma}/(p-2))<infinity`
for every `sigma>0`.)  Let `0<rho<1` and let `K^{(eps,rho)}` be the q-form of the kernel
`-Sfrak(N) N^{-w} 2^{w-1}/(1-rho 2^{w-1}) eta_eps(w)P_N(w) K_-(s,conj z)` (note the
`N^{-w}`).  For `sigma in (0,1)` with `rho 2^{sigma-1}<1`, (A.3) gives
```
sum_{j,l} rho^j 2^{-(j+1)} |c_l^{(eps)}| A_{j,l}^{-sigma}
  = N^{-sigma} [sum_j rho^j 2^{(j+1)(sigma-1)}] eta_eps^+(sigma)P_N(sigma) < infinity,
```
so the double series is absolutely summable against the contour; applying Prop. 1(a) to
each scale `A_{j,l}=Nl/2^{j+1}` and Fubini,
```
K^{(eps,rho)} = -Sfrak(N) sum_{j,l} rho^j 2^{-(j+1)} c_l^{(eps)} F_h(A_{j,l}).           (A.4)
```
This is the step that was missing in the tail note (bounding `|int int ...|=|F_h(A_{j,l})|`
is not an integrable majorant for the functions; (A.3) and the geometric convergence are).

**Step 2 — `eps -> 0` at fixed `rho`.**  By Abel's theorem for the convergent Dirichlet
series `sum(-1)^{n-1}n^{-w}`, `eta_eps(w)->eta(w)` for `Re w>0`.  The uniform Euler bound
```
|eta_eps(w)| <= C_sigma(1+|w|),       Re w = sigma in a compact subset of (0,infinity), uniformly in eps>0,
```
holds (partial summation: with `A_N = sum_{n<=N}(-1)^{n-1} in {0,1}` and
`b_n=e^{-eps n}n^{-w}`, `|eta_eps| <= sum_N|b_N-b_{N+1}| <= |w|zeta(1+sigma)+eps sum_N e^{-eps N}N^{-sigma} <= C_sigma(1+|w|)`).
On `Gamma_N^2`: `|K_-(s,conj z)|` is bounded (the Beta bound `|B(a,b)|<=B(Re a,Re b)`
with `Re(1/2-s)>=1/4`, `Re(s+conj z)>=2alpha>0`), `|P_N|` is bounded, `|2^{w-1}/(1-rho2^{w-1})|`
is bounded on `Re w<=1/4`, and `h` is Schwartz on the lines.  Dominated convergence gives
`K^{(eps,rho)} -> K^{(rho)}`, the q-form of the `rho`-regularised kernel.

**Step 3 — `eps -> 0` in the `(j,l)` series (the corrected dominated convergence).**
`inner_j^{(eps)} = sum_l c_l^{(eps)}F_h(A_{j,l})` is a finite sum (`F_h(A)=0` for
`l>L_j`), so `inner_j^{(eps)} -> inner_j`.  For the domination, use Abel summation
**uniformly in `eps`** instead of the false `O(L_j log L_j)` v1 bound:
`S^{(eps)}(L):=sum_{l<=L}c_l^{(eps)} = sum_{m<=L} b_m sum_{n<=L/m}(-1)^{n-1}e^{-eps n}`
satisfies `|S^{(eps)}(L)| <= sum_{m<=L} b_m = B(L) <= C_1 log(eL)` uniformly in `eps`
(the inner alternating sum over `n` lies in `[0,1]`, so its absolute value is at most 1;
`B(L)<=C_1 log(eL)` is the tail note's Theorem 2(a)).  Abel summation then gives, uniformly in `eps`,
```
|inner_j^{(eps)}| <= B(L_j)(sup|F_h|+TV(F_h)) <= C_1 log(eL_j)(sup|F_h|+TV(F_h)).          (A.5)
```
Since `L_j = floor(2e^Xi 2^{j+1}/N)`, `log(eL_j) <= (j+1)log 2 + beta_0` with
`beta_0 = 1 + log(2e^Xi/N)`, and `sum_j rho^j 2^{-(j+1)}(j+1) < infinity` (even at
`rho=1`).  Dominated convergence gives `lim_{eps->0}sum_j rho^j2^{-(j+1)}inner_j^{(eps)}
= sum_j rho^j2^{-(j+1)}inner_j`.  With Step 2,
```
K^{(rho)} = -Sfrak(N) sum_j rho^j 2^{-(j+1)} inner_j.                                   (A.6)
```

**Step 4 — `rho -> 1`.**  `K^{(rho)} -> <K_N h,h>` by dominated convergence for the
regularised kernel (tail note Theorem 1(i); `|1-rho2^{w-1}|>=1-2^{-3/4}` on the contour).
By (A.5) the series `sum_j 2^{-(j+1)}inner_j` converges absolutely, so Abel's theorem
gives the limit `-Sfrak(N)sum_j2^{-(j+1)}inner_j`.  This is (A.1), and (A.2) is (A.5).
`square`

*Remark 2.1.*  The only "external" inputs are: (i) the summatory bound
`B(L)<=C_1 log(eL)` (tail note Theorem 2(a), proved by an explicit Euler-product
estimate); (ii) Abel's theorem for the convergent `eta` series; (iii) standard
Beta/step-identity computations.  Both `F_h` and the regularised kernels are handled
pointwise, so complex `hhat` causes no change relative to the real case.

---

## 3. Lemmas B, C, D: Mellin inversion, contour crossing, residue

Write `Ftilde_h(w) = int_0^inf F_h(A) A^{w-1} dA`.

**Lemma B.**  For every `0<rho<1` and every `c` with `1<c<1+log_2(1/rho)`,

```
K^{(rho)} = -Sfrak(N)(1/2 pi i) int_{(c)} Ftilde_h(w) N^{-w} eta(w)P_N(w) 2^{w-1}/(1-rho 2^{w-1}) dw.   (B.1)
```

*Proof.*  By (A.4), the absolutely convergent `(j,l)` series.  For fixed `j,l` and
`c>1`, Mellin inversion holds: `F_h(A)=(1/2pi i)int_{(c)}Ftilde_h(w)A^{-w}dw` (F_h is
bounded with compact support in `[0,2e^Xi]` and smooth on it; `A^{w-1}` integrable for
`Re w=c>0`).  The interchange is justified by absolute convergence at `c>1`:
`sum_{j,l}rho^j2^{-(j+1)}|c_l|A_{j,l}^{-c}=N^{-c}[sum_jrho^j2^{(j+1)(c-1)}][sum_l|c_l|l^{-c}]<infinity`
(using `|c_l|<=sum_{nm=l}b_m` and `sum_l|c_l|l^{-c}<=zeta(c)P_N(c)<infinity` for `c>1`,
and `rho 2^{c-1}<1`).  Finally `sum_lc_ll^{-w}=eta(w)P_N(w)` for `Re w>1`, and
`sum_j rho^j2^{-(j+1)}2^{(j+1)w}=2^{w-1}/(1-rho2^{w-1})`.  `square`

*Wording (R3).*  `F_h(0)=2int|L^-|^2/x>0`, so `Ftilde_h` is **not** entire: it is
holomorphic on `Re w>0` (where `w int_0^{2e^Xi}F_h(A)A^{w-1}dA = int_0^{2e^Xi}F_h(A)d(A^w)`
converges) and has at most a simple pole at `w=0`; the lines used below are `c>1` and
`0<c_0<1`, so the pole at `0` is never encountered.  On every strip
`{c_1 <= Re w <= c_2}` with `c_1>0`, `Ftilde_h` decays **rapidly** in `|Im w|`:
integration by parts `K` times,
`Ftilde_h(w)=(-1)^K/(w(w+1)...(w+K-1)) int_0^{2e^Xi}F_h^{(K)}(A)A^{w+K-1}dA`,
uses the vanishing of the boundary terms at `A=0` (since `Re w>0`) and at `A=2e^Xi`
(since `F_h` is flat there), and gives `|Ftilde_h(u+iT)| <= C_K(1+|T|)^{-K}`
uniformly for `u` in compact subintervals of `(0,infinity)`.  The correct statement is
`F_h in C_c^inf([0,infinity))` (smooth up to `0`), `supp F_h subset [0,2e^Xi]`, flat at
`2e^Xi`.

**Lemma C.**  For every `0<c_0<1`,

```
<K_N h,h> = Sfrak(N) (1/2 pi i) int_{(c_0)} Ftilde_h(w) N^{-w} zeta(w) P_N(w) dw,          (C.1)
```
and, since `Ftilde_h(1)=int F_h=0`, for every `c_1>1`
```
<K_N h,h> = (1/2 pi i) int_{(c_1)} Ftilde_h(w) N^{-w} S_N(w) dw = sum_{k>=1} Sfrak(kN) F_h(kN).   (C.2)
```

*Proof.*  (i) `eta(w)P_N(w)` is holomorphic on `Re w>0`: `eta` is entire, and
`P_N(w)=sum_m b_mm^{-w}` converges absolutely and locally uniformly for `Re w>0`
because `log P_N(sigma)=O(sum_p p^{-sigma}/(p-2))<infinity` for every `sigma>0`.  The
zeros of `1-rho2^{w-1}` lie at `Re w=1+log_2(1/rho)+2pi k/log2>c`, so no singularity is
met in the strip `c_0<=Re w<=c`; `Ftilde_h` is holomorphic there by R3.  Horizontal
edges at `Im w=±T` vanish: `|Ftilde_h|=O(T^{-K})`, while
`|eta(u+iT)|<=C(1+|T|)^{1/2}` for `u>=c_0>0` (`eta=(1-2^{1-w})zeta`, `|1-2^{1-w}|` bounded,
and the convexity bound `|zeta(u+iT)|<=C(1+|T|)^{1/2}` for `u>=c_0`) and
`|P_N(u+iT)|<=P_N(u)<=C`; the geometric factor is bounded because `rho2^{u-1}<=rho2^{c-1}<1`.
Moving the contour to `c_0` at fixed `rho`, then letting `rho->1` by dominated
convergence (uniform bound `|2^{w-1}/(1-rho2^{w-1})|<=2^{c_0-1}/(1-2^{c_0-1})` on
`Re w=c_0`), and using `-2^{w-1}/(1-2^{w-1})=1/(1-2^{1-w})`, `eta/(1-2^{1-w})=zeta`,
gives (C.1).
(ii) Shift `c_0` to `c_1>1`.  The integrand `Ftilde_hN^{-w}zeta P_N` has, in
`0<Re w<=c_1`, the only singularity of `zeta` at `w=1` (simple pole, residue `1`);
`Ftilde_h` and `P_N` are holomorphic on `Re w>0`.  The residue is
`Ftilde_h(1)N^{-1}P_N(1)=0` by Prop. 1(c), so the shift is free.  At `c_1>1`,
`S_N(w)=sum_kSfrak(kN)k^{-w}` converges absolutely (`|Sfrak(kN)|=O(loglog k)`), and
`sum_k|Sfrak(kN)|int|Ftilde_h(c_1+it)|(kN)^{-c_1}dt<infinity`, so termwise Mellin
inversion is legitimate and gives (C.2).  `square`

**Lemma D (restated for `F_h`).**  `Ftilde_h(1)=int_0^inf F_h(A)dA=0` for every
admissible `h` (real or complex `hhat`).  *Proof:* Prop. 1(c).  `square`

*Remark 3.1.*  Lemma D is the exact analogue of Li--Liu's `Htilde_0(1)=0` (Lemma 7.2):
it removes the zeta pole and permits the shift to `Re w>1`, where the density series
produces the `k`-sum over the scales `kN`.

---

## 4. Theorem 1: the closed form

**Theorem 1.**  Let `Xi>0` and let `h` be given by `hhat in C_c^inf([-Xi,Xi])` (complex).
Then

```
<K_N h,h>_model = sum_{k>=1} Sfrak(kN) F_h(kN).                                         (4.1)
```

*Proof.*  Lemma A gives `<K_Nh,h>=-Sfrak(N)sum_j2^{-(j+1)}inner_j`.  By Lemmas B, C
(with `0<c_0<1` arbitrary, `rho->1` already taken) the same number equals
`(1/2pi i)int_{(c_1)}Ftilde_hN^{-w}S_Ndw` for any `c_1>1`, and that equals the stated
`k`-sum.  `square`

**Corollary 1 (vanishing for `e^Xi<=N/2`).**  If `N>=2e^Xi` then, for every `k>=1`,
`kN>=N>=2e^Xi`, and `supp F_h subset [0,2e^Xi]` (Prop. 1(b), endpoint included), so
`F_h(kN)=0`; by (4.1),

```
e^Xi <= N/2   ==>   <K_N h,h>_model = 0                                              (4.2)
```

for every smooth band-limited `h` (complex `hhat`), and by §5 for every band-limited
`h in H^2(Gamma_N)`.  This proves the statement left open in
`docs/K-BLOCK-STATUS.md`.  (Quantitative version: for `N<2e^Xi`,
`|<K_N h,h>| <= sup|F_h| sum_{k<=2e^Xi/N}|Sfrak(kN)|.`)

---

## 5. Extension to the paper's band-limited `H^2(Gamma_N)` class (R5)

An element `h in H^2(Gamma_N)` whose `t`-frequency support lies in `[-Xi,Xi]` has the
form `h(s)=(1/sqrt(2pi))int_{-Xi}^{Xi}hhat(xi)e^{sxi}dxi` with `hhat in L^2([-Xi,Xi])`
(Plancherel on each of the two lines); its `H^2` norm is comparable to
`||hhat||_{L^2}`.  Smooth compactly supported `hhat` are dense in `L^2([-Xi,Xi])`, hence
in this class.

**Lemma E (Hilbert–Schmidt bound).**  Let `N>=e^8`.  There is `C(N,Xi)<infinity` such that
for every `h in L^2(Gamma_N)`
```
|<K_N h,h>| <= C(N,Xi) ||h||^2_{L^2(Gamma_N)}.
```
Consequently `Q_K[h]=<K_Nh,h>` is a bounded Hermitian form on `L^2(Gamma_N)`, and in
particular on the band-limited subspace.

*Proof.*  On `Gamma_N^2`, with `Re s=sigma in {alpha,beta}`, `Re z=sigma' in {alpha,beta}`
(so `sigma,sigma'<=beta=1/8` because `N>=e^8`):
```
|K_N(s,conj z)| <= C (1+|t|)^{-sigma}(1+|tau|)^{-sigma'} (1+|t-tau|)^{1/8+epsilon}.        (5.1)
```
Indeed `|Sfrak(pi/N)^w|<=Sfrak`; `|P_N(w)|<=P_N(Re w)<=C`; `|X_1(sigma+it)|<=C(1+|t|)^{-sigma}`
(Stirling); and `|zeta(1-w)|<=C(1+|t-tau|)^{(sigma+sigma')/2+epsilon}<=C(1+|t-tau|)^{1/8+epsilon}`
(convexity, since `Re(1-w)=1-sigma-sigma' in [3/4,1]`).  Put
`k(s,z)=K_N(s,conj z)/((1+s)(1+conj z))`, so `|1+s|^{-1}<= (1+|t|)^{-1}`, `|1+conj z|^{-1}<=(1+|tau|)^{-1}`.
By Cauchy–Schwarz,
```
|<K_Nh,h>| = |int int k(s,z) h(z) conj(h(s)) |ds||dz||
          <= ||k||_{L^2(Gamma_N^2)} ||h||^2_{L^2(Gamma_N)}.
```
Finally `||k||_2^2 <= C int int (1+|t|)^{-2sigma-2}(1+|tau|)^{-2sigma'-2}(1+|t-tau|)^{1/4+2epsilon} dt dtau
< infinity`: for fixed `u=t-tau`, `int(1+|tau|)^{-p}(1+|u+tau|)^{-p}dtau <= C(1+|u|)^{-p}`
with `p=2sigma+2>1`, and then `int(1+|u|)^{-2sigma-2+1/4+2epsilon}du<infinity` for
`epsilon` small since the exponent is `<-1`.  `square`

**Lemma F (continuity of the right side).**  For every fixed `A>0`, the map
`hhat -> F_h(A)` is a continuous Hermitian form on `L^2([-Xi,Xi])`; more precisely
`|F_h(A)| <= C(A,Xi,N) ||hhat||^2_{L^2}`.  Consequently, on the band-limited subspace, the
right side of (4.1) is a continuous function of `hhat` (the sum is finite: `F_h(kN)=0`
for `kN>=2e^Xi`).

*Proof.*  From the definition of `L^±`, `|L^±_x| <= sqrt(2pi) x sum_sigma e^{(1+2sigma)Xi}
int_{-Xi}^{Xi}|hhat| d xi <= C_Ξ x ||hhat||_2`.  Hence
`|I_1^h(A)| <= C_Ξ^2 ||hhat||_2^2 int_0^{e^Xi} x^{1/2}(x+A)^{1/2}dx` and
`|I_3^h(A)| <= C_Ξ^2 ||hhat||_2^2 B(3/2,3/2) A^2`, both finite.  `square`

**Corollary (extension).**  Theorem 1 and Corollary 1 hold for every band-limited
`h in H^2(Gamma_N)` (in particular for complex `hhat in L^2([-Xi,Xi])`).  Indeed, choose
smooth `hhat_n -> hhat` in `L^2`; then `h_n -> h` in `L^2(Gamma_N)`, so by Lemma E
`<K_Nh_n,h_n> -> <K_Nh,h>`, while by Lemma F `F_{h_n}(kN)->F_h(kN)` for each of the
finitely many contributing `k`; the identity for `h_n` passes to the limit.

*Remark 5.1.*  The v1 parenthetical "the kernel is bounded on `Gamma_N^2`" is false
(`zeta` grows polynomially in `|Im w|`); the correct statement is the Hilbert–Schmidt
bound of Lemma E, proved above.  If one insists on the literal class "arbitrary
`L^2(Gamma_N)` functions with `t`-frequency support in `[-Xi,Xi]`" without the `H^2`
relation between the two traces, the theorem is stated for the subspace of `H^2` elements
on which Li--Liu's operator `T_N` is defined; the paper's applications use smooth test
functions, for which Theorem 1 is unconditional.

---

## 6. Theorem 2: sharpness (rigorous for all `e^Xi>N/2`)

**Theorem 2.**  For every `N` and every `Xi` with `e^Xi>N/2` there exists a real
non-negative `hhat in C_c^inf([-Xi,Xi])` with `<K_Nh,h> != 0` (case (i); in case (ii) one
uses the real Li--Liu profile `psi`, which is not non-negative).

*Proof.*  Two cases cover all `Xi>` log(N/2).

**Case (i): `N/2<e^Xi<N`.**  Fix `g in C_c^inf([0,1])`, `g>=0`, `int_0^1 g=1`; for
`0<eps<min(Xi, e^Xi-N/2)` put `hhat_eps(xi)=eps^{-1}g((xi+Xi)/eps)`, a non-negative
smooth profile supported in `[-Xi,-Xi+eps]` with `int hhat_eps=1` (real, so
`L^+=L^-=:L_eps` is real).  Claim:
```
L_eps(x) -> c x   for every fixed x in (0,e^Xi),     c := sqrt(2 pi) sum_{sigma} e^{(1+2 sigma)(-Xi)} > 0,
|L_eps(x)| <= C x  for all x>0 and all eps,          L_eps(x)=0 for x>=e^Xi.               (6.1)
```
Indeed, for `x<e^Xi` fixed and `eps<-log x+Xi`, the support of `hhat_eps` lies in
`[-Xi,-log x]`, so `L_eps(x)=sqrt(2pi)x sum_sigma int hhat_eps(xi)e^{(1+2sigma)xi}dxi ->
sqrt(2pi)x sum_sigma e^{(1+2sigma)(-Xi)}=cx`; the bound follows from
`|e^{(1+2sigma)xi}|<=e^{(1+2sigma)(-Xi+eps)}` on the support.
Since `N>e^Xi`, `I_1^h(N)=0` (it needs `L_eps(x+N)` with `x+N>=N>e^Xi`), so
`F_{h_eps}(N)=-I_3^h(N)`.  Also `F_{h_eps}(kN)=0` for `k>=2` since `kN>=2N>2e^Xi`.
By (6.1) and dominated convergence (the integrand is dominated by
`C^2 x^{1/2}(N-x)^{1/2} in L^1([0,N])`),
```
F_{h_eps}(N) = - int_0^N x^{-1/2}(N-x)^{-1/2} L_eps(x)L_eps(N-x) dx
  -> - c^2 int_{N-e^Xi}^{e^Xi} x^{1/2}(N-x)^{1/2} dx < 0,
```
and the limit is strictly negative because `e^Xi>N/2` makes the interval
`(N-e^Xi,e^Xi)` non-empty and the integrand positive on it.  Hence for small `eps`,
`F_{h_eps}(N)!=0`, and by (4.1) `<K_Nh_eps,h_eps> = Sfrak(N)F_{h_eps}(N) != 0`.

**Case (ii): `e^Xi>=2N/3`.**  Take `h=v_N`, Li--Liu's Riesz vector (Prop. 7.4), with
`hhat=psi` real, smooth, compactly supported in `[-log(2N/3),-log(N/3)]`; this is an
admissible band profile because `log(2N/3)<=Xi`.  By Prop. 7.1 (below),
`F_{v_N}(N)=-c_phi` and `F_{v_N}(kN)=0` for `k>=2` (since `kN>=2N>4N/3=2e^{Xi_{v_N}}`);
hence (4.1) gives `<K_N v_N,v_N> = -c_phi Sfrak(N) != 0`.

Since `2N/3<N`, the union `(N/2,N) U [2N/3,infinity) = (N/2,infinity)` covers every
`e^Xi>N/2`.  `square`

*Remark 6.1.*  The two cases are genuinely different mechanisms: case (i) is the
"lower-band-edge concentration" where `F_h(N)` is an `O(1)` negative number, while case
(ii) uses the exact Li--Liu vector with `Theta(Sfrak(N))` value.  Combining Corollary 1
and Theorem 2: for each fixed `N`, the K-block vanishes on the entire band-limited class
if and only if `e^Xi<=N/2`.

*Remark 6.2 (correction of v1 Appendix B).*  For the *symmetric flat-top* profile,
`F(N)` at `e^Xi=2N/3` is only about `-7.2e-3` at `N=3000` (not `Theta(1)`); the
`Theta(1)` band-edge value belongs to `v_N`.  What is true is that the flat-top `F(N)`
grows from `0` at `e^Xi=N/2` (flatness) and reaches `O(1)` only for `e^Xi ~ N` and
beyond (table in §8.2).

---

## 7. The Li--Liu vector `v_N` (exact)

Let `v_N` be Li--Liu's Riesz vector (Prop. 7.4):
```
psi(xi) = V(e^{-xi}/N)/(sqrt(2 pi) w_{H,N}(xi)),   V(u)=Phi(u)-uPhi'(u),  Phi(u)=sqrt(u)phi(u),
w_{H,N}(xi)=e^{2 alpha xi}+e^{2 beta xi},   supp psi = [-log(2N/3),-log(N/3)],
```
`phi in C_c^inf(1/3,2/3)`, `phi(u)=phi(1-u)`, `c_phi=int_0^1 phi^2`.

**Proposition 7.1.**  For this `v_N` one has `L^+ = L^- = Phi(x/N)` on `(N/3,2N/3)` and
`0` outside; consequently `I_1^h(N)=0`, `I_3^h(N)=c_phi`, `F_{v_N}(N)=-c_phi`, and

```
<K_N v_N,v_N>_model = Sfrak(N)F_{v_N}(N) = - c_phi Sfrak(N) != 0.                          (7.1)
```

*Proof.*  For real `psi`, `L_x = sqrt(2pi)x sum_sigma int_{xi=-Xi}^{min(-log x,-log(N/3))} psi e^{(1+2sigma)xi}dxi`
with `Xi=log(2N/3)`.  Since `sum_sigma e^{(1+2sigma)xi}/(e^{2alpha xi}+e^{2beta xi})=e^{xi}` and
`psi=V(e^{-xi}/N)/(sqrt(2pi)w_{H,N})`, we get `L_x = x int_{-Xi}^{min(-log x,-log(N/3))}V(e^{-xi}/N)e^{xi}dxi`.
Substituting `u=e^{-xi}/N` and using `V(u)/u^2 = -d(Phi(u)/u)/du`:
for `x in (N/3,2N/3)`, `L_x = Phi(x/N)`; for `x<N/3`, the integral is
`Phi(1/3)/(1/3)-Phi(2/3)/(2/3)=0`; for `x>=2N/3`, `L_x=0` by support.  Hence
`I_1^h(N)=0` (it needs `L_{x+N}` with `x+N<2N/3`, while `L_x` needs `x>N/3` — empty),
and `I_3^h(N)=int_0^N x^{-1/2}(N-x)^{-1/2}L_xL_{N-x}dx`; substituting `x=Nsin^2 theta`
gives `I_3^h(N)=int_{1/3}^{2/3}Phi(u)Phi(1-u)/sqrt(u(1-u))du=int_{1/3}^{2/3}phi(u)^2du=c_phi`.
The only contributing `k` in (4.1) is `k=1` since `2e^{Xi_{v_N}}=4N/3<2N`.  `square`

This reproduces Li--Liu's Lemma 7.2 / Theorem 7.1 value analytically, independent of their
`u`-support mechanism.

---

## 8. Numerical experiments (updated)

Script: `scripts/kblock_n2_closed_form.py`.  Sections: [A] validation of `F_fft`; [B]
closed form across the threshold; [C] `v_N` analytic; [D] complex-`hhat` sesquilinear check;
[E] lower-band-edge sharpness check; [F] `v_N` eta-scale check; [G] eta-scale comparison
(full run only).  All computations use `numpy` and the repo module
`kblock_tail_rigorous`; runtime `--quick` ≈ 27 s, full ≈ 38 s (MacBook, single run).

### 8.1 Validation of `F_h` (real profiles)

* `F_fft` vs independent Gauss–Legendre evaluation of `I_1,I_3` at `W=1`,
  `A=0.5,1,2,e^W,1.5e^W`: relative differences `8e-11, 1e-10, 5e-13, 1.4e-11, 5.4e-12`.
* `int_0^inf F dA = -6.66e-15` at `W=1` (exact value 0, Prop. 1(c)); `sup|F|=51.723`,
  support `=5.437=2e^W`.
* the delivered `scripts/kblock_tail_rigorous.py` `I3`/`Ffun` are **correct**
  (`theta in [0,pi/2]`; no theta-range bug); the remaining discrepancy is the default
  Gauss--Legendre resolution `nq=96`: at `W=1`, `A=0.5,1,2.5,4` the relative differences
  `Ffun` vs `F_fft` are `2.4e-5, 4.8e-6, 4.7e-5, 2.3e-5` (absolute `4.2e-4, 3.6e-5,
  3.5e-4, 5.8e-6`); with `nq=400` they drop to `8e-11, 5e-9, 2.6e-8, 4e-11`.  This is
  quadrature error, not a code fault, and `Ffun` is not used in the main computations
  (they use `F_fft`).  v1's "bug" claim is withdrawn (§8.7).

### 8.2 Closed form across the threshold (`N=3000`, `Sfrak(N)=3.5208630178`)

Exactly the script's table (`W=log(N/2)` at `W=7.313220`):

| `W` | `e^W` | `2e^W/N` | #k | `K_closed=sum_k Sfrak(kN)F_h(kN)` |
|---|---|---|---|---|
| 1.000 | 2.7 | 0.0018 | 0 | 0 |
| 7.263 | 1426.8 | 0.9512 | 0 | 0 |
| 7.313 | 1500.0 | 1.0000 | 0 | 0 |
| 7.363 | 1576.9 | 1.0513 | 1 | `-7.0840e-08` |
| 7.413 | 1657.8 | 1.1052 | 1 | `-9.4822e-05` |
| 7.500 | 1808.0 | 1.2054 | 1 | `-4.1353e-03` |
| 7.600 | 1998.2 | 1.3321 | 1 | `-2.5474e-02` |
| 7.800 | 2440.6 | 1.6271 | 1 | `-1.6827e-01` |
| 8.000 | 2981.0 | 1.9873 | 1 | `-5.4100e-01` |
| 9.000 | 8103.1 | 5.4021 | 5 | `-2.10074` |

The vanishing region ends exactly at `2e^W/N=1` (`e^W=N/2`); above it the `k=1` term
switches on smoothly (flatness of `F_h` at `2e^Xi`).  The independent Abel-tail
computation at `e^W=1998.2` gives the interval `[-3.716e-2,-1.250e-2]`, which contains the
closed-form value `-2.5474e-2`.

### 8.3 Complex `hhat`: sesquilinear vs bilinear (R1 check)

Flat-top `W=1`, `A=1`, `hhat -> e^{i phi}hhat`:

| `phi` | `F_h(1)` (sesquilinear) | `F_fft(1)` | bilinear v1 expression | `e^{-2i phi}F_fft` |
|---|---|---|---|---|
| 0 | `-7.361134787` | `-7.361134787` | `-7.361135-0.000000 i` | `-7.361135` |
| `pi/4` | `-7.361134787` | `-7.361134787` | `0.000000+7.361135 i` | `+7.361135 i` |
| `pi/2` | `-7.361134787` | `-7.361134787` | `+7.361135+0.000000 i` | `+7.361135` |

The bilinear column equals `e^{-2i phi}F_fft` to machine precision, while the
sesquilinear `F_h` is invariant, as required by the Hermitian q-form: this is the precise
content of repair R1, and it shows that the identity (4.1) is phase-independent.

### 8.4 Lower-band-edge sharpness check (R4 numerics)

`N=3000`, `e^Xi=1800.0` (`0.6N`, between `N/2` and `2N/3`), lower-edge bump of width
`delta`:

| `delta` | `F_h(N)` | `Sfrak(N)F_h(N)` |
|---|---|---|
| 0.10 | `-1.3152e-01` | `-4.6307e-01` |
| 0.05 | `-1.4868e-01` | `-5.2348e-01` |
| 0.02 | `-1.5793e-01` | `-5.5607e-01` |

The proved limit is `-c^2 int_{N-e^Xi}^{e^Xi}x^{1/2}(N-x)^{1/2}dx = -1.6029e-01`; the
values converge to it as `delta->0`, confirming case (i) of Theorem 2.

### 8.5 `v_N`: analytic, eta-scale, and direct four-line values

* `c_phi = int phi^2 = 0.096371034572`; `F_{v_N}(N)=-c_phi` to machine precision;
  `Sfrak(N)F_{v_N}(N) = -0.3393092116 = -c_phi Sfrak(N)` (Li--Liu Lemma 7.2).
* eta-scale Abel sum for `v_N` (analytic `L_x=Phi(x/N)`, correct `c_l`, `J=20`):
  `K^(20) = -0.3393084805`, approaching the closed form (the `j`-tail is `~-7e-7`),
  in agreement with `-0.3393092116`.
* independent direct four-line quadrature (`scripts/kblock_special_tests.py --quick --N 3000`)
  gives the Lean-block value `+0.3393122953` vs `c_phi Sfrak(N)=0.3393092116`
  (relative `9e-6`, imaginary part `1.3e-17`); the full run gives `+0.3393163932`
  (relative `2e-5`).

### 8.6 Eta-scale comparison at large band (full run)

| `W` | `e^W` | `K^(20)` | closed form | reading |
|---|---|---|---|---|
| 7.60 | 1998.2 | `-2.346924e-02` | `-2.547441e-02` | last terms `-5.1e-3,-4.4e-3,-2.7e-3,-1.5e-3`; affine-tail extrapolation `~-2.5e-2` |
| 8.00 | 2981.0 | `-5.392276e-01` | `-5.410011e-01` | last term `-1.3e-3`; extrapolation `~-5.41e-1` |

The raw partial sums at `J=20` are 8% (W=7.6) and 0.3% (W=8.0) below the closed form; the
"agreement to `~0.1`–`2`%" quoted in v1 was after the affine-tail extrapolation, and this
should be said explicitly (repair R6).

### 8.7 Errata to the tail note (documentation only)

* `docs/archive/K-block-tail-rigorous.md`, validation bullet: the value
  `F(2.5)=-5.342810` is a typo.  The true value is `F(2.5)=-7.463112` (verified by both
  `F_fft` and direct quadrature: `I_1(2.5)=0.002288`, `I_3(2.5)=7.467688`).  All other
  values in that bullet are correct.  No result uses this bullet.
* v1's §6.1 claim that the delivered `I3`/`Ffun` are wrong by a factor 2 is
  **withdrawn**: the delivered script integrates `theta` over `[0,pi/2]` (correct) and
  `Ffun` agrees with `F_fft` to quadrature accuracy.  `Ffun` is not used in the main
  computations (they use `F_fft`), so no main number changes.

---

## 9. Honest classification

| Claim | Status |
|---|---|
| Prop. 1 (`F_h` sesquilinear, real, support, flatness, `int F_h=0`, phase invariance) | **proved** |
| Lemma A (eta-scale identity, with uniform Abel bound) | **proved** (Abel regularisation + Abel's theorem; the previous Fubini gap is filled by (A.3)/Step 3) |
| Lemmas B, C, D | **proved** (with the corrected wording: `Ftilde_h` holomorphic on `Re w>0`, rapid decay there; `P_N` holomorphic on `Re w>0`) |
| Theorem 1: closed form for smooth complex `hhat` | **proved** |
| Theorem 1 / Corollary 1 for band-limited `h in H^2(Gamma_N)` | **proved** (Lemmas E, F + density) |
| Corollary 1: `e^Xi<=N/2 ==> <K_Nh,h>=0` | **proved** (endpoint included) |
| Theorem 2: sharpness for every `e^Xi>N/2` | **proved** (case (i) lower-edge concentration; case (ii) exact `v_N`) |
| Prop. 7.1: `v_N` value `-c_phiSfrak(N)` | **proved** analytically; numerically confirmed (eta `2e-6`, four-line `1e-5`) |
| "Kernel bounded on `Gamma_N^2`" (v1) | **false and withdrawn**; replaced by the HS bound (Lemma E) |
| "T1 for complex `hhat`" (v1) | **was false as stated**; now true with the sesquilinear `F_h` |
| `N^2/2` statement of the paper | **false** (`v_N`, §7); the correct threshold is `N/2` |
| `e^Xi<N/2` K-vanishing (previously open) | **resolved: true** |

*Remaining technical remarks.*  (i) The summatory bound `B(L)<=C_1log(eL)` is the one
external analytic input (tail note Theorem 2(a)); it is elementary and proved there.
(ii) Lemma E assumes `N>=e^8` only to have `alpha<=beta=1/8`; for smaller `N` replace
`1/8` by `max(alpha,beta)/...` in (5.1) — the argument is unchanged (the paper's range is
`N>e^{10}`).  (iii) If the paper's test class is read as arbitrary `L^2(Gamma_N)`
functions with band-limited Fourier transform (independent traces), Theorem 1 applies to
the `H^2(Gamma_N)` band-limited class used by Li--Liu; for smooth profiles no such
distinction arises.

---

## 10. Relation to the paper and its erratum (unchanged from v1)

1. **Theorem 3.2 must be restated with threshold `N/2`** (not `N^2/2`, which is false;
   not withdrawn).  The paper's scale mechanism is essentially correct once one adds
   (i) the Abel/eta continuation needed for the density series on `Gamma_N` and
   (ii) the residue cancellation `int F_h=0` (the analogue of `Htilde_0(1)=0`); the
   correct scale count is `kN=2e^Xi`, giving `e^Xi<=N/2`.
2. Abstract sentence "weaker threshold `N^2/2`... both sharp" -> "the same threshold
   `e^Xi<=N/2`, which is sharp".
3. Remark 3.5: the K-block threshold is `e^Xi=N/2`; above it the `k=1` scale `h=N` of the
   single-scale model contributes; `v_N` (`e^Xi=2N/3`) is the band-edge witness with
   `F_{v_N}(N)=-c_phi`.
4. Corollary 3.3's K-input `hKvan` is now a theorem (in the band `e^Xi<N/2`), no longer a
   hypothesis; formalising the proof is a finite analysis task, not a definitional trick.
5. Li--Liu's results are untouched; (4.1) reproduces their Lemma 7.2 exactly.

---

## Appendix A. Reproduction

```
python3 scripts/kblock_n2_closed_form.py --quick   # ~27 s: [A]-[E]
python3 scripts/kblock_n2_closed_form.py           # ~38 s: adds [F],[G]
```

Constants: `Sfrak(3000)=3.5208630178`, `c_phi=0.096371034572`, `alpha=1/log 3000=0.124900586`,
`beta=0.125`, `N/2=1500`.

## Appendix B. The lower-edge limit constant in case (i)

With `hhat_eps` as in the proof of Theorem 2,
`F_{h_eps}(N) -> -c^2 int_{N-e^Xi}^{e^Xi} x^{1/2}(N-x)^{1/2}dx`,
`c=sqrt(2pi) sum_sigma e^{(1+2sigma)(-Xi)}>0`.  For `N=3000`, `e^Xi=1800`: `c=4.2791e-4`,
`c^2=1.8311e-7`, the integral is `8.754e5`, limit `-1.6029e-1` (script: `delta=0.02` gives
`-1.5793e-1`, consistent).  This confirms the analytic limit used in Theorem 2.
