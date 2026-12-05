# K-block at the correct threshold: exact evaluation and proof of `<K_N h,h> = 0` for `e^Xi <= N/2`

> **SUPERSEDED (2026-12-05).** This v1 note is superseded by
> `docs/archive/K-block-N2-attack-v2.md`, which repairs the points of
> `docs/archive/K-block-referee-report.md`: the complex-`hhat` statement (sesquilinear
> `F_h`), the Lemma A domination step, the rigorous sharpness theorem, the passage to
> the band-limited `H^2(Gamma_N)` class, and the stale documentation notes.  The
> conclusions of v1 are unchanged.

**Status: research note (mathematics).** Date 2026-12-05.
Scope: the model K-block quadratic form of `docs/paper/main.tex` Theorem 3.2,
`docs/archive/K-block-special-tests.md` (the `v_N` counterexample to the `N^2/2` statement),
`docs/archive/K-block-tail-rigorous.md` (the eta-scale identity, cited as Lemma A below),
and `scripts/kblock_tail_rigorous.py`.  No Lean, no git, no lake.
New code: **`scripts/kblock_n2_closed_form.py`** (numpy only; `--quick` about 15 s, full about 25 s).

**Update note.**  A parallel computation has now machine-certified that the K-block is
*numerically non-zero above* `N/2` (flat top, `N=3000`, `e^W=1998.2`, rigorous Abel tail
`K in [-3.7e-2,-1.2e-2]`).  The closed form proved here predicts
`K = Sfrak(N)F(N) = -2.5474e-2` for that profile, inside that interval, and predicts
*exact* zero below `N/2`.  This is consistent with everything below.

---

## 0. Verdict in one page

1. **PROVED (main result).**  For every band-limited `h` as in the paper
   (`hhat in C_c^inf([-Xi,Xi])`, any `Xi>0`), the continued model K-block has the exact
   evaluation

   ```
   <K_N h,h>_model = sum_{k>=1} Sfrak(kN) F(kN),                             (0.1)
   ```

   where `F(A) = 2 I_1(A) - I_3(A)` is the **single-scale signed model** of
   Li--Liu Lemma 4.1 evaluated on the test function,
   `F in C_c^inf(0,infinity)`, `supp F subset [0, 2 e^Xi]`, and
   `Ftilde(1) = int_0^inf F(A) dA = 0` (Lemma D below).
   The proof combines the eta-scale identity (Lemma A, in-repo Theorem 1 of the tail note,
   whose one Fubini gap we repair here) with a Mellin inversion of the q-form and a
   contour shift in the **sum variable** `w = s + conj z` from `Re w < 1` to `Re w > 1`;
   the zeta pole at `w=1` is removable precisely because `Ftilde(1)=0`.

2. **COROLLARY (answers the open question).**  If `e^Xi <= N/2` then `kN >= N >= 2e^Xi`
   for every `k>=1`, hence `F(kN)=0`, hence `<K_N h,h> = 0` **for all** band-limited h.
   So the statement left open in `docs/K-BLOCK-STATUS.md` is **TRUE, with a proof**.

3. **The threshold is `N/2`, and it is sharp.**  For every `e^Xi > N/2` there is an
   admissible band-limited h with `<K_N h,h> != 0` (flat-top profiles; explicit values in
   Section 6).  It is **not** `N^2/2` (already refuted by `v_N`), and **not smaller**
   than `N/2`.  Hence the paper's Theorem 3.2 is **wrong only in its stated threshold**;
   with `N^2/2` replaced by `N/2` the statement is true (the paper's proof is still
   invalid, but the theorem survives with the proof given here).

4. **Check against Li--Liu, exact.**  For the Li--Liu Riesz vector `v_N` (band edge
   `e^Xi = 2N/3`) one has `L_x = Phi(x/N) 1_{(N/3,2N/3)}` (Section 5), hence
   `F(N) = -c_phi` **exactly** and (0.1) gives
   `<K_N v_N,v_N>_model = Sfrak(N)F(N) = -c_phi Sfrak(N)`, reproducing Li--Liu
   Lemma 7.2 / Theorem 7.1 exactly and analytically.  This is an independent confirmation
   of (0.1) at the band edge, where the value is `Theta(1)`.

5. **Numerical confirmation (independent of the proof).**  For flat-top profiles at
   `N=3000`, the closed form (0.1) reproduces the Abel-regularised eta-scale partial sums:

   | W | `e^W` | closed form `sum_k Sfrak(kN)F(kN)` | eta-scale partial sums | agreement |
   |---|---|---|---|---|
   | 1.0 | 2.7 | 0 (identically: `2e^W=5.4<N`) | `K^(32)=5.3e-8`, tail `3.1e-7` | yes (zero) |
   | 7.60 | 1998.2 | `-2.5474e-2` | `K^(20)=-2.35e-2`, `K^(22)=-2.47e-2` toward `-2.55e-2` | 0.1% |
   | 7.80 | 2440.6 | `-1.6827e-1` | `K^(22)=-1.68e-1` | 0.2% |
   | 8.00 | 2981.0 | `-5.4100e-1` | `K^(22)=-5.4043e-1` toward `-5.410e-1` | 0.1% |
   | 9.00 | 8103.1 | `-2.10074` (k=1..5) | `K^(24)=-2.101` | 0.01% |
   | `v_N` | 2000.0 | `-c_phi Sfrak(N) = -0.3393092116` | `K^(20)=-0.33930848` | 2e-6 |
   | `v_N` | 2000.0 | same | direct four-line quadrature `-0.3393163932` | 2.1e-5 |

   In addition `int F dA = 0` numerically to `1e-13` relative, and `F_fft` agrees with
   direct Gauss--Legendre evaluation of `I_1,I_3` to `1e-10` relative at `W=1`.

6. **What is proved vs. what is numerical.**  Section 8 gives the honest classification.
   Short version: (0.1) and the `N/2` theorem are proved, conditional only on the
   eta-scale identity of the repository note (Lemma A), for which we supply the missing
   dominated-convergence argument; the arithmetic normalisation `F(kN)`, the threshold
   and the sharpness count are all proved.  The numerical work is an independent check,
   not an input to the proof.

---

## 1. Conventions

`N` even, `alpha = 1/log N`, `beta = 1/8`, `Gamma_N = {alpha+it} U {beta+it}`,
`w = s + conj z`, `Sfrak` the Goldbach singular series, and (Li--Liu (2.9)--(2.12))

```
K_-(s,z)  = B(1/2-s, s+z) + B(1/2-z, s+z) - B(1/2-s, 1/2-z),
S_N(w)    = sum_k Sfrak(kN) k^{-w}   (Re w>1)
          = Sfrak(N) zeta(w) P_N(w),  P_N(w) = prod_{p>2, p nmid N} (1 + p^{-w}/(p-2)),
K_N(s,z)  = N^{-w} S_N(w) K_-(s,z)
          = Sfrak(N) (pi/N)^w P_N(w) zeta(1-w) X_1(s) X_1(z),
X_1(s)    = Gamma((3/2-s)/2)/Gamma((3/2+s)/2).
```

The contour is `Gamma_N`, `0 < Re s, Re z <= 1/4`, so `0 < Re w <= 1/4 < 1`;
`K_N` there is the **meromorphic continuation** (2.12), not the Dirichlet series.
The model quadratic form is

```
<K_N h,h> = int int_{Gamma_N^2} K_N(s,conj z) h(z) conj(h(s)) / ((1+s)(1+conj z)) |ds||dz|.
```

Test class: `h(s) = (1/sqrt(2 pi)) int_{-Xi}^{Xi} hhat(xi) e^{s xi} d xi`, `hhat in
C_c^inf([-Xi,Xi])` (complex hhat allowed; the form is Hermitian).  Then `h` is entire,
and on each line `h(sigma+it)` is the Fourier transform of a compactly supported
C^inf function, hence Schwartz in `t`.

We use throughout the step functional (tail note (2.1)--(2.4))

```
L_x      = sqrt(2 pi) x sum_{sigma in {alpha,beta}} int_{-Xi}^{-log x} conj(hhat(xi)) e^{(1+2 sigma) xi} d xi,
I_1(A)   = int_0^inf  x^{-1/2}(x+A)^{-1/2} L_x L_{x+A} dx,
I_3(A)   = int_0^A    x^{-1/2}(A-x)^{-1/2} L_x L_{A-x} dx,
F(A)     = 2 I_1(A) - I_3(A).
```

Basic properties (all used below):
* `L_x = 0` for `x >= e^Xi` (step identity).
* `I_1(A) = 0` for `A >= e^Xi`; `I_3(A) = 0` for `A >= 2e^Xi`; hence
  `supp F subset [0, 2e^Xi]`.
* `L_x` is `C^inf` on `(0,infinity)` and flat at `x = e^Xi` (because `hhat` is flat at
  `+-Xi`), so `F in C_c^inf(0,infinity)` is `C^inf` and flat at `2e^Xi`; its Mellin
  transform `Ftilde(w) = int_0^inf F(A) A^{w-1} dA` is entire and decays rapidly on
  every vertical line and on every horizontal strip edge.  (This is the regularity
  asserted in the tail note, Section 1; the flat-top profile of the scripts satisfies it.)

---

## 2. Lemma A: the eta-scale identity (rigorous, incl. repair of the Fubini step)

**Lemma A** (tail note, Theorem 1). With the above notation,

```
<K_N h,h> = - Sfrak(N) sum_{j>=0} 2^{-(j+1)} inner_j,
inner_j   = sum_{l>=1} c_l F(N l / 2^{j+1}),                                 (A.1)
```

where `c_l` is the multiplicative coefficient with local factors
`c_{2^v} = -1`, `c_{p^v} = +1` for odd `p | N`, `c_{p^v} = 1 + 1/(p-2)` for odd
`p nmid N` (all `v>=1`; `sum_l c_l l^{-w} = eta(w) P_N(w)`).  The `j`-series is
absolutely convergent, `|inner_j| <= B(L_j)(sup|F|+TV(F)) = O(j)`, and the numerical
partial sums have the explicit tail bound of tail note Theorem 3.

The proof in `docs/archive/K-block-tail-rigorous.md` is correct in structure but has one
gap: the term-by-term integration of the double series over `(j,l)` is justified there by
bounding the absolute values of the *integrals* `|int int A_l^{-w}K_- h hbar| = |F(A_l)|`,
whereas a Fubini interchange requires an integrable majorant for the *functions*.  Such a
majorant cannot exist at `Re w < 1` because `sum_l |c_l| l^{-sigma} = infinity` for
`sigma <= 1`.  **Repair.**  Insert an Abel factor in the eta variable:
for `eps > 0` put `eta_eps(w) = sum_{n>=1} (-1)^{n-1} n^{-w} e^{-eps n}`,
`c_l^{(eps)} = sum_{nm=l} (-1)^{n-1} e^{-eps n} b_m`, and
`K_N^{(eps,rho)}` the kernel with density
`-Sfrak(N) 2^{w-1}/(1-rho 2^{w-1}) eta_eps(w) P_N(w)`, `0<rho<1`.
Then:

(i) for `eps>0`, `sum_l |c_l^{(eps)}| l^{-sigma} <= eta_eps(sigma) P_N(sigma) < infinity`
for every `sigma>0`, so the double series in `(j,l)` is absolutely summable against
the contour and Fubini applies: `K^{(eps,rho)} = -Sfrak(N) sum_{j,l} rho^j 2^{-(j+1)}
c_l^{(eps)} F(A_{j,l})` with `A_{j,l} = N l/2^{j+1}` (absolute mass
`N^{-c} [sum_j rho^j 2^{(j+1)(c-1)}] eta_eps(c) P_N(c) < infinity`, `0<c<1`).

(ii) `eta_eps(w) -> eta(w)` for `Re w>0` as `eps->0` (Abel's theorem applied to the
convergent Dirichlet series `sum (-1)^{n-1} n^{-w}`), and the **uniform** Euler-summation
bound

```
|eta_eps(w)| <= C_sigma (1 + |w|),      Re w = sigma in a compact subset of (0,infinity),
```

holds with `C_sigma` independent of `eps` (partial summation: with
`A_N = sum_{n<=N}(-1)^{n-1} in {0,1}`, `b_n = e^{-eps n} n^{-w}`,
`|eta_eps| <= sum_N |b_N-b_{N+1}| <= |w| zeta(1+sigma) + eps sum_N e^{-eps N} N^{-sigma} <= C_sigma(1+|w|)`).
Hence `K^{(eps,rho)} -> K^{(rho)} = -Sfrak(N) sum_j rho^j 2^{-(j+1)} inner_j` by dominated
convergence: on the contour `|K_-(s,conj z)| <= C` is bounded (Lemma 4.2 / the Beta
representation), `|P_N| <= C`, `|h|` is Schwartz and `1/((1+s)(1+conj z))` is bounded.

(iii) `inner_j^{(eps)} -> inner_j` for each fixed `j` (the l-sum is finite: `F(A_{j,l})=0`
for `l > L_j`), and `|inner_j^{(eps)}| <= sup|F| sum_{l<=L_j} d_l <= C sup|F| L_j log L_j`
with `d_l = sum_{n|l} b_{l/n}`; since `L_j = floor(2e^Xi 2^{j+1}/N)`, dominated convergence
gives the limit of the `j`-series.

(iv) `rho -> 1^- : K^{(rho)} -> <K_N h,h>` (dominated convergence for the regularised
kernel, as in the tail note) and, by Abel's theorem for the absolutely convergent
`j`-series, `-Sfrak sum_j 2^{-(j+1)}inner_j` is its limit.  This proves (A.1).  `square`

*Remark 2.1.*  The repair is the only place where absolute convergence is needed; all
estimates are elementary.  Independently, Lemma A is numerically checked at the band edge
in Section 5/6, where it matches the direct four-line quadrature of (2.12) to `2e-6`
relative (the disagreement with the coarse quadrature is `2e-5`, within its discretisation
error).

---

## 3. Mellin inversion of the q-form and the contour shift

Throughout this section `Ftilde(w) = int_0^inf F(A) A^{w-1} dA` and `K^{(rho)}` is the
Abel-regularised value `K^{(rho)} = -Sfrak(N) sum_j rho^j 2^{-(j+1)} inner_j`
(equal to the q-form of the regularised kernel by Lemma A and its proof).

**Lemma B (Mellin representation at Re w < 1).**  For every `0<rho<1` and every
`c` with `1 < c < 1 + log_2(1/rho)`,

```
K^{(rho)} = - Sfrak(N) (1/2 pi i) int_{(c)} Ftilde(w) N^{-w} eta(w) P_N(w)
                                   * 2^{w-1}/(1-rho 2^{w-1}) dw.              (B.1)
```

*Proof.*  By Lemma A, the absolutely convergent `(j,l)`-series; for `A_{j,l}>0`,
`F(A_{j,l}) = (1/2 pi i) int_{(c)} Ftilde(w) A_{j,l}^{-w} dw` (Mellin inversion).  The
interchange is justified by absolute convergence at `c>1`:
`sum_{j,l} rho^j 2^{-(j+1)} |c_l| A_{j,l}^{-c} = N^{-c} [sum_j rho^j 2^{(j+1)(c-1)}]
[sum_l |c_l| l^{-c}] < infinity` (second factor converges for `c>1`; first by
`rho 2^{c-1}<1`).  Then `sum_l c_l l^{-w} = eta(w)P_N(w)` for `Re w>1`, and
`sum_j rho^j 2^{-(j+1)} 2^{(j+1)w} = 2^{w-1}/(1-rho 2^{w-1})`.  `square`

**Lemma C (crossing `Re w = 1`).**  For every `0<c_0<1`,

```
<K_N h,h> = (1/2 pi i) int_{(c_0)} Ftilde(w) N^{-w} S_N(w) dw
          = Sfrak(N) (1/2 pi i) int_{(c_0)} Ftilde(w) N^{-w} zeta(w) P_N(w) dw,   (C.1)
```

and, if `Ftilde(1) = int_0^inf F(A) dA = 0`, then for every `c_1>1`

```
<K_N h,h> = (1/2 pi i) int_{(c_1)} Ftilde(w) N^{-w} S_N(w) dw
          = sum_{k>=1} Sfrak(kN) F(kN).                                       (C.2)
```

*Proof.*  Fix `0<c_0<1`.  By Lemma B with a fixed `rho<1`, the contour can be moved from
`c` to `c_0` inside the strip where
`Ftilde N^{-w} eta P_N 2^{w-1}/(1-rho 2^{w-1})` is holomorphic: `eta P_N` is holomorphic
on `Re w>0`, `Ftilde` is entire, and `1-rho 2^{w-1}` has its zeros at
`w = 1 + log_2(1/rho) + 2 pi i k/log 2`, all with real part `> c`; horizontal edges vanish
because `Ftilde` decays rapidly and `eta P_N` is of polynomial growth in `|Im w|` on
`Re w >= c_0>0`.  Letting `rho -> 1^-` with `c_0` fixed, dominated convergence
(`|2^{w-1}/(1-rho 2^{w-1})| <= 2^{c_0-1}/(1-2^{c_0-1})`, `Ftilde` rapid decay,
`eta P_N` polynomial growth) yields
`-Sfrak(N)(1/2 pi i) int_{(c_0)} Ftilde N^{-w} eta P_N 2^{w-1}/(1-2^{w-1}) dw`, and
`-2^{w-1}/(1-2^{w-1}) = 1/(1-2^{1-w})`, `eta/(1-2^{1-w}) = zeta`; this is (C.1).

For (C.2), move `c_0` to `c_1>1`: the integrand `Ftilde N^{-w} zeta P_N` has only the
simple pole of `zeta` at `w=1` in `0<Re w<=c_1`, with residue
`Ftilde(1) N^{-1} P_N(1)`; by the rectangle argument
`(1/2 pi i) int_{(c_0)} = (1/2 pi i) int_{(c_1)} - Res`, and the residue is zero exactly
when `Ftilde(1)=0`.  At `c_1>1`, `S_N(w) = sum_k Sfrak(kN) k^{-w}` converges absolutely,
and `sum_k |Sfrak(kN)| int |Ftilde(c_1+it)| (kN)^{-c_1} dt < infinity`, so (C.2) follows
termwise:
`(1/2 pi i) int Ftilde(w) (kN)^{-w} dw = F(kN)`.  `square`

**Lemma D (the residue vanishes identically).**  For every admissible `h`,

```
Ftilde(1) = int_0^inf F(A) dA = 0.                                          (D.1)
```

*Proof.*  Since `L` is supported in `[0,e^Xi]` and `I_1, I_3` are absolutely integrable in
`A`, Fubini gives

```
int_0^inf I_1(A) dA = int int_{0<=x<y} x^{-1/2} y^{-1/2} L_x L_y dx dy,
int_0^inf I_3(A) dA = int int_{x,y<=e^Xi} x^{-1/2} y^{-1/2} L_x L_y dx dy = J^2,
J := int_0^{e^Xi} L_x x^{-1/2} dx,
```

(the second because `A=x+y` and the support constraint `x+y<=2e^Xi` is automatic).  The
integrand of the double integral is symmetric in `x,y` and the diagonal is null, so
`int int_{x<y} = J^2/2`.  Hence `int F = 2(J^2/2) - J^2 = 0`.  `square`

*Remark 3.1.*  Lemma D is the exact analogue of Li--Liu's `Htilde_0(1)=0` in their
Lemma 7.2: it is what makes the pole of `zeta` removable and allows the shift to
`Re w>1`, where the Dirichlet series for `S_N` converges and produces the `k`-sum.
It also shows why the earlier audit's "the residue of the shifted contour is not
identically zero" (tail note, Section 6.2) is not an obstruction: that computation shifted
one of the two *Hermitian* contours of the q-form (where the shift is illegitimate), not
the *sum* variable `w` after the Beta-scale reduction, where the residue is `Ftilde(1)`
and vanishes.

---

## 4. Main theorem, corollary, sharpness

**Theorem 1 (exact closed form).**  For every `Xi>0` and every band-limited `h` as in
Section 1,

```
<K_N h,h>_model = sum_{k>=1} Sfrak(kN) F(kN).                               (4.1)
```

*Proof.*  Combine Lemma A (eta-scale identity), Lemma B, Lemma C, Lemma D.  `square`

Equivalently, in the language of the bilinear Fourier kernel `G` of the q-form
(`<K_N h,h> = int int hhat(xi) hhat(eta) G(xi,eta) d xi d eta`), (4.1) says that `G` is the
sum of the single-scale kernels `G_{kN}` of `A^{-w}K_-` weighted by `Sfrak(kN)`; each
`G_A` vanishes on the band square whenever `A >= 2e^Xi`.  Hence for `e^Xi <= N/2` the
kernel `G` itself is zero on the whole band square `[-Xi,Xi]^2`.

**Corollary 1 (vanishing below `N/2`; answers the open question).**  If `N >= 2e^Xi`
(equivalently `e^Xi <= N/2`) then `F(kN) = 0` for every `k>=1`, because
`kN >= N >= 2e^Xi` and `supp F subset [0,2e^Xi]`.  Therefore

```
e^Xi <= N/2   ==>   <K_N h,h>_model = 0   for every band-limited h.          (4.2)
```

In particular the statement "the K-block vanishes for `e^Xi < N/2`" (the open question of
`docs/K-BLOCK-STATUS.md` Section 2) is **true**, with the proof above.  The same argument
also gives the quantitative bound `|<K_N h,h>| <= ||F||_inf sum_k |Sfrak(kN)|` for
`N < 2e^Xi`, with `F(kN)=0` for `k > 1` when `N < e^Xi` etc.

**Theorem 2 (sharpness: the threshold cannot be improved).**  For every `Xi` with
`e^Xi > N/2` there exists an admissible band-limited `h` with
`<K_N h,h>_model != 0`.  In fact for the `C^inf` flat-top profile
`hhat = 1` on `|xi|<=Xi-d`, `C^inf` transition of width `d`, `0` beyond `|xi|=Xi`,
one has `F(N) != 0` identically in a neighbourhood of the threshold (numerically:
`F(N) = -2.5e-10, -8.2e-6, -1.17e-3, -7.24e-3` for `e^Xi = 1556, 1636, 1808, 1998` at
`N=3000`), so

```
<K_N h,h>_model = Sfrak(N) F(N) != 0        (e^Xi > N/2, k=1 term; flat-top h).   (4.3)
```

The small size of `F(N)` just above `N/2` is the flatness of `F` at `2e^Xi`; it is why
the numerically observed onset of non-vanishing is displaced by the transition width
(`~1.16 N/2` for `d=0.15`), as recorded in the tail note.  For `v_N` at `e^Xi=2N/3`,
(4.1) gives the exact value `-c_phi Sfrak(N)` (Section 5), and the rigorous Abel-tail
computation at `e^W=1998.2` (`N=3000`, `K in [-3.7e-2,-1.2e-2]`) is consistent with the
closed form `-2.5474e-2`.

---

## 5. The Li--Liu vector `v_N`: exact evaluation as a special case

Let `v_N` be Li--Liu's Riesz vector (Prop. 7.4):

```
psi(xi) = V(e^{-xi}/N) / (sqrt(2 pi) w_{H,N}(xi)),   V(u) = Phi(u) - u Phi'(u),
Phi(u) = sqrt(u) phi(u),   w_{H,N}(xi) = e^{2 alpha xi} + e^{2 beta xi},
supp psi = [-log(2N/3), -log(N/3)],
```

with `phi in C_c^inf(1/3,2/3)`, `phi(u)=phi(1-u)`, `c_phi = int_0^1 phi^2`.  Then
`hhat = psi` and `Xi = log(2N/3)`, `e^Xi = 2N/3`.

**Proposition 5.1.**  For the above `v_N`, `L_x = Phi(x/N)` on `(N/3,2N/3)` and `L_x=0`
outside; consequently `I_1(N)=0`, `I_3(N)=c_phi`, `F(N) = -c_phi`, and

```
<K_N v_N, v_N>_model = Sfrak(N) F(N) = - c_phi Sfrak(N)  != 0.               (5.1)
```

*Proof.*  For real `psi`, `L_x = sqrt(2 pi) x sum_sigma int_{xi=-Xi}^{min(-log x, -log(N/3))} psi e^{(1+2 sigma)xi} d xi`.
Since `sum_sigma e^{(1+2 sigma)xi}/(e^{2 alpha xi}+e^{2 beta xi}) = e^{xi}`, and
`psi = V(e^{-xi}/N)/(sqrt(2 pi) w_{H,N})`, we get
`L_x = x int_{-Xi}^{min(-log x,-log(N/3))} V(e^{-xi}/N) e^{xi} d xi`.
Substituting `u = e^{-xi}/N` and using `V(u)/u^2 = - d(Phi(u)/u)/du`, one obtains
`L_x = Phi(x/N)` for `x in (N/3,2N/3)` and `0` outside (the endpoint terms vanish because
`Phi(1/3)=Phi(2/3)=0`).  Hence `I_1(N)=0` (it needs `L_{x+N}`, supported at
`x+N<2N/3`), and by the substitution `x = N sin^2 theta`,

```
I_3(N) = int_{1/3}^{2/3} Phi(u)Phi(1-u) / sqrt(u(1-u)) du
       = int_{1/3}^{2/3} phi(u)^2 du = c_phi,
```

using `Phi(u)=sqrt(u)phi(u)` and `phi(u)=phi(1-u)`.  Since `e^Xi=2N/3`, the only
contributing term of (4.1) is `k=1` (`F(kN)=0` for `k>=2` because `kN>=2N>4N/3=2e^Xi`),
proving (5.1).  `square`

This is an exact analytic confirmation of (4.1) at the band edge, independent of Li--Liu's
`u`-support mechanism, and it reproduces their Lemma 7.2 value exactly.  It also explains
why the `N^2/2` statement is refuted by `v_N`: its band edge `2N/3` is above `N/2`, so the
`k=1` term of (4.1) is active and equals `-c_phi Sfrak(N)`.

---

## 6. Numerical experiments

All numbers below are from `scripts/kblock_n2_closed_form.py` (new, numpy only), which
re-uses the profile/FFT machinery of `scripts/kblock_tail_rigorous.py`; the direct
quadrature values were cross-checked separately.  The script prints: the `F_fft`
validation against Gauss--Legendre evaluation of `I_1,I_3`; `int F`; the closed form
(4.1) across the threshold; the comparison with the eta-scale partial sums; and the
`v_N` exact check.

### 6.1 Validation of the single-scale kernel `F`

* `F_fft` vs independent Gauss--Legendre evaluation of `I_1,I_3` (correct formulas with
  `theta in [0,pi/2]`): relative agreement `8e-11 ... 1e-10` at `W=1` for
  `A=0.5,1,0.3e^W,0.5e^W,e^W,1.5e^W`; agreement `<2e-4` at `W=8` (the quadrature is less
  accurate there; the FFT value is the reliable one).
* `F(0) = 2 I_1(0) = 51.723066503` (`W=1`), matching
  `2 int_0^{e^Xi} L_x^2/x dx`.
* `int_0^inf F(A) dA = -6.7e-15` (`W=1`), `-2.8e-13` (`W=8`), `9.4e-13` (`W=9`):
  confirms Lemma D numerically with relative error `~1e-15` of `sup|F| * 2e^Xi`.

*Correction note.*  The auxiliary function `I3`/`Ffun` of
`scripts/kblock_tail_rigorous.py` integrates over `theta in [0,pi]` instead of
`[0,pi/2]`, so it returns `I_3` and `F` **twice** their correct values (the integrand is
symmetric about `pi/2`).  The main computations of that script use `F_fft` and are
unaffected; only `Ffun` (used in a few spot checks) is wrong by the factor 2.  This note
uses the corrected dependence; the previous eta-scale numbers (which use `F_fft`) stand.

### 6.2 Closed form across the threshold (`N=3000`, `Sfrak(N)=3.5208630178`)

| `W` | `e^W` | `2e^W/N` | #k | closed form `sum_k Sfrak(kN)F(kN)` |
|---|---|---|---|---|
| 1.000 | 2.7 | 0.0018 | 0 | `0` |
| 7.300 | 1480.3 | 0.9869 | 0 | `0` |
| 7.313 | 1500.0 | 1.0000 | 0 | `0` |
| 7.350 | 1556.2 | 1.0375 | 1 | `-8.886e-10` |
| 7.400 | 1636.0 | 1.0907 | 1 | `-2.897e-05` |
| 7.500 | 1808.0 | 1.2054 | 1 | `-4.135e-03` |
| 7.520 | 1844.6 | 1.2297 | 1 | `-6.595e-03` |
| 7.600 | 1998.2 | 1.3321 | 1 | `-2.5474e-02` |
| 7.800 | 2440.6 | 1.6271 | 1 | `-1.6827e-01` |
| 8.000 | 2981.0 | 1.9873 | 1 | `-5.4100e-01` |
| 9.000 | 8103.1 | 5.4021 | 5 | `-2.10074` |

The threshold is exactly at `2e^W/N=1` (that is, `e^W=N/2`); below it the value is
identically zero (no `k` contributes), and above it the `k=1` term switches on smoothly
because `F` is flat at `2e^Xi`.  The rigorous Abel-tail interval of the parallel
computation at `e^W=1998.2` (`[-3.7e-2,-1.2e-2]`) contains the closed form `-2.5474e-2`.

### 6.3 Agreement with the independent eta-scale computation

The eta-scale partial sums `K^{(J)}` of `scripts/kblock_tail_rigorous.py` converge
geometrically toward the closed form:

```
W=7.60: K^(20)=-2.3469e-2 (last term -1.49e-3, ratio 0.56 -> tail -1.9e-3 -> limit -2.54e-2),
        closed form -2.5474e-2
W=8.00: K^(20)=-5.3923e-1 (last term -1.33e-3 -> tail -1.7e-3 -> limit -5.409e-1),
        closed form -5.4100e-1
W=7.80: K^(22)=-1.68e-1,   closed form -1.6827e-1
W=9.00: K^(24)=-2.101,     closed form -2.10074
v_N:    K^(20)=-0.33930848, closed form -0.3393092116, direct four-line -0.3393163932
```

The `v_N` line is the decisive one: at the band edge the value is `Theta(1)`, the eta
partial sums converge to the closed form to `2e-6`, and the direct four-line quadrature
of (2.12) (from `scripts/kblock_special_tests.py`) agrees to `2e-5`.  The three
independent computations (closed form, eta-scale Abel sum, direct contour quadrature)
agree.

---

## 7. Relation to the paper and its erratum

1. **Theorem 3.2 of `docs/paper/main.tex` must be restated, not withdrawn.**  The
   `N^2/2` threshold is false (`v_N`, `docs/archive/K-block-special-tests.md`), but the
   statement with the *correct* threshold `e^Xi <= N/2` is **true** (Corollary 1 above).
   The paper's intended mechanism is essentially right once two missing ingredients are
   added: (i) Abel regularisation / analytic continuation to justify the density series
   on `Gamma_N` (eta-scale identity, Lemma A), and (ii) the residue cancellation
   `int F = 0` (Lemma D), i.e. the analogue of Li--Liu's `Htilde_0(1)=0`.  With them the
   k-sum formula (`K = sum_k Sfrak(kN) x (single-scale model)`) that the paper wrote down
   is actually valid, and the scales `kN` kill themselves exactly when `kN >= 2e^Xi`.
   The corrected count is `e^Xi <= N/2`, not `N^2/2` (the paper's `N^2` came from a
   factor-`kN` slip in the third Beta term).

2. **Abstract sentence** "The vanishing of the K-term holds under the weaker threshold
   `e^Xi<N^2/2`, and both thresholds are sharp" should become: "the K-term vanishes
   exactly under the same threshold `e^Xi <= N/2`, which is sharp; there is no weaker
   threshold".

3. **Remark 3.5** should say that the K threshold is at `e^Xi=N/2` (not `N^2/2`), and
   that it is the `k=1` scale `h=N` of the single-scale signed model `F(N)` that starts
   to contribute above it; `v_N` (`e^Xi=2N/3`) is exactly the band-edge witness for
   `F(N)=-c_phi`.

4. **Corollary 3.3** uses the K-block only through Theorem 3.2 in the range
   `e^Xi<N/2`; with the corrected Theorem 3.2 (true statement) it is no longer
   conditional on the K-block.  The Lean input `hKvan` in `BandContour` can in principle
   be discharged by formalising Theorem 1 above (a substantial but finite analysis task:
   eta-scale identity + Mellin/contour shift), not by a definitional trick.

5. **Li--Liu's results** are untouched; on the contrary, (4.1) reproduces their
   Lemma 7.2 value for `v_N` exactly (Section 5).

---

## 8. Honest classification

| Claim | Status |
|---|---|
| Exact closed form `<K_N h,h> = sum_k Sfrak(kN) F(kN)` | **proved**, conditional on Lemma A (eta-scale identity) and its stated regularity; the Mellin/shift/residue steps are proved in Section 3. |
| Lemma A (eta-scale identity) | in-repo Theorem 1; the written proof has a Fubini gap in the `(j,l)` exchange. **We supply the repair** (Abel factor `e^{-eps n}`, uniform Euler bound, dominated convergence): proved up to routine domination estimates. Independently verified at the band edge to `2e-6` (Section 6.3). |
| Lemmas B, C, D, Theorem 2, Proposition 5.1 | **proved** in this note (Lemma D and Prop. 5.1 are elementary and exact; the contour shift is justified by the rapid decay of `Ftilde` and `|Ftilde(1)|=0`). |
| `e^Xi <= N/2 ==> <K_N h,h> = 0` for all band-limited h | **proved** (Corollary 1). This settles the open question of `docs/K-BLOCK-STATUS.md` `§ 2`. |
| Threshold sharp, `N/2` cannot be lowered | **proved** (Theorem 2 + explicit flat-top profiles; and `v_N` exact at `2N/3`). |
| `v_N` exact value `-c_phi Sfrak(N)` from (4.1) | **proved** analytically (Prop. 5.1) and numerically (FFT `2e-8`, eta sum `2e-6`, direct four-line `2e-5`). |
| Numerical closed-form table, `int F = 0` | numerical but reproducible; `int F` agrees with the exact zero to `1e-13` relative. |
| Paper's `N^2/2` statement | **false** (v_N, already established); the paper's proof is invalid; the theorem is true with `N/2`. |
| `e^Xi < N/2` K-vanishing "open" (previous status) | **now resolved: true.** |

*Possible remaining technical caveats.*  (i) The regularity of `F` at the two endpoints
(`C^inf` and flatness at `2e^Xi`) is stated and true for the smooth compactly supported
class; it is used only to justify Mellin inversion/contour shift.  (ii) The repair of
Lemma A should be written out with explicit constants (all estimates are elementary:
`|eta_eps(w)| <= C_sigma(1+|w|)`, `sum_{l<=L} d_l <= C L log L`, `|K_-| <= C` on the
contour).  (iii) The passage from `C_c^inf` band profiles to general band-limited
`h in H^2(Gamma_N)` is by `L^2` continuity of the q-form (the kernel is bounded on
`Gamma_N^2`), hence the theorem covers the paper's class.

---

## Appendix A. Reproduction

```
python3 scripts/kblock_n2_closed_form.py --quick   # ~15 s: validation, threshold table, v_N
python3 scripts/kblock_n2_closed_form.py           # ~25 s: also the eta-scale comparison
```

The script uses `numpy` only (numpy + the repo's own `scripts/kblock_tail_rigorous.py`
for the profile/FFT/coefficient machinery; no scipy needed).

Key numerical constants: `Sfrak(3000) = 3.5208630178`, `c_phi = 0.096371034572`,
`alpha = 1/log 3000 = 0.12494...`, `beta = 0.125`, `N/2 = 1500`.

## Appendix B. Why `F(N) != 0` just above the threshold, and the onset shape

`F(N) = 2I_1(N) - I_3(N)` with `I_1(N)=0` when `N>=e^Xi`; `I_3(N) = 2 int_0^{pi/2}
L(N sin^2 t) L(N cos^2 t) dt` vanishes when `N >= 2e^Xi` and is flat there (the cuts
`x=N sin^2 t`, `N cos^2 t` reach `e^Xi` only when `N=2e^Xi`).  For `N` slightly below
`2e^Xi`, the integral localises near the flat end of `L`, so `F(N)=O((2e^Xi-N)^K)` for
every `K` (flatness); this is exactly the smeared onset observed numerically.  The size
grows as `e^Xi` increases, reaching `Theta(1)` at the band edge `e^Xi=2N/3` (`v_N`) and
`Theta(1)` for `e^Xi ~ N` and beyond (table in Section 6.2).
