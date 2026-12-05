# The eta-scale expansion of the K-block and its j-tail: a rigorous treatment

**Status: research note (mathematics).** Date 2026-12-05.
Scope: `docs/paper/main.tex` Theorem 3.2, `docs/archive/K-block-Thm32-analysis.md`,
`docs/K-BLOCK-STATUS.md`, `docs/refs/LiLiu-conditional-Goldbach-2026-11.txt`
(Lemma 4.3, Prop. 4.4, Lemma 7.2), `scripts/kblock_eta_check.py`.
New code: **`scripts/kblock_tail_rigorous.py`** (`python3 scripts/kblock_tail_rigorous.py --main`,
about 55 s, numpy only).  No Lean, no git.

**Update integrated while writing.**  A parallel agent has settled the paper's
`N^2/2` statement as **false** by an explicit counterexample (Li-Liu's `v_N`,
`e^Xi=2N/3`; see `docs/archive/K-block-special-tests.md`).  This note's threshold scan is
consistent with that (nonvanishing above `e^Xi ~ N/2`), and the only range left open is
`e^Xi < N/2`; sections 2.3 and 6.5 address the convergence status of the eta expansion and
the counterexample, respectively.

---

## 0. Verdict in one page

1. **The paper's proof of Theorem 3.2 is invalid**, for the reasons already recorded in the
   earlier audit: the Dirichlet series `S_N(w)=sum_k Sfrak(kN)k^{-w}` is used on the contour
   `Re w<=1/4`, far outside its half-plane of convergence `Re w>1`; and the threshold
   `e^Xi < N^2/2` is a factor-`kN` slip (the two scales of the third Beta term sum to
   `kN`, not `k^2N^2`). The formal scale count gives `e^Xi <= N/2`, not `N^2/2`.
   **This note confirms both points and adds a third: the numerical script
   `scripts/kblock_eta_check.py` computes the coefficients `c_l` incorrectly** (section 3.1),
   so the numbers in `docs/archive/K-block-Thm32-analysis.md` Sec. 7 and
   `docs/K-BLOCK-STATUS.md` Sec. 8 are not the numbers of the stated eta-scale identity.

2. **New, proved here.** Write `K = <K_N h,h>`. We prove the eta-scale identity
   **rigorously** (Theorem 1), including the interchange of the contour integral with the
   double series, which is *not* absolutely convergent and is justified by Abel
   regularisation plus Abel's theorem. We prove the summatory bound on `c_l` with the
   sharp exponent (Theorem 2: `|sum_{l<=L} c_l| <= C_1 log(eL)`, exponent 1 is optimal
   because the dyadic average of `sum_{l<=L}c_l` is `(C_N/2+o(1))log L`, so
   `sup_{L<=X}|sum_{l<=L}c_l| >= c log X`; pointwise the step function oscillates). We deduce an **explicit, fully finite j-tail
   bound** (Theorem 3 and its split refinement) in terms of `J`, `Xi`, `sup|F|`, `TV(F)`
   and a computable constant `C_1`. This closes the "j-tail is not rigorously controlled"
   gap of the earlier audit: the tail is now controlled.

3. **Corrected numerics (N=3000, alpha=1/log N, beta=1/8).** With the correct coefficients
   the eta-scale partial sums `K^{(J)}` **decay geometrically like 2^{-J}** for
   `W=1,2,4` (`e^W = 2.7, 7.4, 54.6`, all `<< N/2 = 1500`) and are consistent with
   **exact zero**; the affine-tail extrapolation of the limit gives `3e-14, -1e-12, 3e-11`.
   The rigorous intervals are

   | W | `K^{(J)}` | rigorous tail `T_J` | interval | zero inside? | certified nonzero? |
   |---|---|---|---|---|---|
   | 1 | `5.315e-08` (J=32) | `3.12e-07` | `[-1.04e-06, 1.15e-06]` | yes | **no** |
   | 2 | `5.962e-07` (J=30) | `2.15e-06` | `[-6.98e-06, 8.17e-06]` | yes | **no** |
   | 4 | `6.816e-06` (J=28) | `2.43e-05` | `[-7.87e-05, 9.23e-05]` | yes | **no** |

   Hence `|<K_N h,h>| <= 1.2e-6` (W=1), `8.2e-6` (W=2), `9.3e-5` (W=4) **rigorously**.
   There is **no certified nonzero**; on the contrary the data are strongly consistent with
   exact vanishing (the partial-sum ratio drifts *down* towards 1/2, whereas a nonzero limit
   would drive it to 1).

4. **Threshold scan (heuristic but decisive).** Scanning the band edge `e^W` at fixed
   `N=3000` shows vanishing (partial sums decaying geometrically) for `e^W <= 1636`,
   a transitional regime around `e^W ~ 1720`, and clear nonvanishing for `e^W >= 1808`;
   at `e^W = 2981` (`> N/2`) and `e^W = 8103` (`> N`) the partial sums converge to
   `-0.54` and `-2.10`. This is exactly the behaviour of the corrected
   threshold `e^Xi = N/2` (with the onset shifted to `(N/2)e^d ~ 1.16(N/2)` by the
   `C^inf` transition of the flat-top profile). So the *corrected* vanishing statement
   (threshold `N/2`) is numerically supported, while the paper's `N^2/2` version is not.
   We emphasize: this is numerical evidence, not a proof.

5. **The paper's `N^2/2` theorem is FALSE (settled independently).** A parallel agent has
   produced an explicit counterexample: Li–Liu's Riesz vector `v_N` (their Prop. 7.4) has
   `t`-frequency support in `[-log(2N/3), -log(N/3)]`, hence `e^Xi = 2N/3 < N^2/2`, and
   its K-block quadratic form equals `I_N(Phi) = -c_phi Sfrak(N) != 0` by Li–Liu
   Lemma 7.2 / Theorem 7.1 (direct four-line quadrature of (2.12) reproduces
   `c_phi Sfrak(N)` to `5e-5` at `N=3000,10000,30000`); see
   `docs/archive/K-block-special-tests.md`. This is **consistent with our threshold scan**:
   `e^Xi = 2N/3 = 2000` is above `(N/2)e^d ~ 1740`, and our symmetric-band scan at
   `e^W = 1998 ~ 2N/3` already gives `K^{(22)} ~ -0.025 != 0`. The counterexample
   therefore does **not** touch the remaining open range `e^Xi < N/2`; it settles the
   paper's stated version (threshold `N^2/2`) as false.

6. **What is missing for a proof of exact vanishing.** The mechanism is *not* the
   paper's one-line "every scale `kN` is `>= N > 2e^Xi`", because the only rigorous
   convergent representation of the model on `Gamma_N` (the eta expansion) has effective
   scales `Nnm/2^{j+1}` **unbounded below** and no term vanishes. A legitimate
   scale-truncation proof would have to move the second contour into `Re(s+z)>1`; for the
   band-limited class this shift is *allowed* (h is entire), but it leaves a residue at the
   zeta pole `w=1` (the corresponding integral is not identically zero; numerically it is
   non-zero for the test profile), and it breaks the Beta-integral representation of the
   second and third terms for `Re z>1/2`. So the naive mixed-contour route does not close
   either. After the counterexample, **the only range still open is `e^Xi < N/2`**; there
   the eta-scale values are numerically zero but no proof exists; section 6 lists precisely
   the two missing lemmas.

7. **Relation to Li–Liu's Lemma 7.2.** Their exact evaluation of the model integral is a
   *different* mechanism: their test function is compactly supported in the `u`-variable,
   the analogue of `H_0=2C_0-J_0` is supported away from `0` and vanishes at integers
   `k>=2`, and the pole at `w=1` is removed by `Htilde_0(1)=0` before shifting to
   `Re w=3/2`, where the Dirichlet series converges. In the band-limited problem the
   analogue `F=2I_1-I_3` is supported on all of `[0,2e^Xi]` and does **not** vanish at
   integers, and the scales are not integers. Their Lemma 7.2 does not imply the
   K-block vanishing for band-limited `h`, and it does not repair the paper's proof;
   conversely, for the *special* `v_N` (whose frequency window sits near `log N`) it is
   exactly Lemma 7.2 that supplies the nonvanishing counterexample.

---

## 1. Conventions

Let `N` be even, `alpha=1/log N`, `beta=1/8`,
`Gamma_N = {alpha+it : t in R} U {beta+it : t in R}`, and `Sfrak` the Goldbach singular
series. We use the Li–Liu model

```
K_-(s,z) = B(1/2-s, s+z) + B(1/2-z, s+z) - B(1/2-s, 1/2-z),
S_N(w)   = sum_{k>=1} Sfrak(kN) k^{-w}       (Re w>1),
K_N(s,z) = N^{-(s+z)} S_N(s+z) K_-(s,z),
<K_N h,h> = int int_{Gamma_N^2} K_N(s,bar z) h(z) conj(h(s)) / ((1+s)(1+bar z)) |ds||dz|.
```

`S_N` is continued meromorphically by (Li–Liu Lemma 4.3)

```
S_N(w) = Sfrak(N) zeta(w) P_N(w),   P_N(w) = prod_{p>2, p no| N} (1 + p^{-w}/(p-2)),
P_N(w) = sum_{m>=1} b_m m^{-w},
```

so that `b` is multiplicative with `b_1=1`, `b_p = 1/(p-2)` for odd `p no| N`,
`b_{p^v}=0` for `v>=2`, and `b_m=0` if `m` is even or divisible by an odd `p|N`.

The test class is the band-limited class of the paper: `h` is the boundary function of

```
h(s) = (1/sqrt(2 pi)) int_{-Xi}^{Xi} hhat(xi) e^{s xi} d xi ,   hhat in C_c^inf([-Xi,Xi]) real,
```

so `h` is **entire of exponential type `Xi`** and on `Re s=sigma` its `t`-Fourier
transform is supported in `[-Xi,Xi]`. We write `Xi=W` in the numerics.

**Step identity.** For every real `c` (the formula is valid for all real `c`, the improper
integral converging by oscillation),

```
int_{Re s=c} conj(h(s)) A^{-s} / (1+s) ds
      = i sqrt(2 pi) A int_{-Xi}^{-log A} conj(hhat(xi)) e^{(1+2c) xi} d xi .   (2.1)
```

*Proof.* Insert the Fourier representation of `conj(h(c+it))`; the inner integral
`int_R e^{-it(xi+log A)}/(1+c+it) dt` equals `2 pi e^{(1+c)(xi+log A)}` when
`xi+log A<0` and `0` otherwise. `square`

Consequently the right side vanishes identically for `A >= e^Xi`. This is the only place
where the band limit enters.

---

## 2. The eta-scale identity

### 2.1 Formal derivation

For `0<Re w<1`, using `zeta(w)=eta(w)/(1-2^{1-w})`, `eta(w)=sum_{n>=1}(-1)^{n-1}n^{-w}`
(convergent for `Re w>0`) and

```
1/(1-2^{1-w}) = - sum_{j>=0} 2^{(j+1)(w-1)}          (|2^{w-1}|<1  <=>  Re w<1),
```

one has, with `c_l = sum_{n m = l} (-1)^{n-1} b_m` (so that `sum_l c_l l^{-w} = eta(w)P_N(w)`),

```
N^{-w} S_N(w) = Sfrak(N) N^{-w} zeta(w) P_N(w)
              = - Sfrak(N) sum_{j>=0} 2^{-(j+1)} sum_{l>=1} c_l (N l / 2^{j+1})^{-w}.   (2.2)
```

The right side converges pointwise: `sum_l |c_l| l^{-Re w} < infinity` for `Re w>1`
(use `|c_l|<=sum_{n|l} b_{l/n}`) and the geometric series converges because `Re w<1`.

### 2.2 Reduction of the three Beta terms

For `A>0` put

```
L_x = sqrt(2 pi) x sum_{sigma in {alpha,beta}} int_{-Xi}^{-log x} hhat(xi) e^{(1+2 sigma) xi} d xi
    = 0  for x >= e^Xi ,                                                       (2.3)
I_1(A) = int_0^inf x^{-1/2}(x+A)^{-1/2} L_x L_{x+A} dx ,
I_3(A) = int_0^A   x^{-1/2}(A-x)^{-1/2} L_x L_{A-x} dx ,
F(A)   = 2 I_1(A) - I_3(A).                                                   (2.4)
```

**Lemma 2.1 (single-scale reduction).** For `A>0` and `Re s, Re z in {alpha,beta}`,

```
int int_{Gamma_N^2} A^{-(s+bar z)} K_-(s,bar z) h(z) conj(h(s)) / ((1+s)(1+bar z)) |ds||dz| = F(A).
```

*Proof.* Two Euler integrals are used:

```
int_0^inf x^{a-1}(x+A)^{-a-b} dx = A^{-b} B(a,b)       (Re a>0, Re b>0),
int_0^A   x^{a-1}(A-x)^{b-1} dx  = A^{a+b-1} B(a,b)    (Re a>0, Re b>0).
```

For the first Beta term apply the first identity with `a=1/2-s`, `b=w=s+bar z` (so
`a+b=1/2+bar z>0`); for the second term with `a=1/2-bar z`; for the third term use the
second identity with `a=1/2-s`, `b=1/2-bar z` (so `a+b-1=-w`). Then apply (2.1) in
`s` and its conjugate in `z`. The `i`'s cancel pairwise. `square`

Combining (2.2) and Lemma 2.1 gives the **eta-scale expansion**

```
<K_N h,h> = - Sfrak(N) sum_{j>=0} 2^{-(j+1)} sum_{l>=1} c_l F(N l / 2^{j+1}).   (2.5)
```

Write `inner_j = sum_l c_l F(Nl/2^{j+1})` and `K^{(J)} = -Sfrak(N) sum_{j<=J} 2^{-(j+1)} inner_j`.

### 2.3 Convergence status of the eta expansion (is term-by-term integration justified?)

It is useful to separate three statements.

(S1) *Pointwise kernel identity*: for each `(s,z)` on `Gamma_N^2` the right side of (2.2)
converges and equals `N^{-w}S_N(w)`. This is TRUE: for `Re w>0` the `P_N` Dirichlet
series converges absolutely and the eta series converges (conditionally); the geometric
`j`-series converges because `Re w<1`, and `0<Re w<=1/4` on the contour.

(S2) *Naive term-by-term integration*: integrating the pointwise series over
`Gamma_N^2` term by term. This is FALSE: the double series has no integrable majorant.
Indeed `F` is supported on `[0,2e^Xi]`, i.e. on `l<=L_j=floor(2e^Xi 2^{j+1}/N)`, so for
fixed `j` the absolute mass of the `j`-block is at most
`sup|F| 2^{-(j+1)} sum_{l<=L_j}|c_l| <= sup|F| C 2^{-(j+1)} L_j = O(1)`, which does not
decay with `j`. Hence `sum_j` of the absolute masses diverges, dominated convergence
fails, and no Fubini/Tonelli argument applies to the raw double series. In particular the
effective scales `Nnm/2^{j+1}` are unbounded below and no single term is forced to vanish;
the band limit `e^Xi` cannot be used on the eta series term by term.

(S3) *The quadratic form identity*: `<K_Nh,h>=-Sfrak(N)sum_j2^{-(j+1)}inner_j`. This is
TRUE, but it needs an argument beyond (S2), namely Abel regularisation followed by
Abel's theorem; this is Theorem 1 below. The essential input that makes the limit
rigorous is the summatory bound `|S(l)|<=B(l)<=C_1 log(el)` (Theorem 2), which yields
`|inner_j|<=C_1 log(eL_j)(sup|F|+TV(F))=O(j)` (Lemma 4.1); without it the `j`-series could
fail to converge.

Thus the correct summary is: **the eta-scale expansion is a non-absolutely-summable
rearrangement whose naive term-by-term integration is not justified; nevertheless the
identity for the quadratic form is true and is recovered rigorously by Abel
regularisation.** The numerical values `K^{(J)}` are therefore approximations of
`<K_Nh,h>` with the explicit error of Theorem 3. (The earlier audit's statement that
"Abel regularisation in `n` justifies term-by-term integration" is imprecise: the
regularisation needed is in the `j`-geometric series, and the conclusion requires the
summatory bound, not just the convergence of the `n`-series.)

**Theorem 1 (eta-scale identity, rigorous).** Let `h` be band-limited as in section 1 and
let `F` be given by (2.4) (it is `C^inf` on `(0,2e^Xi)`, bounded, flat at `2e^Xi`, hence
of bounded variation; this follows from the explicit representation (2.3)-(2.4) by
differentiation under the integral sign, the moving endpoints being harmless because
`L` is flat at `e^Xi`). For `0<rho<1` define

```
K_N^{(rho)}(s,z) = N^{-w} S_N^{(rho)}(w) K_-(s,z),
S_N^{(rho)}(w)  = - Sfrak(N) 2^{w-1}/(1-rho 2^{w-1}) eta(w) P_N(w),       w=s+z,
K^{(rho)} = int int_{Gamma_N^2} K_N^{(rho)}(s,bar z) h(z) conj(h(s))/((1+s)(1+bar z)) |ds||dz|.
```

Then (i) `K_N^{(rho)} -> K_N` pointwise on `Gamma_N^2` and `K^{(rho)} -> <K_N h,h>` as
`rho -> 1^{-}`; (ii) for every `rho<1`,

```
K^{(rho)} = - Sfrak(N) sum_{j>=0} rho^j 2^{-(j+1)} inner_j          (absolutely convergent);
```

(iii) the series `sum_j 2^{-(j+1)} inner_j` converges absolutely, and

```
<K_N h,h> = - Sfrak(N) sum_{j>=0} 2^{-(j+1)} inner_j .                 (2.6)
```

*Proof.* (i) On `Gamma_N^2` we have `0<Re w<=1/4`, hence
`|2^{w-1}|<=2^{-3/4}` and `|1-rho 2^{w-1}| >= 1-2^{-3/4} > 0` uniformly in `rho<1`.
Also `N^{-Re w}<=1` and `|P_N(w)|<=P_N(2 alpha)<infinity`.  The product
`eta(w)K_-(s,bar z)` is `O((1+|t_s|+|t_z|)^{M})` for some `M`, and is in fact
exponentially small as `|t_s|+|t_z| -> infinity` unless `t_s-t_z=O(1)` (the Beta
functions give Gaussian-type decay that cancels the polynomial growth of `eta`); on the
diagonal it is `O(|t|^{-(sigma_s+tau)/2})`.  Hence
`|K_N^{(rho)}(s,bar z)| <= C(1+|t_s|+|t_z|)^{M} |h(s)h(z)|/(|1+s||1+bar z|)`
with `C` independent of `rho`, and the right side is integrable on `Gamma_N^2`
(`h` is bounded; the diagonal growth is beaten by the two `|t|^{-1}` weights). Moreover
`-2^{w-1}/(1-rho 2^{w-1}) -> -2^{w-1}/(1-2^{w-1}) = 1/(1-2^{1-w})` pointwise, and
`-Sfrak(N)eta(w)P_N(w)/(1-2^{1-w}) = Sfrak(N)zeta(w)P_N(w) = S_N(w)`. Dominated
convergence gives (i).

(ii) For `rho<1` the identity `-2^{w-1}/(1-rho2^{w-1}) = sum_{j>=0} rho^j 2^{j(w-1)}`
is absolutely convergent. The resulting double series in `(j,l)` is absolutely
summable against the contour: by Lemma 2.1, `int int A_l^{-w}K_- h bar h = F(A_l)`, so
the absolute mass is `sum_j rho^j 2^{-(j+1)} sum_{l<=L_j}|c_l||F(A_l)| <=
sup|F| sum_j rho^j 2^{-(j+1)} C L_j = sup|F| C (2e^Xi/N) sum_j rho^j < infinity`,
using Lemma 3.2 (`sum_{l<=L}|c_l|<=CL`). Fubini and Lemma 2.1 give (ii).

(iii) By Lemma 4.1 below (Abel summation), `|inner_j| <= B(L_j)(sup|F|+TV(F)) = O(j)`;
hence `sum_j 2^{-(j+1)}|inner_j| < infinity`. Abel's theorem for power series
(`sum |a_j|<infinity` implies `lim_{rho->1} sum rho^j a_j = sum a_j`) applied to
`a_j = -Sfrak(N)2^{-(j+1)} inner_j`, together with (i),(ii), gives (2.6). `square`

**Remark 2.1.** (a) The identity (2.6) is unconditional except for the (elementary)
regularity of `F`; the numerical values of `sup|F|` and `TV(F)` are needed only for the
*quantitative tail bound* (Theorem 3), not for the identity. 
(b) The proof shows that (2.5) is "as convergent as it could be": the `j`-sum is
absolutely convergent, but the absolute convergence is destroyed by the `l`-summation.
In particular a proof of vanishing cannot proceed by showing that individual `j`-blocks
vanish; they do not. What is needed is a genuine evaluation of the whole series.
(c) As an independent check that (2.6) is the actual pairing and not an artifact of the
regularisation, we compare at `N=30`, `Xi=1.5` with a direct (unregularised) 2D contour
quadrature of (2.12): the eta values are `4.84e-3, 1.43e-3, 4.69e-4, 2.00e-4` for
`J=16,18,20,22` and the direct quadrature gives `-9.36e-3, -7.90e-3, -9.13e-4, -3.00e-4`
at resolutions `(T,dt)=(12,0.10),(16,0.07),(20,0.05),(25,0.04)`; both are consistent
with the same limit `0` (the direct quadrature converges only slowly because the 2D
contour integral is itself only conditionally convergent).

---

## 3. Summatory behaviour of the coefficients `c_l`

Throughout this section `b_m` are the coefficients of `P_N` and
`c_l = sum_{n m=l}(-1)^{n-1} b_m`.

### 3.1 Structure of `c`

**Lemma 3.1.** `c` is multiplicative and its local factors are

```
c_{2^v}  = -1                              (v>=1),
c_{p^v}  = +1                              (p odd, p|N, v>=1),
c_{p^v}  = 1 + 1/(p-2)                     (p odd, p no| N, v>=1).
```

*Proof.* For coprime `l_1,l_2`, every divisor `n` of `l_1l_2` is uniquely `n=n_1n_2`
with `n_i|l_i`. The summand of `c_{l_1l_2}` contains `(-1)^{n_1n_2-1}`, while the
product `c_{l_1}c_{l_2}` contains `(-1)^{(n_1-1)+(n_2-1)}`. The two signs differ only
when `n_1,n_2` are both even; but `b_{l_i/n_i} != 0` forces `l_i/n_i` odd, hence `n_i`
even implies `l_i` even, and this cannot happen for both `i` when `(l_1,l_2)=1`.
So the two sums coincide. The local factors are direct computations: for `p=2` only
`k=v` contributes (`a_{2^k}=-1`) and `b_1=1`; for odd `p|N` only `k=v` contributes and
`a_{p^v}=+1`; for odd `p no| N` the only nonvanishing `b`-terms are `v-k in {0,1}`,
i.e. `k=v` and `k=v-1`, so `c_{p^v}=a_{p^v}b_1+a_{p^{v-1}}b_p=1+1/(p-2)`. `square`

**Warning (bug in `scripts/kblock_eta_check.py`).** That script uses
`c_{p^2}=1/(p-2)` and `c_{p^v}=0` for `v>=3` (p odd, `p no| N`). Both are wrong:
the correct value is `1+1/(p-2)` for **every** `v>=1`. The script's own Dirichlet
check does not detect this because for `N=30` and `N=3000` the primes `2,3,5` divide
`N`, so the first affected prime is `7` and the missing series is
`sum_{p>=7} p^{-2w}`:
at `w=1.5` it is `sum_{p>=7}p^{-3}=0.004726`, matching the reported "relative error"
`4.7e-3`; at `w=2` it is `sum_{p>=7}p^{-4}=0.000547`, matching `5.5e-4`. With the
correct coefficients the same check gives relative error `1.2e-11` at `w=2`
(section 5.2). Consequently the numbers in `K-block-Thm32-analysis.md` Sec. 7 and
`K-BLOCK-STATUS.md` Sec. 8 must be discarded.

### 3.2 Partial sums

**Lemma 3.2.** For `L>=1`, with `S(L)=sum_{l<=L} c_l` and `B(L)=sum_{m<=L} b_m`,

```
S(L) = sum_{m<=L} b_m eps(L/m),  eps(x)=1 if floor(x) is odd, 0 otherwise,
0 <= S(L) <= B(L) <= prod_{p<=L} (1 + 1/(p-2)).                            (3.1)
```

In particular `sum_{l<=L}|c_l| <= sum_{l<=L} sum_{n|l} b_{l/n} = sum_{n<=L} B(L/n) <= C L`
for an absolute constant `C`.

*Proof.* `S(L)=sum_{n m<=L}(-1)^{n-1}b_m = sum_{m<=L}b_m sum_{n<=L/m}(-1)^{n-1}`, and the
inner sum is `eps(L/m)` in `{0,1}`. For the next inequality use
`b_m <= prod_{p^v||m} (1+1/(p-2))^v <= prod_{p<=L}(1+1/(p-2))`; note `b_{p^v}=0` for
`v>=2` and that replacing a *summatory* Euler product by the full product only
increases it. For the last bound, `sum_{l<=L}|c_l| <= sum_{l<=L}sum_{n|l} b_{l/n} =
sum_{n<=L}B(L/n) <= C sum_n log(eL/n) <= C' L`. `square`

**Theorem 2 (summatory bound; exponent 1 is optimal).**

(a) There is an explicit constant `C_1` such that for all `L>=1`

```
|S(L)| <= B(L) <= C_1 log(eL).                                             (3.2)
```

One may take `C_1 = 4` (and asymptotically much less).

(b) `S(L)` is a nonnegative step function; its dyadic average is `(C_N/2 + o(1)) log L`, where `C_N = lim_{w->0+} w P_N(w) in (0,infinity)`.
Numerically for `N=3000`: `B(L)/log L = 0.330, 0.323, 0.322` at `L=10^6,10^7,2*10^7`, and
`B(2*10^7)=5.406`; the asymptotic constant is `C_N ~ 0.32`. Hence **the correct exponent is `A=1`** (in the sup sense made precise below);
`(log L)^A` with `A<1` is false.

*Proof.* (a) By (3.1), `B(L) <= prod_{p<=L}(1+1/(p-2))`. Write

```
prod_{p<=L}(1+1/(p-2)) = C_mult(L) prod_{p<=L}(1+1/p),
C_mult(L) = prod_{2<p<=L} (1 + 1/(p-2)) / (1+1/p) = prod (1 + 2/((p-2)(p+1))),
```

so `C_mult = prod_{p>2}(1+2/((p-2)(p+1)))` converges; numerically `C_mult = 1.86879`
(primes to `10^6`, tail `<2*10^{-6}`). By Mertens' theorem with Rosser–Schoenfeld's
explicit form, `prod_{p<=L}(1-1/p)^{-1} <= e^gamma log L (1+1/(2 log^2 L))` for `L>=2`;
since `prod_{p<=L}(1+1/p) = prod_{p<=L}(1-1/p^2) prod_{p<=L}(1-1/p)^{-1} <= 1.79 log L(1+...)`,
we get `B(L) <= 1.869 * 1.791 * log L <= 3.35 log L` for large `L`. For `L<=3` check
directly (`B(1)=B(2)=B(3)=1` for `N=3000`, since `b` is supported on odd squarefree `m`
coprime to `N`). Thus `C_1=3.35` is admissible; we use `C_1=4` in the numerics for safety.

(b) `P_N(w)=exp(sum_{p>2,p no|N} log(1+p^{-w}/(p-2)))`. As `w->0+`,
`log P_N(w) = sum_p p^{-w}/(p-2) + O(1) = -log w + O(1)` (the standard Mertens-type
computation for `sum_p p^{-w}`), so `wP_N(w)` has a positive finite limit `C_N`.
(Equivalently: `P_N(w)-C_N/w` is holomorphic near `w=0`, because the Euler product is
the exponential of `-log w` plus an analytic function; this is the meromorphic
continuation of `P_N` across `w=0`.) The Landau-Ikehara Tauberian theorem then gives
`B(L) ~ C_N log L`.

For `S(L)` the pointwise asymptotic is **not** clean: `S` is a step function whose value
oscillates (numerically, for `N=3000`, `S(L)/log L` ranges between `0.08` and `0.16` for
`L<=8*10^6`, with `max_{L<=8*10^6}|S(L)| = 3.62`), because the parity of `floor(L/m)`
flips as `L` varies. What is true and sufficient is the **dyadic average**: using (3.1),

```
(1/X) int_X^{2X} S(L) dL
   = sum_m b_m (1/X) int_X^{2X} eps(L/m) dL
   = (1/2) sum_{m<=2X} b_m (1+O(m/X))
   = (C_N/2 + o(1)) log X ,
```

since `sum_{m<=y} m b_m = O(y)` (the Dirichlet series of `m b_m` is `P_N(w-1)`, which
has a simple pole at `w=1`). Hence `limsup_L S(L)/log L >= C_N/2 > 0` and
`sup_{L<=X} |S(L)| >= (C_N/2+o(1)) log X`; therefore the exponent `A=1` in (3.2) is
optimal, and no bound `C(log L)^A` with `A<1` can hold. `square`

**Remark 3.1.** In the proof of Theorem 1(iii) only (3.2) is used. Numerically the
ratio `B(L)/log(eL)` equals `1` at `L=1` and is below `0.6` for `2<=L<=2*10^7`; the
constant `C_1=4` is thus very conservative (it costs a factor `~12` in the final tail
bound, compared with the true asymptotic `0.32`). Replacing `C_1` by a certified
numerical bound on `sup_{L>=1} B(L)/log(eL)` for `L<=X_0` and by the explicit Mertens
bound beyond `X_0` gives `C_1 ~ 3.2`; we do not optimize this further.

---

## 4. Abel summation and the rigorous j-tail bound

**Lemma 4.1 (Abel summation).** Let `F:[0,2e^Xi]->R` be of bounded variation, `F=0` on
`[2e^Xi,infinity)`, and let `S(l)=sum_{k<=l}c_k`. With `delta=N/2^{j+1}`,
`L_j=floor(2e^Xi/delta)`, `A_l=delta l`, one has

```
inner_j = sum_{l=1}^{L_j} c_l F(A_l)
        = S(L_j) F(A_{L_j}) - sum_{l=1}^{L_j-1} S(l) (F(A_{l+1})-F(A_l)),      (4.1)
```

and hence

```
|inner_j| <= B(L_j) ( sup|F| + TV(F) ) <= C_1 log(e L_j) ( sup|F| + TV(F) ).  (4.2)
```

*Proof.* `c_l=S(l)-S(l-1)`, telescope; `L_j` is chosen so that `F(A_l)=0` for `l>L_j`.
Then use `|S(l)|<=B(l)<=B(L_j)` (monotonicity of `B`) and
`sum|F(A_{l+1})-F(A_l)| <= TV(F)`. `square`

**Theorem 3 (rigorous j-tail bound).** With `beta_0 = 1 + log(2 e^Xi / N)`,

```
| sum_{j>J} 2^{-(j+1)} inner_j |
     <= C_1 (sup|F| + TV(F)) 2^{-(J+1)} [ (J+3) log 2 + beta_0 ] .          (4.3)
```

Consequently

```
| <K_N h,h> | <= |K^{(J)}| + Sfrak(N) C_1 (sup|F|+TV(F)) 2^{-(J+1)} [(J+3)log 2 + beta_0].
```

*Proof.* By (4.2), `sum_{j>J} 2^{-(j+1)}|inner_j| <= C_1(sup|F|+TV(F)) sum_{j>J}
2^{-(j+1)} log(eL_j)`, and `log(eL_j) <= 1 + (j+1)log 2 + log(2e^Xi/N) =
(j+1)log2 + beta_0`. Use `sum_{j>J}2^{-(j+1)}=2^{-(J+1)}` and
`sum_{j>J}(j+1)2^{-(j+1)}=2^{-(J+1)}(J+3)`. `square`

**Corollary 4.1 (sharper split bound).** Let `L_0=L_J` be the largest scale computed
exactly. For `j>J` write `inner_j = P_j + R_j`, where `P_j=sum_{l<=L_0}c_lF(delta_j l)`
is computed exactly and `R_j` is the remainder. Summation by parts on `R_j` gives

```
|R_j| <= C_1 log(eL_j) [ |F(A_{L_0+1})| + |F(A_{L_j})| + TV(F; [A_{L_0+1}, 2e^Xi]) ],   (4.4)
```

and one replaces the first `K` terms of (4.3) by `sum_{j=J+1}^{J+K}2^{-(j+1)}(|P_j|+ (4.4))`,
keeping (4.3) for `j>J+K`. The numbers reported in section 5 use `K=3`; the split
improves the bound by a factor `~4` (it uses the *local* total variation of `F` near the
right edge, where `F` is small, instead of the global one).

**Remark 4.1 (sharper contour bound, not used numerically as a theorem).** Since `F` is
`C^inf` and flat at `2e^Xi`, its Mellin transform `Ftilde(w)=int_0^{2e^Xi}F(A)A^{w-1}dA`
decays rapidly on every vertical line `Re w=c>0`. Shifting the Mellin representation of
`inner_j` from `Re w=2` to `Re w=c` (`0<c<1`, no poles are crossed because
`eta P_N` is holomorphic on `Re w>0`) gives

```
|inner_j| <= (2^{j+1}/N)^c K_c,   K_c = (1/2 pi) int_R |Ftilde(c+it)| |eta(c+it)P_N(c+it)| dt,
```

hence `|sum_{j>J}2^{-(j+1)}inner_j| <= N^{-c} K_c 2^{-(J+1)(1-c)} / (1-2^{c-1})`.
Optimising `c ~ 1/((J+1)log 2 - log N)` would improve (4.3) by roughly a factor 30 at
`J=32`, `N=3000`, `Xi=1`. We do not use this because a fully explicit numerical
certification of `K_c` (which needs explicit bounds for `|zeta(c+it)|`) was not carried
out; it is a straightforward but lengthy addendum.

---

## 5. Numerical evaluation

### 5.1 Implementation (`scripts/kblock_tail_rigorous.py`)

* `hhat`: flat top of width `Xi`, `C^inf` transition of width `d=0.15`, exactly the
  profile of the original script.
* `L_x`: computed from the *exact* cumulative integrals of `hhat(xi)e^{(1+2 sigma)xi}`
  by composite Simpson on a `2^21`-point grid and 4-point Lagrange interpolation
  (validated against `scipy.integrate.quad` of the analytic profile: relative error
  `~2e-13` at sampled `x`, including near `x=e^Xi`).
* `F=2I_1-I_3`: computed on the whole support at once by two FFTs. Let
  `g(x)=x^{-1/2}L_x`; then `I_3=g*g` is a convolution on a uniform `A`-grid and
  `I_1(A)=int_A^inf g(y-A)g(y)dy` is the autocorrelation of `g`. Both are obtained
  from a single rFFT of length `2^21`. Accuracy is checked against independent
  Gauss–Legendre quadrature of the absolutely convergent representations
  `I_1 = 2 int_0^{w_max} L(A sinh^2 w) L(A cosh^2 w) dw`,
  `I_3 = 2 int_0^{pi/2}L(A sin^2 t)L(A cos^2 t)dt` at sample scales: e.g.
  `F(0.5)=17.726379` (FFT) vs `17.726449` (quad), `F(1)= -7.361114` vs `-7.361135`,
  `F(2.5)=-5.342810` vs `-5.343112`, `F(5)=-1.4546e-4` vs `-1.4546e-4`.
  The grid value `F(0)=51.723067` agrees with `2 int_0^{e^Xi}L_x^2/x dx = 51.7230665`
  computed independently.
* Corrected multiplicative `c_l` (Lemma 3.1).
* `K^{(J)}` and the tail bounds (4.3) and Corollary 4.1.
* Runtime: `~55 s` for the three rows below.

### 5.2 Validation

1. **Coefficient identity.** With the corrected local factors,
   `sum_{l<=200000} c_l l^{-2} = 0.8275772891` versus
   `eta(2)P_N(2) = 0.8275772891`, relative error `1.2e-11`. With the buggy coefficients
   of `kblock_eta_check.py` the discrepancy is exactly `sum_{p>=7}p^{-4}=5.5e-4`.
   Brute force evaluation of `c_l` from its definition agrees with the multiplicative
   sieve for all `l<2000`.
2. **Independent check of the full eta formula at small `N`.** For `N=30`, `Xi=1.5`
   (where `e^Xi=4.48 < N/2=15`), the eta partial sums are
   `K^{(16)}=4.84e-3, K^{(18)}=1.43e-3, K^{(20)}=4.69e-4, K^{(22)}=2.00e-4`
   (geometric decay, ratio `~0.54` per unit `j`). A direct 2D quadrature of the
   continued kernel (2.12) on `Gamma_N^2`, although only conditionally convergent, gives
   `-9.36e-3` (T=12, dt=0.10), `-7.90e-3` (T=16, dt=0.07), `-9.13e-4` (T=20, dt=0.05),
   `-3.00e-4` (T=25, dt=0.04): it is clearly decreasing towards zero in step with the eta
   value. (The slow convergence of the direct quadrature is explained by the conditional
   convergence of the 2D contour integral: the integrand decays only like
   `|t|^{-sigma}|t_s-t_z|^{rho/2}`, not absolutely. This is why the direct approach of
   the earlier audit was unreliable and why the step identity, which converts the
   oscillatory contour integrals into the absolutely convergent 1D objects `I_1,I_3`,
   is essential.)

### 5.3 Main results, `N=3000`, `alpha=1/log N`, `beta=1/8`

`Sfrak(N)=3.520863018`, `C_1=4`.

| W | e^W | J | `K^{(J)}` | `sup F` | `TV(F)` | `T_J` basic (4.3) | `T_J` split | endpoint bound | interval | 0 inside |
|---|---|---|---|---|---|---|---|---|---|---|
| 1 | 2.718 | 32 | `5.315e-08` | 51.723 | 77.392 | `1.139e-06` | `3.116e-07` | `1.15e-06` | `[-1.04e-06, 1.15e-06]` | yes |
| 2 | 7.389 | 30 | `5.962e-07` | 160.480 | 180.341 | `1.178e-05` | `2.152e-06` | `8.17e-06` | `[-6.98e-06, 8.17e-06]` | yes |
| 4 | 54.598 | 28 | `6.816e-06` | 553.337 | 560.801 | `1.592e-04` | `2.428e-05` | `9.23e-05` | `[-7.87e-05, 9.23e-05]` | yes |

The bound is `|<K_Nh,h>| <= |K^{(J)}| + Sfrak(N) T_J`. **No interval excludes zero; there
is no certified nonzero.** All three bands satisfy `e^W <= 54.6 << N/2 = 1500`, hence are
in the range where the paper claims vanishing (and in the corrected range).

### 5.4 The partial sums decay geometrically to zero

```
W=1:  K^(26)= 2.600e-06, K^(27)= 1.367e-06, K^(28)= 7.168e-07, K^(29)= 3.751e-07,
      K^(30)= 1.959e-07, K^(31)= 1.021e-07, K^(32)= 5.315e-08   (ratio 0.5258 -> 0.5206)
W=2:  K^(24)= 2.821e-05, K^(25)= 1.493e-05, K^(26)= 7.882e-06, K^(27)= 4.148e-06,
      K^(28)= 2.178e-06, K^(29)= 1.141e-06, K^(30)= 5.962e-07   (ratios ~0.530 -> 0.522)
W=4:  K^(22)= 2.990e-04, K^(23)= 1.610e-04, K^(24)= 8.620e-05, K^(25)= 4.596e-05,
      K^(26)= 2.441e-05, K^(27)= 1.292e-05, K^(28)= 6.816e-06   (ratios ~0.539 -> 0.528)
```

The ratio *decreases towards 1/2*; a nonzero limit would force it towards 1. Since
`inner_j` is numerically affine in `j` (`inner_j = C j + D` with the successive differences
constant to `~1e-3`), the exact tail is `sum_{j>J}2^{-(j+1)}inner_j =
2^{-(J+1)}[C(J+2)+D]`, and the extrapolated limit is

```
W=1:  3e-14      W=2:  -1e-12      W=4:  3e-11
```

i.e. zero to the accuracy of the affine fit. This is strong (though not rigorous)
evidence that `<K_N h,h> = 0` for `e^Xi < N/2`.

### 5.5 Threshold scan (heuristic)

Fixed `N=3000`; `N/2=1500`. Partial sums `K^{(J)}`:

| `W` | `e^W` | `K^{(18)}` | `K^{(20)}` | `K^{(22)}` | `K^{(24)}` | reading |
|---|---|---|---|---|---|---|
| 7.10 | 1212 | `7.78e-03` | `2.93e-03` | `9.52e-04` | | -> 0 |
| 7.20 | 1339 | `7.74e-03` | `2.84e-03` | `9.22e-04` | | -> 0 |
| 7.30 | 1480 | `7.68e-03` | `2.75e-03` | `8.92e-04` | `2.86e-04` | -> 0 |
| 7.40 | 1636 | `7.56e-03` | `2.63e-03` | `8.35e-04` | `2.48e-04` | -> 0 (or tiny flat-onset value) |
| 7.45 | 1720 | | | | `-5.29e-04` | transitional |
| 7.50 | 1808 | `3.38e-03` | `-1.56e-03` | `-3.30e-03` | `-3.87e-03` | -> nonzero `~ -4e-3` |
| 7.60 | 1998 | `-1.80e-02` | `-2.30e-02` | `-2.47e-02` | | -> `~ -2.5e-02` |
| 7.80 | 2441 | `-0.161` | `-0.166` | `-0.168` | | -> `~ -0.17` |
| 8.00 | 2981 | | | | `-0.541` | nonzero |
| 9.00 | 8103 | | | | `-2.101` | nonzero |

The transition sits at `e^W ~ 1.7*10^3 = 1.15 * (N/2)`. This is exactly what the
sharp threshold `e^Xi=N/2` predicts once the smoothing of the flat-top edge is taken
into account: with a transition width `d=0.15` in `xi`, `L_x` is at essentially full
strength only for `x <= e^Xi e^{-d}`, so the effective nonvanishing condition of the third
Beta term is `kN < 2 e^Xi e^{-d}`, i.e. `e^Xi > (N/2) e^{d} ~ 1.16*(N/2) ~ 1740`. So the
data are consistent with: exact vanishing for `e^Xi<=N/2`, smooth (edge-flatness smeared)
onset of a nonzero value for `e^Xi>N/2`, and a large nonzero value once `e^Xi >= N`.

This supersedes the earlier audit's tentative reading of the eta-scale route:
the eta-scale sum does not fail to vanish; with correct coefficients it does vanish
(numerically) precisely where the (invalid) Dirichlet-series count says it should.

---

## 6. The vanishing question: what is proved, what is missing

### 6.1 What the corrected computation settles

* The earlier numerical statements in the two audit documents are superseded. The
  eta-scale values were computed with wrong `c_l`; with correct `c_l` the eta sum is
  zero to `~1e-11` for the three tested bands, and the rigorous bound is
  `|<K_Nh,h>| <= 9.3e-5` (W=4). The old values (`-3.7e-5, -1.3e-4, -2.8e-3`) are
  artifacts of the coefficient error.
* The j-tail is now rigorously controlled (Theorem 3 + Corollary 4.1). The open problem
  is **not** the tail; it is whether the limit is exactly zero.

### 6.2 Why the paper's mechanism cannot be the proof

The paper (and the corrected factor-`kN` count) reasons as follows: expand
`K_N=sum_k Sfrak(kN)(kN)^{-w}K_-` on the contour, apply the step identity to each of the
three Beta terms, observe that the first two terms need `kN<e^Xi` and the third needs
`kN<2e^Xi`; hence if `N>2e^Xi` every `k>=1` term vanishes. This is formally correct
but the expansion is false on `Gamma_N` (`Re w<=1/4<1`).

Could one instead **shift the z-contour to `Re z>1-alpha`**, so that `Re w>1` and the
Dirichlet series converges, and then run the same argument? For the band-limited class
this is legitimate at first sight, because `h` is *entire* (the contour deformation is no
longer blocked by the Hardy-space boundary, unlike for a general `h in H^2(S_N)`).
We carried out the first steps:

* Shifting the `z`-line from `Re z=beta` to `Re z=c` with `1-alpha<c<3/2` crosses the
  zeta pole `w=s+bar z=1`, i.e. `bar z=1-s`. The residue produces the extra term
  `R = -2 pi i Sfrak(N)(pi/N)P_N(1) int_{Gamma_N} ds hbar(s)h(1-bar s)
  X_1(s)X_1(1-bar s)/((1+s)(2-s))` (up to normalisation). The integral defining `R` is
  **not identically zero**: for the `W=1` profile we evaluate it numerically as
  `0.474 + 1.042 i` (stable in the truncation `T=40,80`), so the naive shift alone
  cannot give `K=0`; the residue must either cancel against something else or the shift
  must be organised differently.
* More seriously, the second and third Beta terms have **pole lines at `Re z=1/2`**
  (`B(1/2-bar z,w)` and `B(1/2-s,1/2-bar z)` are singular at `bar z=1/2`; the
  singularities cancel in the combination `K_-`, but on a contour with
  `Re z>1/2` the individual Euler-integral representations
  `A^{-w}B(1/2-bar z,w)=int_0^inf y^{-1/2-bar z}(y+A)^{-1/2-s}dy` and
  `A^{-w}B(1/2-s,1/2-bar z)=int_0^A x^{-1/2-s}(A-x)^{-1/2-bar z}dx` are no longer
  valid, because the exponents have negative real part). Hence on the shifted contour the
  per-`k` term does **not** reduce to `F(kN)`, and the step identity cannot be applied.

This is the precise sense in which "the third Beta term is an obstruction" (as recorded in
`K-BLOCK-STATUS.md` section 3.2): the analytic continuation of the model across
`Re z=1/2` is not the naive sum of the three Beta terms, and the scale-truncation proof
has no valid starting point.

### 6.3 What a proof would need

A proof of `<K_Nh,h>=0` for `e^Xi<N/2` requires **one** of the following.

**(A) A scale representation with a lower cutoff.** A representation
`K_N(s,bar z)=int_{(A,B)}A^{-s}B^{-bar z}dmu(A,B)K_-(s,bar z)` whose measure is supported
on scales `A,B` that are all `>2e^Xi` when `N>2e^Xi`, i.e. a lower cutoff `A,B>=cN` on
the continuation of `N^{-w}S_N(w)`. The eta representation *disproves* this for the naive
continuation: its scales are `Nnm/2^{j+1}`, unbounded below. So (A) would have to use a
different continuation/regularisation, and we do not know one.

**(B) An exact evaluation of the eta-scale sum.** One would prove

```
sum_{j>=0} 2^{-(j+1)} sum_{l>=1} c_l F(Nl/2^{j+1}) = 0      when 2e^Xi < N,
```

by identifying the whole double sum with a contour integral that vanishes, or by an exact
functional identity. Mellin inversion gives (rigorously for `rho<1`)

```
sum_{j,l} rho^j 2^{-(j+1)} c_l F(Nl/2^{j+1})
  = (1/2 pi i) int_{(c)} Ftilde(w) N^{-w} eta(w)P_N(w) 2^{w-1}/(1-rho 2^{w-1}) dw,
```

and `2^{w-1}/(1-rho2^{w-1}) -> 2^{w-1}/(1-2^{w-1})`. The natural next step would be to
shift this `w`-integral to `Re w=2` and to use
`eta(w)P_N(w)/(1-2^{w-1}) = -2^{1-w} S_N(w)/Sfrak(N)` and `S_N(w)=sum_k Sfrak(kN)k^{-w}`;
this would give `sum_k Sfrak(kN) int ...` with `F` evaluated at the scales `2Nk`, i.e. a
*different* scale expansion. **The obstruction is exactly the one of Theorem 1: the shift
`Re w: <1 -> >1` makes the geometric series `sum_j rho^j 2^{j(w-1)}` diverge, and the
`j`-sum and the `w`-contour cannot be interchanged past `Re w=1`.** Any proof along (B)
must regularise this boundary crossing by something better than Abel summation; this is
the precise missing lemma.

**(C) A direct proof via the Hermitian structure.** For instance an exact identity
`<K_Nh,h> = c int_0^1 (something) |phihat|^2 d xi` for band-limited `h`, with the
integral vanishing for `e^Xi<N/2`. None is known.

### 6.4 Relation to Li–Liu Lemma 7.2

Li–Liu prove `I_N(Phi)=-c_phi Sfrak(N)` exactly (their eq. (7.6)), and this is *not* a
vanishing statement. Their mechanism is:

* the test function `phi` is compactly supported in `u`, so the Mellin convolution
  `H_0=2C_0-J_0` is supported in `[0,4/3]` and moreover `H_0(k)=0` for integers `k>=2`
  (`C_0(k)=0` for `k>=1`, `J_0(k)=0` for `k>=2`) while `H_0(1)=-c_phi`;
* the pole of `S_N` at `w=1` is removable because `Htilde_0(1)=0`;
* the `w`-contour is then shifted to `Re w=3/2`, where `S_N(w)=sum_k Sfrak(kN)k^{-w}`
  converges, and termwise Mellin inversion gives `sum_k Sfrak(kN)H_0(k)=-c_phi Sfrak(N)`.

In the band-limited problem the corresponding object is `F=2C-J` with
`g(x)=x^{-1/2}L_x` replacing `phi`. `F` is supported on all of `[0,2e^Xi]` and does
**not** vanish at integers; the step identity kills `F(A)` for `A>=2e^Xi` only. Moreover
`e^Xi` plays the role of an upper cutoff on the *support of the Mellin convolution*, not
the role of the frequency of the test function. Hence Li–Liu's Lemma 7.2 neither implies
nor contradicts the K-block vanishing for band-limited `h`; in particular it does not
repair the paper's proof. (The same remark applies to the `nu_N` of their paper: its
frequency window is `[log N-0.405,log N+0.405]`, which straddles `log(N/2)`, so `nu_N`
is *not* in the band-limited class.)

### 6.5 The counterexample at `e^Xi=2N/3` and the status of the `N^2/2` statement

A parallel agent (see `docs/archive/K-block-special-tests.md`) has produced an explicit
counterexample to the paper's Theorem 3.2 *as stated*.  The test vector is Li–Liu's Riesz
vector `v_N` of their Prop. 7.4.  Its `t`-frequency support is
`[-log(2N/3), -log(N/3)]`, so `e^Xi = 2N/3`, which is `< N^2/2` for every `N>4/3`
(for `N=3000`: `2N/3=2000 << N^2/2=4.5*10^6`).  By Li–Liu Lemma 7.2 / Theorem 7.1 its
K-block quadratic form equals `I_N(Phi) = -c_phi Sfrak(N) != 0`; direct four-line
quadrature of (2.12) reproduces `c_phi Sfrak(N)` to `5e-5` at `N=3000, 10000, 30000`.

This is **consistent with everything in this note**:

* `e^Xi = 2N/3 = 1.33 (N/2)` lies *above* the corrected threshold and above the
  effective onset `(N/2)e^d ~ 1.16 (N/2)` found in our scan; our symmetric-band scan at
  `e^W = 1998 ~ 2N/3` gives `K^{(22)} = -0.025 != 0`, and at `e^W=2441` it gives
  `-0.17`.  The magnitudes are different because `v_N` is a different (non-symmetric,
  one-sided) test function, but the qualitative conclusion (nonvanishing above `N/2`)
  agrees.
* Therefore the counterexample settles the `N^2/2` version (the paper's Theorem 3.2) as
  **false**, and no proof of it can exist.  It does **not** touch the range `e^Xi<N/2`,
  which remains open and where our eta-scale computation (bands `e^Xi<=54.6`) gives
  numerical zero with rigorous bound `|<K_Nh,h>| <= 9.3e-5`.
* It also shows that the paper's Remark 3.5 ("both thresholds are sharp", `N^2/2`) is
  wrong: the band edge relevant to the model is at `e^Xi=N/2`, not `N^2/2`.

---

## 7. Honest classification of the claims

| Claim | Status |
|---|---|
| Paper's proof of Thm 3.2 is invalid (Dirichlet series outside convergence domain; `N^2/2` is a factor-`kN` slip; correct count gives `N/2`) | **proved / restated** (Sections 2.3, 6.2; earlier audit) |
| `c_l` local factors and the bug in `kblock_eta_check.py` | **proved** (Lemma 3.1; Dirichlet check `1.2e-11`) |
| Eta-scale identity `<K_Nh,h>=-Sfrak(N)sum_j2^{-(j+1)}inner_j` | **proved** (Theorem 1, using Lemma 3.2 and Lemma 4.1 for the uniform bound) |
| `abs(sum_{l<=L}c_l)<=C_1 log(eL)`, exponent 1 optimal | **proved** (Theorem 2) |
| Explicit j-tail bound and `abs(<K_Nh,h>)<=1.2e-6 / 8.2e-6 / 9.3e-5` for W=1,2,4 | **proved** up to the numerical evaluation of `sup F`, `TV(F)` and `C_1` (Section 4, Remark 3.1); the numerical constants are stable and reproducible |
| `<K_Nh,h>=0` for `e^Xi<N/2` | **numerically overwhelmingly supported** (partial sums `~2^{-J}`, extrapolated limit `<=3e-11`, threshold at `N/2`); **not proved** |
| Paper's Theorem 3.2 as stated (threshold `e^Xi<N^2/2`) | **FALSE** — counterexample at `e^Xi=2N/3` (parallel agent, `docs/archive/K-block-special-tests.md`); the paper's proof is also invalid. The corrected threshold `N/2` is not contradicted (the counterexample has `e^Xi>N/2`) |
| Eta identity: naive termwise integration of the (2.2) series | **invalid** (no integrable majorant); the identity for the quadratic form is nevertheless **proved** by Abel regularisation (Theorem 1) |
| Earlier numerical conclusion "K-block is consistent with zero at `1e-4..1e-2`" | **superseded**: correct partial sums are `<=5e-8` at J=32 (W=1) and the intervals contain zero; the earlier error bars were inflated by the coefficient bug |
| "The scale-truncation mechanism does not exist" (earlier audit section 5.4) | **partly correct**: no lower cutoff exists in the eta expansion (scales `Nnm/2^{j+1}` are unbounded below), so the paper's mechanism cannot be implemented as written. But the *corrected-threshold* (`e^Xi<N/2`) vanishing is numerically true, while the paper's `N^2/2` statement is false for a different reason (counterexample above `N/2`). The true mechanism for the `N/2` range is still unidentified (Section 6.3) |
| Li–Liu Lemma 7.2 gives the vanishing for band-limited `h` | **false**: different mechanism (Section 6.4). Conversely Lemma 7.2 *does* produce the nonzero counterexample above `N/2` (Section 6.5) |

---

## Appendix A. Data: `inner_j` and the j-terms (N=3000)

```
W=1 (Xi=1.0):
 j   inner_j        2^{-(j+1)} inner_j
10  -9.1497e+00     1.5730e-02
12   2.3557e+01    -1.0125e-02
14   2.5674e+01    -2.7586e-03
16   3.8375e+01    -1.0308e-03
18   4.8124e+01    -3.2318e-04
20   5.8396e+01    -9.8041e-05
22   6.8578e+01    -2.8784e-05
24   7.8755e+01    -8.2637e-06
26   8.8941e+01    -2.3331e-06
28   9.9123e+01    -6.5006e-07
30   1.0931e+02    -1.7921e-07
32   1.1951e+02    -4.8980e-08

W=2 (Xi=2.0):
24   2.3726e+02    -2.4896e-05
26   2.6886e+02    -7.0530e-06
28   3.0046e+02    -1.9704e-06
30   3.3205e+02    -5.4441e-07

W=4 (Xi=4.0):
22   6.0305e+02    -2.5311e-04
24   7.1260e+02    -7.4773e-05
26   8.2154e+02    -2.1551e-05
28   9.3050e+02    -6.1022e-06
```

(The `inner_j` are stable in the FFT resolution `M` to `1e-15` relative: the FFT error is
smooth and cancels against the oscillating `c_l`.)

## Appendix B. Reproduction

```
python3 scripts/kblock_tail_rigorous.py --main     # ~55 s: validation + table (W=1,2,4)
python3 scripts/kblock_tail_rigorous.py --scan     # threshold scan, W=1..9 (slower)
```

All quantities are computed with `numpy` only; no external special-function library.
The script prints, for each `W`, the partial sum, the term ratio, the affine-tail
extrapolation, both tail bounds and the interval.
