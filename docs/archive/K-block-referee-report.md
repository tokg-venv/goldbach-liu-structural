# Adversarial referee report: `docs/archive/K-block-N2-attack.md`

**Referee:** kblock-referee (no Lean edits, no git). **Date:** 2026-12-05.
**Scope:** `docs/archive/K-block-N2-attack.md` (528 lines), the objects it cites
(`docs/archive/K-block-tail-rigorous.md`, `scripts/kblock_n2_closed_form.py`,
`scripts/kblock_tail_rigorous.py`, `scripts/kblock_special_tests.py`,
`docs/K-BLOCK-STATUS.md`), plus independent recomputation of the numerical claims.
All arithmetic below was reproduced in this session unless marked otherwise.

---

## 0. Verdict table

| Item | Verdict | One-line reason |
|---|---|---|
| **Lemma A** (eta-scale identity + Abel repair) | **MINOR GAP** | The `e^{-eps n}` repair is the right idea and the contour domination works, but two displayed majorants are wrong: (a) `sum_l|c_l^{eps}|l^{-sigma} <= eta_eps(sigma)P_N(sigma)` fails for the alternating `eta_eps` (needs the positive sum); (b) the forward reference `|inner_j^{eps}| <= C sup|F| L_j log L_j` gives a non-summable majorant after `2^{-(j+1)}`, so "dominated convergence gives the limit of the j-series" is not justified. Both are fixed by the tail-note Abel bound, uniform in eps. |
| **Lemma B** (Mellin representation, `Re w<1`) | **PROVED** (minor wording error) | The `(j,l)` interchange is absolutely convergent for `1<c<1+log_2(1/rho)`; `F(A_{j,l})` Mellin inversion is valid for `c>1`. But "`Ftilde` is entire" is false (`F(0)!=0` gives a simple pole at `w=0`); harmless because the line is at `c>1`. |
| **Lemma C** (contour shift across `Re w=1`) | **PROVED** (minor missing standard estimates) | `eta P_N` **is** holomorphic on `Re w>0` (not just `Re w>1`): `P_N=sum_m b_m m^{-w}` converges absolutely for every `sigma>0` because `b_p=1/(p-2)` makes `log P_N ~ sum p^{-sigma-1}`. `Ftilde` decays **rapidly** (not merely `1/|w|`) on all strips with `Re w>=c_0>0` because the lower boundary term vanishes for `Re w>0`; the residue at `w=1` is `Ftilde(1)=0`; the termwise inversion at `c_1>1` is absolutely convergent. Growth of `eta` and boundedness of `P_N` are standard but not written. |
| **Lemma D** (`int F=0`) | **PROVED** | Change of variables/ Jacobian and symmetry are correct; Fubini is legitimate (`int|w|<inf`, `w=x^{-1/2}L_x`); diagonal is null; `int F = 2(J^2/2)-J^2=0`. Extends to the sesquilinear `F` needed for complex `hhat`. |
| **Corollary 1** (support, `e^Xi<=N/2`) | **PROVED** (given T1) | `supp F subset [0,2e^Xi]` and `F(2e^Xi)=0` (both intersection conditions empty); `kN>=N>=2e^Xi` gives exact zero, endpoint included. |
| **Theorem 2** (sharpness) | **SERIOUS GAP** (statement true) | The proof is numerical at `N=3000` flat-top only; no argument for general `Xi`, no continuity/sign proof. Statement is true and has a short rigorous proof (see §8): lower-band-edge concentration for `N/2<e^Xi<N`, `v_N` for `e^Xi>=2N/3`; since `2N/3<N`, these cover all `Xi>log(N/2)`. |
| **Proposition 5.1 / `v_N`** | **PROVED** | `L_x=Phi(x/N)` on `(N/3,2N/3)` is exactly right (checked by the substitution `u=e^{-xi}/N`, using `sum_sigma e^{(1+2sigma)xi}=e^{xi}w_{H,N}`, `V/u^2=-(Phi/u)'`); `I_1(N)=0`; `I_3(N)=c_phi`; only `k=1` survives; hence `F(N)=-c_phi` and `<K>=-c_phi S(N)`. |
| **T1 as stated** (all band-limited `h`, "complex `hhat` allowed") | **FALSE as stated** | Hidden reality hypothesis. The displayed `L_x` uses `conj(hhat)` in **both** factors of `I_1,I_3`, so `hhat -> i hhat` gives `L -> -iL`, `F -> -F`, RHS `->` `-RHS`, while the true q-form is Hermitian: `Q(ih)=Q(h)`. With `v_N` this gives `RHS=+-c_phi S(N)` for the same LHS. See §6. |
| **T1 for real `hhat`** | **PROVED modulo Lemma A gap** | With `hhat` real (the tail note's hypothesis) the reduction is correct and `F` is real; combining A,B,C,D gives (4.1). |
| **Passage to the paper's `H^2` class** | **SERIOUS GAP** | Caveat (iii) invokes "`L^2` continuity of the q-form (kernel bounded on `Gamma_N^2`)"; the kernel is not bounded (`zeta` grows polynomially) and general band-limited `H^2` boundary functions are not Schwartz. Smooth profiles are dense in `hhat`, but continuity of the band-limited q-form is not proved. |

**Overall.** The mathematical content is, in my judgement, **correct**: the threshold is
`e^Xi<=N/2`, it is sharp, the closed form is right, and `v_N` is reproduced exactly.
**But the note as written is not yet a complete proof**: (i) T1 is false for the
complex profiles it explicitly allows; (ii) the Lemma A repair has a real (repairable)
domination gap; (iii) Theorem 2 is numerical only; (iv) the `H^2` extension is
asserted, not proved; (v) several minor errors in definitions/statements. All gaps are
repairable without changing the conclusions.

---

## 1. Lemma A: the eta-scale identity and its Abel repair

**The Fubini gap is real.** The tail note (`K-block-tail-rigorous.md`, proof of
Theorem 1(ii), lines 289-294) bounds `|int int A_l^{-w}K_- h bar h| = |F(A_l)|` and then
treats that as the mass of the functions; a Fubini interchange requires an integrable
majorant for the *integrands*, and none exists at `Re w<1` since `sum_l|c_l|l^{-sigma}`
diverges for `sigma<=1`. The referee accepts that the gap exists and that the idea of
the repair (Abel factor in the `eta` variable) is the right one.

**What is correct in the repair.**
* `eta_eps(w)=sum_{n>=1}(-1)^{n-1}n^{-w}e^{-eps n}`, `c_l^{eps}=sum_{nm=l}(-1)^{n-1}e^{-eps n}b_m`;
  for `eps>0` the (j,l)-series is absolutely summable against the contour:
  `sum_{j,l} rho^j 2^{-(j+1)}|c_l^{eps}|A_{j,l}^{-sigma}
   = N^{-sigma}[sum_j rho^j 2^{(j+1)(sigma-1)}][sum_l|c_l^{eps}|l^{-sigma}] < infinity`
  for `0<sigma<1`, and `rho 2^{sigma-1}<1`. Fubini then gives
  `K^{(eps,rho)}=-Sfrak(N) sum_{j,l} rho^j2^{-(j+1)}c_l^{eps}F(A_{j,l})`.
* The uniform Euler bound is correct: with `A_N=sum_{n<=N}(-1)^{n-1} in {0,1}`,
  `|eta_eps(w)| <= sum_n |b_n-b_{n+1}| <= |w| zeta(1+sigma) + eps sum_n e^{-eps n}n^{-sigma}
   <= C_sigma(1+|w|)` for `sigma` in a compact subset of `(0,inf)` (the `eps`-sum is
  bounded uniformly: it is `<= zeta(sigma_0)` for `sigma>=sigma_0>0`, or `O(eps^{sigma_0})`).
* `eps->0`: pointwise `eta_eps -> eta` on `Re w>0` by Abel's theorem. Dominated
  convergence on `Gamma_N^2` is legitimate: `|K_-|` is bounded (the Beta bound
  `|B(a,b)|<=B(Re a,Re b)` with `Re(1/2-s)>=1/4`, `Re(s+bar z)>=2alpha>0`), `|P_N(w)|`
  is bounded on `Re w>=2alpha`, `h` is Schwartz on the lines, and
  `|2^{w-1}/(1-rho2^{w-1})|<=2^{-3/4}/(1-2^{-3/4})` on the contour. Hence
  `K^{(eps,rho)} -> K^{(rho)}` (the q-form of the `rho`-regularised kernel).
* `rho->1`: `K^{(rho)} -> <K_N h,h>` by the tail note's Theorem 1(i); Abel's theorem for
  the absolutely convergent `j`-series then gives (A.1).

**Gap 1 (real but minor).** Line 155-158 claims
`sum_l|c_l^{eps}|l^{-sigma} <= eta_eps(sigma)P_N(sigma)`. This is false for the
*alternating* `eta_eps` (e.g. `eps->0`, `sigma=1/2`: the left side is
`~eps^{-1/2}Gamma(1/2)P_N(1/2)` while `eta_eps(1/2)P_N(1/2)->eta(1/2)P_N(1/2)<inf`).
The correct bound is with the non-alternating sum
`eta_eps^+(sigma)=sum_n e^{-eps n}n^{-sigma}`, and it is finite for every `eps>0,sigma>0`
because `P_N(sigma)=sum_m b_m m^{-sigma}=prod_p(1+p^{-sigma}/(p-2))` converges
(`log P_N <= sum_p p^{-sigma}/(p-2) < infinity`). Only finiteness is used, so the repair
is unaffected, but the displayed inequality must be corrected.

**Gap 2 (the one that matters).** Step (iii), lines 176-179:
`|inner_j^{eps}| <= sup|F| sum_{l<=L_j} d_l <= C sup|F| L_j log L_j`, then
"dominated convergence gives the limit of the `j`-series". After multiplication by
`2^{-(j+1)}` this is `~C'(2e^Xi/N) log L_j = O(j)`, and `sum_j O(j)` diverges; so the
claimed majorant is **not summable** and the passage `eps->0` inside the `j`-series is
**not justified by the argument given**. (Even the correct `sum_{l<=L}d_l=O(L)` — which
follows from `sum_m b_m/m<infinity` — leaves `2^{-(j+1)}L_j=O(1)`, still divergent.)

**Fix.** Use Abel summation for the `eps`-coefficients, exactly as the tail note does for
the unregularised coefficients: `S^{eps}(L):=sum_{l<=L}c_l^{eps}` satisfies
`|S^{eps}(L)| = |sum_{m<=L} b_m sum_{n<=L/m}(-1)^{n-1}e^{-eps n}| <= B(L) <= C_1 log(eL)`
**uniformly in `eps`** (the inner alternating sum has partial sums in `[0,1]`). Then
`inner_j^{eps} = S^{eps}(L_j)F(A_{L_j}) - sum_{l<L_j}S^{eps}(l)(F(A_{l+1})-F(A_l))`
gives
`|inner_j^{eps}| <= C_1 log(eL_j)(sup|F|+TV(F))`,
and `sum_j 2^{-(j+1)} log(eL_j) < infinity`. This is precisely the tail note's
Lemma 4.1, made uniform in `eps`. With this corrected bound, (iii) and hence (A.1) go
through. (The note's own line 140 already records the right bound `=O(j)` for
`inner_j`, but does not use it in (iii).)

**Typo.** Lines 152-153 define `K_N^{(eps,rho)}` with density
`-Sfrak(N)2^{w-1}/(1-rho2^{w-1})eta_eps P_N` but no `N^{-w}`; the mass display in (i)
does contain `N^{-c}`, and the correct kernel is `N^{-w}` times the display. Internal
inconsistency only.

---

## 2. Lemma B: Mellin representation at `Re w<1`

Correct. For each `j,l` and `c>1`, `F(A_{j,l})=(1/2pi i)int_{(c)}Ftilde(w)A_{j,l}^{-w}dw`
is valid Mellin inversion: `F` is bounded, compactly supported in `[0,2e^Xi]`, and
`F(A)A^{c-1} in L^1`; `Ftilde(c+it)` decays rapidly because `F^{\infty}` and flat at the
upper endpoint (the `A=0` boundary term vanishes since `c>1`). The interchange is
justified by
`sum_{j,l}rho^j2^{-(j+1)}|c_l|A_{j,l}^{-c}
 = N^{-c}[sum_j rho^j2^{(j+1)(c-1)}][sum_l|c_l|l^{-c}] < infinity`
(`rho2^{c-1}<1` by choice of `c`; `sum_l|c_l|l^{-c} <= zeta(c)P_N(c) < infinity` for
`c>1`). The two remaining sums are elementary. **Wording errors only:**
* "`Ftilde` is entire" (line 122) is **false**: `F(0)=2I_1(0)=2 int_0^{e^Xi}L_x^2/x dx>0`,
  so `Ftilde` has a simple pole at `w=0` (and further poles at non-positive integers);
  `Ftilde` is holomorphic on `Re w>0` only. Lemma B uses `c>1`, so nothing is lost.
* "decays rapidly on every vertical line" (line 123) is true only for `Re w>0`; not used
  for `Re w<=0`.
* Line 30/122 "`F in C_c^\infty(0,infinity)`" is **false** as written because the support
  touches `0` and `F(0)!=0`; the correct statement is `F in C_c^\infty([0,infinity))`,
  `supp F subset [0,2e^Xi]`, smooth up to `0`, flat at `2e^Xi`. (For completeness: `F` is
  `C^\infty` at `A=0` because `L_x=O(x)` cancels the endpoint singularities of
  `x^{-1/2}(x+A)^{-1/2}`.)

---

## 3. Lemma C: the contour crossing `Re w=1`

This is the technically delicate step, and (given A, B, D) it is **correct**. Points
checked:

1. **Is `eta P_N` holomorphic on `Re w>0`?** Yes. `P_N(w)=sum_m b_m m^{-w}` with
   `b_m` supported on odd squarefree `m`, `b_p=1/(p-2)`, and
   `sum_m |b_m|m^{-sigma} = prod_{p>2,p nmid N}(1+p^{-sigma}/(p-2)) < infinity` for **every**
   `sigma>0` (log of the product is `<= sum_p p^{-sigma}/(p-2) <= C sum_p p^{-sigma-1}`).
   So `P_N` is holomorphic on `Re w>0` (this is *not* the trivial statement that
   `p^{-w}->0`, but it is true). `eta(w)=sum(-1)^{n-1}n^{-w}` is holomorphic on `Re w>0`.
   The product is holomorphic there. Note this is a genuinely different (and stronger)
   statement from the tail note's abscissa of the Dirichlet series `S_N`, which is
   `Re w>1`; the note fails to spell out the Euler-product convergence at `Re w<=1`, but
   the step is valid.
2. **Growth on vertical lines.** `|P_N(u+it)|<=P_N(u)<=P_N(c_0)` for `u>=c_0`;
   `eta(s)=(1-2^{1-s})zeta(s)` and `zeta(u+it)=O((1+|t|)^{1/2})` for `u>=c_0>0`
   (standard convexity/Euler-Maclaurin). Polynomial growth, as needed.
3. **Horizontal edges.** The task flags a worry: since `F(0)!=0`, one might think only
   `|Ftilde| ~ 1/|w|`. That is **not** the case on `Re w>0`: integration by parts in
   `Ftilde(u+iT)=int_0^{2e^Xi}F(A)A^{u-1+iT}dA` gives boundary terms
   `F(A)A^{u+iT}/(u+iT)` at `A=0` (vanishes because `u>0`) and at `A=2e^Xi`
   (vanishes because `F(2e^Xi)=0` flat). Repeating with `F^{(k)}` gives
   `Ftilde(u+iT)=O(|T|^{-k})` for every `k`, uniformly for `u` in a compact subset of
   `(0,inf)`. This remains true even if `F` were only bounded at `0`; smoothness of
   `F` on `(0,2e^Xi)` and flatness at the right endpoint are what is used. So the edges
   vanish.
4. **Residue at `w=1`.** `S_N(w)=Sfrak(N)zeta(w)P_N(w)`; `P_N` holomorphic at `1`;
   the residue is `Ftilde(1)N^{-1}P_N(1)` and `Ftilde(1)=int_0^inf F(A)dA=0` by Lemma D.
   No further pole exists in `0<Re w<=c_1` (`Ftilde` holomorphic there, `eta P_N` too).
5. **Termwise inversion at `c_1>1`.** `S_N(w)=sum_k Sfrak(kN)k^{-w}` converges absolutely
   for `Re w>1`; `|Sfrak(kN)|<=C log log k` (standard), `int_R|Ftilde(c_1+it)|dt<infinity`
   by the rapid decay of point 3; hence
   `sum_k |Sfrak(kN)| int |Ftilde(c_1+it)|(kN)^{-c_1}dt < infinity`, and
   `(1/2pi i)int Ftilde(w)(kN)^{-w}dw=F(kN)`. This is clean.
6. **The `rho->1` step at fixed `c_0`.** Correct: on `Re w=c_0<1`,
   `|2^{w-1}/(1-rho2^{w-1})|<=2^{c_0-1}/(1-2^{c_0-1})` uniformly in `rho`, and
   `-2^{w-1}/(1-2^{w-1})=1/(1-2^{1-w})`, so the limit is
   `-Sfrak(N)(1/2pi i)int_{(c_0)}Ftilde N^{-w}eta P_N 2^{w-1}/(1-2^{w-1})dw
    = Sfrak(N)(1/2pi i)int_{(c_0)}Ftilde N^{-w}zeta P_N dw`, which is (C.1).
7. **Shift of the original `c` line to `c_0` at fixed `rho`.** No pole is crossed
   (`1-rho2^{w-1}` has zeros at `Re w=1+log_2(1/rho)+2pi k/log2 > c`), and the strip
   stays in `Re w>0`, where `Ftilde` is holomorphic. Fine.

**Conclusion:** Lemma C is proved, *given* Lemmas A, B, D; the note should replace
"`Ftilde` entire" and should write the standard `zeta`/Euler-product growth estimates
explicitly. No hidden use of `Re w<=0` occurs; the pole of `Ftilde` at `0` is never
crossed because the final contour is at `c_0>0`. This resolves the specific worry raised
in the review request: the argument never leaves `Re w>0`.

---

## 4. Lemma D: `int F = 0`

Correct and elementary. With `w(x)=x^{-1/2}L_x` and `J=int_0^{e^Xi}w`:
`int_0^inf I_1(A)dA = int int_{0<x<y}w(x)w(y)dxdy` (the change `y=x+A` has Jacobian 1, so
there is **no** missing `(y-x)` factor), `int_0^inf I_3(A)dA = intint w(x)w(y)=J^2`
(automatic support), and the diagonal is null, so `intint_{x<y}=J^2/2` and
`int F = 2(J^2/2)-J^2=0`. Fubini is legitimate since `intint|w(x)w(y)|=(int|w|)^2<infinity`
(`L_x=O(x)` at 0 and flat at `e^Xi`). This is why the zeta pole at `w=1` is removable.
For the complex `hhat` repair see §6: the same computation with the mixed functional gives
`int F = 2 Re K - |J|^2 = 0` because `K+bar K = |J|^2` (total mass over `x!=y`, diagonal null).

---

## 5. Corollary 1 (support and `N/2`)

Correct given T1 (for real profiles, or the corrected T1). `I_1(A)=0` for `A>=e^Xi`
because `L_{x+A}=0` for all `x>=0`; `I_3(A)=0` for `A>=2e^Xi` because
`x<e^Xi`, `A-x<e^Xi` is impossible. Hence `supp F subset [0,2e^Xi]`, and in fact
`F(2e^Xi)=0` (empty intersection). Therefore `kN>=N>=2e^Xi` implies `F(kN)=0`,
**including the endpoint** `kN=2e^Xi`; no strictness issue. So
`e^Xi<=N/2 ==> <K>=0`. The note's claim that this settles the previously open
`N/2` question is correct in substance.

---

## 6. **The most serious gap: `hhat` complex ("the form is Hermitian")**

The claim's test class (lines 101-105) explicitly says "`hhat in C_c^\infty([-Xi,Xi])`
(complex `hhat` allowed; the form is Hermitian)". The displayed `L_x` (line 110) uses
`conj(hhat)` in **both** factors of `I_1` and `I_3`. This is only correct for **real**
`hhat` — the hidden hypothesis. Here is the exact failure.

* Correct reduction for the q-form: the `s`-contour integral produces a functional of
  `conj(hhat)`, the `z`-contour a functional of `hhat`. Concretely, with
  `L^+_x = sqrt(2pi) x sum_sigma int_{-Xi}^{-log x} hhat e^{(1+2sigma)xi}dxi` and
  `L^-_x = conj(L^+_x) = sqrt(2pi)x sum_sigma int conj(hhat)e^{...}`, the single-scale
  q-form is
  `Q_A(h,h) = int_0^inf x^{-1/2}(x+A)^{-1/2}(L^-_x L^+_{x+A}+L^-_{x+A}L^+_x)dx
             - int_0^A x^{-1/2}(A-x)^{-1/2}L^-_x L^+_{A-x}dx`
  (for real `hhat`, `L^-=L^+`, and this is `2I_1-I_3`). The displayed `F` instead uses
  `L^- L^-` in both slots.
* The q-form is Hermitian: `K_N(s,bar z)=conj(K_N(z,bar s))` because `K_-` is symmetric in
  its arguments and has real coefficients in the beta representation, so
  `Q(h,h)=intint K_N(s,bar z)h(z)conj(h(s))w(s)w(z)` is real for all complex `h`; in
  particular `Q(ih)=Q(h)` exactly.
* Under `hhat -> i hhat`: `L^- -> -i L^-`, so `F -> -F` (it is quadratic in `L^-`), and the
  claimed RHS `sum_k Sfrak(kN)F(kN)` changes sign, while the LHS is unchanged.
* **Concrete contradiction with the note's own numbers:** take `hhat=psi` for Li-Liu's
  `v_N` (real) and then `hhat=i psi`. Both are "complex `hhat` allowed". The claimed
  identity gives RHS `=-c_phi S(N)` for the first and `=+c_phi S(N)` for the second,
  while the LHS is the same number in both cases. Since the band-edge value is nonzero
  (`-c_phi S(N) = -0.3393092...`, independently reproduced, see §10), the two assertions
  are incompatible.

**Verdict: T1 as literally stated is FALSE for complex `hhat`; the proof silently
assumes `hhat` real** (as the tail note does: "hhat in C_c^\infty([-Xi,Xi]) real").

**Repair (does not change the conclusions).** State the theorem with
`F_h(A):=Q_A(h,h)` (the sesquilinear single-scale q-form above), not the displayed
`F`. Then `F_h` is real, `C^\infty` on `[0,2e^Xi]`, flat at `2e^Xi`,
`supp F_h subset [0,2e^Xi]` (same support proof: both `L^\pm` are supported in
`(0,e^Xi)`), and `int F_h=0` (the mixed computation above: `2Re K - |J|^2 = 0`). The whole
Lemma A/B/C machinery is linear in the q-form and applies verbatim with `F=F_h`, giving
`<K>=sum_k Sfrak(kN)F_h(kN)` for every complex band-limited `h`; Corollary 1 then
follows for the paper's complex class as well. **So C1 survives; the note just does not
write the correct object.**

---

## 7. Theorem 2 (sharpness): statement true, proof missing

The note (lines 310-327) asserts that for every `e^Xi>N/2` the flat-top profile has
`F(N)!=0`, citing values at `N=3000` only and saying "numerically ... in a
neighbourhood of the threshold". Numerics is not a proof; no continuity/perturbation
argument is given, and "identically" is unproved. **This is a serious gap in the proof**,
although the statement is true.

**A rigorous proof (available, not in the note).**
(i) For `N/2<e^Xi<N`: take `hhat_eps = eps^{-1}1_{[-Xi,-Xi+eps]}` (smoothed), i.e.
concentrate at the **lower** band edge. Then for every fixed `x<e^Xi`,
`L^\pm_x -> c x` with `c=sqrt(2pi)sum_sigma e^{(1+2sigma)(-Xi)}>0` (the integration range
`[-Xi,-log x]` eventually contains the whole bump), and `L^\pm` vanish for `x>e^Xi`;
domination by `Cx` gives
`F(N)=-I_3(N) -> -c^2 int_{N-e^Xi}^{e^Xi} x^{1/2}(N-x)^{1/2}dx < 0`
(the interval is nonempty because `e^Xi>N/2`; `I_1(N)=0` since `N>e^Xi`), while
`F(kN)=0` for `k>=2`. Hence `<K>=Sfrak(N)F(N)!=0`.
(ii) For `e^Xi>=2N/3`: the same `v_N` is admissible for the larger band
(`supp psi subset [-log(2N/3),-log(N/3)] subset [-Xi,Xi]`) and gives
`<K>=-c_phi S(N)!=0` independently of `Xi`. Since `2N/3<N`, the two ranges cover every
`e^Xi>N/2` (indeed every `Xi>log(N/2)`). This also removes the note's Appendix B
mis-statement that the flat-top `F(N)` is `Theta(1)` at `2N/3` (it is `-7.2e-3` there;
the `Theta(1)` value belongs to `v_N`).

---

## 8. Section 5 (Proposition 5.1, `v_N`): correct

Checked in detail:
* `sum_{sigma}e^{(1+2sigma)xi}/(e^{2alpha xi}+e^{2beta xi})=e^{xi}`; inserting
  `psi=V(e^{-xi}/N)/(sqrt(2pi)w_{H,N})` gives
  `L_x=x int_{-Xi}^{min(-log x,-log(N/3))}V(e^{-xi}/N)e^{xi}dxi`.
* Substituting `u=e^{-xi}/N`, using `V(u)/u^2=-d(Phi(u)/u)/du` and
  `Phi(1/3)=Phi(2/3)=0` gives exactly `L_x=Phi(x/N)` on `(N/3,2N/3)` and `0` outside
  (for `x<N/3` the integral is `Phi(x/N)/(x/N)-Phi(2/3)/(2/3)=0`; for `x>=e^Xi=2N/3`
  the step identity). This is correct, and correct also with the `conj(hhat)` convention
  because `psi` is real.
* `I_1(N)=0` (needs `L_{x+N}`, i.e. `x+N<2N/3`, incompatible with `L_x` support
  `x>N/3`); `I_3(N)=int_{1/3}^{2/3}Phi(u)Phi(1-u)/sqrt(u(1-u))du
  = int_{1/3}^{2/3}phi(u)^2du=c_phi` (using `Phi=sqrt(u)phi`, `phi(u)=phi(1-u)`);
  `F(N)=-c_phi`. The `k>=2` terms vanish because `kN>=2N>4N/3=2e^Xi`. Hence
  `<K>=-c_phi S(N)`, matching Li-Liu Lemma 7.2/Theorem 7.1. The sign conventions agree
  with the independent direct four-line values (§10).

**Conclusion: PROVED.** The note's claim that this is an independent confirmation of the
closed form at the band edge is fair (the reduction uses only the closed form and the
explicit `L_x`; the agreement with Li-Liu and with direct quadrature is a genuine check).

---

## 9. Passage to the paper's `band-limited H^2` class (caveat (iii))

Line 502-503: "the passage from `C_c^\infty` band profiles to general band-limited
`h in H^2(Gamma_N)` is by `L^2` continuity of the q-form (the kernel is bounded on
`Gamma_N^2`)". This is **not proved and the parenthetical is false**: on `Gamma_N^2`,
`|K_N(s,bar z)| = N^{-Re w}|Sfrak(N)zeta(w)P_N(w)||K_-(s,bar z)|` and `zeta` grows
polynomially in `|Im w|`, so the kernel is unbounded; a general band-limited `H^2`
boundary function is `L^2` in `t` but not Schwartz, so the displayed double integral
need not converge absolutely. The band-limited subspace is isomorphic to
`hhat in L^2([-Xi,Xi])`, and `C_c^\infty` profiles are dense, but continuity of the
q-form on that subspace is exactly what is missing. **Fix needed:** either prove the
polynomial-growth kernel pairing is continuous on the band-limited subspace (e.g. by a
Hilbert-Schmidt/Toeplitz estimate; the kernel is a function of `t-tau` only, so the
question is whether its symbol is bounded), or state the theorem for
`hhat in C_c^\infty` (which is all the present proof covers) and note that the paper's
applications use smooth test functions. This does not affect the truth of the `N/2`
statement for smooth profiles, but the note's "for every band-limited `h` as in the
paper" is not established.

---

## 10. Script and numerical audit

### 10.1 `scripts/kblock_n2_closed_form.py`

* `--quick` ran in ~15 s, full run in ~25 s, both exit 0.
* Validation `[A]` reproduces: `F_fft` vs independent Gauss–Legendre of `I_1,I_3` agrees
  to `8e-11, 9.9e-11, 5e-13, 1.4e-11, 5.4e-12` at `A=0.5,1,2,e^W,1.5e^W` (W=1);
  `int_0^inf F dA = -6.66e-15`; `sup|F|=51.723067` at W=1.
* Closed-form table `[B]` reproduced. The doc's §6.2 table is reproducible with its own
  `W` values (the delivered script rounds a slightly different `W` list): e.g.
  `W=7.350: F(N)=-2.5238e-10, S F=-8.8859e-10` (doc `-8.886e-10`);
  `W=7.400: -8.2275e-6, -2.8968e-5` (doc `-2.897e-5`);
  `W=7.520: -1.8732e-3, -6.5953e-3` (doc `-6.595e-3`);
  `W=7.500: -1.1745e-3, -4.1353e-3`; `W=7.600: -7.2353e-3, -2.5474e-2`;
  `W=8.000: -1.5370e-1, -5.4100e-1`; `W=9.000`: five terms, `-2.10074`.
* `int F` at W=8,9 (not printed by the delivered script; recomputed ad hoc):
  `-2.842e-13` and `+9.379e-13`, matching the doc's `-2.8e-13, 9.4e-13`.
* `[C]` v_N: `c_phi=0.096371034572`, `F(N)=-c_phi` to machine precision,
  `Sfrak(N)F(N)=-0.3393092116` = `-c_phi S(N)`. Correct.
* `[D]` full run: W=7.60 `K^(20)=-2.346924e-2` vs closed `-2.547441e-2`; W=8.00
  `K^(20)=-5.392276e-1` vs closed `-5.410011e-1`. These match the doc, but the doc's
  "agreement 0.1%" is an **extrapolated** statement: the raw partial sums are 2.5%–8%
  below the closed form at J=20–22; the affine-tail extrapolation is what agrees to
  ~0.1%. This should be said explicitly.

### 10.2 Consistency with the eta-scale expansion (independent checks)

* `scripts/kblock_tail_rigorous.py --main` reproduces the tail-note table exactly
  (W=1: `K^(32)=5.3150e-8`, split tail `3.116e-7`, interval `[-1.044e-6,1.150e-6]`;
  W=2: `5.9621e-7`, `2.152e-6`, `[-6.979e-6,8.172e-6]`; W=4: `6.8165e-6`,
  `2.428e-5`, `[-7.865e-5,9.229e-5]`). These use `F_fft`, not `Ffun`.
* Reported "rigorous Abel tail" at `e^W=1998.2`: `report(7.6,22)` gives
  `K^(22)=-2.48313e-2`, split tail `3.501e-3`, interval
  `[-3.716e-2,-1.250e-2]`, **reproducing the doc's `[-3.7e-2,-1.2e-2]` and
  K-BLOCK-STATUS §十**. Caveat: this interval certifies the *eta-scale partial sum +
  Abel tail*, and is therefore conditional on the eta-scale identity (Lemma A) and on
  the numerical constants `sup|F|,TV(F)`; it is not an independent certificate of the
  q-form itself.
* W=7.8, J=22: `K^(22)=-0.167663` (doc `-1.68e-1`); W=9, J=22:
  `K^(22)=-2.100309` vs closed `-2.10074` (doc quotes `K^(24)=-2.101`, plausible).
* The doc's `v_N` eta-scale value `K^(20)=-0.33930848` is **not** produced by the
  delivered script. I recomputed it directly from the analytic `L_x=Phi(x/N)` of
  Prop. 5.1 (FFT `F`, correct `c_l`, `J=20`) and found `K^(20)=-0.3393084805`,
  matching the doc's number exactly, with `int F=7.1e-15`, `F(N)=-0.0963710346`.
  So the number is correct but its provenance is missing from the scripts; it should be
  added to `kblock_n2_closed_form.py`.
* Independent direct four-line quadrature (`scripts/kblock_special_tests.py --quick --N 3000`)
  gives the Lean-block value `+0.3393122953` vs `c_phi S(N)=0.3393092116` (rel `9.1e-6`),
  imaginary part `1.3e-17`. This is a genuine independent confirmation of the band-edge
  value and of the `v_N` normalisation.

### 10.3 The claimed `I3`/`Ffun` bug in `scripts/kblock_tail_rigorous.py`

**The claimed bug is NOT present in the delivered script, and the correction note is
stale/incorrect.**

* `scripts/kblock_tail_rigorous.py` lines 171-180: `I3` uses
  `th=0.25*pi*(xg+1)`, i.e. `theta in [0,pi/2]`, which is correct
  (`I_3=2int_0^{pi/2}L(A sin^2 t)L(A cos^2 t)dt`). The comment on line 176 even says
  "an earlier version used `[0,pi]` and returned `2*I3`".
* `Ffun` (lines 183-185) therefore also uses the correct `I3`. `Ffun` is **not called
  anywhere** in the main computations: `report`, `tail_bound_basic`, `tail_bound_split`,
  `eta_partials`, and the threshold scan all use `F_fft` (lines 188-203, 298-300, 362).
  So even if an earlier version had the `[0,pi]` bug, **no number in the tail bounds,
  the `W=1,2,4` table, the threshold scan, or the closed-form table is affected** (all
  are `F_fft`-based, and the reproduced values in §10.1–10.2 match the docs).
* The correction note's *mathematical description* is also imprecise: if `I3` were
  doubled but `I1` correct, `Ffun=2I1-2I3 = 2F-2I1`, which is **not** `2F` unless
  `I1=0` (e.g. at `A=0.5`, W=1: correct `F=17.7264`, the `[0,pi]` version gives
  `5.2703`, not `35.45`). Only `I_3` is doubled.
* The only related documentation error I found: `docs/archive/K-block-tail-rigorous.md`
  line 525-526 lists `F(2.5)=-5.342810` (FFT) vs `-5.343112` (quad); the true value is
  `F(2.5)=-7.463112` (confirmed here both by `F_fft` and by independent
  Gauss–Legendre evaluation; `I_1(2.5)=0.00229`, `I_3(2.5)=7.46804`). The other listed
  values (`F(0.5)=17.7264`, `F(1)=-7.36113`, `F(5)=-1.4546e-4`) are correct.
  This is a typo-level error in a validation bullet; it does not affect any result
  (the `sup F`, `TV(F)` and the tail bounds are computed from `F_fft` on a grid).

### 10.4 Other reproducibility nits (not mathematical errors)

* The doc's §6.1`[A]` list of test points (`A=0.3e^W,0.5e^W`, "agreement <2e-4 at
  W=8") is not what the delivered script computes (`A=0.5,1,2,e^W,1.5e^W`, W=1 only).
* The doc's §6.2 `W` values (`7.350,7.400,7.520`) are not the script's rounded `W`
  list (`7.263,7.313,7.363,7.413,7.5,7.6,7.8,8,9`), though they are reproducible.
* "W=7.80: `K^(22)=-1.68e-1` ... 0.2%" is really `-0.16766` vs `-0.16827` (0.36%).
* The script docstrings (`kblock_n2_closed_form.py` lines 25-28) still carry the stale
  `I3`-bug warning.

---

## 11. Independent numerical checks performed in this review

| Check | Result |
|---|---|
| `int F=0` (W=1,8,9) | `-6.66e-15`, `-2.84e-13`, `+9.38e-13` (script + ad hoc) |
| `F_fft` vs Gauss–Legendre (W=1) | `1e-13`–`1e-10` relative |
| closed form table | all reproduced (see §10.1) |
| eta partial sums W=7.6/8.0 | `-2.3469e-2 / -5.3923e-1` vs closed `-2.5474e-2 / -5.4100e-1` |
| eta partial sums W=7.8/9.0 | `-0.16766 / -2.10031` at J=22 |
| Abel interval at e^W=1998.2 | `[-3.716e-2,-1.250e-2]` (matches doc) |
| `v_N` analytic | `F(N)=-c_phi=-0.096371034572`, `S F=-0.3393092116` |
| `v_N` eta sum (custom, analytic `L`) | `K^(20)=-0.3393084805` (matches doc's `-0.33930848`) |
| `v_N` direct four-line (quick) | `+0.3393123` vs `c_phi S=0.3393092` (rel `9e-6`) |
| `I3` range check | delivered code `[0,pi/2]`; `[0,pi]` would double `I3` but not `F` |

---

## 12. Overall verdict on (T1), (C1), (S1)

**T1 (closed form).** Does **not** survive as stated: it is false for complex `hhat`
because of the hidden reality hypothesis (§6), and the proof of the stated version has
an unjustified domination step in Lemma A(iii) (§1). **It does survive after two
corrections**: (a) replace the displayed `F` by the sesquilinear single-scale q-form
`F_h`; (b) replace the `L_j\log L_j` majorant by the Abel-summation bound uniform in
`eps`. With these, (4.1) is correct for all smooth band-limited `h` (real or complex).

**C1 (vanishing for `e^Xi<=N/2`).** The statement is **true**; the proof is essentially
complete for smooth real profiles (Corollary 1 is immediate from the support of `F`), and
with the sesquilinear `F` correction it extends to all smooth complex profiles. Two
caveats: (i) as written, the proof covers only real profiles; (ii) passage to arbitrary
band-limited `H^2(Gamma_N)` elements is not justified (§9). Neither caveat affects the
paper's intended `N/2` statement for smooth test functions, but both must be addressed
in a publication-level proof.

**S1 (sharpness).** The `v_N` half is **PROVED exactly** and independently confirmed
numerically. The "for every `e^Xi>N/2`" half is **not proved in the note** (numerics on
one profile at one `N` only); it is nevertheless true and has a short rigorous proof
(§7: lower-edge concentration for `N/2<e^Xi<N`, `v_N` for `e^Xi>=2N/3`). So the
threshold `N/2` is correct and sharp.

**Grand verdict.** The mathematical content of the note — closed form, `N/2` threshold,
sharpness, `v_N=-c_phiS(N)` — is **correct**. The note is **not yet a complete,
self-contained proof as written**: the complex-`hhat` error is a genuine
theorem-level flaw (though repairable), the Lemma A repair is missing one domination
argument, Theorem 2 is numerical, and the `H^2` extension is unproved. The scripts are
consistent with all claimed numbers (with the documentation errors listed in §10).
The claim in the update note that the `N/2` result is "proved" is **premature but
correctable**; it should be downgraded to "proved for smooth real profiles; complex case
by the sesquilinear reduction; sharpness by the edge-concentration argument".

---

## 13. Minimal repair list (to make the note a complete proof)

1. **Replace `F`** by `F_h(A)=Q_A(h,h)` (sesquilinear; §6) or restrict the theorem to
   real `hhat`. Prove `F_h in C_c^\infty`, `supp subset [0,2e^Xi]`, `int F_h=0` for
   the mixed functional (the last is `2ReK-|J|^2=0`).
2. **Lemma A(iii):** replace `C sup|F| L_j\log L_j` by
   `C_1\log(eL_j)(sup|F|+TV(F))`, uniform in `eps` (Abel summation; tail note Lemma 4.1);
   fix `eta_eps` to `eta_eps^+` in the absolute-convergence bound; add `N^{-w}` to the
   displayed kernel density.
3. **Lemma B/C wording:** `Ftilde` is holomorphic on `Re w>0` with a simple pole at
   `w=0` (not entire); `F not in C_c^\infty(0,inf)`; rapid decay on strips with
   `Re w>=c_0>0` (not on `Re w<=0`). Add the two standard estimates
   `|zeta(c+it)|<<(1+|t|)^{1/2}`, `|P_N(w)|<=P_N(Re w)`, `P_N(w)=sum b_m m^{-w}` for
   `Re w>0`.
4. **Theorem 2:** replace the flat-top numerics by the rigorous edge-concentration
   argument (`N/2<e^Xi<N`) plus `v_N` for `e^Xi>=2N/3` (§7); or provide interval
   arithmetic only as a consistency check, clearly labelled.
5. **§9:** either prove continuity of the band-limited q-form on `hhat in L^2([-Xi,Xi])`
   (the kernel depends only on `t-tau`, so this is a Toeplitz-symbol boundedness
   statement) or restrict the theorem to `C_c^\infty` profiles.
6. **Documentation:** delete the stale `I3/Ffun` bug claim (the delivered script is
   correct; `Ffun` is unused); correct `F(2.5)` to `-7.463112` in the tail note; add the
   `v_N` eta-scale check to the script; make the `§6.2` `W` list match the script;
   state that "agreement 0.1%` is after affine-tail extrapolation.

---

## 14. Line reference index (claim under review)

* T1 statement: lines 20-35, 282-289. Test class/reality: 101-105. `L_x` and `F`: 107-124.
  `Ftilde` "entire": 122. Lemma A repair: 128-190; eps bound: 155-159; DC gap: 176-183.
  Lemma B: 193-213. Lemma C: 215-248. Lemma D: 250-276. Corollary 1: 290-308.
  Theorem 2: 310-327. `v_N`: 331-372. Numerical tables: 376-443.
  Stale `I3` note: 396-401. Classification: 484-503 (H^2 caveat: 502-503).
* Tail note defect being repaired: `K-block-tail-rigorous.md` 289-294 (mass = |integral|);
  correct Abel bound: 440-457.

---

# Addendum (final bounded second pass): review of `K-block-N2-attack-v2.md`

**Referee:** kblock-referee. Date: 2026-12-05. Scope: the six repair items (R1-R5 in v2's
§0 table), the new §5/§6 (H^2 extension, sharpness), Prop. 7.1, and the revised
`scripts/kblock_n2_closed_form.py`. I did not re-review the parts already certified in
the main report. I ran the revised script in full (sections [A]-[G], exit 0) and checked
every numerical table in v2 §8 against its output.

**Verdict table**

| Item | Verdict |
|---|---|
| **R1** sesquilinear `F_h` (Prop. 1(a)-(d)) | **REPAIRED** (verified symbolically and numerically) |
| **R2** Lemma A(iii) uniform Abel bound / dominated convergence / `N^{-w}` | **REPAIRED** (one incorrect intermediate equality; conclusion correct) |
| **R3** `F_h in C_c^inf([0,inf))`, `Ftilde_h` pole at 0 / rapid decay / growth | **REPAIRED** |
| **R4** Theorem 2 sharpness (two cases) | **REPAIRED** (limits, domination, sign, union all check out) |
| **R5** band-limited `H^2` extension (Lemmas E, F, density) | **REPAIRED** (HS exponents and density argument sound) |
| Prop. 7.1 (`v_N` exact), numerical [D], [E], [F], [G] | **UNCHANGED / CORRECT / CONSISTENT** |
| Remaining FALSE/wrong claims | only cosmetic/documentation-level (list below); no mathematical gap found |

**R1 (repaired).** Reading the three Beta terms through the two Euler integrals gives
term 1 `= I_1^h(A) = int x^{-1/2}(x+A)^{-1/2}L^-_x L^+_{x+A}dx`, term 2 `= conj(I_1^h(A))`
(it is the same integral with the two functionals exchanged), and term 3 `= -I_3^h(A)`;
hence `F_h = 2 Re I_1^h - I_3^h` is exactly the single-scale q-form (Prop. 1(a)).
`I_3^h` is real (the substitution `x -> A-x` turns it into its conjugate), so `F_h` is
real; `F_h in C^inf([0,inf))` because `L^{+-}=O(x)` kills the endpoint singularities;
`supp F_h subset [0,2e^Xi]` with `F_h(2e^Xi)=0` (both supports empty) and flatness at
`2e^Xi` inherited from flatness of `hhat` at `+-Xi`; `F_h(0)=2 int|L^+|^2/x dx>0`
(the map `hhat -> L^+` is injective: differentiating the running integral gives
`hhat(u)sum_sigma e^{2sigma u}=0`). Prop. 1(c) is correct: with
`W=x^{-1/2}L^-`, `W^+=x^{-1/2}L^+`, `J=int W`, one gets
`int I_1 = int int_{x<y} W(x)W^+(y)`, `int conj I_1 = int int_{x>y} W(x)W^+(y)`,
`int I_3 = J conj(J)=|J|^2`; the diagonal is null, so `int F_h = |J|^2-|J|^2=0` (Fubini is
legitimate since `intint|WW^+|=(int|W|)^2<infinity`). Prop. 1(d): under
`hhat -> e^{i phi} hhat`, `L^+ -> e^{i phi}L^+`, `L^- -> e^{-i phi}L^-`, so
`L^- L^+` is invariant; the v1 bilinear expression uses `L^-L^-` and rotates by
`e^{-2i phi}`. The numerical check [D] reproduces this: `F_h(1)=-7.361134787` for
`phi=0,pi/4,pi/2` while the bilinear column equals `e^{-2i phi}F_h` to 9 digits. The rest
of the proof uses `F_h` only through Prop. 1(a) (once, in Lemma A Step 1) and through the
scalar properties (b)-(d); no residual use of the v1 bilinear definition was found.

**R2 (repaired, one display fix).** (A.3) with the positive convolution
`eta_eps^+(sigma)=sum e^{-eps n}n^{-sigma}` and `P_N(sigma)<infinity` for every
`sigma>0` is correct, and the absolute summability of the `(j,l)` series against the
contour (Step 1) follows. Step 2 (`eps->0` on the contour) is justified by the uniform
bound `|eta_eps|<=C_sigma(1+|w|)`, the boundedness of `K_-`, `P_N` and the geometric
factor, and Schwartz decay of `h`. Step 3 is now justified: with
`S^{(eps)}(L)=sum_{l<=L}c_l^{(eps)}` one has `|S^{(eps)}(L)|<=B(L)<=C_1 log(eL)`
uniformly in `eps` (the inner alternating partial sum of `e^{-eps n}` lies in `[0,1]`);
Abel summation gives `|inner_j^{(eps)}|<=C_1 log(eL_j)(sup|F_h|+TV(F_h))`, and
`sum_j rho^j2^{-(j+1)}log(eL_j)<infinity` (even at `rho=1`), so dominated convergence
gives `lim_{eps->0}sum_j rho^j2^{-(j+1)}inner_j^{(eps)}=sum_j rho^j2^{-(j+1)}inner_j`.
Step 4 (Abel's theorem for the now absolutely convergent `j`-series) and the `N^{-w}`
normalisation in the regularised kernel are correct. *One displayed equality is wrong:*
line "227" of v2 writes
`|S^{(eps)}(L)| <= sum_{m<=L}b_m floor(L/m) = B(L)`; the equality is false
(`sum b_m floor(L/m) >= B(L)`, and is only `O(L)`). The *conclusion* `|S^{(eps)}(L)|<=B(L)`
is nevertheless true and immediate from `0<=sum_{n<=L/m}(-1)^{n-1}e^{-eps n}<=1`; the
display should simply be corrected to `|S^{(eps)}(L)|<=sum_{m<=L}b_m=B(L)`. This is a
cosmetic fix; the dominated-convergence argument is valid after it.

**R3 (repaired).** `F_h in C_c^inf([0,inf))` and flat at `2e^Xi`; `F_h(0)>0` gives a
simple pole of `Ftilde_h` at `w=0` and holomorphy on `Re w>0` only; the integration by
parts formula
`Ftilde_h(w)=(-1)^K/(w...(w+K-1)) int F_h^{(K)}(A)A^{w+K-1}dA`
is correct, the boundary term at `A=0` vanishes because `Re w>0` and at `A=2e^Xi`
because `F_h` is flat, so `|Ftilde_h(u+iT)|<=C_K(1+|T|)^{-K}` uniformly on compact
`u`-intervals. `eta` is entire (`(1-2^{1-w})zeta(w)`, pole cancelled),
`|eta(u+iT)|<=C(1+|T|)^{1/2}` for `u>=c_0>0`, `P_N` is holomorphic on `Re w>0` and
`|P_N(u+iT)|<=P_N(u)`. The strip `c_0<=Re w<=c` avoids the zeros of `1-rho2^{w-1}`
(real part `1+log_2(1/rho)>c`), so the `c->c_0` shift, the `rho->1` limit
(`|2^{w-1}/(1-rho2^{w-1})|<=2^{c_0-1}/(1-2^{c_0-1})` on `Re w=c_0`, then
`-2^{w-1}/(1-2^{w-1})=1/(1-2^{1-w})`), the residue at `w=1`
(`Ftilde_h(1)N^{-1}P_N(1)=0`), and the termwise inversion at `c_1>1` all go through.
Lemma C is now correct for complex `hhat`.

**R4 (repaired).** Case (i): `hhat_eps=eps^{-1}g((xi+Xi)/eps)` supported in
`[-Xi,-Xi+eps]`, `int hhat_eps=1`. For fixed `x in (0,e^Xi)` and small `eps` the support
lies inside `[-Xi,-log x]`, so `L_eps(x)->sqrt(2pi)x sum_sigma e^{(1+2sigma)(-Xi)}=cx`
with `c>0`; the bound `|L_eps(x)|<=Cx` holds because `e^{(1+2sigma)xi}<=1` on the
support (`xi<=0`) and `int hhat_eps=1`; `L_eps=0` for `x>=e^Xi`. Since
`e^Xi<N`, `I_1^h(N)=0`, so `F_h(N)=-I_3^h(N)`; dominated convergence with
`C^2 x^{1/2}(N-x)^{1/2} in L^1` gives
`F_h(N)->-c^2 int_{N-e^Xi}^{e^Xi}x^{1/2}(N-x)^{1/2}dx<0` (the interval is nonempty and
the integrand positive because `e^Xi>N/2`); `F_h(kN)=0` for `k>=2` since
`kN>=2N>2e^Xi`. The script section [E] confirms the limit: `F_h(N)=` `-1.3152e-1,
-1.4868e-1, -1.5793e-1` for `delta=0.1,0.05,0.02` against the asymptotic
`-1.602901e-1` (my independent Gauss-Legendre value of the constant is `-0.1602901`).
Case (ii): `v_N` is admissible for every `Xi>=log(2N/3)`; Prop. 7.1 gives
`F_{v_N}(N)=-c_phi`, `F_{v_N}(kN)=0` for `k>=2`; hence
`<K_Nv_N,v_N>=-c_phi S(N)!=0`. Since `2N/3<N`, the ranges `(N/2,N)` and
`[2N/3,infinity)` cover all `e^Xi>N/2`. Correct. *Wording nit:* the theorem's
"(real, non-negative)" only holds for the case-(i) profile; `psi` in case (ii) is real
but not necessarily non-negative. No effect on the existence statement.

**R5 (repaired).** Lemma E: on `Gamma_N^2` with `N>=e^8` one has `sigma,sigma'<=1/8` and
`|K_N|<=C(1+|t|)^{-sigma}(1+|tau|)^{-sigma'}(1+|t-tau|)^{1/8+eps}` (Stirling for
`X_1`, convexity for `zeta(1-w)`, boundedness of `P_N`, `Sfrak`); after the weight
`1/((1+s)(1+conj z))` the squared kernel has exponents `-2sigma-2`, `-2sigma'-2`;
`p=2sigma+2>=2`, `q=2sigma'+2>=2`, so
`int(1+|tau|)^{-q}(1+|u+tau|)^{-p}dtau <= C(1+|u|)^{-min(p,q)}` and
`int(1+|u|)^{-min(p,q)+1/4+2eps}du<infinity` (min `-1/4>=7/4>1`). Cauchy-Schwarz gives
the bounded-form bound on `L^2(Gamma_N)`. Lemma F: `|L^{+-}_x|<=C_Ξ x||hhat||_2`, hence
`|I_1^h(A)|,|I_3^h(A)| <= C(A,Xi,N)||hhat||_2^2`, and the RHS of (4.1) is a finite sum
of continuous functionals. The norm comparability
`||h||^2=2pi int|hhat|^2(e^{2alpha xi}+e^{2beta xi})dxi` on the band makes
`hhat -> h` an isomorphism onto the band-limited class, so smooth profiles are dense;
passing to the limit in (4.1) gives it for every band-limited `H^2` element (indeed
every `hhat in L^2([-Xi,Xi])`). Sound. The only hypothesis is `N>=e^8` (the paper uses
`N>e^{10}`); the small-`N` remark in §9 is adequate.

**Prop. 7.1 and numerics.** Prop. 7.1 is unchanged and correct (re-derived: substituting
`u=e^{-xi}/N` and `V/u^2=-(Phi/u)'` gives `L_x=Phi(x/N)` on `(N/3,2N/3)`, `0`
outside; `I_1(N)=0`; `I_3(N)=c_phi`). The revised script reproduces every v2 table:
[A] quadrature validation `8e-11..5e-13`, `int F=-6.66e-15`; [B] the closed-form table
(e.g. `W=7.35`: `-8.886e-10`; `W=7.6`: `-2.5474e-2`); [C] `F_{v_N}(N)=-c_phi`;
[D] phase invariance and `F_bilin=e^{-2i phi}F_h`; [E] the lower-edge table and
`-1.602901e-1`; [F] `K^(20)=-0.3393084805` against `-0.3393092116`; [G] the `W=7.6/8.0`
eta comparisons. No inconsistency with v2 §8 was found.

**Remaining FALSE/imprecise claims (all cosmetic; none affects a theorem).**
1. v2 §2 Step 3: the equality `sum_{m<=L}b_m floor(L/m)=B(L)` is false; use
   `|S^{(eps)}(L)|<=sum_{m<=L}b_m=B(L)` directly (as above).
2. v2 §8.1: "`Ffun` agrees with `F_fft` to `~1e-7` at `A=0.5,1,2.5`" is too strong for
   the delivered default `nq=96`: the actual differences are `~2e-5` relative
   (`~4e-4` absolute) at `A=0.5`, `~5e-6` at `A=1`, `~5e-5` at `A=2.5`. The point that
   `I3/Ffun` are correct (not doubled) is true; the error level should read
   "`~1e-5` relative (quadrature error, improves with `nq`)".
3. v2 Appendix B: the intermediate constants are slightly off (`c=4.2791e-4`,
   `c^2=1.8311e-7`, integral `8.754e5`, vs the quoted `4.274e-4`, `1.827e-7`,
   `8.773e5`); the final limit `-1.6029e-1` is correct (exact `-0.1602901`).
4. Script docstring cross-references: the complex-`hhat` check is section **[D]** (not
   [E]) and the sharpness check is **[E]** (not [G]); v2 line 14's "see §8.4" should be
   "§8.1"; the quoted runtimes differ slightly from v2. Documentation only.

**Overall verdict on v2.** The six referee items are **repaired**. The previously
theorem-level flaw (T1 false for complex `hhat`) is gone: `F_h` is the correct
sesquilinear single-scale q-form, and all later steps use only its scalar properties plus
Prop. 1(a). Lemma A's repair is now a genuine proof (with the one displayed
`floor`-equality to correct). Lemma C crosses `Re w=1` legitimately for complex `hhat`;
Theorem 2 is now rigorous for every `e^Xi>N/2` (two cases, with `2N/3<N`); the
`H^2`/`L^2` extension is proved via a genuine Hilbert-Schmidt bound and density. Thus
**v2 is a complete proof of T1, C1 and S1 modulo the tail note's elementary summatory
bound `B(L)<=C_1 log(eL)` (tail note Theorem 2(a)) and standard analysis (Abel's
theorem, Beta/step identities, `zeta` convexity bound)**, plus the cosmetic fixes above.
The external input is no longer the eta-scale identity itself (v2 re-proves Lemma A) but
only the summatory estimate. I found no remaining mathematical gap.
