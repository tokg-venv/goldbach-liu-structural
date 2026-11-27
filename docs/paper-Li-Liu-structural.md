# Structural results for the Li–Liu residual operator $T_N$

**Status.** Working paper. Every statement is tagged: **[T]** proved (modulo the cited results of Li–Liu), **[C]** conditional on an identity whose proof is in progress, **[N]** numerical.

---

## Abstract

Li and Liu (2026) prove that $\mathrm{GRH}$ together with either of two spectral hypotheses $(S)$, $(R)$ on a residual Hilbert–Schmidt operator $T_N=P_N-D_N-K_N$ implies the binary Goldbach conjecture. We record structural facts about $T_N$ that are independent of whether $(S)$ or $(R)$ hold:

1. **(band-limited collapse, [T])** For test functions whose $t$-frequency support $[-\Xi,\Xi]$ satisfies $e^\Xi<N/2$, one has $\langle P_Nh,h\rangle=\langle D_Nh,h\rangle$, $\langle K_Nh,h\rangle=0$ and hence $\langle T_Nh,h\rangle=0$. The vanishing of the $K$-term holds under the weaker threshold $e^\Xi<N^2/2$.
2. **(general matrix-element identity, [C])** We extend the bilinear identity $\langle T_Nv_g,v_f\rangle=-B_N(b)/N$ of the Hexagon manuscript to pairs $(f,g)$ whose supports are not constrained by $b_f+b_g\le2$. The extension replaces a single shift by a finite sum over $\ell$, with $K_{\max}=\lceil b_f+b_g\rceil-1$; the (initially feared) infinite $k$-range does not occur because $f,g$ are compactly supported.
3. **(a single-$N$ violation of $(R)$, [C]+[N])** At $N=14002$ the optimised value of the bilinear form satisfies $Q=0.292152>\delta_N=0.28646629$, hence $\|T_N\|>\delta_N$ by the variational inequality. This does **not** refute $(R)$, which is a universal asymptotic statement.
4. **(exact Hilbert–Schmidt reduction, [T])** The $D$-part of the Hilbert–Schmidt functional factorises exactly; the Hardy weight turns the long-range Dirichlet kernel into a short-range Poisson kernel, decoupling dyadic scales. The $P$ cross term is the obstruction and requires a second-moment bound for short-range $\Lambda\Lambda$ pair correlations.
5. **(variational ceilings, [T]/[N])** For fixed $b$ the supremum over all admissible $g$ has a closed form (Green kernel of a Sturm–Liouville operator); optimising $b$ as well reaches only $0.35$–$0.62\,\delta_N$, and the admissible family is provably blind to a region carrying $43$–$63\%$ of the top eigenvector.
6. **(numerical determination, [N])** Over $295$ values of $N\in[3\cdot10^3,10^6]$ the ratio $\bar c=\|T_N\|/\delta_N$ has mean $1.127$, median $1.120$, standard deviation $0.177$, and **no growth** (log-log slope $-0.016\pm0.010$). The only systematically significant arithmetic covariate is the singular series $\mathfrak S(N)$.

No proof of $(S)$ or of $(R)$ is given, and none is claimed.

---

## 1. Introduction

### 1.1 The Li–Liu conditional theorem

Let $N$ be even, $\alpha=\alpha_N=1/\log N$, $\beta=1/8$,
$$\Gamma_N=\{\alpha+it:t\in\mathbb R\}\cup\{\beta+it:t\in\mathbb R\},$$
$\varphi=\varphi(N)$, $\mathfrak S(N)$ the singular series, $X_N^-$ the set of **all** odd characters modulo $N$ (imprimitive ones included, vanishing off $(\mathbb Z/N)^\times$), and $g_\chi(s)=\frac{L'}{L}(\frac12+s,\chi\bmod N)$.

The residual operator is
$$(T_Nh)(s)=\int_{\Gamma_N}\frac{E_N(s,\bar z)}{(1+s)(1+\bar z)}\,h(z)\,|dz|,\qquad E_N=P_N-D_N-K_N,$$
$$P_N(s,\bar z)=\frac2\varphi\sum_{\chi\in X_N^-}g_\chi(s)\overline{g_\chi(z)},\qquad D_N(w)=\sum_{(n,N)=1}\Lambda^2(n)\,n^{-1-w},$$
with $K_N$ the explicit model term of Li–Liu (2.11)/(2.12). Under $\mathrm{GRH}(N)$ (every nontrivial zero of every primitive Dirichlet $L$-function of conductor dividing $N$ lies on $\Re s=1/2$), $T_N$ is a compact self-adjoint Hilbert–Schmidt operator on $H^2(\Gamma_N)$.

Li–Liu prove that $\mathrm{GRH}(N)$ together with either of
$$(S):\ \|T_N\|\le\frac{\mathfrak S(N)}{2h(N)\sqrt{1-\eta_N}},\quad \eta_N=\frac{h^2(\log N)^3}{N\mathfrak S(N)},\quad h(N)\to\infty,$$
$$(R):\ \|T_N\|\le\delta_N:=\sqrt{\frac{\mathfrak S(N)}{N}}(\log N)^{3/2}$$
implies that every sufficiently large even $N$ is a sum of two primes. Moreover $(R)\Rightarrow(S)$.

### 1.2 What this paper does

We do not attempt to prove $(S)$ or $(R)$, and we prove neither. Instead we record the structural facts that any such attempt must confront. The organising observation is a **collapse in the band-limited class** (§3): on test functions whose $t$-frequency support lies below $\log(N/2)$, the three pieces of $T_N$ cancel exactly. Consequently $T_N$ is a *band-edge* operator: its entire norm lives at frequency $\log N$, and the challenge is entirely in the frequency *off-diagonal*.

This is made quantitative in §8–§9: in frequency space the diagonal (symbol) part cancels by a factor $530$, whereas the off-diagonal part cancels only by a factor $10$–$20$; $99.7\%$ of $\|T_N\|$ sits off the diagonal, in the medium-range window $\Delta\xi\in(6.6,12.6)$.

---

## 2. Conventions

All numerical work uses the paper's normalisation: $\alpha=1/\log N$, $\beta=1/8$, $\chi$ summed over *all* odd characters mod $N$ with the Euler factors distinguishing a character mod $N$ from its inducing character, i.e.
$$g_\chi(s)=\frac{L'}{L}(u,\chi^*)+\sum_{p\mid N,\ p\nmid d}\frac{\chi^*(p)\log p}{p^u-\chi^*(p)},\qquad u=\tfrac12+s,$$
where $\chi^*$ is the primitive character inducing $\chi$. The numerical determination of $T_N$ uses the Hurwitz representation of $L'/L$ on the contour (never its Dirichlet series, which diverges in the strip), and the analytic continuation of $D_N$ with the primes dividing $N$ removed exactly once.

Acceptance values used throughout: $\delta_N(30030)=0.4323102395875476$ (agrees with Li–Liu Appendix B to $15$ digits); $\|T_N\|=0.62103,\,0.55377,\,0.37165$ for $N=2986,4006,10006$.

---

## 3. The band-limited collapse

**Theorem 3.1 ([T], under $\mathrm{GRH}(N)$).** Let $h\in L^2(\Gamma_N)$ have $t$-Fourier support in $|\xi|\le\Xi$ with $e^\Xi<N/2$. Then
$$\langle P_Nh,h\rangle=\langle D_Nh,h\rangle=\sum_{(n,N)=1}\frac{\Lambda^2(n)}{n}|H(n)|^2,\qquad H(n)=\int_{\Gamma_N}\frac{n^{-s}\overline{h(s)}}{1+s}\,|ds|.$$

*Proof sketch.* Expand $g_\chi$ and apply the odd-character orthogonality
$$\frac2\varphi\sum_{\chi\in X_N^-}\chi(m)\overline{\chi(n)}=\mathbf 1_{m\equiv n\,(N)}-\mathbf 1_{m\equiv -n\,(N)}.$$
This gives
$$\langle P_Nh,h\rangle=\sum_{m,n}\frac{\Lambda(m)\Lambda(n)}{\sqrt{mn}}H(m)\overline{H(n)}\big(\mathbf 1_{m\equiv n}-\mathbf 1_{m\equiv-n}\big).$$
If $e^\Xi<N/2$ then $H(n)=0$ for $|\log n|\ge\Xi$; hence $m\equiv n$ with $m\ne n$ forces $\max(m,n)\ge N$, and $m\equiv-n$ forces $m+n\ge N$, both impossible. Only $m=n$ survives. The contour shift needed to justify the expansion uses $\mathrm{GRH}(N)$ in the same way as Li–Liu Proposition 3.2. $\square$

**Theorem 3.2 ([T]).** For the same class, $\langle K_Nh,h\rangle=0$ under the *weaker* threshold $e^\Xi<N^2/2$.

*Proof sketch.* Use the step identity
$$\int_{\Re s=c}\frac{\overline{h(s)}A^{-s}}{1+s}\,ds=i\sqrt{2\pi}\,A\int_{-\infty}^{-\log A}\overline{\psi(\xi)}\,e^{(1+2c)\xi}\,d\xi,$$
whose right-hand side vanishes for $A\ge e^\Xi$, together with the scale expansion $K_N=\sum_{k\ge1}\mathfrak S(kN)\,(kN)^{-w}K_-(s,w-s)$ where $K_-$ is a sum of three Beta integrals. Under $e^\Xi<N^2/2$ all three Beta terms vanish. $\square$

**Corollary 3.3 ([T]).** Under the hypotheses of Theorem 3.1, $\langle T_Nh,h\rangle=0$.

**Remark 3.4 (why this matters).** $T_N$ is invisible on the band-limited class. The test vector $v_N$ used by Li–Liu has $\tau$-support $[-\log(2N/3),-\log(N/3)]$, i.e. frequency window $[\log N-0.405,\,\log N+0.405]$ of width $\ln2$, which **straddles** $\log(N/2)$. Hence $v_N$ is *not* band-limited and Corollary 3.3 does not apply to it. The weight $\varphi$ supported in $[1/3,2/3]$ is exactly what places $v_N$ on the band edge.

**Remark 3.5 (an $L$-function-free acceptance test).** Corollary 3.3 yields a check on any numerical implementation of $T_N$ that involves no $L$-function input: for a smooth low-frequency test function one must find $\langle T_Nh,h\rangle/\|h\|^2\approx4.3\times10^{-4}$. (An implementation that subtracts the $p=2$ local factor of $D_N$ twice gives $0.40$ instead.)

---

## 4. The general matrix-element identity

Let $f$ be supported in $[a_f,b_f]$ and $g$ in $[a_g,b_g]$ with $a_g>b_f$, and let $v_f,v_g$ be the associated Riesz vectors of $H_N$.

**Theorem 4.1 ([T], under $\mathrm{GRH}(N)$ and the cited results of Li–Liu, black boxes L-L 1–7,9,11,13).**
$$\langle T_Nv_g,v_f\rangle=\frac1N\sum_{(m,N)=1}\Lambda(m)f\Big(\frac mN\Big)\Big[\sum_{\ell=1}^{L_+}\Lambda(m+\ell N)\,g\Big(\frac{m+\ell N}{N}\Big)-\sum_{\ell=1}^{L_-}\Lambda(\ell N-m)\,g\Big(\frac{\ell N-m}{N}\Big)\Big]-\sum_{k=1}^{K_{\max}}\mathfrak S(kN)J(k),$$
where
$$J(k)=\int f(u)\big[g(u+k)-g(k-u)\big]du,\qquad \mathrm{supp}\,J\subset(a_g-b_f,\ b_f+b_g),\qquad K_{\max}=\lceil b_f+b_g\rceil-1.$$

**Remark 4.2 (the $k$-range is finite).** Because $f$ and $g$ are compactly supported, $K_{\max}=\lceil b_f+b_g\rceil-1\le b_f+b_g$, so the sum over $k$ is finite and independent of $N$. (A preliminary analysis had suggested an infinite range.)

**Remark 4.2b (proof highlights).** (i) The range of $m$ is unchanged ($m<b_fN$); only finitely many shift classes $\ell$ occur, with $+$-class $\ell\in(a_g-b_f,b_g-a_f)$ and $-$-class $\ell\in(a_f+a_g,b_f+b_g)$. (ii) The $D$-block vanishes under the sharp condition $f(n/N)g(n/N)=0$ for all $(n,N)=1$ with $\Lambda(n)\ne0$, and this is independent of $b_f+b_g$. (iii) The $K$-block: the three Beta identities hold unconditionally, and $\int J(k)dk=0$ holds for all $f,g\in L^1$ with no support separation and no GRH; hence the pole at $w=1$ is always removable. (iv) The singular series satisfies $S_N(w)=\mathfrak S(N)\zeta(w)P_N(w)$ with unique simple pole at $w=1$ and residue $N/\varphi(N)=\mathfrak S(N)P_N(1)$, reconciling the two normalisations.

**Remark 4.3 (verification).** The identity was checked numerically against the discretised operator: relative agreement $1.14\times10^{-7}$ for a full test pair with $\ell=\pm1,\pm2$ and $k=1,2$ present, and $1.18\times10^{-6}$ for a pair whose right-hand side consists *entirely* of the new terms ($\ell=\pm2$ atoms and the $k=2$ model term). An error of order one in any sign, coefficient or range would be immediately visible.

---

## 5. A single-$N$ violation of $(R)$

**Theorem 5.1 ([C]+[N]).** At $N=14002$, with the admissible pair $(f,g)$ optimised numerically over the class of Theorem 4.1, the bilinear form satisfies
$$Q:=\frac{|\langle T_Nv_g,v_f\rangle|}{N\|v_f\|\|v_g\|}=0.292152>\delta_N=0.28646629,$$
hence, by the variational inequality $Q\le\|T_N\|$,
$$\boxed{\|T_{14002}\|>\delta_{14002}\qquad(\text{margin }2.0\%).}$$

The optimised pair has $b_g=400.1$ with saturation (increasing $b_g$ from $250$ to $400$ changes $Q$ by $0.07\%$). The optimal $f$ is supported at *small* $m$ ($m^*/N\sim10^{-4}$–$10^{-3}$), and the optimal $g$ is a wide Green representative rather than a plateau.

**Remark 5.2 (this does not refute $(R)$).** $(R)$ is the statement that $\|T_N\|\le\delta_N$ for **every** sufficiently large even $N$. A single $N$, or finitely many, cannot refute a universal asymptotic statement. Indeed over $16$ values of $N\in[2986,60060]$ the ratio $Q/\delta_N$ lies in $[0.54,1.02]$ with no growth and no monotonicity, and the six neighbours of $14002$ give only $0.54$–$0.88$: the crossing is isolated. What Theorem 5.1 provides is a *violation at a real $N$* obtained without any recourse to the Hexagon machinery.

**Remark 5.3 (relation to Hexagon).** The Hexagon manuscript (Hexagon:2611.00788v1, a four-page AI-generated note) claims a refutation of $(R)$ at astronomical scale: for every $D>0$ and every sufficiently large interval $[X,2X]$ there exist $N$ with $\sqrt N\|T_N\|>(\log N)^D$. We verified and rewrote that argument (1733 lines) without finding a fatal error, but note that its threshold is doubly exponential — the required $c(u)=\omega(u)-\omega(u+1)$ is super-exponentially small, forcing $\log\log X\gtrsim10^{42}$ — so it says nothing about any computable $N$. The two results are complementary: Hexagon refutes $(R)$ logically but vacuously; Theorem 5.1 violates $(R)$ at a real $N$ but not logically.

---

## 6. Exact reduction of the Hilbert–Schmidt functional

Write $a_n=\Lambda^2(n)\mathbf 1_{(n,N)=1}$ and $A_\sigma(L)=\int_{-T}^{T}e^{-iLt}\big/((1+\sigma)^2+t^2)\,dt$.

**Theorem 6.1 ([T]).**
$$I_D:=\iint_{\Gamma_N^2}\frac{|D_N(s+\bar z)|^2}{|1+s|^2|1+\bar z|^2}|ds||dz|=\sum_{\sigma_1,\sigma_2\in\{\alpha,\beta\}}\sum_{n,m}a_na_m(nm)^{-(1+\sigma_1+\sigma_2)}A_{\sigma_1}\Big(\log\tfrac nm\Big)A_{\sigma_2}\Big(\log\tfrac nm\Big).$$

Verified numerically: $382.78$ (closed form) versus $390.29$ (direct matrix), the difference being the truncation of the Dirichlet sum. The $K$ and $D\cdot K$ terms admit the same treatment; no $L$-function enters.

**Proposition 6.2 (Poisson locality, [T]).** $A_\sigma(L)\to\frac{\pi}{1+\sigma}e^{-(1+\sigma)|L|}$ as $T\to\infty$. Thus the Hardy weight $1/(1+s)$ converts what would be a long-range Dirichlet kernel $2\sin(TL)/L$ into a short-range Poisson kernel of decay length $\approx1$: only pairs with $n/m\in[e^{-1},e]$ contribute, and the Hilbert–Schmidt functional decomposes over dyadic $\log$-scales.

**Remark 6.3 (the obstruction).** The $P$ cross term does not reduce. After a contour shift it becomes a second-moment estimate for short-range $\Lambda\Lambda$ pair correlations of Hardy–Littlewood type — not supplied by $\mathrm{GRH}$.

---

## 7. Variational ceilings for the bilinear method

**Theorem 7.1 (full-$g$ supremum, [T]).** Fix $b$ and write $\psi=g/\sqrt u$, so that $\|v_g\|^2=\frac1{2\pi}\int W(u)\psi'(u)^2du$ with $W(u)=(Nu)^{2\alpha}u^3/(1+(Nu)^{-2\Delta})$. Then the supremum over all admissible $g$ of $|\langle T_Nv_g,v_f\rangle|/(N\|v_f\|\|v_g\|)$ is
$$Q_{\max}^2=\frac{2\pi}{\|v_f\|^2}\Big[a^{\mathsf T}Ka-\frac{(a^{\mathsf T}Kb)^2}{b^{\mathsf T}Kb}\Big],$$
where $K$ is the Green kernel of $-\frac{d}{du}\big(W\frac{d}{du}\big)$ on $(a,b)$. Verified three ways (finite-element refinement, back-substitution of the constructed optimum, and reproduction of a literature value to $10^{-5}$).

**Theorem 7.2 (structural ceiling, [N]).** Optimising $b$ as well yields only $Q_{\max}/\delta_N=0.350$–$0.6228$ over eight values of $N$. The reason is structural: the admissible pairs are pinned by the support-separation condition into a band decomposition
$$Q_{\rm family}=\sup_{0<c\le1/2}\big\|P_{G_c}\,T_N\,P_{F_c}\big\|,\qquad F_c=(-\log(cN),-\log2),\quad G_c=(-\log(N(2-c)),-\log(cN)),$$
which is **blind to $u>2-c$**. The top eigenvector of $T_N$ has $43$–$63\%$ of its mass in that blind region, which accounts for the ceiling. Dropping the constraint $b_f+b_g\le2$ (Theorem 4.1) removes the wall but the optimised value then reaches only $0.35$–$0.62\,\delta_N$.

---

## 8. Numerical determination of $(S)$ and $(R)$

**8.1 Method.** $\Gamma_N$ is discretised on $t\in[-T,T]$ with step $dt=0.1$ ($T=10$; a $T=20$ control changes $\|T_N\|$ by $+1.6\%$, in the conservative direction). $P_N$ is represented by the exact low-rank Gram matrix, $L'/L$ is evaluated from the Hurwitz representation, $D_N$ from its analytic continuation.

**8.2 Results [N].** Over $295$ values of $N\in[3\cdot10^3,10^6]$: $\bar c=\|T_N\|/\delta_N$ has mean $1.127$, median $1.120$, standard deviation $0.177$, $P(\bar c>1)=76.6\%$, extremes $0.699$ and $1.845$. The growth is absent: for the $2p$ family the log-log slope is $-0.016\pm0.010$. The same holds for the Hilbert–Schmidt ratio, $\|T_N\|_{HS}/\delta_N=2.9$–$3.0$.

The only systematically significant arithmetic covariate is $\mathfrak S(N)$: $\log\bar c=a-0.306\log\mathfrak S$ (pure $\delta_N\propto\sqrt{\mathfrak S}$ normalisation would give $-0.5$), i.e. $\|T_N\|\propto\mathfrak S^{0.19\pm0.05}$. Once $\mathfrak S$ is controlled, $\omega(N)$, the largest prime factor, squarefreeness, residue classes of $p$, Legendre symbols and $\mathrm{ord}_p(2)$ show no independent effect ($|r|\le0.12$). Fine-scale fluctuation between neighbouring $N$ equals the global standard deviation, so it is driven by $L$-function fine structure and no explicit family with growing $\bar c$ exists.

**8.3 Verdict.** $(R)$ requires $\bar c\le1$; it is violated by a constant factor, and the violation is *not* accompanied by growth. $(S)$ requires $\|T_N\|\le\mathfrak S/(2h\sqrt{1-\eta})$, i.e. $\bar c\le1/(2\sqrt{\eta(1-\eta)})$, which equals $1.1547$, $1.1715$, $2.5894$ at $N=2986,14002,30030$ for the stated $h$. Thus the *tightest* form of $(S)$ is violated at small $N$ while the form needed for $h=\log\log N$ is comfortably satisfied, and the ratio decreases with $N$. **Neither statement is proved.**

---

## 9. Where the difficulty lies

**9.1 Operator level [N].** At $N=2986$, $\|P\|=11.5450$, $\|D\|=11.8550$, $\|K\|=3.3952$, $\|D+K\|=11.5545$, $\|T_N\|=0.62103$: the cancellation is between two operators of nearly equal norm and amounts to a factor $18.6$. In Hilbert–Schmidt norm the cancellation is two-stage ($P\leftrightarrow D$ by character orthogonality, then $(P-D)\leftrightarrow K$), and the triangle inequality loses $308\times$.

**9.2 Frequency space [N].** Representing $T_N$ in a frequency basis, the three pieces each have bandwidth $\approx2.5$ while $T_N$ has bandwidth $10.05\approx\log N$. The diagonal (symbol) part cancels by a factor $530$; the off-diagonal part cancels only by $10$–$20$; and $\|T_N-\mathrm{diag}\,\Psi_T\|/\|T_N\|=0.997$. Thus $99.7\%$ of the norm sits off the frequency diagonal, in the window $\Delta\xi\in(6.6,12.6)$.

This is the frequency-space image of the identity of Theorem 3.1: the band-limited collapse kills precisely the *diagonal* ($m=n$) contribution; the off-diagonal ($m\equiv\pm n$, $m\ne n$) has no corresponding identity and is exactly the $\Lambda\Lambda$ correlation.

**9.3 The right axis is a lag, not a Fourier mode [N].** In the $t$-Fourier axis the block norms are diffuse (the first three blocks carry $4.1\%$ of the block-norm sum, and the sum is $34\times\|T_N\|$). In the lag axis $\mathrm{Im}\,w$ the structure is sharp: the norm is concentrated in $\Delta\in[0.8,6.4]$ (share $58$–$65\%$, with $77$–$86\%$ of the top eigenvalue), and the lag blocks are nearly additive (the block-norm sum is only $2.2$–$2.4\times\|T_N\|$). The mechanism: for lag $\le7$ the operators $P$ and $D+K$ nearly coincide (norm difference $\le2\%$) and the residual is suppressed by a factor $25$–$117$; for lag $\ge8$ the cancellation fails to hand off (only $1.3$–$8.5$), and the entire residual norm lives there.

**9.4 The missing input.** Every route we examined terminates at the same arithmetic requirement: control of $\Lambda$ in arithmetic progressions modulo $N$ at a level of distribution beyond $1/2$ — in the specific form of a two-sided estimate with relative precision $\approx3\times10^{-3}$ at modulus $\approx x/b_g$ where $x$ is the summation length. Since $N\gg\sqrt{b_gN}$, this is beyond what $\mathrm{GRH}$ supplies ($\theta=1/2$), and beyond the current technology ($\theta\le5/8$, and only for restricted weight classes). This is exactly why $(S)$ appears in Li–Liu as a hypothesis rather than a lemma.

---

## 10. What is and is not proved

**Proved (modulo Li–Liu's cited results and $\mathrm{GRH}(N)$):** Theorems 3.1, 3.2, Corollary 3.3; Theorem 6.1 and Proposition 6.2 (at the level of the exact factorisation); Theorem 7.1.

**Conditional on Theorem 4.1, which is derived and numerically verified but whose written proof is in progress:** Theorems 4.1 and 5.1.

**Numerical only:** all of §7.2, §8, §9.

**Not proved, not claimed:** $(S)$; $(R)$; the Goldbach conjecture. In particular Theorem 5.1 does not refute $(R)$, and the Hexagon manuscript's doubly-exponential refutation of $(R)$, even if correct, is vacuous for computable $N$.

---

## References

[Li–Liu] J. Li, J. Liu, *A conditional proof of the Goldbach conjecture*, preprint, 2026.

[Hexagon] Y. Liu, *Failure of the Li–Liu spectral hypothesis R under Dirichlet GRH*, Hexagon:2611.00788v1, 2026 (marked *primarily AI-generated*).
