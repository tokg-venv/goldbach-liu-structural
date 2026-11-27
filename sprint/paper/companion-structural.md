# A companion note: structural facts about the Li–Liu residual operator

**Companion to** `sprint/paper/note.md` (band-limited cancellation identity).
**Status.** Structural note. Every statement is tagged: **[P]** rigorous (modulo the same Li–Liu inputs as the main note), **[N]** numerical, **[C]** correction of an earlier mis-statement.

---

## Abstract

For the residual operator $T_N=P_N-D_N-K_N$ of the Li–Liu conditional approach to Goldbach we record structural facts that are independent of whether the spectral hypotheses $(S)$ or $(R)$ hold. Specifically: (i) the band-limited cancellation is an **operator-block** statement, not merely a quadratic-form one; (ii) the norm of $T_N$ is not carried by the high-frequency block but by the **low–high coupling block**, so estimating the high-frequency block alone can capture at most $20$–$40\%$ of $\|T_N\|$; (iii) the Hilbert–Schmidt integrand admits an **exact factorization** in which the Hardy weight turns the long-range Dirichlet kernel into a short-range **Poisson kernel**, decoupling dyadic scales; (iv) the residual mass sits in a **medium-range correlation window** $\Delta\in(0.8,6.4]$, not near the diagonal; (v) the bilinear ("matrix-element") method is **capped a priori** by $\|T_N\|$ itself, so it can never produce the $(\log N)^D/\sqrt N$ that the Hexagon mechanism needs. None of these facts proves or disproves $(S)$ or $(R)$.

---

## 1. Setting

Let $N$ be even, $\alpha=1/\log N$, $\beta=1/8$, $\Gamma_N=\{\alpha+it\}\cup\{\beta+it\}$, $\varphi=\varphi(N)$, $X_N^-$ the odd characters mod $N$ (imprimitive included, vanishing off $(\mathbb Z/N)^\times$), $g_\chi=\frac{L'}{L}(\frac12+s,\chi\bmod N)$, and

$$T_Nh(s)=\int_{\Gamma_N}\frac{E_N(s,\bar z)}{(1+s)(1+\bar z)}h(z)|dz|,\qquad E_N=P_N-D_N-K_N,$$

$$P_N(s,\bar z)=\frac2\varphi\sum_{\chi\in X_N^-}g_\chi(s)\overline{g_\chi(z)},\qquad D_N(w)=\sum_{(n,N)=1}\Lambda^2(n)n^{-1-w},$$

$K_N$ as in (2.11)/(2.12). Under $\mathrm{GRH}(N)$, $T_N$ is compact self-adjoint Hilbert–Schmidt on $H^2(\Gamma_N)$.

**Numerical conventions.** $\alpha=1/\log N$, $\beta=1/8$, $T=10$, $dt=0.1$ unless stated; $D_N$ computed via the analytic continuation with the primes dividing $N$ removed exactly once **[C: an earlier pipeline subtracted the $p=2$ local factor twice, injecting a spurious $N$-independent Hankel term of norm $1.224$–$1.275$]**; $L'/L$ from the true contour (Hurwitz representation), never from the Dirichlet series. Baselines: $\|T_N\|=0.62103,\,0.55377,\,0.37165$ for $N=2986,4006,10006$; $\delta_{30030}=0.4323102395875476$ (agrees with Li–Liu Appendix B to 15 digits).

---

## 2. Block-level collapse **[N]**

Split the discretised matrix exactly as $M=M_P+M_{-D}+M_{-K}$ (identity verified to $2.7\times10^{-16}$) and partition by band-limited / high-frequency ($L/H$):

$$\|P_{LL}-D_{LL}\|/\|P_{LL}\|\le10^{-4},\qquad \frac{\|K_{LL}\|}{\|P_{LL}\|}=0.5\text{–}0.7\%,\qquad \frac{\|T_{LL}\|}{\|P_{LL}\|}=0.08\text{–}0.13\%.$$

At $T=20$, $K_{LL}$ drops to $0.12\%$. Thus the band-limited cancellation of the main note holds **as an operator block**, not only as a quadratic form. This also yields an **$L$-function-free acceptance test** for any implementation of $T_N$: a smooth low-frequency test function must give $\langle T_Nh,h\rangle/\|h\|^2\approx4.3\times10^{-4}$; the buggy $p=2$ version gives $0.40$.

---

## 3. The norm lives in the low–high coupling block **[N]**

| $N$ | $\|T_{LL}\|$ | $\|T_{HH}\|$ | $\mathbf{\|T_{LH}\|}$ | $\|T_N\|$ |
|---|---|---|---|---|
| 2986 | 0.015 | 0.378 | **0.506** | 0.621 |
| 4006 | 0.014 | 0.280 | **0.478** | 0.554 |
| 10006 | 0.010 | 0.196 | **0.327** | 0.372 |

For the top eigenvector, $q_{LL}\approx10^{-4}$ (consistent with §2), while

$$\frac{|q_{LH}|}{|\lambda|}=62\%,\,78\%,\,79\%,\qquad \frac{|q_{HH}|}{|\lambda|}=38\%,\,22\%,\,21\%.$$

> **Even a complete proof for the high-frequency block captures at most $20$–$40\%$ of $\lambda$.** **[C]** The frequently quoted figure "91% of the top eigenvector lives at $|\xi|>\log 97$" is specific to the configuration $N=194$, $\alpha=0.06$; at the paper's normalisation the fraction is $60$–$69\%$.

A related test: since $P$ is not negligible at high frequency ($\|P\|_{\rm high}/\|(D{+}K)\|_{\rm high}=1.013,\,1.007,\,1.006$), the reduction "$T\approx-(D+K)$ at high frequency" **fails**; $T$'s smallness is the $1$–$7\%$ cancellation of two comparable pieces. Moreover $\|D+K\|_{\rm high}\asymp0.7\log N$, so $\|D+K\|_{\rm high}/\delta_N=11.97,13.34,18.97$ **grows** like $\sqrt N/\sqrt{\log N}$: no constant bound.

---

## 4. Exact factorization of the Hilbert–Schmidt integrand **[P]**

Write $a_n=\Lambda^2(n)\mathbf 1_{(n,N)=1}$ and $A_\sigma(L)=\int_{-T}^{T}\frac{e^{-iLt}}{(1+\sigma)^2+t^2}\,dt$. Then

$$I_D:=\iint_{\Gamma_N^2}\frac{|D_N(s+\bar z)|^2}{|1+s|^2|1+\bar z|^2}|ds||dz|=\sum_{\sigma_1,\sigma_2\in\{\alpha,\beta\}}\ \sum_{n,m}a_na_m(nm)^{-(1+\sigma_1+\sigma_2)}A_{\sigma_1}\!\Big(\log\tfrac nm\Big)A_{\sigma_2}\!\Big(\log\tfrac nm\Big).$$

Verified numerically: $382.78$ (closed form) vs $390.29$ (direct matrix), ratio $0.981$ (difference is the $X=2\times10^6$ truncation). The $K$ and $D\cdot K$ terms admit the same treatment; no $L$-function enters.

### 4.1 Poisson locality

$$A_\sigma(L)\ \xrightarrow{T\to\infty}\ \frac{\pi}{1+\sigma}e^{-(1+\sigma)|L|}.$$

Without the Hardy weight $1/(1+s)$ the kernel would be the long-range Dirichlet kernel $2\sin(TL)/L$; the weight converts it into a **short-range Poisson kernel** with decay length $1/(1+\sigma)\approx1$. Hence only pairs with $n/m\in[e^{-1},e]$ contribute, and the Hilbert–Schmidt norm **decomposes over dyadic $\log$-scales**. (The Lorentzian-to-Poisson transform is standard; what is recorded here is that the Hardy weight is exactly what makes the HS functional local.)

The obstacle is the $P$ cross term, which after a contour shift (using $\mathrm{GRH}$) becomes a second-moment estimate for short-range $\Lambda\Lambda$ pair correlations of Hardy–Littlewood type — **not** supplied by $\mathrm{GRH}$.

---

## 5. Where the residual mass sits: a medium-range window **[N]**

Dyadic $\Delta$-decomposition (integer-lag bands, coverage check $\sum=1.000000$; the exact split of §2 gives the kernel to $5.6\times10^{-15}$):

| region | share of $I_E=\|T_N\|_{HS}^2$ |
|---|---|
| $\Delta\le0.4$ (near diagonal) | **$2.9$–$4.5\%$** |
| $\Delta\in(0.8,6.4]$ (medium range) | **$63$–$78\%$** ($\approx65\%$ after $T$-convergence) |
| $>12.8$ | edge artefact |

Three-band absolute contributions change by $<0.1\%$ when $T$ is doubled from $20$ to $40$, and $99.9\%$ lies inside the $t$-window: the window is intrinsic, not a truncation artefact.

**Mechanism: a failed hand-off between the two cancellations.** For $\Delta\lesssim1.6$ one has $P\approx D$ (correlation $\rho_{PD}\ge0.88$). For $\Delta\in(1.6,6.4]$ the $P$ mass dominates the $D$ mass ($I_P=1.13/0.78$ vs $I_D=0.48/0.12$), $\rho_{PD}$ collapses to $0.69/0.40$, and $K$ takes over only partially ($\rho_{PK}=0.34/0.55$). Consequently **only about $50\%$ of the local $P$ mass is cancelled** ($I_E/I_P=0.48/0.54$).

**Correction to earlier numbers [C]**: extrapolating $I_N$ in $1/T$ gives $I_\infty\approx2.32$ (the $T=10$ value $1.92$ underestimates by $17\%$), hence $\|T_N\|_{HS}/\delta_N\approx3.2$ (not $2.92$) and a triangle-inequality loss of $308\times$ (not $369\times$). The direction of every conclusion is unchanged.

---

## 6. A priori ceiling for the bilinear ("matrix-element") method **[P]**

For Riesz vectors $v_f,v_g$ one has the identity (verified numerically to $5.2\times10^{-17}$)

$$\langle T_Nv_g,v_f\rangle=\frac1N\sum_{(m,N)=1}\Lambda(m)b(m)\big[g(1+\tfrac mN)\Lambda(N+m)-g(1-\tfrac mN)\Lambda(N-m)\big]-\mathfrak S(N)J(1),$$

$$J(1)=\int f(u)\big[g(1+u)-g(1-u)\big]du .$$

Hexagon uses $g\equiv1$ (then $J(1)=0$). For fixed $b$ and all admissible $g$ the supremum of $|\langle T_Nv_g,v_f\rangle|/(N\|v_f\|\,\|v_g\|)$ has the closed form

$$Q_{\max}^2=\frac{2\pi}{\|v_f\|^2}\Big[a^{\mathsf T}Ka-\frac{(a^{\mathsf T}Kb)^2}{b^{\mathsf T}Kb}\Big],\qquad K=\text{Green kernel of }-\tfrac{d}{du}\big(W\tfrac{d}{du}\big),$$

$W=(Nu)^{2\alpha}u^3/(1+(Nu)^{-2\Delta})$; verified three ways (FEM refinement, back-substitution, reproduction of the literature value $0.050661$ to $10^{-5}$).

**Numbers.** Optimising $g$ alone buys only $2.7$–$2.9\times$ over $g\equiv1$ (a geometric constant independent of $N,\alpha,b$); optimising $b$'s support geometry buys $1.0$–$12.5\times$. The best value reached is $Q_{\rm best}/\delta_N=0.050$–$0.184$. Even with $J(1)=0$ dropped, the supremum stays below $\delta_N$. The power-law is $Q\propto\log N/\sqrt N$ (slope $-0.57$), reflecting that the arithmetic signal comes from only $\sim N/(\log N)^2$ sparse atoms.

**Hard ceiling.** By Cauchy–Schwarz,
$$Q(b,g)\ \le\ \|T_N\| .$$
Since $\|T_N\|/\delta_N=1.16$–$1.30$ with no growth over $295$ values of $N$, **no choice of $(b,g)$ can make the matrix-element method produce more than $\approx1.3\,\delta_N$**. Hexagon's asymptotic claim $\sqrt N\|T_N\|>(\log N)^D$ requires $(\log N)^D/\sqrt N$, which exceeds $\delta_N$ by $\sqrt{\log N/\mathfrak S}$ and grows. The matrix-element mechanism is therefore closed **quantitatively**, independently of its doubly-exponential threshold and of the quantifier issue.

---

## 7. Numerical verdict on $(S)$ and $(R)$ **[N]**

Over $295$ values of $N\in[3\times10^3,10^6]$, $\bar c=\|T_N\|/\delta_N=1.127$ (mean), $1.120$ (median), std $0.177$, $P(\bar c>1)=76.6\%$, with **no growth** (log-log slope $-0.016\pm0.010$ for the $2p$ family). The only systematically significant arithmetic covariate is $\mathfrak S(N)$: $\log\bar c=a-0.306\log\mathfrak S$ (pure $\delta_N\propto\sqrt{\mathfrak S}$ normalisation would give $-0.5$), i.e. $\|T_N\|\propto\mathfrak S^{0.19\pm0.05}$. Once $\mathfrak S$ is controlled, $\omega(N)$, the largest prime factor, squarefreeness and residue classes of $p$ show no independent effect ($|r|\le0.12$). Fine-scale fluctuation between neighbouring $N$ equals the global standard deviation, so it is driven by $L$-function fine structure, and no explicit family with growing $\bar c$ exists.

Consequently: $(R)$ is violated by a **constant factor** ($\bar c\approx1.13>1$) rather than by a growing one; the tightest form of $(S)$ ($\Theta=1.1547$ at $\eta=1/4$) is marginal, while the form actually needed by Li–Liu ($h=\log\log N$, $\Theta\approx2.55$) is comfortably satisfied. **Neither statement is proved.**

---

## 8. The general identity and a single-$N$ violation **[P·conditional]/[N]**

The ceiling of §7 is an artefact of the hypothesis $b_f+b_g\le2$ that the classical identity requires. Dropping it (take $f$ narrow on the left, $g$ wide on the right, $a_g>b_f$), one obtains

$$\langle T_Nv_g,v_f\rangle=\frac1N\!\!\sum_{(m,N)=1}\!\!\Lambda(m)f\Big(\tfrac mN\Big)\Big[\sum_{\ell=1}^{L_+}\Lambda(m+\ell N)\,g\Big(\tfrac{m+\ell N}{N}\Big)-\sum_{\ell=1}^{L_-}\Lambda(\ell N-m)\,g\Big(\tfrac{\ell N-m}{N}\Big)\Big]-\sum_{k=1}^{K_{\max}}\mathfrak S(kN)J(k),$$

$$J(k)=\int f(u)\big[g(u+k)-g(k-u)\big]du,\qquad \mathrm{supp}\,J\subset(a_g-b_f,\,b_f+b_g),\qquad K_{\max}=\lceil b_f+b_g\rceil-1 .$$

Here $K_{\max}$ is **finite** (a point that was initially mis-stated as unbounded), and $\int J=0$ holds unconditionally, so the pole at $w=1$ is always removable. The three "walls" of §7 (blind zone $u>2-c$, band splitting, $g$-window incompatibility) are all products of the condition $b_f+b_g\le2$; dropping it turns the family into a **single-cutpoint cross-block** supremum.

**Verification.** With smooth $f,g$ and $\ell=\pm1,\pm2$, $k=1,2$ all present: RHS vs $LHS$ computed from the discretised operator agree to $1.14\times10^{-7}$; for a pair whose RHS is **entirely** the new terms ($\ell=\pm2$ atoms and the $k=2$ model term) the agreement is $1.18\times10^{-6}$ — an $O(1)$ error in any sign, coefficient or range would be immediately visible. The residual scales as $dt^4$ and is unchanged between $T=60$ and $T=80$, so it is a discretisation error, not a systematic bias of the identity.

**A single-$N$ violation.** At $N=14002$ the optimised value is $Q=0.292152$ against $\delta_N=0.28646629$, i.e. $Q/\delta_N=1.01985$ and $Q/\|T_N\|=0.8639$; by the variational inequality $Q\le\|T_N\|$,
$$\|T_N\|>\delta_N\qquad(\text{margin }2.0\%).$$
This is the first violation of $(R)$ that does **not** rely on the Hexagon manuscript.

**It is not a refutation of $(R)$.** $(R)$ is a universal asymptotic statement. Over $16$ values of $N\in[2986,60060]$ one finds $Q/\delta_N\in[0.54,1.02]$ with no growth and no monotonicity, and the six neighbours of $14002$ give only $0.54$–$0.88$: the crossing point is isolated. The capture ratio $Q/\|T_N\|$ does increase with $N$ (from $0.65$ to $0.86$, reaching $0.963$ at $N=60060$), but whether a given $N$ crosses $\delta_N$ is governed by the arithmetic fluctuation of $\|T_N\|/\delta_N$.

**Correction.** An earlier implementation of the singular series failed to strip the factor $2$ first, so for even $N$ the largest prime factor was omitted and $\delta_N(30030)$ came out as $0.4224405752$ instead of $0.4323102395875476$ (a $2.3\%$ deficit). All values quoted here use the corrected normalisation.

## 9. What this note does and does not do

- It does **not** prove or disprove $(S)$, and does **not** prove or disprove $(R)$. A single $N$ (or finitely many) cannot refute a universal asymptotic statement, and $\mathrm{GRH}(N)$ cannot be verified in a finite computation.
- It does **not** give a new spectral estimate. Its content is the localisation of the difficulty: the residual mass lives in a bounded medium-range window, the norm lives in a coupling block, and the bilinear method is capped by $\|T_N\|$ itself.
- It **does** provide (i) an operator-block form of the band-limited cancellation, (ii) an exact and computable reduction of the $D$ part of the Hilbert–Schmidt functional with a Poisson-kernel locality, (iii) a closed-form ceiling for all bilinear test-function optimisations, and (iv) an implementation-level acceptance test independent of $L$-functions.

The one missing analytic input remains the same throughout: a second-moment control for short-range $\Lambda\Lambda$ pair correlations (Hardy–Littlewood type), which $\mathrm{GRH}$ does not supply. That is precisely why $(S)$ appears in Li–Liu as a hypothesis rather than a lemma.
