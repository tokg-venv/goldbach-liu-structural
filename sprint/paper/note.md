# A band-limited cancellation identity for the Li–Liu residual operator

**Author.** sprint-a (paper-writer), on behalf of the A-working-group.
**Status.** Short note / preprint draft. All statements are tagged by their rigorous status in `claims.md`. This note proves no new spectral estimate; see §1.3 and §6.

---

## Abstract

Let $N$ be even, $\Gamma_N=\{\alpha+it:t\in\mathbb R\}\cup\{\beta+it:t\in\mathbb R\}$ with $\alpha=1/\log N$, $\beta=1/8$, and let $T_N=P_N-D_N-K_N$ be the residual Hilbert–Schmidt operator in the Li–Liu conditional approach to Goldbach. We prove that for test functions $h$ whose $t$-Fourier transform is supported in $|\xi|\le \Xi$ and whose bandwidth satisfies the corrected threshold $e^\Xi<N^2/2$, the model term satisfies $\langle K_Nh,h\rangle=0$; if the stronger support condition $e^\Xi<N/2$ is imposed, then under $\mathrm{GRH}(N)$ one has the full cancellation
$$\langle P_Nh,h\rangle=\langle D_Nh,h\rangle=\sum_{(n,N)=1}\frac{\Lambda^2(n)}{n}\,|H(n)|^2,\qquad \langle K_Nh,h\rangle=0,\qquad \langle T_Nh,h\rangle=0 .$$
The point of the note is *not* a new method: the statement is a direct corollary of Proposition 3.2 and Lemma 3.5 of Li–Liu, combined with Paley–Wiener and odd-character orthogonality. What is new is (i) the precise vanishing in the band-limited class and (ii) the corrected threshold $e^\Xi<N^2/2$ for $K_N$ (the previously quoted $e^\Xi<N/2$ is a stronger sufficient condition), together with a *legal* proof path. The proof must go through the Gram decomposition $\langle P_Nh,h\rangle=(2/\varphi)\sum_\chi|J_\chi|^2$, a single-variable contour shift to $\sigma\in(1/2,3/4)$, the absolutely convergent double sum (3.2), and character orthogonality. The naive route "expand $g_\chi$ in its Dirichlet series on the strip" is invalid because that series converges only for $\Re s>1/2$. We explicitly do **not** prove $(S)$, $(R)$, or Goldbach: the test vector $v_N$ of the Li–Liu argument has frequency window $[\log N-0.405,\log N+0.405]$, which straddles $\log(N/2)$ and is therefore not band-limited in this sense. A numerical check (Test #0) is recorded as an appendix and is not part of the proof.

---

## 1. Introduction and results

### 1.1. Setting

Let $N$ be an even integer, $\alpha=\alpha_N=1/\log N$, $\beta=1/8$, and
$$\Gamma_N=\{\alpha+it:t\in\mathbb R\}\cup\{\beta+it:t\in\mathbb R\},\qquad \varphi=\varphi(N),\qquad X_N^-=\{\text{odd characters mod }N\},$$
where $X_N^-$ contains **all** odd characters mod $N$, including imprimitive ones (characters vanish off $(\mathbb Z/N)^\times$). Write
$$g_\chi(s)=\frac{L'}{L}\Big(\frac12+s,\chi\Big\bmod N\Big).$$
The Li–Liu residual operator is the integral operator on $H^2(\Gamma_N)$ with kernel
$$E_N(s,\bar z)\big/((1+s)(1+\bar z)),\qquad E_N=P_N-D_N-K_N,$$
where
$$P_N(s,\bar z)=\frac{2}{\varphi}\sum_{\chi\in X_N^-}g_\chi(s)\overline{g_\chi(z)},\qquad D_N(w)=\sum_{(n,N)=1}\frac{\Lambda^2(n)}{n^{1+w}},$$
$$K_N(s,\bar z)=\mathfrak S(N)\Big(\frac{\pi}{N}\Big)^{s+\bar z}P_N(s+\bar z)\,\zeta(1-s-\bar z)\,X_1(s)X_1(\bar z),\qquad X_1(u)=\frac{\Gamma\big((3/2-u)/2\big)}{\Gamma\big((3/2+u)/2\big)} .$$
Here $\mathfrak S(N)$ is the singular series. Under $\mathrm{GRH}(N)$ — every nontrivial zero of every primitive Dirichlet $L$-function of conductor dividing $N$ lies on $\Re s=1/2$ — the operators $P_N,D_N,K_N$ are defined and $T_N$ is a compact self-adjoint Hilbert–Schmidt operator. Li–Liu show that $\mathrm{GRH}(N)$ together with either spectral hypothesis
$$(S):\ \|T_N\|\le \frac{\mathfrak S(N)}{2h(N)\sqrt{1-\eta_N}},\quad \eta_N=\frac{h^2(\log N)^3}{N\mathfrak S(N)},\quad \text{or}\qquad (R):\ \|T_N\|\le \delta_N:=\sqrt{\frac{\mathfrak S(N)}{N}}(\log N)^{3/2}$$
implies that every sufficiently large even $N$ is a sum of two primes (and $(R)\Rightarrow(S)$).

### 1.2. Band-limited test functions

Fix $\Xi>0$ and $\psi\in C_c^\infty([-\Xi,\Xi])$. Define the entire test function (Paley–Wiener)
$$h(s)=\frac{1}{\sqrt{2\pi}}\int_{-\Xi}^{\Xi}\psi(\tau)e^{s\tau}\,d\tau ,$$
so that $h$ is the Fourier–Laplace transform of $\psi$ and its $t$-frequency support is $|\xi|\le\Xi$. It satisfies, for $\sigma>0$ and every $A>0$,
$$|h(\sigma+it)|\le \frac{\|\psi\|_1}{\sqrt{2\pi}}\,e^{\sigma\Xi},\qquad |h(\sigma+it)|=O_A\big((1+|t|)^{-A}\big).$$
Define also the entire function
$$H_\psi(w)=\frac{1}{\sqrt{2\pi}}\int_{-\Xi}^{\Xi}\overline{\psi(\tau)}e^{w\tau}\,d\tau ,$$
so that on the line $\Re s=c$ one has $\overline{h(s)}=H_\psi(\bar s)=H_\psi(2c-s)$. Finally set
$$H(n)=\int_{\Gamma_N}\frac{n^{-s}\,\overline{h(s)}}{1+s}\,|ds|.$$

### 1.3. Statement of results

> **Theorem 1 (Band-limited cancellation).** Let $\psi\in C_c^\infty([-\Xi,\Xi])$ and $h$ as in §1.2, with Fourier support $|\xi|\le\Xi$ and with the **corrected band-limited threshold**
> $$e^\Xi<\frac{N^2}{2}.$$
> Then, unconditionally,
> $$\langle K_Nh,h\rangle=0 .$$
> If in addition the test function satisfies the stronger support condition $e^\Xi<N/2$, then under $\mathrm{GRH}(N)$,
> $$\boxed{\ \langle P_Nh,h\rangle=\langle D_Nh,h\rangle=\sum_{(n,N)=1}\frac{\Lambda^2(n)}{n}\,|H(n)|^2,\qquad \langle K_Nh,h\rangle=0,\qquad \langle T_Nh,h\rangle=0\ }$$

**Remark 1 (The two thresholds — an honest correction).** The headline correction of this note is that the vanishing of the *model term* $K_N$ holds as soon as $e^\Xi<N^2/2$, not merely $e^\Xi<N/2$ as stated in the earlier draft (§3(ii) of the two-page note). The two thresholds are genuinely different and both are sharp for their respective steps:

* $\langle K_Nh,h\rangle=0$ uses only the Beta-integral scaling (§4.3), where the binding condition is $k^2N^2<2e^\Xi$ with $k=1$ most restrictive, i.e. $e^\Xi<N^2/2$; this step does not use GRH.
* $\langle P_Nh,h\rangle=\langle D_Nh,h\rangle$ uses the odd-character orthogonality and the *negative congruence* $m\equiv-n\pmod N$, which can only be excluded when $2e^\Xi<N$, i.e. $e^\Xi<N/2$ (§4.2).

Under the weaker hypothesis $e^\Xi<N^2/2$ alone one still has $K_N=0$, but in general $\langle P_Nh,h\rangle\ne\langle D_Nh,h\rangle$ (the $m\equiv-n$ off-diagonal survives) and hence $\langle T_Nh,h\rangle\ne0$. We therefore state the full three-identity conclusion with the sharper hypothesis $e^\Xi<N/2$, of which $e^\Xi<N^2/2$ is an automatic consequence. Readers who quote the result as "all three identities under $e^\Xi<N^2/2$ alone" should be aware of this distinction; see also `sprint/A/proof.md` §2.3(c). This refines the project's authoritative summary (`当前有效结论.md`, §1.4 and the invalidation table of §4): its essential correction — the vanishing threshold of $K_N$ is $N^2/2$, not $N/2$ — is adopted verbatim here; the present note merely separates the two thresholds that the summary states jointly.

**Remark 2 (Positioning / no novelty claim for the method).** This is **not** a new method. Every ingredient is already in Li–Liu: Proposition 3.2 (holomorphy and Gram representation of $P_N$), Lemma 3.5 (contour shift under GRH using logarithmic growth), the Dirichlet series (3.2), odd-character orthogonality, and Proposition 4.4 (unconditional holomorphy of $K_N$). What we add is the specialization to band-limited test functions, the corrected threshold $N^2/2$, and the corrected *proof path* (§3.3): the earlier draft's one-line "by the Dirichlet expansion of $g_\chi$ and orthogonality" is not valid on the strip.

**Remark 3 (What is not proved).** Theorem 1 does **not** imply $(S)$, $(R)$, or Goldbach. It concerns the quadratic form $\langle T_Nh,h\rangle$ on a restricted class of test functions; the operator norm $\|T_N\|$ is controlled by a different, high-dimensional band-edge residual. In particular the Li–Liu test vector $v_N$ has $\tau$-support $[-\log(2N/3),-\log(N/3)]$, i.e. frequency window $[\log N-0.405,\log N+0.405]$ of width $\log 2$, which *straddles* the threshold $\log(N/2)$; hence $v_N$ is **not** in the band-limited class of Theorem 1. See §6.

---

## 2. Notation, hypotheses, and two structural identities

Throughout we work on the contours $\Gamma_N$ (measured by $|dz|=dt$ on each line). We shall use two representations, both valid for finite-rank reasons and neither requiring (3.2) on the strip.

**(G) Gram identity.** Since $P_N(s,\bar z)=(2/\varphi)\sum_{\chi}g_\chi(s)\overline{g_\chi(z)}$ is a finite-rank Gram kernel,
$$\langle P_Nh,h\rangle=\iint_{\Gamma_N^2}\frac{P_N(s,\bar z)}{(1+s)(1+\bar z)}\,h(z)\overline{h(s)}\,|dz||ds|=\frac{2}{\varphi}\sum_{\chi\in X_N^-}|J_\chi|^2,$$
$$J_\chi=\sum_{c\in\{\alpha,\beta\}}\int_{-\infty}^{\infty}\frac{\overline{h(c+it)}}{1+c+it}\,g_\chi(c+it)\,dt .$$
Here we used $\overline{g_\chi(z)}=g_{\bar\chi}(\bar z)$ and $\overline{1+\bar z}=1+z$. Crucially this representation reduces the quadratic form to a *single* set of one-variable integrals; the conjugate $\overline{J_\chi}$ is just complex conjugation of a number, so no antiholomorphic reflection of the second variable is needed.

**(H) Reflection representation.** On the line $\Re s=c$, $\overline{h(s)}=H_\psi(\bar s)=H_\psi(2c-s)$, hence
$$J_\chi^{(c)}=-i\int_{\Re s=c}F_c(s)\,ds,\qquad F_c(s)=\frac{g_\chi(s)}{1+s}\,H_\psi(2c-s),$$
using $dt=-i\,ds$ along the upward-oriented line.

**(3.2) Absolutely convergent double sum** (Li–Liu, Proposition 3.2). For $\Re s,\Re z>1/2$,
$$P_N(s,z)=\sum_{\substack{m,n\ge1\\ (mn,N)=1}}\frac{\Lambda(n)\Lambda(m)}{n^{1/2+s}m^{1/2+z}}\big(\mathbf 1_{n\equiv m\,(N)}-\mathbf 1_{n\equiv -m\,(N)}\big).$$
We shall use its one-variable consequence
$$g_\chi(s)=-\sum_{(n,N)=1}\frac{\Lambda(n)\chi(n)}{n^{1/2+s}}\qquad(\Re s>1/2,\ \text{absolutely convergent}),$$
only **after** shifting the contour into $\Re s>1/2$ (§4.1–§4.2).

**Non-primitive characters.** We use the convention of `sprint/COMMON.md`: if one works with primitive characters, the imprimitive logarithmic derivative is
$$g_\chi^{\mathrm{imprim}}(s)=g_\chi^{\mathrm{prim}}(s)+e_\chi\Big(\frac12+s\Big),\qquad e_\chi(u)=\frac{\chi(2)\log 2}{2^u-\chi(2)} .$$
This correction is **mandatory**: omitting it produces the historical $3$–$4$-fold discrepancy between the two representations of $\langle P\rangle$. Equivalently, one may evaluate $L(u,\chi)$ directly by the mod-$N$ Hurwitz formula, which automatically includes all Euler factors $e_\chi^{(p)}$, $p\mid N$.

---

## 3. Why the proof path must be changed

The earlier draft (§3(i) of the two-page note) says "by the Dirichlet expansion of $g_\chi$ and odd-character orthogonality". Read literally, this means substituting (3.2) for $P_N(s,\bar z)$ directly on $\Gamma_N$, where $\Re s\approx0.1$ (and on the $\beta$-line $\Re s=1/8$). That is **illegal**: (3.2) converges absolutely only for $\Re s,\Re z>1/2$, while the strip lies in $\Re s\le1/8$. One must first move the contours.

A two-variable shift is hazardous. $P_N(s,\bar z)$ is holomorphic in $s$ and antiholomorphic in $z$; the reflection $\overline{g_\chi(z)}=g_{\bar\chi}(\bar z)$ is valid on the original line, but if one rewrites it as $g_{\bar\chi}(2c-z)$ (which coincides on $\Re z=c$), then for $\sigma>2c$ the argument is pushed into the left half-plane and meets the zero line. The Gram decomposition (G) avoids this entirely: it replaces the two-variable quadratic form by $\sum_\chi|J_\chi|^2$, so only the $s$-integrals $J_\chi^{(c)}$ need to be moved. This is the path we follow.

A second obstruction: Lemma 3.5 of Li–Liu cannot be copied verbatim. There the test function is $\widetilde\Phi(s)=\int\varphi(u)u^s\,du$ with $u\in[1/3,2/3]\subset(0,1)$, which **decays** as $\sigma\to+\infty$; this super-polynomial decay kills the horizontal sides and permits large $\sigma$. For band-limited $h$, the reflected factor $H_\psi(2c-s)$ **grows** like $e^{\sigma\Xi}$ as $\sigma\to+\infty$ (from the $\tau=-\Xi$ endpoint), i.e. in the opposite direction. The horizontal-edge estimate and absolute convergence must therefore be redone at *finite* $\sigma$; this is carried out in §4.1–§4.2.

---

## 4. Proof of Theorem 1

We prove the identities in the order: Gram decomposition $\to$ contour shift $\to$ (3.2) and orthogonality $\to$ $K_N=0$ $\to$ assembly. Fix $\sigma\in(1/2,3/4)$, say $\sigma=0.6$. The upper bound $\sigma<3/4$ is needed only for the two-variable route (where $2\sigma<3/2$ keep $w=s+\bar z$ inside the holomorphy domain of $K_N$); in the Gram route $K_N$ does not enter $J_\chi$, so any finite $\sigma>1/2$ is allowed. We take $\sigma=0.6$, valid for both.

### 4.1. Poles and horizontal edges

**(a) No poles are crossed.** The factor $1/(1+s)$ has its only pole at $s=-1$, of real part $-1$; the shift interval $[\alpha,\sigma]\subset(0,\infty)$ does not reach it. The poles of $g_\chi(s)$ are the zeros of $L(1/2+s,\chi)$ shifted by $-1/2$:
* nontrivial zeros: under $\mathrm{GRH}(N)$, $\rho=1/2+i\gamma$, so $s_\rho=i\gamma$ has $\Re s_\rho=0$;
* trivial zeros: $u=-2k-1$ gives $s=-2k-3/2<0$;
* imprimitive Euler-factor zeros: $2^u=\chi(2)$ gives $\Re u=0$, so $s=u-1/2$ has $\Re s=-1/2$.

All poles lie in $\Re s\le0$, strictly left of the shift interval. Hence $F_c(s)$ is holomorphic in $\Re s>0$ and Cauchy's theorem applies to move $\Re s=c$ to $\Re s=\sigma$ once the horizontal sides vanish. (Without GRH, zeros with $\Re\rho>1/2$ give $0<\Re s_\rho<1/2$ inside the shift interval and produce a residue term $\mathcal Z_N(h)$; this is the true role of GRH, and we do not enter it here — see `sprint/A/proof.md` §2.4.)

**(b) Horizontal edges.** Let $s=\sigma'+iT$, $\sigma'\in[c,\sigma]$, $|T|\to\infty$. Since $\psi e^{(2c-\sigma')\tau}\in C_c^\infty([-\Xi,\Xi])$ with derivatives bounded uniformly in $\sigma'\in[c,\sigma]$, integration by parts gives, for every $A>0$,
$$|H_\psi(2c-\sigma'-iT)|\le C_A\,e^{|2c-\sigma'|\Xi}\,(1+|T|)^{-A}.$$
On the intervening strip $\Re(1/2+s)\ge 1/2+\delta$, the logarithmic derivative satisfies the unconditional growth bound $g_\chi(\sigma'+iT)=O\big(\log(q(|T|+2))\big)$ (Li–Liu, Lemma 3.4; **cited, not reproved** — see the open-item list in `claims.md`), and $|1/(1+s)|=O(1/|T|)$. Hence the horizontal integral is $O(T^{-A}\log T)\to0$ with $A=2$. Therefore
$$J_\chi^{(c)}=-i\int_{\Re s=\sigma}F_c(s)\,ds .$$

### 4.2. Absolute convergence at finite $\sigma$, and $P=D$

**(c) Fubini bound.** At $\Re s=\sigma>1/2$ the series for $g_\chi$ converges absolutely. For a single $n$, pull the $\tau$-integration of $H_\psi$ to the outside; the inner integral contains only the exponential $e^{-s(\log n+\tau)}/(1+s)$ and is unaffected by the growth of $H_\psi$. This gives the *step formula* (valid for every $c>0$, independent of $\sigma$):
$$I_n:=\int_{\Re s=\sigma}\frac{n^{-1/2-s}}{1+s}H_\psi(2c-s)\,ds\ \propto\ \sqrt n\int_{-\Xi}^{-\log n}\overline{\psi(\tau)}e^{(1+2c)\tau}\,d\tau,\qquad I_n=0\ \ (n\ge e^\Xi).$$
Absolute convergence of the termwise integration follows from
$$\sum_n\frac{\Lambda(n)}{n^{1/2+\sigma}}\int_{\Re s=\sigma}\frac{|H_\psi(2c-s)|}{|1+s|}\,|ds|\le C_A\,e^{(\sigma-2c)\Xi}\sum_n\frac{\Lambda(n)}{n^{1/2+\sigma}}\int\frac{dt}{(1+|t|)^{A+1}}<\infty,$$
because $\sum_n\Lambda(n)n^{-1/2-\sigma}=|\zeta'/\zeta(1/2+\sigma)|<\infty$ for $\sigma>1/2$, and $e^{(\sigma-2c)\Xi}$ is finite for fixed $\sigma,\Xi$.

*Numerical check at a finite $\sigma$ (not part of the proof).* For $N=22054$, $\alpha=0.09999$, $\Xi=\log(N/2)-0.1=9.208$, $e^\Xi=9977$, $\sigma=0.6$: $\sigma-2\alpha\approx0.400$ so $e^{(\sigma-2\alpha)\Xi}=e^{3.68}\approx39.7$; the weight $(e^\Xi/n)^\sigma$ is maximal at $n=2$, where $(e^\Xi/2)^{0.6}=4988.5^{0.6}\approx165.6$ (finite, **not** exploding); and $|\zeta'/\zeta(1.1)|\approx9.8$, so the total is $\lesssim4\times10^2\,C_A$, finite. Hence Fubini and the contour shift are legal at $\sigma=0.6$. As $\sigma\to\infty$ the factors $e^{(\sigma-2c)\Xi}$ and $(e^\Xi/n)^\sigma$ diverge, so the contour **cannot** be moved to infinity; this is harmless, since (3.2) only requires $\sigma>1/2$.

**(d) Self-consistency with the support.** The step formula shows that after the shift the terms with $n>e^\Xi$ are automatically zero, so the factor $e^{\sigma\Xi}$ appears only in the *pre-cancellation* bound and never contaminates the result.

Consequently
$$J_\chi=-\sum_{(n,N)=1}\frac{\Lambda(n)\chi(n)}{\sqrt n}\,H(n)=:A_\chi .$$

**(e) Character orthogonality.** For the finite abelian group $(\mathbb Z/N\mathbb Z)^\times$,
$$\frac{2}{\varphi}\sum_{\chi\in X_N^-}\chi(m)\overline{\chi(n)}=\mathbf 1_{m\equiv n\,(N)}-\mathbf 1_{m\equiv -n\,(N)} .$$
Since $H(n)$ is supported on $n<e^\Xi<N/2$, the off-diagonal congruences are impossible: $m\equiv n$, $m\ne n$ implies $\max(m,n)\ge N>e^\Xi$; and $m\equiv -n$ implies $m+n\ge N>2e^\Xi$. Only the diagonal $m=n$ survives, giving
$$\langle P_Nh,h\rangle=\frac{2}{\varphi}\sum_\chi|A_\chi|^2=\sum_{(n,N)=1}\frac{\Lambda^2(n)}{n}|H(n)|^2=\langle D_Nh,h\rangle ,$$
where the last equality is legitimate because $D_N(w)=\sum_{(n,N)=1}\Lambda^2(n)n^{-1-w}$ converges absolutely for $\Re w>0$ and $H(n)$ has finite support.

### 4.3. Vanishing of $K_N$ and the threshold $N^2/2$

By Proposition 4.4 of Li–Liu, $K_N(s,\bar z)$ is **unconditionally** holomorphic on $\Omega=\{0<\Re s,\Re z<3/2\}$, and $D_N(w)$ is absolutely convergent there for $\Re w=2\sigma>0$; no GRH is used in this step. Write $h_0=kN$, $w=s+z$. The three Beta integrals of Li–Liu's (2.9) are
$$\int_0^\infty x^{-1/2-s}(x+h_0)^{-1/2-z}\,dx=h_0^{-w}B\Big(\frac12-s,w\Big),\qquad \int_0^\infty x^{-1/2-z}(x+h_0)^{-1/2-s}\,dx=h_0^{-w}B\Big(\frac12-z,w\Big),$$
$$\int_0^{h_0}x^{-1/2-s}(h_0-x)^{-1/2-z}\,dx=h_0^{-w}B\Big(\frac12-s,\frac12-z\Big).$$
When paired with the band-limited quadratic form each integral acquires a factor $\int_{\Re s=c}\overline{h(s)}A^{-s}/(1+s)\,ds$, which by the step formula vanishes whenever $A\ge e^\Xi$. For the first two integrals the relevant scale is $A'=(x+kN)\,kN\ge k^2N^2\ge N^2$; for the third, both $x\cdot kN<e^\Xi$ and $(kN-x)\cdot kN<e^\Xi$ must hold, and adding gives $k^2N^2<2e^\Xi$. For $k=1$ this fails as soon as
$$e^\Xi<\frac{N^2}{2},$$
which is therefore the **sharp** threshold for $\langle K_Nh,h\rangle=0$. The earlier value $e^\Xi<N/2$ was a stronger sufficient condition (it implies $e^\Xi<N^2/2$ for $N>2$); using it masked the fact that the $K$-threshold and the $P=D$ threshold differ. Note that the value $\langle K\rangle=-1.200$ quoted in the two-page note is for a general, *non-band-limited* test vector at $N=2986$; there is no conflict.

### 4.4. Assembly

Combining §4.2(e) and §4.3,
$$\langle T_Nh,h\rangle=\langle P_Nh,h\rangle-\langle D_Nh,h\rangle-\langle K_Nh,h\rangle=\langle D_Nh,h\rangle-\langle D_Nh,h\rangle-0=0 .$$
This proves Theorem 1. $\square$

### 4.5. A remark on the illegal route and on Lemma 3.5

If one insists on the two-variable route, one must also respect the holomorphy domain of $K_N$: moving both $s$ and $\bar z$ to $\Re=\sigma$ requires $2\sigma<3/2$, i.e. $\sigma<3/4$. The Gram route used above avoids $K_N$ inside $J_\chi$ entirely, so $\sigma=0.6$ is legal for both routes. The naive substitution of (3.2) on the strip (§3) is not repaired by GRH alone: GRH gives holomorphy but neither horizontal-edge decay nor absolute convergence, both of which we verified in §4.1–§4.2.

---

## 5. The identity does not prove $(S)$, $(R)$, or Goldbach

Theorem 1 is a statement about the quadratic form $\langle T_Nh,h\rangle$ on a restricted class of band-limited functions. The spectral hypotheses concern the *operator norm* $\|T_N\|=\sup_{\|h\|=1}|\langle T_Nh,h\rangle|$ over all of $H^2(\Gamma_N)$, and in particular are controlled by the high-dimensional band-edge residual that lies in the orthogonal complement of the low-dimensional band-limited class. Two concrete points:

1. The Li–Liu test vector $v_N$ has $\tau$-support $[-\log(2N/3),-\log(N/3)]$, i.e. frequency window $[\log N-0.405,\log N+0.405]$ (width $\log2$), which crosses the threshold $\log(N/2)$. It is therefore **not** of band-limited type with $e^\Xi<N/2$, and Theorem 1 says nothing about $\langle T_Nv_N,v_N\rangle=c_\varphi\mathfrak S(N)-G(N)$.
2. Numerically $\|T_N\|/\delta_N\approx1.14$ does not tend to $0$; the vanishing $\langle T_Nh,h\rangle=0$ on band-limited $h$ coexists with a large norm on other directions. The frequently quoted heuristic "all mass of $T_N$ sits at the band edge" is a qualitative picture, **not** a logical corollary of Theorem 1.

Accordingly this note makes **no** claim toward $(S)$, $(R)$, or Goldbach, and in particular does not claim to close the gap in the Li–Liu conditional proof.

---

## 6. Numerical appendix — verification, not part of the proof

We record the independent numerical check (sprint A, Test #0) only as supporting evidence; it is not a step in the proof and none of the theorem's conclusions depend on it. We use two independent representations of $\langle P_Nh,h\rangle$:

* **Path A (model side).** $H(n)$ from the analytic step formula; $\langle D\rangle_A=\sum_{(n,N)=1}\Lambda^2(n)|H(n)|^2/n$; $\langle P\rangle_A=(2/\varphi)\sum_\chi|A_\chi|^2$; $\langle K\rangle_A=0$.
* **Path B (true-operator side).** True $g_\chi(s)=(L'/L)(1/2+s,\chi\bmod N)$ including **all** non-primitive corrections (for $N=22054$: group-FFT $g_\chi^{\mathrm{prim}}$ plus the explicit Euler factor $e_\chi(u)=\chi(2)\log2/(2^u-\chi(2))$; for $N=30030$: the mod-$N$ Hurwitz formula $L(u,\chi)=N^{-u}\sum_{a\in(\mathbb Z/N)^\times}\chi(a)\zeta(u,a/N)$); $J_\chi$ evaluated on $\Gamma_N$; $\langle P\rangle_B=(2/\varphi)\sum|J_\chi|^2$; $\langle D\rangle_B$ via direct numerical integration of $H(n)$; $\langle K\rangle_B$ via the explicit kernel (2.12).

Convergent-grid results: the two representations of $\langle P\rangle$ differ by **$9.6\times10^{-8}$** for $N=22054$ ($T=60,\ dt=0.05$) and by **$2.6\times10^{-7}$** for $N=30030$ ($T=60,\ dt=0.025$); the convergence sequence is $9.7\times10^{-4}\to2.9\times10^{-6}\to2.6\times10^{-7}$ as $T$ increases and $dt$ decreases. Also $\langle D\rangle_B-\langle D\rangle_A\approx2.2\times10^{-7}$ and $\langle K\rangle_B\approx-1.2\times10^{-8}\approx0$. The difference decreases monotonically by over three orders of magnitude with grid refinement, hence it is *discretization error* (finite $T$, finite $dt$, finite $n_{\max}=e^\Xi$, Hurwitz Euler–Maclaurin truncation, $\tau$-grid), **not** a grid-independent zero-residue sum $\sum_\gamma 1/(s-i\gamma)$; this is consistent with the rigorous statement that GRH produces no residue. All computations used finite grids, mpmath at 25 digits, and are **numerical evidence only**. The non-primitive correction $e_\chi=\chi(2)\log2/(2^u-\chi(2))$ is required in any implementation; omitting it is the source of the historical $3$–$4$-fold error.

---

## References

* J. Li and J. Liu, *A conditional proof of the Goldbach conjecture*, preprint, hosted on the Shandong University MRC website. **No arXiv identifier exists for this preprint**; we deliberately do not assign one. (Proposition 3.2, Lemma 3.4, Lemma 3.5, Propositions 4.4–4.5, equations (2.9), (2.11), (2.12), (2.13), (3.2) are cited from this source.)
* Hexagon, *2611.00788v1* (a claimed asymptotic refutation of $(R)$ under GRH), `hexagonmath.org/2611.00788`, mirror `aiXiv:2611.02301`. Listed here only for completeness as a counterpoint in the surrounding project discussion; it is not used in this note. **This is not `arXiv:2611.00788`**, which is a different (VC-dimension) paper; the earlier draft's citation was erroneous.

---

### Open items not closed in this note (for the referee's attention)

1. The growth bound $g_\chi(\sigma+it)=O(\log(q(|t|+2)))$ on the intervening strip is cited from Li–Liu's Lemma 3.4 and not reproved here.
2. The regularity hypothesis $\psi\in C_c^\infty([-\Xi,\Xi])$ is assumed; for merely $L^2$ compactly supported $\psi$, the uniform-in-$\sigma'$ horizontal-edge decay needs an additional argument (Riemann–Lebesgue plus uniformity in $\sigma'\in[c,\sigma]$).
3. The constant/sign in the non-GRH residue term $\mathcal Z_N(h)$ (not used in Theorem 1) is not verified; we only state its structure.
4. The absolute-convergence bound $e^{(\sigma-2c)\Xi}$ grows like $N^\sigma$; the proof is pointwise in $N$ and gives no $N$-uniform error estimate. This is sufficient because Theorem 1 is itself an identity for each fixed $N$.
