# `main.tex` K 块相关段落的修改稿（**已于 2026-12-06 应用到 main.tex**；本文件保留作对照）

> 2026-12-06，最终版。依据 `docs/paper/K-block-erratum.md` 与 `docs/archive/K-block-N2-attack-v2.md`。
> 本文件给出可直接替换 `docs/paper/main.tex` 的 LaTeX 片段；需要作者确认后再应用。

## 1. 摘要（原第 59–62 行附近）

**原**
```latex
First, on test functions whose $t$-frequency support lies below $\log(N/2)$ the
three constituents of $T_N$ cancel exactly:
$\ip{P_Nh}{h}=\ip{D_Nh}{h}$ and $\ip{K_Nh}{h}=0$, so that $\ip{\TT h}{h}=0$.
The vanishing of the $K$-term holds under the weaker threshold
$e^{\Xi}<N^{2}/2$, and both thresholds are sharp.
```

**改为**
```latex
First, on test functions whose $t$-frequency support lies below $\log(N/2)$ the
three constituents of $T_N$ cancel exactly:
$\ip{P_Nh}{h}=\ip{D_Nh}{h}$ and $\ip{K_Nh}{h}=0$, so that $\ip{\TT h}{h}=0$.
The $P$--$D$ cancellation and the vanishing of the $K$-term hold under the same
sharp threshold $e^{\Xi}\le N/2$; there is no weaker threshold for the $K$-term.
```

## 2. Theorem 3.2 与证明（原第 256–277 行）

**替换为**
```latex
\begin{theorem}[Vanishing of $K_N$]\label{thm:K}
Let $h$ have $t$-frequency support in $[-\Xi,\Xi]$ with
\begin{equation}\label{eq:thmK}
  e^{\Xi}\le\frac{N}{2}.
\end{equation}
Then $\ip{K_Nh}{h}=0$.
\end{theorem}

\begin{proof}[Proof sketch]
Let $F_h$ be the sesquilinear single-scale model
$F_h(A)=2\Re I_1^h(A)-I_3^h(A)$, where $I_1^h,I_3^h$ are obtained by inserting
the two Euler integrals for the three Beta terms; $F_h$ is real, smooth, supported in
$[0,2e^{\Xi}]$, and satisfies $\int_0^\infty F_h(A)\,dA=0$ (the latter is the
band-limited analogue of Li--Liu's $\tilde H_0(1)=0$).  Writing $w=s+\bar z$,
the Mellin representation of the model q-form and the shift of the {\(w\)}-contour
from $\Re w<1$ to $\Re w>1$ (the pole of $\zeta$ at $w=1$ is removable because
$\tilde F_h(1)=0$) give, at $\Re w>1$, the absolutely convergent expansion
$S_N(w)=\sum_{k\ge1}\Sfrak(kN)k^{-w}$; termwise Mellin inversion yields
\[
  \ip{K_Nh}{h}=\sum_{k\ge1}\Sfrak(kN)\,F_h(kN).
\]
Since $\supp F_h\subset[0,2e^{\Xi}]$ and $e^{\Xi}\le N/2$, we have
$kN\ge N\ge2e^{\Xi}$ and hence $F_h(kN)=0$ for every $k\ge1$.
\end{proof}
```

**说明**：完整的 Mellin 反演、围道平移、Abel 正则化与 $F_h$ 的光滑性/支撑证明放附录
（见第 5 节的附录骨架）。正文只保留上述 4 步 sketch。

## 3. Remark 3.5（原第 283–295 行）

**替换为**
```latex
\begin{remark}[Sharpness and the test vector $\nu_N$]\label{rem:sharp}
The threshold $e^{\Xi}\le N/2$ is sharp for each of the three constituents:
for the $P$--$D$ cancellation this is classical, and for the $K$-term it follows from
the closed form $\ip{K_Nh}{h}=\sum_{k\ge1}\Sfrak(kN)F_h(kN)$ together with explicit
band profiles for which $F_h(N)\ne0$ whenever $e^{\Xi}>N/2$ (an explicit construction
is given in the appendix).

The test vector of \cite{LiLiu} is
$\nu_N=\frac{\varphi}{2}\frac{A_+-A_-}{1+s}$ with $A_\pm$ supported in $[1/3,2/3]$.
Its frequency window has half-width $\log N+0.405$, i.e.\ $e^{\Xi}\approx 1.5N$; this
window lies \emph{above} $\log(N/2)$, so $\nu_N$ is outside the band of
Theorem~\ref{thm:P} and Corollary~\ref{cor:T}.  Its $K$-block value is
$\ip{K_N\nu_N}{\nu_N}=-c_\varphi\Sfrak(N)\ne0$ (Li--Liu, Lemma~7.2), which is
consistent with the sharpness of the threshold at $N/2$.
\end{remark}
```

## 4. Corollary 3.3（原第 279–282 行）

**保留原陈述**，但在其后加一句：
```latex
\begin{corollary}[Collapse of $T_N$]\label{cor:T}
Under the hypotheses of Theorem~\ref{thm:P}, $\ip{\TT h}{h}=0$.
\end{corollary}
```
（在修正后的 Theorem~\ref{thm:K}（$e^{\Xi}\le N/2$）之下，此推论不再需要额外假设；
P--D 由 Theorem~\ref{thm:P} 给出，K 由 Theorem~\ref{thm:K} 给出。）

## 5. 附录骨架（新增）

```latex
\appendix
\section{The $K$-term: proof of Theorem~\ref{thm:K}}\label{app:K}

\subsection{The sesquilinear single-scale model}
% 定义 L^\pm_x, I_1^h, I_3^h, F_h; 证明 Prop. 1 (q-form identity,
% reality, smoothness, support [0,2e^Xi], F_h(0)>0, int F_h=0, phase invariance).

\subsection{The eta-scale identity}
% 证明 <K_N h,h> = -Sfrak(N) sum_j 2^{-(j+1)} sum_l c_l F_h(Nl/2^{j+1})
% (Abel factor e^{-eps n}; uniform Abel bound C_1 log(eL)(sup|F_h|+TV);
% eps->0, rho->1 dominated convergence).

\subsection{Mellin inversion and the contour shift}
% 将正则化 q-form 写成 (1/2 pi i) int Ftilde_h(w) N^{-w} S_N(w) dw (Re w<1);
% 移到 Re w>1; w=1 的 zeta 极点留数 Ftilde_h(1)=0; 逐项反演得 sum_k Sfrak(kN)F_h(kN).

\subsection{Sharpness}
% 两种情形: N/2<e^Xi<N 的下带边集中 (F_h(N)<0), 与 e^Xi>=2N/3 的 nu_N (-c_phi S(N)).

\subsection{Extension to band-limited $H^2(\Gamma_N)$}
% HS 核估计 + 光滑剖面稠密 + 两侧连续性.
```

## 6. 需要删除/检查的其它位置

1. 摘要中 “both thresholds are sharp” 的旧表述（随第 1 节替换一起删除）；
2. 引言/§1 中任何把 K 消失用于 `e^Ξ>N/2` 的句子；
3. `thm:quant`（`e^Ξ<N²/2` 的 P−D 定量界）保持原样，但建议在文字中说明它只涉及 P−D；
4. §6 数值判定若依赖 K=0，需复核其使用范围是否 ≤N/2；
5. 致谢/脚注中若声称 K 块已证或 N²/2，改为 N/2 并指向附录。

## 7. 数值内容的位置

`N=3000` 的闭式表、`∫F_h≈0`、`F_fft` 校验、`v_N` 数值等**不放入正文**；
可作为补充材料的 “numerical verification” 一节，或只保留在仓库
`docs/archive/K-block-N2-attack-v2.md` / `scripts/kblock_n2_closed_form.py`。

## 8. 应用顺序建议

1. 先改摘要（第 1 节）与 Theorem 3.2（第 2 节）；
2. 改 Remark 3.5（第 3 节）与 Corollary 3.3 的说明（第 4 节）；
3. 加附录骨架（第 5 节），正文只留 4 步 sketch；
4. 全篇搜索 `N^{2}/2`、`weaker threshold`、`both thresholds`、`straddles`，按本文件处理；
5. 用 `pdflatex` 两遍编译检查（本机未装 TeX，建议 Overleaf）。
