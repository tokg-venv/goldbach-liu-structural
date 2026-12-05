# `main.tex` K 块相关段落的修改草案（供作者审核，未改正文）

> 2026-12-05。依据：`docs/paper/K-block-erratum.md`、`docs/archive/K-block-special-tests.md`、
> `docs/archive/K-block-tail-rigorous.md`、`docs/K-BLOCK-STATUS.md` §九。
> 本文件只给建议文本；`docs/paper/main.tex` 尚未改动，等你确认后再应用。

## 一、摘要（第 60–62 行附近）

**现状**
```
The vanishing of the $K$-term holds under the weaker threshold
$e^{\Xi}<N^{2}/2$, and both thresholds are sharp.
```

**建议改为**
```
The $P$--$D$ cancellation holds under $e^{\Xi}<N/2$.  The corresponding vanishing
of the $K$-term is not established: the proof previously sketched is invalid, and
the statement with threshold $e^{\Xi}<N^{2}/2$ is in fact false (see Remark 3.5).
What remains is the open question whether $\ip{K_Nh}{h}=0$ holds in the range
$e^{\Xi}<N/2$.
```
（这样摘要只剩已证的 Theorem 3.1 与开放的 `N/2` 问题，不再声称 K 消失或 sharpness。）

## 二、Theorem 3.2（第 256–262 行）与证明（264–277 行）

**建议**：把定理改为 conjecture/remark（或删除定理环境），明确标注 open，并把原证明改成
"失效原因"的说明。建议文本：
```latex
\begin{remark}[The $K$-term: what is known]\label{rem:K}
The computation of $\ip{K_Nh}{h}$ on band-limited $h$ is not settled.  The
argument previously given here is invalid: it uses the Dirichlet series
$S_N(w)=\sum_k\Sfrak(kN)k^{-w}$ on $\Gamma_N\times\Gamma_N$, where
$\Re w\le1/4$, although its abscissa of convergence is $\Re w>1$; on the contour
$K_N$ must be used through its continuation (2.12).  Moreover, with the correct
scale count the two scales of the third Beta term are $x$ and $kN-x$ (sum $kN$),
so the sharp threshold $N^{2}/2$ does not follow from the step identity.
The natural remaining question is whether $\ip{K_Nh}{h}=0$ for all $h$ with
$t$-frequency support in $[-\Xi,\Xi]$ and $e^{\Xi}<N/2$.  Rigorous numerical
bounds (N=3000) give $|\ip{K_Nh}{h}|\le 1.2\cdot10^{-6}$ for $e^{\Xi}\le54.6$,
but no proof is known.
\end{remark}
```
**必须删除**：原 Theorem 3.2 环境、其 proof sketch、以及 `eq:thmK` 标签（或改为 remark 的
引用）。如果其它章节引用 `\ref{thm:K}`，相应改为开放问题的引用。

## 三、Remark 3.5（第 283–295 行）

**现状**
```
Both thresholds are sharp: for $e^{\Xi}>N/2$ ... and for $e^{\Xi}>N^{2}/2$ the $k\ge1$ Beta terms do not vanish.
The test vector ... frequency window [log N-0.405, log N+0.405] ...
```

**建议改为**
```latex
\begin{remark}[The $N/2$ threshold and the test vector $\nu_N$]\label{rem:sharp}
The $P$--$D$ threshold $e^{\Xi}<N/2$ from Theorem \ref{thm:P} is sharp: for
$e^{\Xi}>N/2$ the terms $m\equiv n\ (N)$, $m\ne n$ can occur.  For the $K$-term
there is no proof of vanishing below any threshold, and the previously claimed
$N^{2}/2$ threshold is false: the Li--Liu Riesz vector $\nu_N=\frac{\varphi}{2}
\frac{A_+-A_-}{1+s}$ with $A_\pm$ supported in $[1/3,2/3]$ has frequency window of
radius $\le\log(2N/3)$ (equivalently, its $t$-support lies in a window of half-width
$\log N+0.405$), so $e^{\Xi}=2N/3$ (up to the convention for the sign of the
frequency); since $2N/3<N^{2}/2$, this vector violates the claimed $K$-vanishing
range.  Indeed Li--Liu's Lemma 7.2 evaluates its $K$-block to $-c_\varphi\Sfrak(N)
in the model normalisation (numerically confirmed to $5\cdot10^{-5}$), so the
$K$-term does vanish \emph{not} in the range $N/2<e^{\Xi}<N^{2}/2$.  In particular
$\nu_N$ lies in that gap, and Remark 3.5 of the previous version was inconsistent
with the stated Theorem 3.2.
\end{remark}
```

## 四、Corollary 3.3（第 279–282 行）

建议在推论后加一句限定（或把推论改为条件陈述）：
```latex
\begin{corollary}[Collapse of $T_N$, conditional on the $K$-term conjecture]
Under the hypotheses of Theorem \ref{thm:P} \emph{and} the open assertion that
$\ip{K_Nh}{h}=0$ for $e^{\Xi}<N/2$, one has $\ip{\TT h}{h}=0$.
\end{corollary}
```
这样 Corollary 3.3 不再被误读为已证。

## 五、其它需要同步的位置

1. 摘要中 "and both thresholds are sharp" 删除（见一）；
2. 引言/§1 中任何从 Theorem 3.2 推出 K 消失或 T_N 消失的句子，改为条件引用；
3. §6 数值判定若依赖 K=0（例如用 T_N 的数值验证），需复核其结论是否仍成立；
4. 脚注/致谢中若声称 K 块已证，需改为 K 块证明有缺口、N²/2 为假；
5. 建议在正文增加一句指向详细反例的说明（可引用本仓库 `docs/archive/K-block-special-tests.md`
   或将其整理为论文附录）。

## 六、确认后我可以做的事

- 按本草案直接修改 `docs/paper/main.tex`（你确认哪几节）；
- 用 `pdflatex` 两遍编译检查（本机未装 TeX，可用 Overleaf 或你本地）；
- 同步更新 `docs/paper/投稿说明.md` 的"就绪度"表和 `docs/paper/K-block-erratum.md`。
