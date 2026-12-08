# 累计源与大坐标输入

固定 $0<r\le1/8$，令 $f$ 为支撑在物理坐标 $(0,r]$ 内的实光滑紧支撑输出窗口。沿用 [小坐标输出估计](S-SMALL-OUTPUT.md) 中的记号。$T_N$ 是原 Hardy 剩余算子，$v_f$ 是其 Riesz 测试向量，$W_N(u)=u^3/((Nu)^{-2\alpha}+(Nu)^{-2\beta})$，$\alpha=1/\log N$、$\beta=1/8$。

## 精确的输入区间范数

定义局部有限的符号测度 $\mu_{N,f}$，使它作用在 $\psi(y)=g(y)/\sqrt y$ 上时等于归一化的算术减模型矩阵元。具体地，对 $y=k+s m/N$ 放置算术原子

$$
\frac{s\Lambda(m)\Lambda(kN+s m) f(m/N)\sqrt y}{N\mathfrak S(N)}
\qquad (k\ge 1,\ s=\pm1,\ (m,N)=1),
$$

再减去把 $s\,\mathfrak S(kN)f(x)\sqrt{k+s x}\,dx/\mathfrak S(N)$ 由 $x\mapsto k+s x$ 推前得到的模型测度。写 $F(t)=\mu_{N,f}((0,t])$。对任意可测输入集 $I\subset[1/2,\infty)$，有

$$
q_{f,I}(N):=\sup_{0\ne v\in\operatorname{ran} P_I}
\frac{|\langle T_Nv,v_f\rangle|}{\mathfrak S(N)\|v\|\|v_f\|}
=\frac{\sqrt{2\pi}}{\|v_f\|}\left(\int_I |F(t)|^2\frac{dt}{W_N(t)}\right)^{1/2}.
$$

先让输入导数 $d$ 光滑、紧支撑在 $(1/2,\infty)$。用支撑在 $(1/4,3/8)$、积分为 $1$ 的光滑函数 $\chi$ 补成 $d_g=d-\chi\int d$。由半模数以下的零压缩，补偿项和 $v_f$ 的配对为零。全部载荷都在 $y\ge1-r$，此处 $\psi(y)=-\int_y^\infty d(t)dt$。交换积分后，归一化的配对是 $-\int d(t)F(t)dt$。每个有限输入区间上两边都是能量空间的连续泛函，等式由稠密性延伸到任意导数。对任意有限带内的可测集 $I$，范数由加权 Cauchy–Schwarz 精确给出。再沿有限带截断逼近无界的 $I$，用单调收敛得到上式。$F$ 从零累计，**无需减去加权均值**。先前要求输入窗口本身在区间两端为零的优化另有 $\int d=0$ 的约束。

## 用奇字符控制极远输入

在所有模数的 Dirichlet GRH 下，对充分大的偶数 $N$ 一致地有

$$
\frac{\|P_{(0,r]}T_NP_{[B,\infty)}\|}{\mathfrak S(N)}
\ll B^{-1/\log N}(\log N)^{3/2}[\log(NB)]^2,\qquad B\ge1 .
$$

先考虑上面的实输出窗口。令 $a_m=\Lambda(m) f(m/N)$，仅取 $m\le rN$ 且 $(m,N)=1$。对 $t\ge1$，算术累计源可写成

$$
\frac{1}{N\mathfrak S(N)\varphi(N)}
\sum_{\xi\, (\mathrm{mod}\,N)}(1-\xi(-1))
\Bigl(\sum_m a_m\overline{\xi(m)}\Bigr)
\Bigl(\sum_{n\le Nt}\Lambda(n)\xi(n)\sqrt{n/N}\Bigr)
-\frac{\sum_m \Lambda(m)a_m\sqrt{m/N}}{N\mathfrak S(N)} .
$$

这里将 $n\equiv m$ 与 $n\equiv-m$ 的两个前缀对齐到同一个截断 $n\le Nt$。最后一项去除第一条级数新纳入的 $n=m$。前缀差只含奇字符，特别是没有主字符项。由 $|f(m/N)|\ll\sqrt{N/m}\|v_f\|$ 及 Chebyshev 界，移除项为 $O(\|v_f\|\log N)$。不同 $m$ 占据不同单位剩余类，故字符 Parseval 给出

$$
\frac1{\varphi(N)}\sum_\xi\left|\sum_m a_m\overline{\xi(m)}\right|^2
=\sum_m |a_m|^2\ll N(\log N)^2\|v_f\|^2 .
$$

最后一步用 $\Lambda(m)^2\le\Lambda(m)\log m$ 对 $\sum_{m\le rN}\Lambda(m)^2/m$ 分部求和。对奇字符，标准 GRH 显式公式给出 $\sum_{n\le x}\Lambda(n)\xi(n)\ll\sqrt x\log^2(Nx)$。再分部求和，带 $\sqrt{n/N}$ 的内和至多 $O(\sqrt N\,t\log^2(Nt))$。结合 Parseval 和 $\mathfrak S(N)\gg1$，算术前缀至多为 $O(\|v_f\|t\log N\log^2(Nt))$。

模型前缀中，完整的第 $k$ 个移位带有差 $\sqrt{k+x}-\sqrt{k-x}=O(k^{-1/2}x)$，合计 $O(\sqrt t\|v_f\|)$，用到 [奇异级数的加权求和界](S-SMALL-OUTPUT.md#矩阵元估计)。至多有一个尚未完整纳入的移位，贡献为 $O(\sqrt k E(k)\|v_f\|)=O(t\|v_f\|)$，其中 $E(k)=\prod_{p\mid k,,p>2}(1+1/(p-2))\ll\sqrt k$。这也包含在算术前缀的上界内。

将前缀界代入精确范数公式，用 $W_N(t)^{-1}\le2(Nt)^{-2\alpha}t^{-3}$，并令 $t=B e^v$。余下的积分满足

$$
\int_0^\infty e^{-2\alpha v}[\log(NB)+v]^4\,dv
\ll \alpha^{-1}[\log(NB)]^4,
$$

因为 $\log(NB)\ge 1/\alpha$。这得到所述上界。输出稠密性见 [小坐标输出估计](S-SMALL-OUTPUT.md#从分离窗口到任意-hardy-向量)。复输出可分成实部与虚部处理。

例如令 $B_N=N^{5\log\log N}$，可得 $O((\log N)^{-3/2}(\log\log N)^2)$。要把小坐标输出的界延伸到固定 $B$，缺少的是在 $[B,B_N]$ 上、对单位能量输出窗一致控制 $F(t)/t$ 的加权二阶矩，测度与 $(Nt)^{-2\alpha}dt/t$ 等价。证明 $(S)$ 所需的大坐标紧性还要覆盖其余输出区间。

## 跨移位空隙上的反证条件

对第二个 bump $f$，$r=0.01$，且第 $k$ 个移位的源支撑在 $[k-r,k+r]$ 内。$F$ 在空隙 $G_k=[k+r,k+1-r]$ 上等于常数 $F_k$。因此仅在 $I$ 内的这些空隙上积分，便给出原算子的认证下界。

若 $K=K(N)$ 为整数且 $1\le K\le N^A$，上述公式给出

$$
\frac{\|T_NP_{[K,2K]}\|}{\mathfrak S(N)}
\gg_{A,f} \left(\frac1K\sum_{K\le k<2K}\left|\frac{F_k}{k}\right|^2\right)^{1/2}.
$$

这是因为 $\int_{G_k}W_N^{-1}\gg (NK)^{-2\alpha}K^{-3}$，$(NK)^{-\alpha}\ge e^{-1-A}$，且固定 $f$ 的 Hardy 能量范数保持有界。因而右侧的二阶矩只要在趋于无穷的偶数子序列上有正的上极限，就足以反证 $(S)$。它测量许多移位的**累计**差，可选取随 $N$ 移动的频带。

扫描时把 $F_k$ 拆成 $F_8+(F_k-F_8)$。驻留在空隙上的第一项仅来自前八个移位，第二项只由后续移位产生。三项 $|F_8|^2$、$|F_k-F_8|^2$ 和 $2F_8(F_k-F_8)$ 分别积分，可判断增益是否来自后续移位和它们与已有前缀的相消。单独一项的范数不能代替完整范数。

数据和认证脚本见 [外侧空隙扫描](../experiments/fixed_window_scan/README_BUMP2_OUTER_GAPS.md)。这份推导使用项目已有的原算子配对与零压缩。新的估计仍是经典证明，尚未录入 Lean。

对预先固定的 $K=\lfloor N^{1/5}\rfloor$，已有移动带的区间证书，以及 Dirichlet GRH 下对 $K^{-1}\sum_{K\le k<2K}|F_k/k|^2$ 的统一对数上界。[移动移位带](S-MOVING-BAND.md)
