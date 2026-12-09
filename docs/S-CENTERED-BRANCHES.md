# 大移位的中心化分支

固定第二个 bump $f$，$K=\lfloor N^{1/5}\rfloor$，$L=\max(9,\lceil K/2\rceil)$。令 $I_f=\int f(x)\,dx$，$\rho_N(h)=\mathfrak S(hN)/\mathfrak S(N)$。对 $s\in\{+1,-1\}$ 定义

$$
Q_s(h)=\frac1{N\mathfrak S(N)}\sum_{(m,N)=1}\Lambda(m)f(m/N)\Lambda(hN+s m),
\quad E_s(h)=Q_s(h)-\rho_N(h)I_f,\quad X_s(h)=\sqrt h\,E_s(h).
$$

共同主项逐移位精确消掉，$X_+(h)-X_-(h)=a_h$。沿用 [滞后分解](S-MOVING-BAND-LAGS.md) 的 $w_h=K^{-1}\sum_{\max(K,h)\le k<2K} k^{-2}$。对角的四项是 $w_h X_s(h)X_t(h)$ 乘以 $st$，滞后段的四项是 $2w_l X_s(h)X_t(l)$ 乘以 $st$ 后对相应的 $h<l$ 求和。令 $Z=(X_++X_-)/2$、$Y=(X_+-X_-)/2$。对任一这样的双线性收缩 $B$，同号两项合计 $2B(Z,Z)+2B(Y,Y)$，异号两项含展开中的负号后合计 $-2B(Z,Z)+2B(Y,Y)$。共同波动 $B(Z,Z)$ 精确消失。哪些单项实现这个相消，仍取决于模数和滞后段。[四项区间证书](../experiments/fixed_window_scan/README_BUMP2_CENTERED_BRANCHES.md)

## GRH 下两个中心化分支的一阶平均趋零

记 $\lambda=\log(2N)$。对充分大的偶数 $N$，在 Dirichlet GRH 下有

$$
\sup_{1\le a\le b\le2K}\left|\frac1K\sum_{h=a}^b E_s(h)\right|
\ll_f K^{-1/2}\lambda^{5/2}=o(1),\qquad s=\pm1 .
\tag{1}
$$

先计算主项的平均。用奇异级数乘积，

$$
\rho_N(h)=\prod_{p\mid h,\ p>2,\ p\nmid N}\left(1+\frac1{p-2}\right),\qquad
\sum_{h\le k}\rho_N(h)=k\frac{N}{\varphi(N)\mathfrak S(N)}+O(\log(2k)).
\tag{2}
$$

把左侧展开为平方自由因子的非负和，系数为 $q(d)=\prod_{p\mid d}(p-2)^{-1}$（只用奇的、与 $N$ 互素的平方自由 $d$）。Mertens 乘积给出 $\sum_{d\le T}q(d)\ll\log(2T)$，因此用 $\lfloor k/d\rfloor$ 换成 $k/d$、再补全 $d>k$ 的尾和，总误差为 $O(\log(2k))$。主项系数 $\prod_{p>2,\ p\nmid N}(1+1/[p(p-2)])$ 恰等于 $N/(\varphi(N)\mathfrak S(N))$，且一致有界。

令 $A_\chi=\sum_{(m,N)=1}\Lambda(m) f(m/N)\overline{\chi(m)}$ 和 $\Psi_\chi(x)=\sum_{n\le x}\Lambda(n)\chi(n)$。在空隙 $k+0.01<t<k+0.99$，条件 $h\le k$ 等价于 $h+s m/N\le t$，所以算术前缀由字符正交展开为

$$
\sum_{h\le k}Q_s(h)=
\frac{1}{N\mathfrak S(N)\varphi(N)}\sum_{\chi\bmod N}
\overline{\chi(s)} A_\chi\Psi_\chi(Nt)
-\frac{\mathbf 1_{s=+1}}{N\mathfrak S(N)}\sum_{(m,N)=1}\Lambda(m)^2 f(m/N).
\tag{3}
$$

最后一项剔除正支的 $n=m$，为 $O_f(\lambda)$。主字符满足 $A_{\chi_0}=N I_f+O_f(\sqrt N\lambda^2)$，从 RH 下的显式公式分部求和得到，去掉不互素的素数幂至多增加 $O_f(\lambda^2)$。在 $1<t\le 4K+1$，主字符对 (3) 的贡献与 (2) 乘 $I_f$ 之差为 $O_f(\log(2k)+kN^{-1/2}\lambda^2)$。

非主字符部分用 Parseval 给出的 $\varphi(N)^{-1}\sum_{\chi}|A_\chi|^2\ll_f N\log N$，再用 $\Psi_\chi(Nt)\ll\sqrt{Nt}\log^2(Nt)$ 的 GRH 界。由 Cauchy–Schwarz，中心化前缀 $B_s(k)=\sum_{h\le k}E_s(h)$ 满足 $B_s(k)\ll_f\sqrt k\lambda^{5/2}$，从而得到 (1)。此处不要求字符为奇，因为共同主项已处理主字符。

## 二阶界和剩余的素数相关

非主字符同样满足 [字符前缀均方界](S-MOVING-BAND.md#dirichlet-grh-下的统一上界) 的 $\int_X^{2X}|\Psi_\chi(x)|^2dx\ll X^2\lambda^2$。按虚部单位区间估计零点和的证明对偶字符也成立。对本原偶字符，显式公式在 $s=0$ 的平凡零点项为 $O(\log x+\log(2N))$。其中 $\log x$ 来自 $L'/L$ 的 $1/s$ 项，正则部分由函数方程化为在 $1$ 处的对数导数及 $O(\log(2N))$ 的 Gamma 与导子项。GRH 下 $1$ 与 $2$ 处对数导数之差由 Hadamard 乘积控制为 $O(\log(2N))$。这些误差都可吸收入该均方界。将 (3) 在空隙上积分，对任一二进尺度 $T\le2K$ 得到 $\sum_{T\le k<2T}|B_s(k)|^2\ll_f T^2\lambda^3$。离散分部求和给出

$$
\sum_{k\le2K}\left|\sum_{h\le k} X_s(h)\right|^2\ll_f K^3\lambda^3 .
$$

其中差分项由 $\sum_{T\le h<2T}|B_s(h)|/\sqrt h\ll_f T\lambda^{3/2}$ 作二进求和。由上界筛，对每支有 $|E_s(h)|\ll_f E(h)$，故分支对角项 $V_s(L)=\sum_{h\ge L}w_hX_s(h)^2$ 一致 $O_f(1)$。对任选两个符号和一个硬截断滞后段，像 [前缀差分估计](S-MOVING-BAND-LAGS.md#每个硬截断滞后段的统一上界) 那样分离移动端点与固定端点并用 Cauchy–Schwarz，得到每个配对项的绝对值 $O_f(\sqrt K\lambda^{3/2})$。

在原始四个 von Mangoldt 因子中，还能无条件去除重复采样。因为 $m,m'\le0.01N$，只要两对中的某个整数相同，必有 $m=m'$。两个大变量在 $h\ne l$ 时相隔至少 $0.98N$。每个 $(h,l)$ 的重复采样总量除以 $N^2\mathfrak S(N)^2$ 后为 $O_f(N^{-1}\lambda^4)$。乘上移动带的权重，总对角贡献为 $O_f(N^{-1}\lambda^4)$，每个滞后段至多 $O_f(KN^{-1}\lambda^4)$，都趋零。

一阶平均的趋零不能控制分支的平均平方。对角仍需 $K^{-1}\sum_{L\le h<2K}|E_s(h)|^2=o(1)$，或直接控制两支之差的均方。滞后段还需估计不同采样位置上的中心化相关。比如对每个所需符号组，$\sum_{\ell/K\in I,\,\ell\ge1}\max_u|\sum_{L\le h\le u}E_s(h)E_t(h+\ell)|=o(K)$ 足以使对应交叉项消失，其中 $u<2K-\ell$。现有界未给出这些二阶衰减。先前已证的 [模型权重误差和较小移位删除](S-MOVING-BAND-LAGS.md) 继续适用。新推导尚未形式化为 Lean。

排除重复采样后，距离分段的奇异级数主项能够统一求平均，并与模型匹配。[采样距离的证书与推导](S-SAMPLE-DISTANCE.md)
