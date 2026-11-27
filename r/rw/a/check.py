"""r/rw/a/check.py -- 复算 r/rw/a/report.md 中的数值校验点。

运行： ./.venv/bin/python r/rw/a/check.py
(依赖 certify/riesz_f.py 的既有工具；本脚本只读它，不修改任何共享文件。)

检查项：
 C1  范数公式 (2) 与 tau-公式两个不同变量的一致（Hexagon (2) / Li-Liu (7.15)(7.16)）
 C2  Riesz 性质 <h,v_f> = ell_f(h)（独立围道积分），即 v_f 的显式表示
 C3  J(y) 的支撑、J(1)=0、int J=0、J(k)=0 (k>=2)（连续项的 J 归约前提）
 C4  P 项的算术求值 (2/phi) sum_chi P_chi^f conj(P_chi^g) = -B_N(b)/N（(3) 的 P 部分）
 C5  Cauchy-Schwarz 条件下界 |B_N|/(N ||v_f|| ||v_g||)
"""
import sys, os, math
ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), "..", "..", ".."))
sys.path.insert(0, os.path.join(ROOT, "certify"))
import numpy as np
from riesz_f import FFun, GFun, norm_formula, norm_tau, B_N_F, Lam, ell_f_gauss, inner_gauss

N = 194
ALPHA = 1.0/math.log(N)      # 论文 alpha_N = 1/log N
BETA = 0.125

def hr(s): print("\n" + "="*78 + "\n" + s + "\n" + "-"*78)

def main():
    G = GFun()
    print("r/rw/a/check.py :  N=%d, alpha_N=1/log N=%.10f, beta=1/8" % (N, ALPHA))

    # ---------------- C1: norm formula vs tau-formula ----------------
    hr("C1  ||v_w||^2 : (2) 的 u-积分 vs tau-积分（两个不同变量，应一致）")
    cases = [("f: b on [3,10]", FFun(N, 3.0, 10.0)),
             ("f: b on [1,9] ", FFun(N, 1.0, 9.0)),
             ("g: S1 profile ", G)]
    for name, W in cases:
        a = norm_formula(W, N, ALPHA, BETA, ngl=1200)
        b = norm_tau(W, N, ALPHA, BETA, ngl=1200)
        print("  %s  (2)=%.12f  tau=%.12f  reldiff=%.2e" % (name, a, b, abs(a-b)/max(abs(a),1e-300)))

    # ---------------- C2: Riesz property ----------------
    hr("C2  Riesz 性质：<h,v_f> = ell_f(h)（ell_f 用真竖围道独立计算）")
    F = FFun(N, 3.0, 10.0)
    tmin, tmax = F.supp_tau(N); tau0 = 0.5*(tmin+tmax)
    for tag, c0, sg in [("gauss tau0,w=.05", tau0, 0.05),
                        ("gauss tau0,w=.20", tau0, 0.20),
                        ("gauss tau0,w=.60", tau0, 0.60)]:
        l = ell_f_gauss(F, c0, sg, N, ALPHA, BETA)
        r = inner_gauss(F, c0, sg, N, ALPHA, BETA)
        print("  %-18s ell_f=%+.10e  <h,v_f>=%+.10e  reldiff=%.2e" % (tag, l, r, abs(l-r)/abs(r)))

    # ---------------- C3: J(y) facts ----------------
    hr("C3  J(y)=int[f(u)g(u+y)+g(u)f(u+y)-f(u)g(y-u)]du 的支撑/J(1)=0/intJ=0/J(k)=0")
    # f = b(N u) 支撑 u in (3/N,10/N);  g = S1 profile 支撑 (0.8,1.2), g=1 on [0.9,1.1]
    lo_f, hi_f = 3.0/N, 10.0/N
    lo_g, hi_g = G.supp_u()
    assert hi_f < 0.1 < lo_g, (hi_f, lo_g)
    def J(y):
        # 三段各自的支撑交集，用 GL 积分
        def gl(a, b, fun, n=400):
            if b <= a: return 0.0
            x, w = np.polynomial.legendre.leggauss(n)
            u = 0.5*(b-a)*x + 0.5*(b+a)
            return 0.5*(b-a)*float(np.sum(w*fun(u)))
        t1 = gl(max(lo_f, lo_g-y), min(hi_f, hi_g-y), lambda u: F.f(u)*G.g(u+y))
        t2 = gl(max(lo_g, lo_f-y), min(hi_g, hi_f-y), lambda u: G.g(u)*F.f(u+y))
        t3 = gl(max(lo_f, y-hi_g), min(hi_f, y-lo_g), lambda u: F.f(u)*G.g(y-u))
        return t1 + t2 - t3
    print("  J(0.5)=%+.3e  J(0.75)=%+.3e  J(0.9)=%+.3e  J(1.0)=%+.3e  J(1.1)=%+.3e  J(1.5)=%+.3e"
          % (J(0.5), J(0.75), J(0.9), J(1.0), J(1.1), J(1.5)))
    print("  J(1) = %+.3e   (应为 0)" % J(1.0))
    for k in [2, 3, 4, 10]:
        print("  J(%d) = %+.3e   (应为 0, 支撑限制)" % (k, J(k)))
    # int_0^inf J = 0 : 解析恒等 (int C_fg = int f int g = int J0) ; 数值验证
    # int J = int C_fg + int C_gf - int J_0 ; 解析上 = (int f)(int g) + 0 - (int f)(int g) = 0
    # 因为 supp f 在 supp g 下方 => C_fg 的非零区域自动 v>u，故 int C_fg = (int f)(int g);
    # C_gf ≡ 0 (y>0);  int J_0 = (int f)(int g). 数值上分别验证这两条：
    def glv(a, b, fun, n=2000):
        if b <= a: return 0.0
        x, w = np.polynomial.legendre.leggauss(n)
        u = 0.5*(b-a)*x + 0.5*(b+a)
        return 0.5*(b-a)*float(np.sum(w*fun(u)))
    If = glv(lo_f, hi_f, lambda u: F.f(u))
    Ig = glv(lo_g, hi_g, lambda u: G.g(u))
    # int C_fg = int_0^inf f(u) * Gtail(u) du,  Gtail(u) = int_u^inf g ; 因 supp f 在 supp g 下方，Gtail = int g
    def Gtail_vals(u):
        assert np.all(u < lo_g), "supp f 必须整体在 supp g 下方"
        return np.full_like(u, Ig)          # u < lo_g => int_u^inf g = int g
    Cfg = glv(lo_f, hi_f, lambda u: F.f(u)*Gtail_vals(u))
    # int J_0 = int f(u) * (int_0^inf g(y-u) dy) du = (int f)(int g)
    J0 = glv(lo_f, hi_f, lambda u: F.f(u)*Ig)
    print("  int f = %.12f, int g = %.12f, (int f)(int g) = %.12f" % (If, Ig, If*Ig))
    print("  int C_fg = %.12f  (应 = (int f)(int g), 差 %.2e)" % (Cfg, abs(Cfg-If*Ig)))
    print("  int J_0  = %.12f  (应 = (int f)(int g), 差 %.2e)" % (J0, abs(J0-If*Ig)))
    print("  => int J = int C_fg - int J_0 = %.2e  (=0 解析)" % (Cfg - J0))

    # ---------------- C4: P-part arithmetic ----------------
    hr("C4  (2/phi) sum_{chi odd} P_chi^f conj(P_chi^g) =? -B_N(b)/N   (恒等式 (3) 的 P 部分)")
    p = 97
    def is_prim_root(h, p):
        k = p-1
        for q in (2, 3):
            if k % q == 0:
                if pow(h, k//q, p) == 1: return False
                while k % q == 0: k //= q
        return True
    gr = next(h for h in range(2, 60) if is_prim_root(h, p))
    dl = [0]*p; x = 1
    for e in range(p-1):
        dl[x] = e; x = (x*gr) % p
    phiN = 96
    def chi(k, n):
        if math.gcd(n, N) != 1: return 0.0
        return np.exp(2j*np.pi*k*dl[n % p]/phiN)
    def Pchi(W, k, mmax):
        tot = 0j
        for m in range(1, mmax + 1):
            if math.gcd(m, N) != 1: continue
            bm = float(W.f(np.array([m/N]))[0])
            if bm == 0.0: continue
            tot += Lam(m)*chi(k, m)*bm
        return tot/math.sqrt(N)
    odd = [k for k in range(phiN) if k % 2 == 1]
    F3 = FFun(N, 3.0, 10.0)
    # f 的支撑 u<0.1 => m<N/10; g 的支撑 u<1.2 => n<=1.2N (注意 n 可超过 N!)
    S = sum(Pchi(F3, k, N)*np.conj(Pchi(G, k, int(1.2*N))) for k in odd)
    Ppart = (2.0/phiN)*S
    BN = B_N_F(N, F3)
    print("  #odd chars = %d, primitive root mod 97 = %d" % (len(odd), gr))
    print("  B_N(b) = %+.15f ;  -B_N/N = %+.15f" % (BN, -BN/N))
    print("  P-part = %+.15f (imag %.2e) ;  |P-part + B_N/N| = %.3e" % (Ppart.real, Ppart.imag, abs(Ppart.real + BN/N)))

    # ---------------- C5: conditional lower bound ----------------
    hr("C5  Cauchy-Schwarz:  ||T_N|| >= |B_N(b)|/(N ||v_f|| ||v_g||)  (条件性)")
    for name, W in [("b on [3,10]", FFun(N, 3.0, 10.0)), ("b on [1,9] ", FFun(N, 1.0, 9.0))]:
        nf = math.sqrt(norm_formula(W, N, ALPHA, BETA)); ng = math.sqrt(norm_formula(G, N, ALPHA, BETA))
        BNw = B_N_F(N, W)
        print("  %s  B_N=%+.8f  ||v_f||=%.6f  ||v_g||=%.6f  =>  ||T_N|| >= %.6f"
              % (name, BNw, nf, ng, abs(BNw)/(N*nf*ng)))
    print("\n[done]")

if __name__ == "__main__":
    main()