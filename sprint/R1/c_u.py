#!/usr/bin/env python3
"""
sprint/R1/c_u.py  --  R1: Buchstab omega(u) 与 c(u)=omega(u)-omega(u+1) 的精确计算

方法（关键改进，相对 r/rw/b/omega.py）：
    不直接插值 omega(u)（它趋于常数 e^{-gamma}，插值 + 相减会 catastrophic
    cancellation，r/rw/b 在 u>=29 触到 ~5e-52 地板）。
    改为追踪 d(u) := omega(u) - e^{-gamma}。由 (u*omega)'=omega(u-1) 与
    omega->e^{-gamma} 得 d 满足同一齐次时滞方程：
        u*d(u) = n*d(n) + int_{n}^{u} d(s-1) ds,   u in [n,n+1].
    d 的超指数衰减由递归本身携带（相对精度不损失），mpmath 高 dps 即可
    算到 u=60（c(60) ~ 1e-128）。

    每个单位区间用 Chebyshev 谱插值（Clenshaw 求值；原函数闭式积分），
    [1,2] 上 d(u)=1/u-e^{-gamma} 的积分用解析式，无任何求积误差。

输出：sprint/R1/c_u.json，并在 stdout 打印校验与摘要。
禁止装包（仅用 mpmath / 标准库）。
"""
import json
import math
import os
import sys
from mpmath import mp

# ----------------------------------------------------------------------------
# 精度与参数
# 可由环境变量覆盖，用于收敛性自检（不同 Chebyshev 次数 / 精度）
mp.dps = int(os.environ.get('R1_DPS', '260'))   # 远高于 c(60)~1e-128 所需
NCHEB = int(os.environ.get('R1_NCHEB', '64'))   # 每单位区间 Chebyshev 次数
M = NCHEB + 1
THETA = [(2 * k + 1) * mp.pi / (2 * M) for k in range(M)]
XI = [mp.cos(t) for t in THETA]                       # Gauss-Chebyshev 节点
COS = [[mp.cos(n * t) for t in THETA] for n in range(M + 2)]  # COS[n][k]=T_n(x_k)
E = mp.e ** (-mp.euler)                               # e^{-gamma}
UMAX = 61                  # 构建区间 [2,61]，可算 c(u) 至 u=60
ZERO = mp.mpf(0)


def cheb_coef(vals):
    """由 M 个节点值求 Chebyshev 系数（f = a0/2 + sum_{n>=1} a_n T_n）。"""
    a = [2 * mp.fsum(vals[k] * COS[n][k] for k in range(M)) / M for n in range(M)]
    a[0] /= 2
    return a


def cheb_val(a, x):
    """Clenshaw 求值。"""
    b1, b2 = ZERO, ZERO
    for n in range(len(a) - 1, 0, -1):
        b0 = 2 * x * b1 - b2 + a[n]
        b2, b1 = b1, b0
    return x * b1 - b2 + a[0]


def antideriv_at_nodes(a):
    """返回 [int_{-1}^{x_k} f(t) dt]_{k=0..M-1}，f 由系数 a 给出。"""
    out = []
    for k in range(M):
        x = XI[k]
        tot = a[0] * (x + 1)          # a[0] 已是 c_0/2，无需再 /2
        if M > 1:
            tot += a[1] * (x * x - 1) / 2
        for n in range(2, M):
            sgn = -1 if n % 2 == 0 else 1          # (-1)^{n+1}
            G = (COS[n + 1][k] / (2 * (n + 1)) - COS[n - 1][k] / (2 * (n - 1))
                 - sgn * (mp.mpf(1) / (2 * (n + 1)) - mp.mpf(1) / (2 * (n - 1))))
            tot += a[n] * G
        out.append(tot)
    return out


def antideriv_full(a):
    """int_{-1}^{1} f(t) dt。"""
    tot = 2 * a[0]                    # int_{-1}^1 T_0 = 2
    for n in range(2, M):
        if n % 2 == 0:
            tot += a[n] * (mp.mpf(1) / (n + 1) - mp.mpf(1) / (n - 1))
    return tot


# ----------------------------------------------------------------------------
# 构建 d(u) = omega(u)-e^{-gamma} 的逐区间 Chebyshev 表示
COEFF = {}        # COEFF[n]: 区间 [n,n+1] 上 d 的 Chebyshev 系数
D_END = {}        # D_END[n] = d(n)


def build():
    D_END[2] = mp.mpf('0.5') - E                       # d(2)=1/2-e^{-gamma}（精确）
    for n in range(2, UMAX):
        if n == 2:
            # [2,3]: 用解析积分 int_1^{u-1} d = log(u-1) - E*(u-2)
            vals = []
            for k in range(M):
                u = n + (1 + XI[k]) / 2
                integ = mp.log(u - 1) - E * (u - 2)
                vals.append((n * D_END[n] + integ) / u)
            COEFF[n] = cheb_coef(vals)
            D_END[3] = (n * D_END[n] + mp.log(2) - E) / 3
        else:
            aprev = COEFF[n - 1]
            A = antideriv_at_nodes(aprev)
            vals = [(n * D_END[n] + A[k] / 2) / (n + (1 + XI[k]) / 2) for k in range(M)]
            COEFF[n] = cheb_coef(vals)
            D_END[n + 1] = (n * D_END[n] + antideriv_full(aprev) / 2) / (n + 1)


def d_val(u):
    u = mp.mpf(u)
    if u <= 1:
        raise ValueError('u>1 required')
    if u <= 2:
        return 1 / u - E
    n = int(mp.floor(u))
    if n > UMAX:
        raise ValueError(f'build higher: u={u}')
    if n == UMAX:                       # 区间 [UMAX-1,UMAX] 的右端点
        return D_END[UMAX]
    return cheb_val(COEFF[n], 2 * (u - n) - 1)


def omega(u):
    return E + d_val(u)


def c_val(u):
    """c(u)=omega(u)-omega(u+1)=d(u)-d(u+1)。"""
    return d_val(u) - d_val(u + 1)


# ----------------------------------------------------------------------------
# 校验
def selfcheck():
    out = {}
    out['d2_minus_(1/2-e^-gamma)'] = mp.nstr(D_END[2] - (mp.mpf('0.5') - E), 6)
    ref3 = (1 + mp.log(2)) / 3 - E
    out['d3_minus_((1+ln2)/3-e^-gamma)'] = mp.nstr(D_END[3] - ref3, 6)
    # 端点连续性：左极限 cheb_val(COEFF[n-1],+1) vs 右极限 D_END[n]
    maxjump = ZERO
    for n in range(3, UMAX):
        left = cheb_val(COEFF[n - 1], mp.mpf(1))
        maxjump = max(maxjump, abs(left - D_END[n]))
    out['max_endpoint_jump'] = mp.nstr(maxjump, 6)
    # 时滞 ODE 残差 u*d' + d - d(u-1) = 0（中心差分，h=1e-40）
    h = mp.mpf('1e-40')
    maxres = ZERO
    for uu in ['2.37', '3.61', '5.2', '7.77', '12.44', '20.5', '30.7', '45.3', '59.6']:
        u = mp.mpf(uu)
        der = (d_val(u + h) - d_val(u - h)) / (2 * h)
        res = abs(u * der + d_val(u) - d_val(u - 1))
        maxres = max(maxres, res / max(abs(d_val(u)), mp.mpf('1e-200')))
    out['max_relative_ODE_residual'] = mp.nstr(maxres, 6)
    return out


# ----------------------------------------------------------------------------
# 主计算：整数点表 + 连续极值搜索
def compute():
    c_int = {}
    omega_int = {}
    for u in range(2, 61):
        c_int[str(u)] = mp.nstr(c_val(u), 30)
        omega_int[str(u)] = mp.nstr(omega(u), 30)

    # 连续区间 [2,60] 上扫描 c(u)：负向极值（含端点 u=2）与正向局部极值
    NSUB = 16
    neg = (ZERO, ZERO)   # (c, u) 最负
    pos = (ZERO, ZERO)   # (c, u) 最正
    absmax = (ZERO, ZERO)
    for n in range(2, 60):
        for j in range(NSUB + 1):
            if n == 2 and j == 0:
                u = mp.mpf(2)
            elif n == 59 and j == NSUB:
                u = mp.mpf(60)
            else:
                u = mp.mpf(n) + mp.mpf(j) / NSUB
            cv = c_val(u)
            if cv < neg[0]:
                neg = (cv, u)
            if cv > pos[0]:
                pos = (cv, u)
            if abs(cv) > absmax[0]:
                absmax = (abs(cv), u)

    # 正向极大值精修：黄金分割搜索 pos[1] 附近 ±1/NSUB
    def golden_max(a, b):
        gr = (mp.sqrt(5) - 1) / 2
        c, d = b - gr * (b - a), a + gr * (b - a)
        fc, fd = c_val(c), c_val(d)
        for _ in range(160):
            if fc > fd:
                b, d, fd = d, c, fc
                c = b - gr * (b - a)
                fc = c_val(c)
            else:
                a, c, fc = c, d, fd
                d = a + gr * (b - a)
                fd = c_val(d)
        um = (a + b) / 2
        return c_val(um), um

    pos_ref = golden_max(max(mp.mpf(2), pos[1] - mp.mpf(1) / NSUB),
                         min(mp.mpf(60), pos[1] + mp.mpf(1) / NSUB))
    # 若精修结果更大则采用
    if pos_ref[0] > pos[0]:
        pos = pos_ref
    # 负向极小（最负）精修
    def golden_min(a, b):
        gr = (mp.sqrt(5) - 1) / 2
        c, d = b - gr * (b - a), a + gr * (b - a)
        fc, fd = c_val(c), c_val(d)
        for _ in range(160):
            if fc < fd:
                b, d, fd = d, c, fc
                c = b - gr * (b - a)
                fc = c_val(c)
            else:
                a, c, fc = c, d, fd
                d = a + gr * (b - a)
                fd = c_val(d)
        um = (a + b) / 2
        return c_val(um), um

    neg_ref = golden_min(max(mp.mpf(2), neg[1] - mp.mpf(1) / NSUB),
                         min(mp.mpf(60), neg[1] + mp.mpf(1) / NSUB))
    if neg_ref[0] < neg[0]:
        neg = neg_ref
    if abs(neg[0]) > absmax[0]:
        absmax = (abs(neg[0]), neg[1])
    if pos[0] > absmax[0]:
        absmax = (pos[0], pos[1])

    return {
        'c_int': c_int,
        'omega_int': omega_int,
        'c_max_positive': {'value': mp.nstr(pos[0], 20), 'u': mp.nstr(pos[1], 15)},
        'c_max_negative': {'value': mp.nstr(neg[0], 20), 'u': mp.nstr(neg[1], 15)},
        'abs_c_max': {'value': mp.nstr(absmax[0], 20), 'u': mp.nstr(absmax[1], 15)},
    }


# ----------------------------------------------------------------------------
# 阈值反推：log z > 2 C_u / c(u);  z=(log X)^d, d=eps/3
#   => 所需 c(u) > 2 C_u / log z = 6 C_u / (eps * log log X)
def threshold_inversion():
    Xlist = [mp.mpf(10) ** 8, mp.mpf(10) ** 10, mp.mpf(10) ** 20]
    epslist = [mp.mpf(1), mp.mpf('0.5'), mp.mpf('0.1')]
    CU = mp.mpf(1)         # b.md §12 的基准归一化 C_u=1
    rows = []
    for X in Xlist:
        L = mp.log(X)
        loglogX = mp.log(L)
        for eps in epslist:
            d = eps / 3
            logz = d * loglogX
            need_c = 2 * CU / logz
            rows.append({
                'X': mp.nstr(X, 5), 'logX': mp.nstr(L, 12),
                'loglogX': mp.nstr(loglogX, 12), 'eps': mp.nstr(eps, 4),
                'd': mp.nstr(d, 8), 'log_z': mp.nstr(logz, 12),
                'C_u': mp.nstr(CU, 4),
                'required_c': mp.nstr(need_c, 12),
            })
    return rows


def main():
    build()
    checks = selfcheck()
    data = compute()
    thr = threshold_inversion()

    # 真正可行的 c(u)：还需 u > u0 = 2 + 2(D+2)/d = 2 + 6(D+2)/eps
    D = mp.mpf(2)
    feas = []
    for eps in [mp.mpf(1), mp.mpf('0.5'), mp.mpf('0.1')]:
        u0 = 2 + 6 * (D + 2) / eps
        # 在 u>=u0 上取 c(u) 的最大值（用已算的整数点；u0 非整数时向上取整并含相邻）
        best = (mp.mpf('-inf'), None)
        for u in range(max(2, int(mp.ceil(u0))), 61):
            cv = mp.mpf(data['c_int'][str(u)])
            if cv > best[0]:
                best = (cv, int(u))
        feas.append({'D': mp.nstr(D, 3), 'eps': mp.nstr(eps, 4),
                     'u0': mp.nstr(u0, 12),
                     'max_positive_c_at_u_ge_u0': (mp.nstr(best[0], 10) if best[1] is not None else 'none (all c(u)<=0 for u>=u0 in [2,60])'),
                     'at_u': best[1]})

    out = {
        'meta': {
            'task': 'R1: Hexagon 渐近反驳的现实可算性判定',
            'method': 'd=omega-e^-gamma 时滞方程 Chebyshev 谱法（避免与常数相减的抵消）',
            'mp_dps': mp.dps, 'NCHEB': NCHEB, 'UMAX': UMAX,
            'equation': 'u*omega(u)=1+int_1^{u-1}omega; c(u)=omega(u)-omega(u+1)',
            'selfcheck': checks,
        },
        'data': data,
        'threshold_inversion_Cu_eq_1': thr,
        'feasible_c_at_u_ge_u0': feas,
        'note': 'C_u=1 为 r/rw/b.md §12 归一化；结果对 C_u 线性缩放。',
    }

    here = os.path.dirname(os.path.abspath(__file__))
    outpath = os.environ.get('R1_JSON', os.path.join(here, 'c_u.json'))
    with open(outpath, 'w', encoding='utf-8') as f:
        json.dump(out, f, ensure_ascii=False, indent=2)

    print('=== selfcheck ===')
    for k, v in checks.items():
        print(f'  {k}: {v}')
    print('\n=== c(u) 整数点（节选）===')
    for u in [2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 20, 24, 26, 27, 28, 30, 40, 50, 60]:
        print(f'  c({u:2d}) = {mp.nstr(mp.mpf(data["c_int"][str(u)]), 12):>16}   '
              f'omega = {mp.nstr(mp.mpf(data["omega_int"][str(u)]), 14)}')
    print('\n=== 连续极值（u in [2,60]）===')
    print('  max c (positive):', data['c_max_positive'])
    print('  min c (negative):', data['c_max_negative'])
    print('  max |c|         :', data['abs_c_max'])
    print('\n=== 阈值反推（C_u=1）===')
    for r in thr:
        print(f'  X={r["X"]:>8} eps={r["eps"]:>5}: log z={r["log_z"]:>12}  '
              f'需要 c(u) > {r["required_c"]}')
    print('\n=== 可行 u (D=2) 上的最大正 c(u) ===')
    for r in feas:
        print(f'  eps={r["eps"]:>5}: u0={r["u0"]:>8}  max c(u>=u0)={r["max_positive_c_at_u_ge_u0"]} @ u={r["at_u"]}')
    print('\nwritten:', outpath)


if __name__ == '__main__':
    main()
