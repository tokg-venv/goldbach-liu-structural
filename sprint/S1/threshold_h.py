#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""S1: 证伪弱 Hypothesis S 所需下界量级的精确计算。

只依赖标准库（math/json），不安装任何包。
输出 sprint/S1/threshold_h.json。

核心公式（与 liu-goldbach.txt / sprint/COMMON.md 一致）：
  S(N)   = 2 C2 prod_{p|N, p>2} (p-1)/(p-2),  C2 = 0.6601618158468696...
  delta_N = sqrt(S(N)/N) * (log N)^{3/2}
  eta_N   = h(N)^2 (log N)^3 / (N S(N))          (论文 (1.7)，要求 <= 1/4)
  Theta(eta) = 1/(2 sqrt(eta(1-eta)))            (= 门槛/delta_N)
  (S) 字典 (2.28): ||T_N|| <= S(N)/(2 h(N) sqrt(1-eta_N)) = delta_N * Theta(eta)
  实测外推 ||T_N|| ~ c_inf * delta_N,  c_inf = 1.1990194932975695 (sprint/e0_analysis.json)
  rho = c_inf / Theta   (rho < 1 表示 (S) 数值成立)
Prop A.4 (论文附录 A.4):
  lim inf_{c->0} c ||T_{N,c}|| >= 2 C_{N,gamma} log N / (1+gamma^2),
  C_{N,gamma} = (2/phi(N)) sum_{chi odd} m_chi(rho)^2  (简单零点 => C <= 1).
"""
import json
import math
from pathlib import Path

OUT = Path(__file__).resolve().parent / "threshold_h.json"

C2 = 0.6601618158468696      # 孪生素数常数 prod_{p>2}(1-1/(p-1)^2)
C_INF = 1.1990194932975695   # sprint/e0_analysis.json: ||T_N||/delta_N 的 T->inf 外推
D_HEX = 2                    # Hexagon 下界 (log N)^D / sqrt(N) 取 D=2（阶段性定论.md:150）


def singular_series_10k(k):
    """N = 10^k = 2^k 5^k，唯一奇素因子 p=5 => prod (p-1)/(p-2) = 4/3。"""
    return 2.0 * C2 * (4.0 / 3.0)


def phi_10k(k):
    """phi(10^k) = 10^k (1-1/2)(1-1/5) = 0.4 * 10^k。"""
    return 0.4 * (10.0 ** k)


def log_star(n):
    """迭代自然对数到 <=1 的次数（log* N 的自然对数版本）。"""
    x = math.log(n)
    k = 1
    while x > 1.0:
        x = math.log(x)
        k += 1
    return float(k)


def h_value(name, N):
    L = math.log(N)
    LL = math.log(L)
    LLL = math.log(LL)  # N>=10^4 => LL>=2.22>1，安全
    return {
        "loglog N": LL,
        "logloglog N": LLL,
        "log* N": log_star(N),
        "sqrt(loglog N)": math.sqrt(LL),
        "loglog N / logloglog N": LL / LLL,
    }[name]


H_NAMES = ["loglog N", "logloglog N", "log* N",
           "sqrt(loglog N)", "loglog N / logloglog N"]
NS = [(4, 10 ** 4), (6, 10 ** 6), (8, 10 ** 8),
      (10, 10 ** 10), (20, 10 ** 20), (100, 10 ** 100)]

rows = []
for k, N in NS:
    L = math.log(N)
    S = singular_series_10k(k)
    delta = math.sqrt(S / N) * L ** 1.5
    phi = phi_10k(k)
    for hname in H_NAMES:
        h = h_value(hname, N)
        eta = h * h * L ** 3 / (N * S)
        admissible = 0 < eta <= 0.25
        Theta = 1.0 / (2.0 * math.sqrt(eta * (1.0 - eta))) if 0 < eta < 0.5 else None
        # 门槛（论文 (2.28) 精确式）
        thr_exact = S / (2.0 * h * math.sqrt(1.0 - eta)) if eta < 1.0 else None
        # 渐近门槛 𝔖/(2h)（eta 很小时等价）
        thr_asym = S / (2.0 * h)
        measured = C_INF * delta
        # 恒等式校验：thr_exact == delta * Theta
        identity_err = (abs(thr_exact - delta * Theta) / thr_exact
                        if thr_exact and Theta else None)
        rho = measured / thr_exact if thr_exact else None  # = c_inf/Theta
        # 与现有工具 Hexagon (log N)^D/sqrt(N) 的差距倍数
        hex_bound = L ** D_HEX / math.sqrt(N)
        gap_hex = thr_asym / hex_bound
        # Prop A.4：达到 thr_asym 所需 C（c=1 的乐观外推；实际 liminf 是 c->0）
        C_gamma1 = S * (1.0 + 1.0 ** 2) / (4.0 * h * L)          # 低零 gamma~1
        C_gammaL = S * (1.0 + L * L) / (4.0 * h * L)             # 典型零 gamma~log N
        # 零点密度：每特征在高度 gamma 附近单位高度的零点数 ~ (1/2pi) log(N gamma/2pi)
        lam_g1 = math.log(N / (2.0 * math.pi)) / (2.0 * math.pi)
        lam_gL = math.log(N * L / (2.0 * math.pi)) / (2.0 * math.pi)
        # 若要求 fraction=C 的奇特征零点落在该点：需窗口 w ~ C/lambda
        w_g1 = C_gamma1 / lam_g1
        w_gL = C_gammaL / lam_gL
        # 需要的（简单零点）特征个数 k = C * phi/2
        k_chars_g1 = C_gamma1 * phi / 2.0
        k_chars_gL = C_gammaL * phi / 2.0
        rows.append({
            "N": int(N), "k": k, "S": S, "logN": L, "delta": delta,
            "phi": phi, "odd_chars": phi / 2.0,
            "h_name": hname, "h": h, "eta": eta, "admissible": admissible,
            "Theta": Theta, "threshold_exact": thr_exact,
            "threshold_asym_1_over_2h": thr_asym,
            "delta_Theta_identity_relerr": identity_err,
            "measured_normT": measured, "rho": rho,
            "S_numeric": (rho < 1.0) if rho is not None else None,
            "threshold_over_delta": Theta,
            "measured_over_delta": C_INF,
            "gap_vs_hexagon_D2": gap_hex,
            "propA4_C_needed_gamma1": C_gamma1,
            "propA4_C_needed_gamma_logN": C_gammaL,
            "propA4_k_chars_gamma1": k_chars_g1,
            "propA4_k_chars_gamma_logN": k_chars_gL,
            "propA4_lambda_gamma1": lam_g1,
            "propA4_lambda_gamma_logN": lam_gL,
            "propA4_window_gamma1": w_g1,
            "propA4_window_gamma_logN": w_gL,
            "propA4_typical_spacing_gamma1": 1.0 / lam_g1,
            "propA4_typical_spacing_gamma_logN": 1.0 / lam_gL,
        })

# 汇总：哪种 h 门槛最低/最高、余量最小
summary = {}
for hname in H_NAMES:
    sub = [r for r in rows if r["h_name"] == hname]
    summary[hname] = {
        "threshold_at_1e100": next(r["threshold_exact"] for r in sub if r["k"] == 100),
        "rho_at_1e100": next(r["rho"] for r in sub if r["k"] == 100),
        "all_admissible_1e4_to_1e100": all(r["admissible"] for r in sub) or
            [r["k"] for r in sub if not r["admissible"]],
    }

out = {
    "meta": {
        "C2": C2, "c_inf": C_INF, "D_hexagon": D_HEX,
        "formulas": {
            "delta_N": "sqrt(S(N)/N)*(log N)^{3/2}",
            "eta_N": "h^2 (log N)^3/(N S(N))",
            "Theta": "1/(2 sqrt(eta(1-eta)))",
            "threshold_S": "S(N)/(2 h sqrt(1-eta)) = delta_N*Theta(eta)",
            "rho": "c_inf/Theta  (<1 => (S) holds numerically)",
            "gap_hexagon": "(S/(2h)) / ((log N)^2/sqrt(N))",
        },
        "note": "N=10^k => S(N)=2C2*4/3=1.76043...; phi(N)=0.4*10^k; log* 用自然对数迭代",
    },
    "rows": rows,
    "summary": summary,
}
OUT.write_text(json.dumps(out, ensure_ascii=False, indent=2), encoding="utf-8")
print("written", OUT, "rows:", len(rows))
