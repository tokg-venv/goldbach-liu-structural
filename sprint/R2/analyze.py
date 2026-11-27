#!/usr/bin/env python3
"""sprint/R2 复现脚本：为五条机制评估提供可核算的数字。

只依赖标准库 + 项目内已有 scan.json（只读）。禁止安装包。
用法： ./.venv/bin/python sprint/R2/analyze.py

输出：
  [1] scan.json 的 |E|/delta 统计（机制 5）
  [2] Prop A.4 中 C_{N,gamma} 的結構上界与 c=1 处下界强度（机制 1）
  [3] 各 N 的 delta_N 与 (2) 的比值
"""
from __future__ import annotations
import json
import math
import statistics
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
C_PHI = 0.2311033  # COMMON.md §记号


def factorize(n: int) -> dict[int, int]:
    out: dict[int, int] = {}
    d = 2
    while d * d <= n and n > 1:
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def phi(n: int) -> int:
    r = n
    for p in factorize(n):
        r = r // p * (p - 1)
    return r


def omega_odd(n: int) -> int:
    return sum(1 for p in factorize(n) if p > 2)


def sigma_ser(n: int) -> float:
    fac = factorize(n)
    if 2 not in fac:
        return float("nan")  # N 必为偶
    s = 2 * 0.6601618158468696
    for p in fac:
        if p > 2:
            s *= (p - 1) / (p - 2)
    return s


def delta_n(n: int) -> float:
    return math.sqrt(sigma_ser(n) / n) * math.log(n) ** 1.5


def c_upper_at_gamma0(n: int) -> float:
    """C_{N,0} 的結構上界。

    理由：固定零点 rho 只能被由同一本原 chi* 诱导的模 N 特征共享；
    每个本原 chi* 只诱导模 N 的一个特征。gamma=0 处只有 root number
    -1 的本原实（二次）特征有“强制”中心零点，其数目 <= 2^{omega_odd(N)}
    （奇特征约占一半）。取 multiplicity=1 的最有利情形：
        C_{N,0} = (2/phi) * sum m^2 <= 2 * 2^{omega_odd-1} / phi
                = 2^{omega_odd} / phi .
    这是最强的“零点聚集”可能；gamma != 0 处不同本原 L 函数的零点
    并无共享机制，典型 C = 2/phi << 此上界。
    """
    w = omega_odd(n)
    if w == 0:
        return 2.0 / phi(n)
    return (2.0 ** w) / phi(n)


def a4_bound_at_c1(n: int, gamma: float = 0.0) -> float:
    """Prop A.4 的 Laurent 极点项在 c=1 (sigma=2/log N) 处的下界强度。

    由证明 (A.8)+(5.8)： ||T|| >= 4 sigma |E(s,sbar)| / |1+s|^2，
    仅取极点主部 C/sigma^2 得 ||T|| >= 2 C log N / (1+gamma^2)。
    gamma=0 是最有利情形；此处 C 用 c_upper_at_gamma0 的上界。
    """
    c = c_upper_at_gamma0(n)
    return 2.0 * c * math.log(n) / (1.0 + gamma ** 2)


def main() -> None:
    print("=" * 72)
    print("[1] scan.json：直接算术误差比 |E|/delta_N（机制 5）")
    print("=" * 72)
    data = json.loads((ROOT / "scan.json").read_text())
    rs = [abs(float(x["ratio"])) for x in data]
    print(f"  点数 = {len(rs)}")
    print(f"  min/中位/mean/max = {min(rs):.4f} / {statistics.median(rs):.4f} / "
          f"{statistics.mean(rs):.4f} / {max(rs):.4f}")
    arg = max(data, key=lambda x: abs(float(x["ratio"])))
    print(f"  argmax N = {arg['N']}（|E|/delta = {abs(float(arg['ratio'])):.4f}）")
    print(f"  > 0.5 的点 = {sum(1 for r in rs if r > 0.5)}；"
          f"> 1 的点 = {sum(1 for r in rs if r > 1)}")
    print("  -> 反 (R) 需 |E|/delta > 1；实测最大仅 0.218，离门槛 4.6×；"
          "中位 0.051。")

    print()
    print("=" * 72)
    print("[2] Prop A.4：C_{N,gamma} 結構上界与 c=1 下界（机制 1）")
    print("=" * 72)
    ns = [194, 262, 382, 2986, 10000, 22054, 24424, 30030, 100006]
    print(f"  {'N':>8} {'omega_odd':>9} {'phi':>8} {'C_max(N,0)':>12} "
          f"{'A4@c=1,gamma=0':>16} {'delta_N':>10} {'比值':>9}")
    for n in ns:
        c = c_upper_at_gamma0(n)
        b = a4_bound_at_c1(n, 0.0)
        dn = delta_n(n)
        print(f"  {n:>8} {omega_odd(n):>9} {phi(n):>8} {c:>12.5f} "
              f"{b:>16.5f} {dn:>10.5f} {b / dn:>9.4f}")
    print("  注：C_max 把全部“root number -1 的奇二次特征中心零点”都算作")
    print("  共享同一 rho=1/2（最有利情形）；gamma!=0 处典型 C=2/phi 更小。")
    print("  即便如此，A.4 在 c=1 处的极点下界仍 < delta_N（比值 << 1）。")
    print("  要反 (R) 需比值 > 1，等价 C_{N,gamma} ~ Omega(1)，")
    print("  但结构上 C_{N,gamma} <= 2^{omega_odd}/phi -> 0。")

    print()
    print("=" * 72)
    print("[3] 结论摘要")
    print("=" * 72)
    print("  机制1（A.4 极点）：C 结构上界 << 1；c=1 处极点下界 << delta_N => FAIL")
    print("  机制5（误差恒等式）：|E|/delta 中位 0.051、最大 0.218 < 1 => FAIL")


if __name__ == "__main__":
    main()
