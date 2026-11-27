#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""h/b/robust_checks.py -- C2 的频率口径/窗函数/因子稳健性 + C1 配对口径 + 控制量

只读 h/b/data/spec_N*_T10_dt0.1.npz。输出 h/b/data/robust.json。
"""
import os, sys, math, json
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
DATA = os.path.join(HERE, "data")


def load(N):
    return np.load(os.path.join(DATA, f"spec_N{N}_T10.0_dt0.1.npz"))


def band_fracs(u, dt, center, halfwidth):
    nt = len(u)
    xi = 2 * np.pi * np.fft.fftfreq(nt, dt)
    m = np.abs(xi - center) <= halfwidth
    m |= np.abs(-xi - center) <= halfwidth
    E = np.abs(np.fft.fft(u)) ** 2
    return float(E[m].sum() / E.sum())


def hann(u):
    n = len(u)
    return u * (0.5 - 0.5 * np.cos(2 * np.pi * np.arange(n) / (n - 1)))


def main():
    out = {}
    for N in (2986, 4006):
        d = load(N)
        V10 = d["V10"]
        nch = int(d["nch"])
        dt = float(d["dt"])
        lN = math.log(N)
        nt = d["Ualpha"].shape[1]
        xi = 2 * np.pi * np.fft.fftfreq(nt, dt)
        res = {}
        # (1) 原口径: u=(1+s)Av, 无窗
        f_raw = [0.5 * (band_fracs(d["Ualpha"][k], dt, lN, 0.5) +
                        band_fracs(d["Ubeta"][k], dt, lN, 0.5)) for k in range(10)]
        # (2) Hann 窗
        f_hann = [0.5 * (band_fracs(hann(d["Ualpha"][k]), dt, lN, 0.5) +
                         band_fracs(hann(d["Ubeta"][k]), dt, lN, 0.5)) for k in range(10)]
        # (3) 去掉 (1+s) 因子: 用 A v （保存在 npz 里没有 A 的 N>4006, 但 2986/4006 有 A）
        if "A" in d.files:
            A = d["A"]
            nt2 = (A.shape[0]) // 2
            VAv = A @ V10.T                     # (npts,10) = sum v_k g/(1+s)
            f_noF = [0.5 * (band_fracs(VAv[:nt2, k], dt, lN, 0.5) +
                            band_fracs(VAv[nt2:, k], dt, lN, 0.5)) for k in range(10)]
        else:
            f_noF = None
        # (4) 备择频带: 以 log(N/2) 为中心、logN 为中心 ±1.0
        f_n2 = [0.5 * (band_fracs(d["Ualpha"][k], dt, math.log(N / 2), 0.5) +
                       band_fracs(d["Ubeta"][k], dt, math.log(N / 2), 0.5)) for k in range(10)]
        f_w1 = [0.5 * (band_fracs(d["Ualpha"][k], dt, lN, 1.0) +
                       band_fracs(d["Ubeta"][k], dt, lN, 1.0)) for k in range(10)]
        # (5) C1 配对口径: 把共轭对合并成 373/500 个自由度后的有效支撑
        w = np.abs(V10) ** 2
        s_pair = []
        for k in range(10):
            wp = w[k] + w[k][::-1]              # 每对质量翻倍 -> 归一化
            wp = wp / wp.sum()
            s_pair.append(float(1.0 / np.sum(wp ** 2)))
        res["c2_frac_raw"] = [float(x) for x in f_raw]
        res["c2_median_raw"] = float(np.median(f_raw))
        res["c2_frac_hann"] = [float(x) for x in f_hann]
        res["c2_median_hann"] = float(np.median(f_hann))
        res["c2_frac_nofactor"] = None if f_noF is None else [float(x) for x in f_noF]
        res["c2_frac_logN2_band"] = [float(x) for x in f_n2]
        res["c2_frac_wide_band"] = [float(x) for x in f_w1]
        res["c1_s_pair"] = s_pair
        res["nch"] = nch
        res["df"] = float(xi[1] - xi[0])
        res["band_bins"] = int(np.sum(np.abs(xi) >= lN - 0.5) - np.sum(np.abs(xi) > lN + 0.5))
        out[str(N)] = res
        print(f"N={N}: C2 raw med={res['c2_median_raw']:.4f} hann={res['c2_median_hann']:.4f} "
              f"nofactor={None if res['c2_frac_nofactor'] is None else round(float(np.median(res['c2_frac_nofactor'])),4)} "
              f"log(N/2)-band={np.median(res['c2_frac_logN2_band']):.4f} "
              f"wide(±1)={np.median(res['c2_frac_wide_band']):.4f}")
        print(f"      C1 s_pair={np.round(s_pair,1)} (nch={nch}; 配对均匀极限~nch/2={nch/2:.0f})")
    with open(os.path.join(DATA, "robust.json"), "w", encoding="utf-8") as f:
        json.dump(out, f, indent=1, ensure_ascii=False, default=float)
    print("== wrote robust.json ==")


if __name__ == "__main__":
    main()
