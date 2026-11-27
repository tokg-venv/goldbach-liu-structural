"""h2/b/dyadic/profile.py -- dyadic lag-band decomposition of the HS integral I_N and its P/D/K two-stage cancellation.

Lag is defined on the integer grid: k = |i-j| (i,j = t-indices, lines share the t-grid),
band edges in units of k: {0},{1},{2,3},{4..7},{8..15},{16..31},{32..63},{64..127},{>=128}.
All sums are dt^2 * X_ij conj(Y_ij)/|den_ij|^2 (real symmetric measure).
Kernels recovered from the exact split: MP=dt P/den, MD=-dt D/den, MK=-dt K/den, M=dt E/den.
"""
import numpy as np, math, os, json, sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
KEDGES = [0, 1, 2, 4, 8, 16, 32, 64, 128, 10**9]


def load(tag):
    return np.load(os.path.join(ROOT, 'h2', 'b', 'data', tag + '.npz'))


def raw_kernels(d):
    s = d['s']; dt = float(d['dt'])
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    P = d['MP'] * den / dt
    D = -d['MD'] * den / dt
    K = -d['MK'] * den / dt
    E = d['M'] * den / dt
    return P, D, K, E, s, dt, den


def main():
    tag = sys.argv[1] if len(sys.argv) > 1 else 'split_N2986_T10_dt0.1'
    d = load(tag)
    N = int(d['N']); alpha = float(d['alpha']); beta = float(d['beta'])
    P, D, K, E, s, dt, den = raw_kernels(d)
    nt = len(s) // 2
    ts = d['ts']
    T = float(ts[-1])
    err = float(np.abs(E - (P - D - K)).max() / np.abs(E).max())
    wgt = dt * dt / np.abs(den) ** 2
    wP = wgt * np.abs(P) ** 2; wD = wgt * np.abs(D) ** 2; wK = wgt * np.abs(K) ** 2
    wPD = wgt * 2 * np.real(P * np.conj(D)); wPK = wgt * 2 * np.real(P * np.conj(K)); wDK = wgt * 2 * np.real(D * np.conj(K))
    wE = wgt * np.abs(E) ** 2
    IP = float(wP.sum()); ID = float(wD.sum()); IK = float(wK.sum())
    CPD = float(wPD.sum()); CPK = float(wPK.sum()); CDK = float(wDK.sum())
    IE = float(wE.sum())
    assert abs(IE - (IP + ID + IK - CPD - CPK + CDK)) / IE < 1e-10
    Kmat = np.abs(np.subtract.outer(np.arange(nt), np.arange(nt)))
    print(f'=== {tag}: N={N} alpha={alpha:.6f} beta={beta} dt={dt} nt={nt} T={T}', flush=True)
    print(f'split rel err |E-(P-D-K)|/|E| = {err:.2e}', flush=True)
    print(f'I_P={IP:.4f} I_D={ID:.4f} I_K={IK:.4f} | C_PD={CPD:.4f} C_PK={CPK:.4f} C_DK={CDK:.4f}', flush=True)
    print(f'I_E = {IE:.6f}  (||T||_HS={math.sqrt(IE):.4f})', flush=True)
    print('\n band |Δt|          IP       ID       IK      C_PD      C_PK      C_DK       IE      IR1    f_IE  IE/floor rhoPD  rhoPK  fIP', flush=True)
    rows = []
    for j in range(len(KEDGES) - 1):
        lo, hi = KEDGES[j], KEDGES[j + 1]
        m = (Kmat >= lo) & (Kmat < hi)
        M = np.tile(m, (2, 2))
        def s_(w):
            return float(w[M].sum())
        ip, idn, ik = s_(wP), s_(wD), s_(wK)
        cpd, cpk, cdk = s_(wPD), s_(wPK), s_(wDK)
        ie = s_(wE)
        ir1 = ip + idn - cpd
        rhoPD = cpd / (2 * math.sqrt(ip * idn)) if ip * idn > 0 else 0.0
        rhoPK = cpk / (2 * math.sqrt(ip * ik)) if ip * ik > 0 else 0.0
        floor = ip + idn + ik
        lab = f'[{lo*dt:g},{hi*dt:g})' if hi < 10**9 else f'[{lo*dt:g},inf)'
        rows.append(dict(band=lab, lo=lo * dt, hi=(hi * dt) if hi < 10**9 else None, klo=lo, khi=hi,
                         IP=ip, ID=idn, IK=ik, CPD=cpd, CPK=cpk, CDK=cdk, IE=ie, IR1=ir1,
                         rhoPD=rhoPD, rhoPK=rhoPK, floor=floor,
                         fIE=ie / IE, fIP=ip / IP))
        print(f'{lab:>14s} {ip:9.3f} {idn:9.3f} {ik:9.3f} {cpd:9.3f} {cpk:9.3f} {cdk:9.3f} {ie:9.4f} {ir1:9.3f} {ie/IE:7.4f} {ie/floor:8.4f} {rhoPD:+.3f} {rhoPK:+.3f} {ip/IP:6.3f}', flush=True)
    print(f'{"TOTAL":>14s} {IP:9.3f} {ID:9.3f} {IK:9.3f} {CPD:9.3f} {CPK:9.3f} {CDK:9.3f} {IE:9.4f}', flush=True)
    print('CHECK sum bands / totals: IP %.6f ID %.6f IK %.6f IE %.6f' % (
        sum(r['IP'] for r in rows) / IP, sum(r['ID'] for r in rows) / ID, sum(r['IK'] for r in rows) / IK, sum(r['IE'] for r in rows) / IE), flush=True)
    out = dict(tag=tag, N=N, alpha=alpha, beta=beta, dt=dt, nt=nt, T=T, split_err=err,
               totals=dict(IP=IP, ID=ID, IK=IK, CPD=CPD, CPK=CPK, CDK=CDK, IE=IE), rows=rows)
    op = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', tag.replace('split_', 'prof_') + '.json')
    os.makedirs(os.path.dirname(op), exist_ok=True)
    json.dump(out, open(op, 'w'), indent=1)
    print('saved', op, flush=True)


if __name__ == '__main__':
    main()
