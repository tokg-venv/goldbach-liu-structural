"""s1/scan.py -- task-64 numerics: counting, sharp band-edge constant, explicit bounds.

Run:  ./.venv/bin/python s1/scan.py
Writes s1/data.json.  All arithmetic is exact-integer enumeration; Lambda via SPF sieve.
"""
import numpy as np, math, sys, json, os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import lib_kernel as LK, lib_count as LCc

def B_coef(m, alpha, beta):
    return sum(m ** (-2 - 2 * sig) / (2 * (1 + sig)) for sig in (alpha, beta))

def pair_stats(N, Xi, alpha, beta):
    X = int(math.floor(math.exp(Xi)))
    Lam = LK.lambdas(2 * X + 2)
    cop = LCc.coprime_mask(X, N)
    C = 0; W1 = 0.0; W2 = 0.0; Tnew = 0.0
    fams = [('m', k) for k in range(1, (2 * X) // N + 1)] + [('p', k) for k in range(1, X // N + 1)]
    for kind, k in fams:
        L = k * N
        if kind == 'm':
            lo = max(1, L - X); hi = min(X, L - 1)
            if hi < lo: continue
            m = np.arange(lo, hi + 1); n = L - m; ok = cop[lo:hi + 1]
            if L % 2 == 0: ok = ok & (m != L // 2)
        else:
            hi = X - L
            if hi < 1: continue
            m = np.arange(1, hi + 1); n = m + L; ok = cop[1:hi + 1]
        if not ok.any(): continue
        mm = m[ok]; nn = n[ok]
        w = Lam[mm] * Lam[nn] * np.sqrt(mm.astype(float) * nn.astype(float))
        C += int(ok.sum()); W2 += float(w.sum())
        W1 += float((w / (mm.astype(float) * nn.astype(float))).sum())
        Tnew += float((w * np.sqrt(np.array([B_coef(int(x), alpha, beta) for x in mm]) *
                                   np.array([B_coef(int(x), alpha, beta) for x in nn]))).sum())
    kap2 = 1.0 / (2 * (1 + alpha)) + 1.0 / (2 * (1 + beta))
    return dict(X=X, C=C, W1=W1, W2=W2, C_new=2 * math.pi * Tnew, C_W1=2 * math.pi * kap2 * W1)

def model_Q(N, Xi, alpha, beta, psi, xi):
    """direct pair-sum Q = (2pi)^2 sum Lambda Lambda sqrt(mn) G_m conj(G_n) eps, G(t)=sum_sig int_{-Xi}^t psi e^{(1+2sig)xi}."""
    X = int(math.floor(math.exp(Xi))); Lam = LK.lambdas(2 * X + 2)
    cop = LCc.coprime_mask(X, N)
    # cumulative integrals of psi*e^{(1+2sig)xi} on the grid
    cum = {}
    for sig in (alpha, beta):
        g = psi * np.exp((1 + 2 * sig) * xi)
        cum[sig] = np.concatenate([[0.0], np.cumsum(0.5 * (g[1:] + g[:-1]) * np.diff(xi))])
    def G(t):
        if t <= xi[0]: return 0.0
        t = min(t, xi[-1])
        j = np.searchsorted(xi, t) - 1
        j = max(0, min(j, len(xi) - 2))
        frac = (t - xi[j]) / (xi[j + 1] - xi[j])
        val = cum[alpha][j] + frac * (cum[alpha][j + 1] - cum[alpha][j]) + \
              cum[beta][j] + frac * (cum[beta][j + 1] - cum[beta][j])
        return val
    Q = 0.0
    fams = [('m', k) for k in range(1, (2 * X) // N + 1)] + [('p', k) for k in range(1, X // N + 1)]
    for kind, k in fams:
        L = k * N
        if kind == 'm':
            lo = max(1, L - X); hi = min(X, L - 1)
            if hi < lo: continue
            m = np.arange(lo, hi + 1); n = L - m; ok = cop[lo:hi + 1]
            if L % 2 == 0: ok = ok & (m != L // 2)
            sg = -1.0
        else:
            hi = X - L
            if hi < 1: continue
            m = np.arange(1, hi + 1); n = m + L; ok = cop[1:hi + 1]; sg = 1.0
        if not ok.any(): continue
        mm = m[ok]; nn = n[ok]
        gm = np.array([G(-math.log(x)) for x in mm]); gn = np.array([G(-math.log(x)) for x in nn])
        w = Lam[mm] * Lam[nn] * np.sqrt(mm.astype(float) * nn.astype(float))
        Q += sg * float(np.sum(w * gm * gn))
    norm = 2 * math.pi * sum(np.sum(np.abs(psi) ** 2 * np.exp(2 * sig * xi)) * (xi[1] - xi[0]) for sig in (alpha, beta))
    return (2 * math.pi) ** 2 * Q, norm

def main():
    out = {}
    for N in (2986, 14002, 30030):
        alpha = 1.0 / math.log(N); beta = 0.125
        X0 = math.log(N / 2.0)
        rows = []
        Xmax = int(math.floor(math.exp(X0 + 2.5)))
        Lam = LCc.sieve_Lambda(Xmax)
        cop = LCc.coprime_mask(Xmax, N)
        for s in (0.0, 0.1, 0.2, 0.3, 0.5, 0.7, 0.9, 1.1, 1.3, 1.5, 1.8, 2.1, 2.4):
            X = int(math.floor(math.exp(X0 + s)))
            r = LCc.count_pairs(X, N, Lam, cop)
            rows.append(dict(s=s, X=X, C=r['C'], C_plus=r['cnt_plus'], W1=r['W1'], W2=r['W2'],
                             C_over_phi_e2s=r['C'] / (sum(1 for i in range(1, N) if math.gcd(i, N) == 1) * math.exp(2 * s))))
        out[str(N)] = dict(phi=None, rows=rows)
    # sharp constants + bounds
    sharp = {}
    for N in (2986, 14002):
        alpha = 1.0 / math.log(N); beta = 0.125; X0 = math.log(N / 2.0)
        rows = []
        for s in (0.1, 0.2, 0.3, 0.5, 0.7, 1.0, 1.5, 2.0, 2.5):
            Xi = X0 + s
            r = LK.sharp_constant(N, Xi, alpha, beta, ngrid=385)
            ps = pair_stats(N, Xi, alpha, beta)
            rows.append(dict(s=s, lam=r['lam'], **ps))
        sharp[str(N)] = rows
    # direct validation of the kernel: rebuild the optimal psi and evaluate Q directly
    N = 2986; alpha = 1.0 / math.log(N); beta = 0.125
    val = []
    for s in (0.5, 1.0):
        Xi = math.log(N / 2.0) + s
        r = LK.sharp_constant(N, Xi, alpha, beta, ngrid=385)
        xi = r['xi']; psi = r['psi'] / r['h']          # density: psi_density = psi/h
        Q, norm = model_Q(N, Xi, alpha, beta, psi, xi)
        val.append(dict(s=s, lam_kernel=r['lam'], Q_direct=Q, norm=norm, ratio=Q / norm))
    out['sharp'] = sharp; out['validation'] = val
    json.dump(out, open(os.path.join(HERE, 'data.json'), 'w'), indent=1)
    print(json.dumps(out['validation'], indent=1))
    print('wrote s1/data.json')

if __name__ == '__main__':
    main()
