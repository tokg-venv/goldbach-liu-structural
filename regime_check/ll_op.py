"""
ll_op.py -- matrix builder for the Li-Liu operator T_N = P_N - D_N - K_N (paper convention),
            in the f = h/(1+bar z) coordinates, i.e. plain kernel on L^2(dt) over Gamma_N.

Self-test:  ./.venv/bin/python regime_check/ll_op.py
"""
import sys, os, math, numpy as np
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
import ll_core as L
import ll_kernel as K
from scipy.special import gamma as Gamma

_LOG = {}


def logbases(p, Nt):
    """log(a/p + n), a=1..p, n=0..Nt-1   (Hurwitz argument x = a/p)."""
    key = (p, Nt)
    if key not in _LOG:
        _LOG[key] = (np.log(np.arange(1, p + 1, dtype=float)[:, None]
                            + p * np.arange(Nt, dtype=float)[None, :]) - math.log(p))
    return _LOG[key]


def hurwitz_sd(s_arr, p, Nt=64, Kb=20):
    """zeta_H(s, a/p) and d/ds zeta_H(s, a/p) for a=1..p, for several s at once.
       Returns (Z, Zd) of shape (len(s), p)."""
    s = np.asarray(s_arr, dtype=np.complex128)
    c = len(s)
    lb = logbases(p, Nt)                       # (p, Nt): log(a/p+n)
    logw = np.log(np.arange(1, p + 1, dtype=float) / p + Nt)
    E = np.exp(-s[:, None, None] * lb[None, :, :])     # (c,p,Nt)
    Z = E.sum(axis=2)
    Zd = -(E * lb[None]).sum(axis=2)
    del E
    sm = s[:, None]
    lw = logw[None, :]
    w1s = np.exp((1 - sm) * lw)
    Z = Z + w1s / (sm - 1) + 0.5 * np.exp(-sm * lw)
    Zd = Zd + (-lw * w1s * (sm - 1) - w1s) / (sm - 1) ** 2 - 0.5 * lw * np.exp(-sm * lw)
    rs = np.ones_like(sm)
    rlog = np.zeros_like(sm)
    wp = np.exp(-sm * lw)
    for k in range(1, Kb + 1):
        m = 2 * k - 1
        if k == 1:
            rs = sm.copy()
            rlog = 1.0 / sm
        else:
            rs = rs * (sm + (m - 2)) * (sm + (m - 1))
            rlog = rlog + 1.0 / (sm + (m - 2)) + 1.0 / (sm + (m - 1))
        term = wp * np.exp(-(2 * k - 1) * lw)
        coef = float(L._B[2 * k]) / math.factorial(2 * k)
        Z = Z + coef * rs * term
        Zd = Zd + coef * (rs * rlog - rs * lw) * term
    return Z, Zd


def A_paper(pts, p, Nt=64, block=16, euler2=True, CHI2=None):
    """A[chi, i] = g_chi(s_i) with the paper's character convention
       (mod-2p L-function: Euler factor at 2 retained).  Odd characters only."""
    pts = np.asarray(pts, dtype=np.complex128)
    nch = (p - 1) // 2
    A = np.zeros((nch, len(pts)), dtype=np.complex128)
    g = L.primitive_root(p)
    logt = np.zeros(p, dtype=np.int64)
    x = 1
    for k in range(p - 1):
        logt[x] = k
        x = (x * g) % p
    # Z indexed by discrete log of a
    inv = np.zeros(p - 1, dtype=np.int64)      # inv[k] = a with log_g(a)=k
    for a in range(1, p):
        inv[logt[a]] = a
    if CHI2 is None:
        CHI2 = np.exp(2j * np.pi * np.arange(1, p - 1, 2) * logt[2] / (p - 1))
    lp = math.log(p)
    for i0 in range(0, len(pts), block):
        ss = pts[i0:i0 + block]
        Z, Zd = hurwitz_sd(ss + 0.5, p, Nt=Nt)
        Z = Z[:, inv - 1]
        Zd = Zd[:, inv - 1]
        Ls = np.conj(np.fft.fft(np.conj(Z), axis=1))[:, 1::2]
        Lds = np.conj(np.fft.fft(np.conj(Zd), axis=1))[:, 1::2]
        ps = np.exp(-lp * ss)[:, None]
        Ls = ps * Ls
        Lds = ps * Lds - lp * Ls
        A[:, i0:i0 + block] = (Lds / Ls).T
        if euler2:
            c2 = CHI2[None, :]
            A[:, i0:i0 + block] += ((c2.T * math.log(2)) / (np.exp(math.log(2) * (0.5 + ss)) - c2.T))
    return A


def Nterms_for(T):
    """direct-sum length so that the Euler-Maclaurin tail is geometrically small."""
    return int(max(64, 2 ** math.ceil(math.log2(max(T, 1.0) / 4.0))))


def build(N, alpha, beta=0.125, T=20.0, dt=None, Nt=None, want_mats=True, euler2=True):
    p = N // 2
    if dt is None:
        dt = alpha / 2.0
    if Nt is None:
        Nt = Nterms_for(T)
    ts = np.arange(-T, T + 1e-9, dt)
    nt = len(ts)
    pts = np.concatenate([alpha + 1j * ts, beta + 1j * ts])
    npts = 2 * nt
    SN = L.S_ser(N)

    A = A_paper(pts, p, Nt=Nt, euler2=euler2)
    P = (2.0 / (p - 1)) * (A.T @ A.conj())

    dts = np.arange(-(nt - 1), nt) * dt
    rews = [2 * alpha, alpha + beta, 2 * beta]
    S = pts[:, None]
    Zc = np.conj(pts)[None, :]
    W = S + Zc
    D = np.empty((npts, npts), dtype=np.complex128)
    Km = np.empty((npts, npts), dtype=np.complex128)
    ii = np.arange(nt)[:, None]
    jj = np.arange(nt)[None, :]
    kdx = (ii - jj) + (nt - 1)
    sg = (alpha, beta)
    Zt = np.empty((npts, npts), dtype=np.complex128)
    PN = np.empty((npts, npts), dtype=np.complex128)
    for r in rews:
        wv = r + 1j * dts
        d = D_correct(wv, N)
        pn = PN_correct(wv, N)
        zt = K.vzeta(wv)
        for a in range(2):
            for b in range(2):
                if abs(sg[a] + sg[b] - r) < 1e-12:
                    sl = (slice(a * nt, (a + 1) * nt), slice(b * nt, (b + 1) * nt))
                    D[sl] = d[kdx]
                    PN[sl] = pn[kdx]
                    Zt[sl] = zt[kdx]
    Km = np.exp(-math.log(N) * W) * SN * Zt * PN * (Gamma(0.5 - S) * Gamma(W) / Gamma(0.5 + Zc)
                                                    + Gamma(0.5 - Zc) * Gamma(W) / Gamma(0.5 + S)
                                                    - Gamma(0.5 - S) * Gamma(0.5 - Zc) / Gamma(1 - W))
    E = P - D - Km
    # f = h/(1+bar z) coordinates, Euclidean norm on f-samples:
    #   <Th,h> = dt * f^H E f,  ||h||^2 = f^H diag(|1+s|^2) f   =>  M_f = dt * E_ij/(|1+s_i||1+s_j|)
    c1 = np.abs(1.0 + pts)
    wt = dt / np.outer(c1, c1)
    P *= wt
    D *= wt
    Km *= wt
    E *= wt
    return dict(N=N, p=p, alpha=alpha, beta=beta, T=T, dt=dt, nt=nt, npts=npts, ts=ts,
                P=P, D=D, K=Km, E=E, A=A, SN=SN)


def band_project(x, nt, kmax):
    """project each line's sequence (length nt) onto DFT modes |k|<=kmax (frequency pi*k/T)."""
    y = x.reshape(2, nt)
    F = np.fft.fft(y, axis=1)
    k = np.fft.fftfreq(nt) * nt
    F[:, np.abs(k) > kmax] = 0
    return np.fft.ifft(F, axis=1).reshape(-1)


def eig_ends(M, Qfun=None, tol=1e-10):
    """largest and smallest eigenvalue (optionally of the compressed operator Q M Q)."""
    if Qfun is None:
        ev = np.linalg.eigvalsh(M)
        return ev[-1], ev[0]
    n = M.shape[0]
    # orthonormal basis of the band-limited subspace, block by line
    cols = []
    nt = n // 2
    Fm = np.fft.fft(np.eye(nt), axis=0)      # (nt, nt): column k = mode k
    k = np.abs(np.fft.fftfreq(nt) * nt)
    keep = np.where(k <= Qfun)[0]
    B = np.zeros((n, len(keep) * 2), dtype=np.complex128)
    B[:nt, :len(keep)] = Fm[:, keep]
    B[nt:, len(keep):] = Fm[:, keep]
    B /= math.sqrt(nt)
    ev = np.linalg.eigvalsh(B.conj().T @ M @ B)
    return ev[-1], ev[0]


def selftest():
    ok = True
    p = 97
    CHI, js = L.char_table(p)
    pts = np.array([0.06 + 0.3j, 0.125 - 7.7j, 0.06 + 55.0j])
    A = A_paper(pts, p, euler2=False)
    ref = np.stack([L.g_chi(s, p, CHI) for s in pts], axis=1)
    err = np.max(np.abs(A - ref) / np.abs(ref))
    # reference (ll_core) uses a finite-difference derivative: accurate to ~2e-9 only
    print(f"  [{'PASS' if err < 1e-8 else 'FAIL'}] A_paper(prim) vs ll_core.g_chi: rel {err:.2e}")
    ok &= err < 1e-8

    # P_N(w) against a brute-force Euler product over primes <= 5e6 + leading tail
    N = 194
    n2 = 5_000_000
    sv = np.ones(n2 + 1, bool); sv[:2] = False
    for q in range(2, int(n2 ** 0.5) + 1):
        if sv[q]:
            sv[q * q::q] = False
    PR = np.nonzero(sv)[0]; PR = PR[(PR > 2) & (PR != 97)].astype(float); LP = np.log(PR)

    def brute(w):
        w = complex(w)
        tot = np.log1p(np.exp(-w * LP) / (PR - 2.0)).sum()
        V = 60.0 / w.real
        v = np.linspace(0.0, V, int(V / 0.002) + 1)      # step 0.002 resolves |Im w| up to ~300
        return complex(tot) + n2 ** (-w) * np.trapezoid(np.exp(-w * v) / ((1 - 2.0 / n2 * np.exp(-v)) * (math.log(n2) + v)), v)

    ws = [0.08, 0.12, 0.12 + 0.09j, 0.185 + 0.02j, 0.24, 0.25 + 37j]
    e_mine = max(abs(complex(PN_correct(np.array([w]), N)[0]) - np.exp(brute(w))) / abs(np.exp(brute(w))) for w in ws)
    e_core = max(abs(complex(L.P_N(w, N)) - np.exp(brute(w))) / abs(np.exp(brute(w))) for w in ws)
    print(f"  [{'PASS' if e_mine < 1e-4 else 'FAIL'}] P_N vs brute force: mine rel {e_mine:.2e} (floor ~4e-5 = prime fluctuations of the smooth tail; ll_core.P_N: {e_core:.2e})")
    ok &= e_mine < 1e-4
    # tail for large |Im w| against an independent mpmath Watson series
    import mpmath as mp
    mp.mp.dps = 30
    keep = (int(N) % _PRP.astype(np.int64)) != 0
    lpp = _LPP[keep]
    es = 0.0
    for w in [0.12 + 2.01j, 0.12 + 3j, 0.12 + 40j, 0.25 + 37j, 0.185 + 120j, 0.12 + 200.1j]:
        wm = mp.mpc(w.real, w.imag); Lm = mp.log(3e5); ep = 2 / mp.mpf(3e5)
        fw = lambda v: 1 / ((1 - ep * mp.e ** (-v)) * (Lm + v))
        tay = mp.taylor(fw, 0, 30)
        tail = mp.e ** (-wm * Lm) * sum(mp.factorial(k) * tay[k] / wm ** (k + 1) for k in range(25))
        ref = complex(np.log1p(np.exp(-w * lpp) / (np.exp(lpp) - 2.0)).sum()) + complex(tail)
        es = max(es, abs(complex(logPN_correct(np.array([w]), N)[0]) - ref))
    print(f"  [{'PASS' if es < 1e-9 else 'FAIL'}] P_N tail (|Im w|>=2) vs independent mp series: abs {es:.2e}")
    ok &= es < 1e-9

    # K assembly: ll_core.K_N_beta is the paper's (2.11) but with ll_core's P_N (spurious tail term),
    # so the ratio K_mine / K_core must equal P_N_mine / P_N_core entry by entry.   D: direct.
    r = build(N, 0.06, beta=0.125, T=6.0, dt=0.15)
    nt = r['nt']; pts = np.concatenate([0.06 + 1j * r['ts'], 0.125 + 1j * r['ts']])
    wt = r['dt'] / np.outer(np.abs(1 + pts), np.abs(1 + pts))
    SN = r['SN']
    ek = ed = 0.0
    for i in range(0, 2 * nt, 6):
        for j in range(0, 2 * nt, 4):
            zb = np.conj(pts[j]); w = pts[i] + zb
            kc = L.K_N_beta(pts[i], zb, SN, N)
            ratio = complex(PN_correct(np.array([w]), N)[0]) / complex(L.P_N(w, N))
            ek = max(ek, abs(r['K'][i, j] / wt[i, j] - kc * ratio) / abs(kc))
            dc = L.D_N(w, N)
            ed = max(ed, abs(r['D'][i, j] / wt[i, j] - dc) / abs(dc))
    print(f"  [{'PASS' if ek < 1e-11 else 'FAIL'}] K kernel = ll_core.K_N_beta x (P_N correct / P_N ll_core): rel {ek:.2e}")
    print(f"  [{'PASS' if ed < 1e-12 else 'FAIL'}] D kernel vs ll_core.D_N: rel {ed:.2e}")
    ok &= ek < 1e-11 and ed < 1e-12
    print("== " + ("ALL PASS" if ok else "SOME FAILED") + " ==")




# ---------------------------------------------------------------------------------------------
# Correct batched Euler product  P_N(w) = prod_{p>2, p nmid N}(1 + p^{-w}/(p-2)).
#
#   log P_N(w) = sum_{p<=X} log(1 + x_p)  +  int_X^inf u^{-w} / ((u-2) log u) du  + O(1e-7),
#   x_p = p^{-w}/(p-2)   (x_p < 8e-7 for p > X = 3e5, so the 2nd-order tail is ~1e-8)
#
# Two existing implementations should not be used for the operator:
#   ll_kernel.batch_logPN : tail integral missing the damping exp(-Re w * v)  -> P_N off by up to 76%
#   ll_core.log_P_N / routeb num_core.logPN_batch : carry a spurious "- tail(2w)/2" term
#                          -> P_N too small by 2.35% at w = 0.08, 0.63% at w = 0.12
# (atk/c.build_n2.logPN_A, used for the certified bounds, is correct.)
# ---------------------------------------------------------------------------------------------
_XP = 3.0e5
_PRP = np.array([p for p in L.primes_upto(int(_XP)) if p > 2], dtype=float)
_LPP = np.log(_PRP)


def logPN_correct(w, N):
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    keep = (int(N) % _PRP.astype(np.int64)) != 0
    lp = _LPP[keep]
    out = np.zeros_like(w)
    for i0 in range(0, len(w), 256):
        wc = w[i0:i0 + 256]
        x = np.exp(-wc[:, None] * lp[None, :])
        out[i0:i0 + 256] = np.log1p(x / (np.exp(lp)[None, :] - 2.0)).sum(axis=1)
    # first-order tail, u = X e^v:   X^-w * int_0^inf e^{-w v} f(v) dv,   f(v) = 1/((1-(2/X)e^{-v})(log X + v))
    out += np.exp(-w * math.log(_XP)) * _tail_integral(w)
    return out


def _tail_integral(w, K=14):
    """int_0^inf e^{-w v} f(v) dv for Re w > 0.  Fine trapezoid where |Im w| is small (integrand smooth),
       Watson asymptotic series  sum_k k! f_k / w^{k+1}  (f_k = Taylor coefficients of f at 0)  where |Im w| >= 2."""
    w = np.asarray(w, dtype=np.complex128)
    out = np.zeros_like(w)
    L = math.log(_XP)
    eps = 2.0 / _XP
    # Taylor coefficients f_0..f_K of f at v = 0   (f = (1 + eps e^{-v} + eps^2 e^{-2v} + ...) / (L + v))
    from math import factorial
    gt = np.array([(-1.0) ** k / L ** (k + 1) for k in range(K + 1)])          # 1/(L+v)
    ft = gt.copy()
    for j in range(1, 4):
        et = np.array([(-float(j)) ** i / factorial(i) for i in range(K + 1)])  # e^{-j v}
        conv = np.zeros(K + 1)
        for a in range(K + 1):
            conv[a:] += et[a] * gt[:K + 1 - a]
        ft += eps ** j * conv
    big = np.abs(w.imag) >= 2.0
    if np.any(big):
        wb = w[big]
        acc = np.zeros_like(wb)
        for k in range(K + 1):
            acc += (factorial(k) * ft[k]) / wb ** (k + 1)          # int_0^inf e^{-wv} v^k dv = k! / w^{k+1}
        out[big] = acc
    small = ~big
    if np.any(small):
        idx = np.where(small)[0]
        ws = w[small]
        c = ws.real
        for cv in np.unique(np.round(c, 9)):
            m = np.isclose(c, cv, atol=1e-9)
            t = ws[m].imag
            V = 50.0 / max(cv, 1e-9)
            nv = int(V / 0.005) + 1
            v = np.linspace(0.0, V, nv)
            g = 1.0 / ((1.0 - eps * np.exp(-v)) * (L + v))[None, :]
            out[idx[m]] = np.trapezoid(g * np.exp(-cv * v - 1j * np.outer(t, v)), v, axis=1)
    return out


def PN_correct(w, N):
    return np.exp(logPN_correct(w, N))


def D_correct(w, N):
    """D_N(w) via ll_core.D_N_grid (mpmath for the leading Psi term)."""
    return L.D_N_grid(np.atleast_1d(np.asarray(w, dtype=np.complex128)), N)


if __name__ == "__main__":
    selftest()


def zeta_d2(w, Nt=96, Kb=22):
    """zeta(s), zeta'(s), zeta''(s) for many s at once (vectorised Euler-Maclaurin, analytic derivatives)."""
    s = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    x = np.arange(1, Nt + 1, dtype=float)
    lx = np.log(x)
    E = np.exp(-s[:, None] * lx[None, :])                   # x^{-s}
    Z = E.sum(axis=1)
    Z1 = -(E * lx[None, :]).sum(axis=1)
    Z2 = (E * (lx ** 2)[None, :]).sum(axis=1)
    wv = Nt + 1.0
    lw = math.log(wv)
    # w^{1-s}/(s-1)
    u = np.exp((1 - s) * lw); u1 = -lw * u; u2 = lw * lw * u
    v = 1.0 / (s - 1); v1 = -1.0 / (s - 1) ** 2; v2 = 2.0 / (s - 1) ** 3
    Z += u * v; Z1 += u1 * v + u * v1; Z2 += u2 * v + 2 * u1 * v1 + u * v2
    # w^{-s}/2
    y = np.exp(-s * lw) / 2.0
    Z += y; Z1 += -lw * y; Z2 += lw * lw * y
    rs = np.zeros_like(s); S1 = np.zeros_like(s); S2 = np.zeros_like(s)
    for k in range(1, Kb + 1):
        m = 2 * k - 1
        if k == 1:
            rs = s.copy(); S1 = 1.0 / s; S2 = 0.0
        else:
            rs = rs * (s + (m - 2)) * (s + (m - 1))
            S1 = S1 + 1.0 / (s + (m - 2)) + 1.0 / (s + (m - 1))
            S2 = S2 + 1.0 / (s + (m - 2)) ** 2 + 1.0 / (s + (m - 1)) ** 2
        lwk = (2 * k - 1) * lw
        yk = np.exp(-s * lwk)                                # w^{-s-2k+1}
        yk1 = -lw * yk; yk2 = lw * lw * yk
        c = float(L._B[2 * k]) / math.factorial(2 * k)
        r1 = rs * S1
        r2 = rs * (S1 * S1 - S2)
        Z += c * rs * yk
        Z1 += c * (r1 * yk + rs * yk1)
        Z2 += c * (r2 * yk + 2 * r1 * yk1 + rs * yk2)
    return Z, Z1, Z2


def _psi_from_zeta(Z, Z1, Z2):
    return Z2 / Z - (Z1 / Z) ** 2


def D_fast(w, N=None, MMAX=24):
    """D_N(w) = sum_{(n,N)=1} Lambda^2(n) n^{-1-w},  vectorised (Re w > 0)."""
    w = np.atleast_1d(np.asarray(w, dtype=np.complex128))
    Z, Z1, Z2 = zeta_d2(1 + w)
    out = _psi_from_zeta(Z, Z1, Z2)
    for m in range(2, MMAX + 1):
        c = L.C_COEFF[m - 1]
        if c == 0:
            continue
        out = out + c * L._Psi_series(m * (1 + w))
    if N:
        ps = [2]
        n = int(N)
        for q in L.primes_upto(int(math.isqrt(n)) + 1):
            if n % q == 0:
                while n % q == 0:
                    n //= q
                if q not in ps:
                    ps.append(q)
        if n > 1 and n not in ps:
            ps.append(n)
        for q in ps:
            r = q ** (-(1 + w))
            out = out - math.log(q) ** 2 * r / (1 - r)
    return out
