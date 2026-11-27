"""advA/lib_adv.py -- ADV-A: hostile independent re-test of rig1's general (f,g) identity.

Independence:
  * RHS (rig1 Theorem 6.1) implemented from scratch: own Lambda sieve, own S(kN),
    own J(k) quadrature, own support/ell-range filters.
  * LHS contraction implemented from scratch (own Toeplitz machinery, own Riesz vectors,
    own P rank evaluation).  The operator *symbols* are evaluated with the project's
    validated corrected pipeline (scan2p.pieces_fast / g_matrix); D is additionally
    cross-checked against LC.D_N_grid(w_arr, N) (direct N, the mandated convention).
  * No use of rig1/checks.py, no use of h6/lib.bilinear.
"""
import numpy as np, math, sys, os, time

ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for _d in (ROOT, os.path.join(ROOT, "s", "c"), os.path.join(ROOT, "r", "n"),
           os.path.join(ROOT, "sprint", "C")):
    if _d not in sys.path:
        sys.path.insert(0, _d)
import ll_core as LC
import scan2p as SC
from scipy.special import gamma as GAM, loggamma

# ----------------------------------------------------------------- profiles
class Bump:
    """f(u) = h(tau), tau=-log(N u), h(x)= (x(1-x))^m / max, x=(tau-tl)/(th-tl)."""
    def __init__(self, N, a, b, m=14):
        self.N = float(N); self.a = float(a); self.b = float(b); self.m = int(m)
        self.tl = -math.log(N * self.b); self.th = -math.log(N * self.a)
        self.W = self.th - self.tl
        self.Bn = 0.5 ** (2 * self.m)
    def h(self, tau):
        tau = np.asarray(tau, float); x = (tau - self.tl) / self.W
        out = np.zeros_like(tau); nz = (x > 0) & (x < 1)
        out[nz] = (x[nz] * (1 - x[nz])) ** self.m / self.Bn
        return out
    def hp(self, tau):
        tau = np.asarray(tau, float); x = (tau - self.tl) / self.W
        out = np.zeros_like(tau); nz = (x > 0) & (x < 1); m = self.m
        out[nz] = m * x[nz] ** (m - 1) * (1 - x[nz]) ** (m - 1) * (1 - 2 * x[nz]) / (self.Bn * self.W)
        return out
    def f(self, u):
        return self.h(-np.log(np.asarray(u, float) * self.N))
    def fd(self, u):
        return -self.hp(-np.log(np.asarray(u, float) * self.N)) / np.asarray(u, float)
    def V(self, u):
        u = np.asarray(u, float); tau = -np.log(u * self.N)
        return np.sqrt(u) * (self.h(tau) / 2.0 + self.hp(tau))

# ----------------------------------------------------------------- Riesz vector
def comp_gl(tmin, tmax, npanel=400, ng=10):
    xg, wg = np.polynomial.legendre.leggauss(ng)
    edges = np.linspace(tmin, tmax, npanel + 1)
    a = edges[:-1, None]; hh = (edges[1:] - edges[:-1])[:, None]
    tau = (a + hh * (xg[None, :] + 1.0) / 2.0).ravel()
    wt = (hh * wg[None, :] / 2.0).ravel()
    return tau, wt

def riesz_vec(prof, N, alpha, beta, ts, npanel=400, ng=10, chunk=1500):
    tau, wt = comp_gl(prof.tl, prof.th, npanel, ng)
    wh = np.exp(2 * alpha * tau) + np.exp(2 * beta * tau)
    psi = prof.V(np.exp(-tau) / N) / (math.sqrt(2 * math.pi) * wh)
    coef = (wt * psi / math.sqrt(2 * math.pi)).astype(np.complex128)
    out = np.empty((2, len(ts)), dtype=np.complex128)
    for k, sig in enumerate((alpha, beta)):
        v = np.empty(len(ts), dtype=np.complex128)
        for i0 in range(0, len(ts), chunk):
            t = ts[i0:i0 + chunk]
            E = np.exp((sig + 1j * t)[:, None] * tau[None, :])
            v[i0:i0 + chunk] = E @ coef
        out[k] = v
    return out

def norm_tau(prof, N, alpha, beta, npanel=800, ng=10):
    tau, wt = comp_gl(prof.tl, prof.th, npanel, ng)
    wh = np.exp(2 * alpha * tau) + np.exp(2 * beta * tau)
    V = prof.V(np.exp(-tau) / N)
    return float(np.sum(wt * V ** 2 / wh) / (2 * math.pi))

# ----------------------------------------------------------------- arithmetic RHS
def sieve_lam(nmax):
    nmax = int(nmax) + 2
    spf = np.arange(nmax + 1, dtype=np.int64)
    for i in range(2, int(nmax ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, nmax + 1, i):
                if spf[j] == j:
                    spf[j] = i
    Lam = np.zeros(nmax + 1)
    for i in range(2, nmax + 1):
        p = int(spf[i]); x = i
        while x % p == 0: x //= p
        if x == 1: Lam[i] = math.log(p)
    return Lam

C2 = 0.6601618158468695739278121100145557784326233602847334133194484233354056423
def S_sing(x):
    x = int(x); s = 2.0 * C2
    while x % 2 == 0: x //= 2
    p = 3
    while p * p <= x:
        if x % p == 0:
            s *= (p - 1.0) / (p - 2.0)
            while x % p == 0: x //= p
        p += 2
    if x > 2: s *= (x - 1.0) / (x - 2.0)
    return s

def Jk(prof_f, prof_g, k, ngl=240):
    """J(k)=int_0^inf f(u)[g(u+k)-g(k-u)]du, analytic segmentation + Gauss-Legendre."""
    if k <= 0: return 0.0
    xg, wg = np.polynomial.legendre.leggauss(ngl)
    A = 0.0
    lo = max(prof_f.a, prof_g.a - k); hi = min(prof_f.b, prof_g.b - k)
    if hi > lo:
        u = lo + (hi - lo) * (xg + 1) / 2
        A = float(np.sum((hi - lo) / 2 * wg * prof_f.f(u) * prof_g.f(u + k)))
    B = 0.0
    lo = max(prof_f.a, k - prof_g.b); hi = min(prof_f.b, k - prof_g.a)
    if hi > lo:
        u = lo + (hi - lo) * (xg + 1) / 2
        B = float(np.sum((hi - lo) / 2 * wg * prof_f.f(u) * prof_g.f(k - u)))
    return A - B

def rhs(prof_f, prof_g, N, Lam=None, Kmax=None, Lplus=None, Lminus=None, return_parts=False):
    """rig1 Theorem 6.1 RHS.  Defaults: L+ = ceil(b_g-a_f)-1, L- = Kmax = ceil(b_f+b_g)-1."""
    bf, bg = prof_f.b, prof_g.b
    nmax = int(math.ceil(max(bg * N, bf * N + (math.ceil(bg) + 4) * N))) + 4
    if Lam is None: Lam = sieve_lam(nmax)
    if Kmax is None: Kmax = int(math.ceil(bf + bg - 1e-12)) - 1
    if Lplus is None: Lplus = int(math.ceil(bg - prof_f.a - 1e-12)) - 1
    if Lminus is None: Lminus = Kmax
    TP = 0.0; part_ell = {}
    mmax = int(math.floor(bf * N))
    for m in range(1, mmax + 1):
        if math.gcd(m, N) != 1: continue
        fm = float(prof_f.f(np.array([m / N]))[0])
        if fm == 0.0: continue
        if m >= len(Lam) or Lam[m] == 0.0: continue
        ssum = 0.0
        for l in range(1, Lplus + 1):
            n = m + l * N
            if n >= len(Lam) or n > bg * N: break
            if Lam[n] != 0.0 and prof_g.a * N < n < prof_g.b * N:
                val = Lam[n] * float(prof_g.f(np.array([n / N]))[0])
                ssum += val
                part_ell[l] = part_ell.get(l, 0.0) + Lam[m] * fm * val / N
        for l in range(1, Lminus + 1):
            n = l * N - m
            if n <= 0: continue
            if n >= len(Lam) or n > bg * N: break
            if Lam[n] != 0.0 and prof_g.a * N < n < prof_g.b * N:
                val = Lam[n] * float(prof_g.f(np.array([n / N]))[0])
                ssum -= val
                part_ell[-l] = part_ell.get(-l, 0.0) - Lam[m] * fm * val / N
        TP += Lam[m] * fm * ssum / N
    TK = 0.0; part_k = {}
    for k in range(1, Kmax + 1):
        Jk_ = Jk(prof_f, prof_g, k)
        Sk = S_sing(k * N)
        TK += Sk * Jk_
        part_k[k] = Sk * Jk_
    out = dict(rhs=TP - TK, TP=TP, TK=TK, part_ell=part_ell, part_k=part_k,
               Kmax=Kmax, Lplus=Lplus, Lminus=Lminus)
    return out if return_parts else out["rhs"]

# ----------------------------------------------------------------- operator discretisation
def make_grid(alpha, beta, T, dt):
    M = int(round(2 * T / dt)) + 1
    ts = -T + dt * np.arange(M)
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts])
    return s, ts, M

_GCACHE = {}
def gmat(N, s):
    key = (N, len(s), s[0].real, s[0].imag, s[1].imag - s[0].imag)
    if key in _GCACHE: return _GCACHE[key]
    ci = SC.char_data(N)
    g, phiN = SC.g_matrix(N, s, charinfo=ci)
    _GCACHE[key] = (g, phiN)
    return g, phiN

def prep_operator(N, alpha, beta, T, dt):
    """All T-independent-of-(f,g) data: s, ts, M, D/G1/G2 Toeplitz symbols, g_chi matrix."""
    s, ts, M = make_grid(alpha, beta, T, dt)
    lags = np.arange(-(M - 1), M)
    rhos = {"aa": 2 * alpha, "ab": alpha + beta, "bb": 2 * beta}
    SN = LC.S_ser(N)
    Dsym, G1sym, G2sym = {}, {}, {}
    for key, rho in rhos.items():
        w = rho + 1j * lags * dt
        D, PN, Z = SC.pieces_fast(w, N)
        baseW = (N ** (-w)) * SN * Z * PN
        Dsym[key] = D
        G1sym[key] = baseW * GAM(w)
        G2sym[key] = baseW / GAM(1.0 - w)
    g, phiN = gmat(N, s)
    return dict(N=N, alpha=alpha, beta=beta, T=T, dt=dt, s=s, ts=ts, M=M, SN=SN,
                D=Dsym, G1=G1sym, G2=G2sym, g=g, phiN=phiN)

def _toeplitz(x, y, hsym, M):
    out = 0.0 + 0.0j
    ar = np.arange(M)
    for k0 in range(0, M, 256):
        ks = np.arange(k0, min(k0 + 256, M))
        Tm = hsym[ks[:, None] - ar[None, :] + (M - 1)]
        out += np.dot(x[ks], Tm @ y)
    return out

def bilinear(vf, vg, P, return_parts=False):
    """<T_N v_g, v_f> = dt^2 * v_f^H (E_N(s_i,conj z_j)/((1+s_i)(1+conj z_j))) v_g."""
    M = P["M"]; s = P["s"]; dt = P["dt"]; g = P["g"]; phiN = P["phiN"]
    d = 1.0 / (1.0 + s)
    vfr = vf.ravel(); vgr = vg.ravel()
    B = g * d[:, None]
    X = B.T @ np.conj(vfr)
    Y = B.conj().T @ vgr
    Pq = (2.0 / phiN) * np.sum(X * Y)
    Ab = GAM(0.5 - s); Bb = 1.0 / GAM(0.5 + s)
    Dq = 0j; K1 = 0j; K2 = 0j; K3 = 0j
    def blk(v, a): return v[a * M:(a + 1) * M]
    for a in (0, 1):
        for b in (0, 1):
            key = "aa" if (a == 0 and b == 0) else ("bb" if (a == 1 and b == 1) else "ab")
            ia = np.arange(a * M, (a + 1) * M); ib = np.arange(b * M, (b + 1) * M)
            x = np.conj(vfr[ia]) * d[ia]
            y = np.conj(d[ib]) * vgr[ib]
            Dq += _toeplitz(x, y, P["D"][key], M)
            xa = x * Ab[ia]; xb = x * Bb[ia]
            yb = y * np.conj(Bb[ib]); ya = y * np.conj(Ab[ib])
            K1 += _toeplitz(xa, yb, P["G1"][key], M)
            K2 += _toeplitz(xb, ya, P["G1"][key], M)
            K3 += _toeplitz(xa, ya, P["G2"][key], M)
    Kq = K1 + K2 - K3
    res = (dt * dt) * (Pq - Dq - Kq)
    if return_parts:
        return dict(lhs=complex(res), P=(dt * dt) * Pq, D=(dt * dt) * Dq, K=-(dt * dt) * Kq)
    return complex(res)
