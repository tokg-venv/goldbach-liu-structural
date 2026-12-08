"""h6/lib.py -- independent verification of h5's general (f,g) matrix-element identity.

LHS (independent pipeline): <T_N v_g, v_f> = dt * v_f^H M v_g  (M = dt*E_N/((1+s)(1+conj z)))
  built from the *corrected* paper-convention pipeline (scan2p: Hurwitz chi, fastcore D_N
  equivalent to LC.D_N_grid(w,N) with p|N subtracted exactly once).
RHS: h5's formula, all l = 1..L_pm and k = 1..Kmax.

Structured (matrix-free) bilinear form: E = P - D - K with
  P rank = nch; D Toeplitz per block (w = rho + i*lag); K = 3 Toeplitz forms with symbols
  g1 = N^-w S_N(w) Gamma(w), g2 = N^-w S_N(w)/Gamma(1-w).
"""
import numpy as np, math, os, sys
from scipy.special import gamma as GAM

ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for _d in (ROOT, os.path.join(ROOT, "s", "c"), os.path.join(ROOT, "r", "n"), os.path.join(ROOT, "sprint", "C")):
    if _d not in sys.path: sys.path.insert(0, _d)
import ll_core as LC
import scan2p as SC

# ---------------------------------------------------------------- smooth profiles
def _xgrid(u, a, b):
    return (np.asarray(u, float) - a) / (b - a)

def bump_val(u, a, b):
    """C^inf bump: exp(4 - 1/(x(1-x))), peak 1 at midpoint, support (a,b)."""
    u = np.asarray(u, float); out = np.zeros_like(u)
    x = _xgrid(u, a, b); nz = (x > 0) & (x < 1)
    out[nz] = np.exp(4.0 - 1.0 / (x[nz] * (1.0 - x[nz])))
    return out

def bump_der(u, a, b):
    u = np.asarray(u, float); out = np.zeros_like(u)
    x = _xgrid(u, a, b); nz = (x > 0) & (x < 1)
    out[nz] = bump_val(u[nz], a, b) * (1.0 - 2.0 * x[nz]) / (x[nz] ** 2 * (1.0 - x[nz]) ** 2) / (b - a)
    return out

def _step(x):
    x = np.asarray(x, float); out = np.zeros_like(x); nz = (x > 0) & (x < 1)
    out[nz] = np.exp(-1.0 / (x[nz] * (1.0 - x[nz])))
    return out / math.exp(-4.0)

def _stepd(x):
    x = np.asarray(x, float); out = np.zeros_like(x); nz = (x > 0) & (x < 1)
    out[nz] = np.exp(-1.0 / (x[nz] * (1.0 - x[nz]))) * (1.0 - 2.0 * x[nz]) / (x[nz] ** 2 * (1.0 - x[nz]) ** 2) / math.exp(-4.0)
    return out

class Prof:
    """Profile with support (a,b); mode 'bump' or 'plateau' (rise/plateau/fall, h=trans width)."""
    def __init__(self, a, b, mode="bump", h=0.1):
        self.a, self.b, self.mode, self.h = float(a), float(b), mode, float(h)
        self.bf, self.bg = self.a, self.b
    def f(self, u):
        u = np.asarray(u, float); out = np.zeros_like(u)
        if self.mode == "bump":
            return bump_val(u, self.a, self.b)
        h = self.h
        m1 = (u > self.a) & (u < self.a + h); out[m1] = _step((u[m1] - self.a) / h)
        m2 = (u >= self.a + h) & (u <= self.b - h); out[m2] = 1.0
        m3 = (u > self.b - h) & (u < self.b); out[m3] = 1.0 - _step((u[m3] - (self.b - h)) / h)
        return out
    def fd(self, u):
        u = np.asarray(u, float); out = np.zeros_like(u)
        if self.mode == "bump":
            return bump_der(u, self.a, self.b)
        h = self.h
        m1 = (u > self.a) & (u < self.a + h); out[m1] = _stepd((u[m1] - self.a) / h) / h
        m3 = (u > self.b - h) & (u < self.b); out[m3] = -_stepd((u[m3] - (self.b - h)) / h) / h
        return out
    def V(self, u):
        u = np.asarray(u, float)
        return np.sqrt(u) * (self.f(u) / 2.0 - u * self.fd(u))
    def supp_tau(self, N):
        return -math.log(N * self.b), -math.log(N * self.a)



class TauProf:
    """Profile specified directly in tau = -log(N u): C^m plateau/transition.
    h(tau) = smoothstep up on [tl, p0], 1 on [p0,p1], smoothstep down on [p1, th].
    f(u)=h(-log(Nu)); V = sqrt(u)(f/2 - u f') = sqrt(u)(h/2 + h')."""
    def __init__(self, N, tl, th, p0, p1, m=12, label=""):
        self.N, self.tl, self.th, self.p0, self.p1, self.m = N, tl, th, p0, p1, m
        self.label = label
        self.a, self.b = math.exp(-th) / N, math.exp(-tl) / N
    def _h(self, tau):
        from scipy.special import betainc
        tau = np.asarray(tau, float); out = np.zeros_like(tau)
        m = self.m
        lo = (tau > self.tl) & (tau < self.p0)
        if np.any(lo):
            out[lo] = betainc(m + 1, m + 1, (tau[lo] - self.tl) / (self.p0 - self.tl))
        mid = (tau >= self.p0) & (tau <= self.p1)
        out[mid] = 1.0
        hi = (tau > self.p1) & (tau < self.th)
        if np.any(hi):
            out[hi] = 1.0 - betainc(m + 1, m + 1, (tau[hi] - self.p1) / (self.th - self.p1))
        return out
    def _hp(self, tau):
        """dh/dtau."""
        from scipy.special import beta as BETA
        tau = np.asarray(tau, float); out = np.zeros_like(tau)
        m = self.m; nrm = BETA(m + 1.0, m + 1.0)
        lo = (tau > self.tl) & (tau < self.p0)
        if np.any(lo):
            x = (tau[lo] - self.tl) / (self.p0 - self.tl)
            out[lo] = x ** m * (1 - x) ** m / nrm / (self.p0 - self.tl)
        hi = (tau > self.p1) & (tau < self.th)
        if np.any(hi):
            x = (tau[hi] - self.p1) / (self.th - self.p1)
            out[hi] = -x ** m * (1 - x) ** m / nrm / (self.th - self.p1)
        return out
    def f(self, u):
        tau = -np.log(np.asarray(u, float) * self.N)
        return self._h(tau)
    def fd(self, u):
        u = np.asarray(u, float)
        tau = -np.log(u * self.N)
        return -self._hp(tau) / u
    def V(self, u):
        u = np.asarray(u, float)
        tau = -np.log(u * self.N)
        return np.sqrt(u) * (self._h(tau) / 2.0 + self._hp(tau))
    def supp_tau(self, N=None):
        return self.tl, self.th

class TauBump:
    """Single polynomial bump in tau over [tl,th]: h(x) = x^m (1-x)^m / max,
    f(u)=h(-log(Nu)); V = sqrt(u)(h/2 + h')."""
    def __init__(self, N, tl, th, m=14):
        self.N, self.tl, self.th, self.m = float(N), float(tl), float(th), int(m)
        self.a, self.b = math.exp(-th) / N, math.exp(-tl) / N
        self.W = th - tl
        self.B = 0.5 ** (2 * m)
    def _h(self, tau):
        tau = np.asarray(tau, float); out = np.zeros_like(tau)
        x = (tau - self.tl) / self.W; nz = (x > 0) & (x < 1)
        out[nz] = (x[nz] * (1 - x[nz])) ** self.m / self.B
        return out
    def _hp(self, tau):
        tau = np.asarray(tau, float); out = np.zeros_like(tau)
        x = (tau - self.tl) / self.W; nz = (x > 0) & (x < 1)
        m = self.m
        out[nz] = m * x[nz] ** (m - 1) * (1 - x[nz]) ** (m - 1) * (1 - 2 * x[nz]) / (self.B * self.W)
        return out
    def f(self, u):
        return self._h(-np.log(np.asarray(u, float) * self.N))
    def fd(self, u):
        u = np.asarray(u, float)
        return -self._hp(-np.log(u * self.N)) / u
    def V(self, u):
        u = np.asarray(u, float); tau = -np.log(u * self.N)
        return np.sqrt(u) * (self._h(tau) / 2.0 + self._hp(tau))
    def supp_tau(self, N=None):
        return self.tl, self.th
class MBump:
    """f(u) = b(N u), b a C^inf bump on [a0,a1] in m-units (certify/riesz_f FFun)."""
    def __init__(self, N, a0, a1):
        self.N, self.a0, self.a1 = float(N), float(a0), float(a1)
        self.a, self.b = self.a0 / self.N, self.a1 / self.N
    def f(self, u):
        return bump_val(np.asarray(u, float) * self.N, self.a0, self.a1)
    def fd(self, u):
        return self.N * bump_der(np.asarray(u, float) * self.N, self.a0, self.a1)
    def V(self, u):
        u = np.asarray(u, float)
        return np.sqrt(u) * (self.f(u) / 2.0 - u * self.fd(u))
    def supp_tau(self, N):
        return -math.log(N * self.b), -math.log(N * self.a)
class MScale:
    """f(u) = Prof(np.array([N*u])) i.e. support in tau via u support; wrapper."""
    def __init__(self, prof): self.p = prof
    def f(self, u): return self.p.f(u)
    def fd(self, u): return self.p.fd(u)
    def V(self, u): return self.p.V(u)
    def supp_tau(self, N): return self.p.supp_tau(N)

# ---------------------------------------------------------------- Riesz vector
def psi_v(prof, tau, N, alpha, beta):
    ul = np.exp(-np.asarray(tau, float)) / N
    w = np.exp(2 * alpha * np.asarray(tau, float)) + np.exp(2 * beta * np.asarray(tau, float))
    return prof.V(ul) / (math.sqrt(2 * math.pi) * w)

def _comp_gl_nodes(tmin, tmax, npanel=400, ng=8):
    xg, wg = np.polynomial.legendre.leggauss(ng)
    edges = np.linspace(tmin, tmax, npanel + 1)
    a = edges[:-1, None]; h = (edges[1:] - edges[:-1])[:, None]
    tau = (a + h * (xg[None, :] + 1.0) / 2.0).ravel()
    wt = (h * wg[None, :] / 2.0).ravel()
    return tau, wt

def riesz_vec(prof, N, alpha, beta, ts, npanel=400, ng=8):
    """Return v_w(sigma + i t) for sigma in (alpha,beta), t in ts  -> (2, nt)."""
    tmin, tmax = prof.supp_tau(N)
    tau, wt = _comp_gl_nodes(tmin, tmax, npanel, ng)
    coef = (wt * psi_v(prof, tau, N, alpha, beta) / math.sqrt(2 * math.pi)).astype(np.complex128)
    out = np.empty((2, len(ts)), dtype=np.complex128)
    for k, sig in enumerate((alpha, beta)):
        v = np.empty(len(ts), dtype=np.complex128)
        step = max(1, int(4e6 // max(1, len(tau))))
        for i0 in range(0, len(ts), step):
            t = ts[i0:i0 + step]
            E = np.exp((sig + 1j * t)[:, None] * tau[None, :])
            v[i0:i0 + step] = E @ coef
        out[k] = v
    return out

def norm_tau(prof, N, alpha, beta, npanel=600, ng=10):
    tmin, tmax = prof.supp_tau(N)
    tau, wt = _comp_gl_nodes(tmin, tmax, npanel, ng)
    w = np.exp(2 * alpha * tau) + np.exp(2 * beta * tau)
    return float(np.sum(wt * prof.V(np.exp(-tau) / N) ** 2 / w) / (2 * math.pi))

# ---------------------------------------------------------------- operator symbols
def make_grid(alpha, beta, T, dt):
    M = int(round(2 * T / dt)) + 1
    ts = -T + dt * np.arange(M)
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts])
    return s, ts, M

_GCACHE = {}
def g_chi_mat(N, s, verbose=False, hurwitz_prefix=64):
    key = (N, int(hurwitz_prefix), len(s), s[0].real, s[0].imag, s[len(s)//2].real, s[len(s)//2].imag, s[1].imag - s[0].imag)
    if key in _GCACHE: return _GCACHE[key]
    ci = SC.char_data(N)
    g, phiN = SC.g_matrix(N, s, charinfo=ci, verbose=verbose, nn=int(hurwitz_prefix))
    _GCACHE[key] = (g, phiN)
    return g, phiN

def symbols(N, alpha, beta, T, dt):
    """D and baseW = N^-w S_N(w) on the 2M-1 lags for each distinct rho."""
    _, ts, M = make_grid(alpha, beta, T, dt)
    lags = np.arange(-(M - 1), M)
    rhos = {"aa": 2 * alpha, "ab": alpha + beta, "ba": alpha + beta, "bb": 2 * beta}
    SN = LC.S_ser(N)
    Dsym, G1sym, G2sym = {}, {}, {}
    for key, rho in rhos.items():
        w = rho + 1j * lags * dt
        Dv, PNv, Zv = SC.pieces_fast(w, N)
        Dsym[key] = Dv
        baseW = (N ** (-w)) * SN * Zv * PNv
        G1sym[key] = baseW * GAM(w)
        G2sym[key] = baseW / GAM(1.0 - w)
    return dict(ts=ts, M=M, lags=lags, rhos=rhos, D=Dsym, G1=G1sym, G2=G2sym)

# ---------------------------------------------------------------- structured bilinear form
def _toeplitz_quad(x, y, hsym, M):
    """sum_{k,l} x_k h((k-l)dt) y_l ; hsym length 2M-1 ordered lags -(M-1)..M-1.
    Direct (row-chunked) evaluation: robust against the huge dynamic range of the
    g2 = N^-w S_N(w)/Gamma(1-w) symbol (FFT would lose ~1e-4)."""
    x = np.asarray(x, np.complex128); y = np.asarray(y, np.complex128)
    hsym = np.asarray(hsym, np.complex128)
    out = 0.0 + 0.0j
    ar = np.arange(M)
    chunk = 256
    for k0 in range(0, M, chunk):
        ks = np.arange(k0, min(k0 + chunk, M))
        Tm = hsym[ks[:, None] - ar[None, :] + (M - 1)]
        out += np.dot(x[ks], Tm @ y)
    return complex(out)

def bilinear(vf, vg, N, alpha, beta, T, dt, sym=None, return_parts=False):
    """<T_N v_g, v_f> under the discretisation: M = dt*E/((1+s)(1+conj z)); result = dt*vf^H M vg.
    vf, vg shape (2,M)."""
    if sym is None: sym = symbols(N, alpha, beta, T, dt)
    M = sym["M"]; ts = sym["ts"]
    vfr = vf.ravel(); vgr = vg.ravel()
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts])
    d = 1.0 / (1.0 + s)
    g, phiN = g_chi_mat(N, s)
    # P part: (2/phi) sum_chi [sum_i conj(vf_i) g_chi(i) d_i] [sum_j conj(g_chi(j) d_j) vg_j]
    B = g * d[:, None]
    X = B.T @ np.conj(vfr)
    Y = B.conj().T @ vgr
    Pq = (2.0 / phiN) * np.sum(X * Y)
    # blocks
    def blk(v, a): return v[a * M:(a + 1) * M]
    Dq = 0.0 + 0j; K1 = 0.0 + 0j; K2 = 0.0 + 0j; K3 = 0.0 + 0j
    Ab = GAM(0.5 - s); Bb = 1.0 / GAM(0.5 + s)
    for a in (0, 1):
        for b in (0, 1):
            key = {0: "a", 1: "b"}[a] + {0: "a", 1: "b"}[b]
            ia = np.arange(a * M, (a + 1) * M); ib = np.arange(b * M, (b + 1) * M)
            x = np.conj(vfr[ia]) * d[ia]
            y = np.conj(d[ib]) * vgr[ib]
            Dq += _toeplitz_quad(x, y, sym["D"][key], M)
            xa = x * Ab[ia]; xb = x * Bb[ia]
            yb = y * np.conj(Bb[ib]); ya = y * np.conj(Ab[ib])
            K1 += _toeplitz_quad(xa, yb, sym["G1"][key], M)
            K2 += _toeplitz_quad(xb, ya, sym["G1"][key], M)
            K3 += _toeplitz_quad(xa, ya, sym["G2"][key], M)
    Kq = K1 + K2 - K3
    res = (dt * dt) * (Pq - Dq - Kq)
    if return_parts:
        return dict(lhs=complex(res), P=(dt * dt) * Pq, D=(dt * dt) * Dq, K=-(dt * dt) * Kq)
    return complex(res)

# ---------------------------------------------------------------- dense matrix (validation)
def dense_M(N, alpha, beta, T, dt):
    s, ts, M = make_grid(alpha, beta, T, dt)
    g, phiN = g_chi_mat(N, s)
    n = len(s)
    P = (2.0 / phiN) * (g @ g.conj().T)
    W = s[:, None] + s.conj()[None, :]
    uw, inv = np.unique(np.round(W.real, 12) + 1j * np.round(W.imag, 12), return_inverse=True)
    idx = inv.reshape(W.shape)
    Dv, PNv, Zv = SC.pieces_fast(uw, N)
    SN = LC.S_ser(N)
    baseW = (N ** (-uw)) * SN * Zv * PNv
    G1 = baseW * GAM(uw); G2 = baseW / GAM(1.0 - uw)
    D = Dv[idx]; g1 = G1[idx]; g2 = G2[idx]
    A1 = GAM(0.5 - s); B1 = 1.0 / GAM(0.5 + s)
    C1 = np.conj(B1); D1 = np.conj(A1)
    K = g1 * (A1[:, None] * C1[None, :] + B1[:, None] * D1[None, :]) - g2 * (A1[:, None] * D1[None, :])
    E = P - D - K
    den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
    return dt * E / den

# ---------------------------------------------------------------- arithmetic RHS
def sieve_Lam(nmax):
    nmax = int(nmax) + 2
    spf = np.arange(nmax + 1, dtype=np.int64)
    for i in range(2, int(nmax ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, nmax + 1, i):
                if spf[j] == j: spf[j] = i
    Lam = np.zeros(nmax + 1)
    for i in range(2, nmax + 1):
        p = int(spf[i]); x = i
        while x % p == 0: x //= p
        if x == 1: Lam[i] = math.log(p)
    return Lam

_C2 = 0.6601618158468696
def S_sing(N):
    """Goldbach singular series S(N) = 2C2 prod_{p|N, p>2} (p-1)/(p-2)."""
    s = 2.0 * _C2; x = int(N)
    while x % 2 == 0: x //= 2
    p = 3
    while p * p <= x:
        if x % p == 0:
            s *= (p - 1.0) / (p - 2.0)
            while x % p == 0: x //= p
        p += 2
    if x > 2: s *= (x - 1.0) / (x - 2.0)
    return s

def J_integral(f, g, k, ngl=400):
    """J(k) = int_0^inf f(u)[g(u+k) - g(k-u)] du."""
    if k <= 0: return 0.0
    af, bf = f.a, f.b
    # A = int f(u) g(u+k) du : u+k in (a_g,b_g)
    loA, hiA = max(af, g.a - k), min(bf, g.b - k)
    A = 0.0
    if hiA > loA:
        xg, wg = np.polynomial.legendre.leggauss(ngl)
        u = loA + (hiA - loA) * (xg + 1) / 2
        A = float(np.sum((hiA - loA) / 2 * wg * f.f(u) * g.f(u + k)))
    # B = int f(u) g(k-u) du : k-u in (a_g,b_g) -> u in (k-b_g, k-a_g)
    loB, hiB = max(af, k - g.b), min(bf, k - g.a)
    B = 0.0
    if hiB > loB:
        xg, wg = np.polynomial.legendre.leggauss(ngl)
        u = loB + (hiB - loB) * (xg + 1) / 2
        B = float(np.sum((hiB - loB) / 2 * wg * f.f(u) * g.f(k - u)))
    return A - B

def rhs_new(f, g, N, Kmax=None, Lam=None, return_parts=False):
    """h5's formula: Theta_P - sum_k S(kN)J(k). f,g profiles with supp f left of supp g."""
    bf, bg = f.b, g.b
    nmax = int(math.ceil(max(bg * N, bf * N + N))) + 4
    if Lam is None: Lam = sieve_Lam(nmax)
    if Kmax is None: Kmax = int(math.ceil(bf + bg - 1e-12)) - 1
    TP = 0.0
    part_l = {}
    mmax = int(math.floor(bf * N))
    for m in range(1, mmax + 1):
        if math.gcd(m, N) != 1: continue
        fm = float(f.f(np.array([m / N]))[0])
        if fm == 0.0 or m >= len(Lam) or Lam[m] == 0.0: continue
        ssum = 0.0
        for l in range(1, int(bg) + 2):
            n = m + l * N
            if n >= len(Lam): break
            if n > bg * N: break
            ln = Lam[n]
            if ln != 0.0 and g.a * N < n < g.b * N:
                val = ln * float(g.f(np.array([n / N]))[0])
                ssum += val
                part_l[l] = part_l.get(l, 0.0) + Lam[m] * fm * val / N
        for l in range(1, int(bg) + 2):
            n = l * N - m
            if n <= 0: continue
            if n >= len(Lam): break
            if n > bg * N: break
            ln = Lam[n]
            if ln != 0.0 and g.a * N < n < g.b * N:
                val = ln * float(g.f(np.array([n / N]))[0])
                ssum -= val
                part_l[-l] = part_l.get(-l, 0.0) - Lam[m] * fm * val / N
        TP += Lam[m] * fm * ssum / N
    TK = 0.0; part_k = {}
    for k in range(1, Kmax + 1):
        Jk = J_integral(f, g, k)
        Sk = S_sing(k * N)
        TK += Sk * Jk
        part_k[k] = Sk * Jk
    res = TP - TK
    if return_parts:
        return dict(rhs=res, TP=TP, TK=TK, part_l=part_l, part_k=part_k, Kmax=Kmax)
    return res
