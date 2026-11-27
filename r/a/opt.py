"""r/a/opt.py -- maximise |<K_N h,h>| / ||h||^2 over genuinely band-limited h.

Representation (technical report S4):  h(s) = (1/sqrt(2pi)) int psi(xi) e^{s xi} d xi,
psi compactly supported in [-Xi, Xi] with e^{Xi} < N/2  =>  <T h,h> = -<K h,h>  (to be checked).
Q(psi)=<K h,h> = (1/2pi) int int conj(psi(xi)) M(xi,eta) psi(eta), with the *explicit* kernel
K_N(s,zbar) = S(N)(pi/N)^{s+zbar} P_N(s+zbar) zeta(1-s-zbar) X1(s) X1(zbar).

Basis: psi(xi) = B((xi-center)/delta) * sum_a c_a T_a((xi-center)/delta),
B = C^inf flat-top bump.  Admissibility: |center|+delta < log(N/2).
"""
import sys, os, math, json
import numpy as np
from scipy.linalg import eigh
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K


def flat_top(x, r0=0.4):
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    m = np.abs(x) <= r0
    out[m] = 1.0
    m2 = (np.abs(x) > r0) & (np.abs(x) < 1.0)
    t = (np.abs(x[m2]) - r0) / (1.0 - r0)
    out[m2] = np.exp(-1.0 / (1.0 - t ** 2))
    return out


def cheb(nodes, deg):
    x = np.asarray(nodes, dtype=float)
    T = np.empty((deg + 1, len(x)))
    T[0] = 1.0
    if deg >= 1:
        T[1] = x
    for a in range(2, deg + 1):
        T[a] = 2 * x * T[a - 1] - T[a - 2]
    return T


class Opt:
    def __init__(self, N=194, alpha=0.06, beta=0.125, T=10.0, dt=0.02, delta=None,
                 nxi=240, Pdeg=30, center=None, r0=0.4):
        self.N, self.alpha, self.beta = N, alpha, beta
        self.T, self.dt = T, dt
        self.M = int(round(2 * T / dt)) + 1
        self.ts = -T + dt * np.arange(self.M)
        self.sigs = (alpha, beta)
        self.w0 = math.log(math.pi / float(N))
        self.Ximax = math.log(N / 2.0)
        self.center = self.w0 if center is None else center
        self.delta = (self.Ximax - abs(self.center) - 1e-6) if delta is None else delta
        self.nxi, self.Pdeg, self.r0 = nxi, Pdeg, r0
        self.Xi = abs(self.center) + self.delta
        self.admissible = self.Xi < self.Ximax
        lags = np.arange(-(self.M - 1), self.M) * dt
        self.syms = {round(2 * alpha, 12): K.ksymbol(2 * alpha, lags, N),
                     round(alpha + beta, 12): K.ksymbol(alpha + beta, lags, N)}
        self.syms[round(2 * beta, 12)] = K.ksymbol(2 * beta, lags, N)
        self.rho_of = {(a, b): round(self.sigs[a] + self.sigs[b], 12) for a in (0, 1) for b in (0, 1)}
        self.Dlist = [K.X1(s + 1j * self.ts) / (1.0 + s + 1j * self.ts) for s in self.sigs]
        q, wq = np.polynomial.legendre.leggauss(nxi)
        self.qnodes = q
        self.xi = self.center + self.delta * q
        self.wxi = wq * self.delta
        self.Phi = flat_top(q, r0)[None, :] * cheb(q, Pdeg)
        self.Ek = np.exp(2 * alpha * self.xi) + np.exp(2 * beta * self.xi)
        self._build()

    def _Mgrid(self):
        xi = self.xi
        M, ts, dt = self.M, self.ts, self.dt
        Ls, Rs = [], []
        for c in (0, 1):
            sig = self.sigs[c]
            ph = np.exp(1j * np.outer(ts, xi))
            Ls.append((dt * self.Dlist[c])[None, :] * np.conj(ph).T * np.exp(sig * xi)[:, None])
            Rs.append((dt * np.conj(self.Dlist[c]))[:, None] * ph * np.exp(sig * xi)[None, :])
        idx = np.arange(M)[:, None] - np.arange(M)[None, :] + (M - 1)
        Mt = np.zeros((len(xi), len(xi)), dtype=np.complex128)
        for a in (0, 1):
            for b in (0, 1):
                Mt += Ls[a] @ (self.syms[self.rho_of[(a, b)]][idx] @ Rs[b])
        return Mt / (2.0 * math.pi)

    def _build(self):
        Mt = self._Mgrid()
        w = self.wxi
        Phi = self.Phi
        self.Mt = Mt
        self.Mb = Phi @ (Mt * w[:, None] * w[None, :]) @ Phi.conj().T
        self.Mb = 0.5 * (self.Mb + self.Mb.conj().T)
        self.Gb = Phi @ (np.diag(w * self.Ek)) @ Phi.conj().T
        self.Gb = 0.5 * (self.Gb + self.Gb.conj().T)

    def solve(self, ntop=5):
        ev, evec = eigh(self.Mb, self.Gb)
        idx = np.argsort(ev)
        return ev, evec, [(float(ev[j].real), evec[:, j]) for j in idx[:ntop]]

    def psi_of(self, c, nodes=None):
        if nodes is None:
            nodes = self.qnodes
        return flat_top(nodes, self.r0) * (c @ cheb(nodes, self.Pdeg))

    def h_from_psi(self, psi_vals, nodes=None, ts=None, nq=4001):
        if nodes is None:
            nodes = self.qnodes
        if ts is None:
            ts = self.ts
        xi = self.center + self.delta * nodes
        wq = self.wxi
        out = []
        for sig in self.sigs:
            amp = wq * psi_vals * np.exp(sig * xi)
            out.append((np.exp(1j * np.outer(ts, xi)) @ amp) / math.sqrt(2 * math.pi))
        return out


if __name__ == "__main__":
    import time
    t0 = time.time()
    cases = []
    for N in (194,):
        for alpha in (0.06,):
            for Pdeg in (20, 30, 40):
                cases.append((N, alpha, None, Pdeg, 0.0))
    for (N, alpha, delta, Pdeg, center) in cases:
        o = Opt(N=N, alpha=alpha, delta=delta, Pdeg=Pdeg, center=center)
        ev, evec, tops = o.solve()
        print(f"N={N} alpha={alpha} center={o.center:+.3f} delta={o.delta:.3f} Pdeg={Pdeg} adm={o.admissible} "
              f"Xi={o.Xi:.3f}/{o.Ximax:.3f}  lowest={['%+.4f' % t[0] for t in tops[:5]]}  [{time.time()-t0:.1f}s]", flush=True)
        if Pdeg == 30:
            best = tops[0][1]
            psi = o.psi_of(best)
            # spectral distribution of |psi|^2
            p2 = np.abs(psi) ** 2 * o.wxi
            mean = float(np.sum(o.xi * p2) / np.sum(p2))
            var = float(np.sum((o.xi - mean) ** 2 * p2) / np.sum(p2))
            print(f"     |psi|^2: mean xi={mean:+.4f}  rms width={math.sqrt(var):.4f}", flush=True)
