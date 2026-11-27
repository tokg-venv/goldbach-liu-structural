
"""routeb/toperator.py -- discrete Li-Liu residual operator T_N on the two boundary lines.

Grid: Re s = alpha (M points) and Re s = beta = 1/8 (M points), t = -T + k dt.
Kernel: K(s,z) = E_N(s,zbar)/((1+s)(1+zbar)),  E = P_N - D_N - K_N.
Discrete operator: M_ij = dt * K(s_i, z_j)   (uniform weights dt), so ||T_N|| ~ sigma_max(M).

Structure used for large sizes:
  P-part : exact low rank, (2/phi) A A^H with A[chi,i] = g_chi(s_i)/(1+s_i)
  D-part : block (a,b) = diag(1/(1+s^a)) Toeplitz(D_rho) diag(conj(1/(1+z^b))), rho = sig_a+sig_b
  K-part : block (a,b) = diag(d X1) Toeplitz(h_rho) diag(conj(d) X1(conj z)),  (2.12 factor form)
"""
import sys, os, math
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
if os.path.join(ROOT,'routeb') not in sys.path: sys.path.insert(0, os.path.join(ROOT,'routeb'))
import numpy as np
from scipy.special import gamma as GammaC
from scipy.linalg import toeplitz
import ll_core as lc
import num_core as nc


def X1(u):
    return GammaC(0.75 - u/2.0) / GammaC(0.75 + u/2.0)


class Op:
    def __init__(self, N=194, alpha=0.10, beta=0.125, T=10.0, dt=0.05,
                 PN_X=3.0e5, verbose=False):
        self.N = N; self.alpha = alpha; self.beta = beta
        self.T = T; self.dt = dt; self.PN_X = PN_X
        self.p = N // 2
        self.M = int(round(2*T/dt)) + 1
        self.t = -T + dt*np.arange(self.M)
        self.sig = (alpha, beta)
        self.Mtot = 2*self.M
        self.SN = lc.S_ser(N)
        self.CHI, self.js = lc.char_table(self.p)
        self.nch = len(self.js)
        self.rhos = {(0,0): 2*alpha, (0,1): alpha+beta, (1,0): alpha+beta, (1,1): 2*beta}
        self.lags = np.arange(-(self.M-1), self.M)
        self._build_diag()
        self._build_symbols(verbose)

    # ------------------------------------------------------------------ grids / diagonals
    def s_grid(self):
        return np.concatenate([self.sig[a] + 1j*self.t for a in (0,1)])

    def _build_diag(self):
        s = self.s_grid()
        self.d = 1.0/(1.0 + s)                  # 1/(1+s_i)
        self.X1s = X1(s)
        self.dX1 = self.d*self.X1s

    def _PN(self, w):
        return np.exp(nc.logPN_batch(w, self.N, X=self.PN_X))

    def _build_symbols(self, verbose):
        M = self.M; lags = self.lags; dt = self.dt
        self.Dsym = {}; self.Ksym = {}
        for key, rho in self.rhos.items():
            w = rho + 1j*lags*dt
            self.Dsym[key] = nc.D_batch(w, self.N)
            z, _, _ = nc.zeta_derivs(1.0 - w)
            PN = self._PN(w)
            lPN = np.log(PN)
            base = self.SN*np.exp(w*math.log(math.pi/self.N))*PN*z
            self.Ksym[key] = base
            if verbose:
                print(f"  rho={rho:.4f}  |D|max={np.abs(self.Dsym[key]).max():.3e} "
                      f"|K|max={np.abs(base).max():.3e}", flush=True)

    # ------------------------------------------------------------------ building blocks
    def A_matrix(self, chunk=2000):
        """(nch, n) matrix A[:,i] = g_chi(s_i)/(1+s_i)."""
        s = self.s_grid(); n = len(s)
        av = np.arange(1, self.p)/self.p
        A = np.zeros((self.nch, n), dtype=np.complex128)
        for i0 in range(0, n, chunk):
            for i in range(i0, min(i0+chunk, n)):
                A[:, i] = lc.g_chi(s[i], self.p, self.CHI)/(1.0+s[i])
        return A

    def P_part(self, A):
        """(2/phi) sum_chi a_chi(s_i) conj(a_chi(z_j))  (kernel without the dt factor)."""
        return (2.0/(self.p-1))*(A.T @ A.conj())

    def D_block(self, a, b):
        key = (a,b); rho = self.rhos[key]
        Dm = self.Dsym[key]
        # Toeplitz T[k,l] = Dm[lags == k-l] -> index offset M-1
        idx = (self.lags[:,None] - self.lags[None,:]) + (self.M-1) if False else None
        c = Dm[self.M-1:]; r = Dm[self.M-1::-1]
        T = toeplitz(c, r)
        da = self.d[a*self.M:(a+1)*self.M]
        db = self.d[b*self.M:(b+1)*self.M]
        return da[:,None]*T*np.conj(db)[None,:]

    def K_block(self, a, b):
        key = (a,b)
        Km = self.Ksym[key]
        c = Km[self.M-1:]; r = Km[self.M-1::-1]
        T = toeplitz(c, r)
        da = self.dX1[a*self.M:(a+1)*self.M]
        # X1(zbar_j) = conj(X1(z_j)) for real-symmetric grid -> conj(X1s) on line b
        X1b_conj = np.conj(self.X1s[b*self.M:(b+1)*self.M])
        return da[:,None]*T*(np.conj(self.d[b*self.M:(b+1)*self.M])*X1b_conj)[None,:]

    # ------------------------------------------------------------------ dense matrix
    def dense(self, A=None):
        if A is None:
            A = self.A_matrix()
        n = self.Mtot
        Mx = np.zeros((n,n), dtype=np.complex128)
        Mx += self.P_part(A)
        M = self.M
        for a in (0,1):
            for b in (0,1):
                sl = slice(a*M, (a+1)*M); sr = slice(b*M, (b+1)*M)
                Mx[sl, sr] -= self.D_block(a,b)
                Mx[sl, sr] -= self.K_block(a,b)
        return self.dt*Mx

    # ------------------------------------------------------------------ matrix-free
    def _conv(self, hsym, v):
        """Toeplitz-vector product T[k,l] = hsym[lags[k]-lags[l]] applied to v (length M)."""
        M = self.M
        c = hsym[M-1:]; r = hsym[M-1::-1]
        # linear convolution: y[k] = sum_l h[k-l] v[l], h index (k-l) in [-(M-1),M-1]
        h = np.concatenate([r[:0:-1], c])   # h[m] for m=-(M-1)..M-1 at index m+M-1
        nfft = 1
        while nfft < 2*M-1: nfft *= 2
        H = np.fft.fft(h, nfft)
        V = np.fft.fft(v, nfft)
        y = np.fft.ifft(H*V)[M-1:M-1+M]
        return y

    def matvec(self, v, A=None):
        M = self.M; dt = self.dt
        if A is None: A = self.A
        vv = v.reshape(2, M)
        out = np.zeros((2, M), dtype=np.complex128)
        # P part:  y_i = (2/phi) sum_j sum_chi A[chi,i] conj(A[chi,j]) v_j
        a_h = A.conj() @ v            # (nch,)
        out += ((2.0/(self.p-1))*(A.T @ a_h)).reshape(2, M)
        d = self.d; X1v = self.X1s; dX1 = d*X1v
        for a in (0,1):
            for b in (0,1):
                vb = vv[b]
                # -D
                wb = np.conj(d[b*M:(b+1)*M])*vb
                y = self._conv(self.Dsym[(a,b)], wb)
                out[a] -= d[a*M:(a+1)*M]*y
                # -K
                wb2 = np.conj(d[b*M:(b+1)*M])*np.conj(X1v[b*M:(b+1)*M])*vb
                y2 = self._conv(self.Ksym[(a,b)], wb2)
                out[a] -= dX1[a*M:(a+1)*M]*y2
        return dt*out.reshape(-1)

    def setup(self, A=None, verbose=False):
        self.A = A if A is not None else self.A_matrix()
        # precompute FFTs would be nicer; for now keep as is
        if verbose: print("  operator ready", flush=True)
        return self



def lanczos_extreme(op, v0=None, niter=150, tol=1e-13, verbose=False):
    """Largest |eigenvalue| of the Hermitian operator via Lanczos with full reorthogonalisation.
    Rayleigh-Ritz on the projected matrix (correct even with reorthogonalisation)."""
    n = op.Mtot
    rng = np.random.default_rng(12345)
    if v0 is None:
        v0 = rng.standard_normal(n) + 1j*rng.standard_normal(n)
    v0 = v0/np.linalg.norm(v0)
    V = np.zeros((niter, n), dtype=np.complex128)
    V[0] = v0
    H = np.zeros((niter, niter), dtype=np.complex128)
    nb = 0
    for j in range(niter):
        aw = op.matvec(V[j])
        H[:j+1, j] = V[:j+1].conj() @ aw
        H[j, :j+1] = np.conj(H[:j+1, j])
        # next vector: orthogonalise aw - sum_i H[i,j] V_i  (V_i^H aw = conj(V_i).aw)
        w = aw - H[:j+1, j] @ V[:j+1]
        for _ in range(2):
            w = w - (V[:j+1].conj() @ w) @ V[:j+1]
        b = np.linalg.norm(w)
        nb = j+1
        if verbose and j % 20 == 0:
            ev = np.linalg.eigvalsh(H[:j+1, :j+1])
            print(f"    lanczos {j}: |eig|max={np.max(np.abs(ev)):.8f} beta={b:.2e}", flush=True)
        if b < tol*max(1.0, np.max(np.abs(np.diag(H[:j+1,:j+1]).real))) or j == niter-1:
            break
        V[j+1] = w/b
    Hk = H[:nb, :nb]
    Hk = 0.5*(Hk + Hk.conj().T)
    ev = np.linalg.eigvalsh(Hk)
    return float(np.max(np.abs(ev))), ev, nb