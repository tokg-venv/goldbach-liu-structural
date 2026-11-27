"""Diagnostic: (i) validate the M(xi,eta) machinery against the known width-1 Gaussian value
   <K>=-5.8036e-5; (ii) scan the 'local Rayleigh quotient' q(xi)=M(xi,xi)/E(xi) over the
   admissible band [-log(N/2), log(N/2)] to see WHERE the response lives."""
import sys, os, math
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import lib_k as K

def Mt_grid(N, alpha, beta, T, dt, xis):
    """M(xi,eta) on the tensor grid (xis, xis), kernel-quadrature on t in [-T,T]."""
    M = int(round(2*T/dt)) + 1
    ts = -T + dt*np.arange(M)
    lags = np.arange(-(M-1), M)*dt
    rhos = {round(2*alpha,12): 2*alpha, round(alpha+beta,12): alpha+beta, round(2*beta,12): 2*beta}
    syms = {k: K.ksymbol(r, lags, N) for k, r in rhos.items()}
    idx = np.arange(M)[:,None]-np.arange(M)[None,:]+(M-1)
    Dlist = [K.X1(s+1j*ts)/(1+s+1j*ts) for s in (alpha, beta)]
    ph = np.exp(1j*np.outer(ts, xis))
    Ls = [(dt*Dlist[c])[None,:]*np.conj(ph).T*np.exp((alpha if c==0 else beta)*xis)[:,None] for c in (0,1)]
    Rs = [(dt*np.conj(Dlist[c]))[:,None]*ph*np.exp((alpha if c==0 else beta)*xis)[None,:] for c in (0,1)]
    Mt = np.zeros((len(xis), len(xis)), np.complex128)
    for a in (0,1):
        for b in (0,1):
            rho = round((alpha if a==0 else beta)+(alpha if b==0 else beta), 12)
            Mt += Ls[a] @ (syms[rho][idx] @ Rs[b])
    return Mt/(2*math.pi)

if __name__ == "__main__":
    N, alpha, beta = 194, 0.06, 0.125
    T, dt = 10.0, 0.02
    Ximax = math.log(N/2.0)
    print(f"N={N} alpha={alpha}  admissible band |xi| < {Ximax:.5f}  log(pi/N)={math.log(math.pi/N):.5f}")
    # ---- (i) validate against the width-1 Gaussian
    xis = np.linspace(-Ximax, Ximax, 241)
    Mt = Mt_grid(N, alpha, beta, T, dt, xis)
    E = np.exp(2*alpha*xis) + np.exp(2*beta*xis)
    psiG = math.sqrt(math.pi)*np.exp(-xis**2/4.0)
    # Gauss-Legendre weights on the uniform grid are not ideal; use trapezoid for this check
    wq = np.gradient(xis)
    Q = np.sum((wq[:,None]*np.conj(psiG)[:,None])*Mt*(wq[None,:]*psiG[None,:]))
    nrm = np.sum(wq*E*np.abs(psiG)**2)
    print(f"  [check] width-1 Gaussian from M-tensor: lambda = {Q.real/nrm:+.6e}   (direct dense value: -5.803653e-05)")
    # ---- (ii) local Rayleigh quotient scan
    q = np.real(np.diag(Mt))/E
    order = np.argsort(-np.abs(q))
    print("  top 12 |q(xi)| = M(xi,xi)/E(xi):")
    for j in order[:12]:
        print(f"    xi={xis[j]:+8.4f}  q={q[j]:+.6e}")
    print("  q at special points:")
    for xv in [0.0, -2.0, -3.0, -math.log(N/2.0)+0.02, math.log(math.pi/N), -math.log(N), -Ximax+0.001]:
        j = int(np.argmin(np.abs(xis-xv)))
        print(f"    xi={xis[j]:+8.4f}  q={q[j]:+.6e}")
    # ---- also inspect off-diagonal magnitude structure
    print(f"  max |M(xi,eta)| = {np.max(np.abs(Mt)):.4e} at (xi,eta)=({xis[np.unravel_index(np.argmax(np.abs(Mt)),Mt.shape)[0]]:+.4f},{xis[np.unravel_index(np.argmax(np.abs(Mt)),Mt.shape)[1]]:+.4f})")
