"""v1/spec.py -- HS norm spectral (tau,tau') decomposition from a saved E matrix.

K_{ss'}(t,v) = E_N(s+it, s'-iv)/((1+s)(1+zbar)),  HS^2 = sum_{s,s'} int int |K_{ss'}(t,v)|^2 dt dv.
Band projector in tau (t-frequency) => band decomposition of HS^2.
"""
import sys, json, math
import numpy as np

def load(path):
    d = np.load(path)
    return d

def analyze(path, N=None, verbose=True):
    d = np.load(path)
    E=d["E"]; s=d["s"]; ts=d["ts"]; den=d["den"]; dt=float(d["dt"]); N=int(d["N"])
    ns=len(s); nt=len(ts)
    K = E/den
    # split blocks: lines 0..nt-1 = alpha line, nt..2nt-1 = beta line
    idx={"a":np.arange(nt),"b":np.arange(nt,2*nt)}
    blocks={}
    for sn in ("a","b"):
        for sm in ("a","b"):
            blocks[sn+sm]=K[np.ix_(idx[sn],idx[sm])]
    def total(mats):
        return float(dt*dt*sum(np.sum(np.abs(M)**2) for M in mats.values()))
    I = total(blocks)
    # 2D FFT with kernel K(t,v) (rows t, cols v) => K_hat(tau,tau')
    def fft2(A):
        return np.fft.fft2(A)
    H={k:fft2(v) for k,v in blocks.items()}
    tau = 2*np.pi*np.fft.fftfreq(nt, d=dt)   # cyclic frequencies
    # Parseval check: sum |DFT2|^2 = nt^2 sum |K|^2 ; HS^2 = dt^2/nt^2 * sum|DFT2|^2
    I2 = float(dt*dt/(nt*nt)*sum(np.sum(np.abs(M)**2) for M in H.values()))
    if verbose:
        print(f"N={N} T={float(ts[-1]):.2f} dt={dt} nt={nt} I={I:.6f} I_fft={I2:.6f} ratio={I2/I:.6f}")
    S = sum(np.abs(M)**2 for M in H.values())* (dt*dt/(nt*nt))   # spectral density mass matrix, sums to I
    # ---- band-limited check: |tau|,|tau'| < log(N/2)
    Xi = math.log(N/2.0)
    TAU1, TAU2 = np.meshgrid(tau, tau, indexing="ij")
    def frac(mask): return float(S[mask].sum()/I)
    res={}
    res["Xi"]=Xi; res["I"]=I; res["I_fft"]=I2
    res["frac_both_bandlim"]=frac((np.abs(TAU1)<Xi)&(np.abs(TAU2)<Xi))
    res["frac_tauL_bandlim"]=frac(np.abs(TAU1)<Xi)
    res["frac_taup_bandlim"]=frac(np.abs(TAU2)<Xi)
    res["frac_both_high"]=frac((np.abs(TAU1)>=Xi)&(np.abs(TAU2)>=Xi))
    # ---- diagonal fraction vs band width Delta
    diag={}
    for Delta in (0.5,1.0,2.0,3.0,4.0,6.0):
        # partition tau axis by floor((tau+shift)/Delta); use shift 0
        b1=np.floor((tau+50.0)/Delta).astype(np.int64)
        B1=b1[:,None]; B2=b1[None,:]
        same=(B1==B2)
        diag[str(Delta)]=frac(same)
    res["diag_frac"]=diag
    res["cover_frac"]={k:1-v for k,v in diag.items()}
    # ---- marginal profiles
    m1 = S.sum(axis=1)*(np.ones(nt)[None,:].sum()*0+1)  # unnormalized
    m_tau = S.sum(axis=1)/I ; m_taup = S.sum(axis=0)/I
    res["marg_tau"]=dict(zip([f"{x:.3f}" for x in tau], [float(y) for y in m_tau])) if False else None
    # print marginal in bins of |tau|
    bins=[0,1,2,3,4,5,6,7,7.5,8,8.5,9,10,12,15,1e9]
    out=[]
    for lo,hi in zip(bins[:-1],bins[1:]):
        mk=(np.abs(tau)>=lo)&(np.abs(tau)<hi)
        out.append((f"|tau|[{lo},{hi})", float(S[mk,:].sum()/I), float(S[:,mk].sum()/I)))
    res["tau_bins"]=out
    # sign structure: mass near tau'=-tau vs tau'=tau
    anti = (np.abs(TAU1+TAU2)<0.7); dia=(np.abs(TAU1-TAU2)<0.7)
    res["frac_anti_diag"]=frac(anti); res["frac_diag_band07"]=frac(dia)
    # per-block diagnostics
    res["block_frac"]={k: float(dt*dt*np.sum(np.abs(M)**2)/I) for k,M in blocks.items()}
    return res, dict(tau=tau,S=S,K=K,blocks=blocks,H=H,ts=ts,N=N,dt=dt,s=s)

if __name__=="__main__":
    path=sys.argv[1]
    res,aux=analyze(path)
    print(json.dumps(res, indent=1, default=float))
    np.savez_compressed("v1/spec_aux.npz", tau=aux["tau"], S=aux["S"].real, N=aux["N"])
