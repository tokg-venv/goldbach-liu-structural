"""h4/final_scan.py -- exact family ceiling = block norm over admissible Riesz bands.
Facts used:
 * v_w = U_H psi_w with supp psi_w = {-log(Nu): u in supp w}; H_N norm = int |psi|^2 w_H dtau,
   w_H(tau) = e^{2 a tau} + e^{2 b tau}  (r/rw/a (2.6)-(2.7), w_H=(Nu)^{-2a}+(Nu)^{-2b}).
 * admissible pair: supp f in (2/N, c), supp g in (c, 2-c)  (K-condition b_f+b_g<=2), so
     band_f = ( -log(cN), -log 2 ),  band_g = ( -log(N(2-c)), -log(cN) ),  c in (0,1/2].
 * {v_f} and {v_g} are dense in their bands (V=sqrt(u)(w/2-uw') has dense range in C_c^inf),
   so family sup = || P_{G} T_N P_{F} ||  (operator norm of the band block).
"""
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, ROOT+"/h2/c", ROOT+"/sprint/C", ROOT+"/s/c", ROOT+"/r/n"]: sys.path.insert(0,d)
import numpy as np
import ll_core as LC
exec(open(ROOT+"/h4/eig_diag.py").read().split('if __name__')[0])

def proj_rows(nt, mask):
    k=np.arange(nt); D=np.exp(-2j*np.pi*np.outer(k,k)/nt)
    return (D.conj().T@np.diag(mask)@D)/nt

def run(N, cs=(0.02,0.05,0.1,0.15,0.2,0.3,0.4,0.5), dt=0.1, T=10.0):
    M,ts,alpha,beta=build_T(N,dt,T); nt=len(ts)
    ev,Vv=np.linalg.eigh(M); ix=int(np.argmax(np.abs(ev))); normT=float(abs(ev[ix])); x=Vv[:,ix]
    delta=math.sqrt(LC.S_ser(N)/N)*math.log(N)**1.5
    tau=2*np.pi*np.fft.fftfreq(nt,dt)
    # eigenvector spectral energy (H_N weight); use both rows
    Fa=np.fft.fft(x[:nt]); Fb=np.fft.fft(x[nt:])
    Pa=(dt/np.sqrt(2*np.pi))*np.exp(-alpha*tau)*Fa; Pb=(dt/np.sqrt(2*np.pi))*np.exp(-beta*tau)*Fb
    e=0.5*(np.abs(Pa)**2+np.abs(Pb)**2)*(np.exp(2*alpha*tau)+np.exp(2*beta*tau))
    out=dict(N=N,dt=dt,T=T,normT=normT,delta=delta,ratio=normT/delta,eig=float(ev[ix]),
             evtop=[float(v) for v in ev[np.argsort(-np.abs(ev))[:5]]],cs=[],best=None)
    for c in cs:
        tc=-math.log(c*N)
        if tc>=-math.log(2.0): continue
        Flo=tc; Fhi=-math.log(2.0); Glo=-math.log(N*(2.0-c)); Ghi=tc
        mF=((tau>=Flo)&(tau<Fhi)).astype(complex); mG=((tau>=Glo)&(tau<Ghi)).astype(complex)
        PF=np.zeros((2*nt,2*nt),complex); PG=np.zeros_like(PF)
        pf=proj_rows(nt,mF); pg=proj_rows(nt,mG)
        PF[:nt,:nt]=pf; PF[nt:,nt:]=pf; PG[:nt,:nt]=pg; PG[nt:,nt:]=pg
        Dm=PG@M@PF
        sv=np.linalg.svd(Dm,compute_uv=False)
        etaF=float(e[(tau>=Flo)&(tau<Fhi)].sum()/e.sum())
        etaG=float(e[(tau>=Glo)&(tau<Ghi)].sum()/e.sum())
        etaU=1.0-etaF-etaG
        rec=dict(c=c,tau_c=tc,F=[Flo,Fhi],G=[Glo,Ghi],Q=float(sv[0]),Q_over_T=float(sv[0]/normT),
                 Q_over_delta=float(sv[0]/delta),sv=[float(v) for v in sv[:3]],
                 etaF=etaF,etaG=etaG,etaU=etaU,rank1=2*math.sqrt(max(etaF,0)*max(etaG,0)))
        out["cs"].append(rec)
    out["best"]=max(out["cs"],key=lambda r:r["Q"])
    return out

if __name__=="__main__":
    Ns=[int(a) for a in sys.argv[1:]] or [2986,4006,10006,14002,22054,30030]
    res=[]
    for N in Ns:
        r=run(N); res.append(r)
        b=r["best"]
        print("N=%6d ||T||=%.6f delta=%.6f ||T||/d=%.4f | best c=%.2f Q*=%.6f Q*/T=%.3f Q*/d=%.3f | etaF=%.3f etaG=%.3f INVISIBLE=%.3f rank1=%.3f"%(
            N,r["normT"],r["delta"],r["ratio"],b["c"],b["Q"],b["Q_over_T"],b["Q_over_delta"],b["etaF"],b["etaG"],b["etaU"],b["rank1"]))
        for cs in r["cs"]:
            print("    c=%.2f tau_c=%+.2f Q*=%.6f Q*/T=%.3f Q*/d=%.3f etaF=%.3f etaG=%.3f inv=%.3f rank1=%.3f"%(
                cs["c"],cs["tau_c"],cs["Q"],cs["Q_over_T"],cs["Q_over_delta"],cs["etaF"],cs["etaG"],cs["etaU"],cs["rank1"]))
    json.dump(res,open(ROOT+"/h4/family_scan.json","w"),indent=1)
