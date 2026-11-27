"""h4/eig_diag.py -- WHY only 45% capture?
Family: f supported in u<c  => v_f has tau=-log(Nu) support in (tau_c,inf);  tau_c=-log(cN).
        g supported in (c,2-c) => v_g has tau support in (-log(N(2-c)), tau_c).
So the Riesz pair family = off-diagonal block with cut tau_c=-log(cN), c in (0,1/2].
Diagnostic: top eigenvector of T_N (h2/c corrected pipeline), its H_N energy vs tau,
and the block decomposition at each admissible cut.
"""
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, ROOT+"/h2/c", ROOT+"/sprint/C", ROOT+"/s/c", ROOT+"/r/n"]: sys.path.insert(0,d)
import numpy as np
import ll_core as LC
import scan2p as SC
from scipy.special import gamma as GAM

def build_T(N, dt=0.1, T=10.0, beta=0.125):
    alpha=1.0/math.log(N)
    ts=np.arange(-T,T+1e-9,dt); nt=len(ts)
    s=np.concatenate([alpha+1j*ts, beta+1j*ts]); n=len(s)
    SN=LC.S_ser(N); ci=SC.char_data(N)
    g,phiN=SC.g_matrix(N,s,charinfo=ci)
    P=(2.0/phiN)*(g@g.conj().T)
    W=s[:,None]+s.conj()[None,:]
    uw,inv=np.unique(np.round(W.real,9)+1j*np.round(W.imag,9),return_inverse=True)
    idx=inv.reshape(W.shape)
    Dv,PNv,Zv=SC.pieces_fast(uw,N)
    baseW=(N**(-uw))*SN*Zv*PNv
    G1=baseW*GAM(uw); G2=baseW/GAM(1.0-uw)
    Dm=Dv[idx]; g1=G1[idx]; g2=G2[idx]
    A1=GAM(0.5-s); B1=1.0/GAM(0.5+s)
    C1=np.conj(B1); D1=np.conj(A1)
    K=g1*(A1[:,None]*C1[None,:]+B1[:,None]*D1[None,:])-g2*(A1[:,None]*D1[None,:])
    E=P-Dm-K
    den=(1.0+s)[:,None]*np.conj(1.0+s)[None,:]
    M=dt*E/den
    M=0.5*(M+M.conj().T)
    return M, ts, alpha, beta

def band_proj(nt, dt, tau_hi, tau_lo=-1e9):
    tau=2*np.pi*np.fft.fftfreq(nt,dt)
    mask=((tau<tau_hi)&(tau>=tau_lo)).astype(complex)
    k=np.arange(nt); D=np.exp(-2j*np.pi*np.outer(k,k)/nt)
    return (D.conj().T@np.diag(mask)@D)/nt, tau

def _ov(a,b): return a/b if abs(b)>1e-300 else None

def analyse(N, dt=0.1, T=10.0, cs=(0.02,0.05,0.1,0.2,0.3,0.5)):
    M,ts,alpha,beta=build_T(N,dt,T); nt=len(ts)
    ev,V=np.linalg.eigh(M); order=np.argsort(-np.abs(ev))
    out=dict(N=N,dt=dt,T=T,norm=float(abs(ev[order[0]])),delta=math.sqrt(LC.S_ser(N)/N)*math.log(N)**1.5,
             evs=[float(ev[int(o)]) for o in order[:6]],rows=[])
    for rank in range(2):
        i=int(order[rank]); x=V[:,i]; ha=x[:nt]; hb=x[nt:]
        Fa=np.fft.fft(ha); Fb=np.fft.fft(hb)
        tau=2*np.pi*np.fft.fftfreq(nt,dt)
        Pa=(dt/np.sqrt(2*np.pi))*np.exp(-alpha*tau)*Fa; Pb=(dt/np.sqrt(2*np.pi))*np.exp(-beta*tau)*Fb
        cons=float(np.linalg.norm(Pa-Pb)/max(np.linalg.norm(Pa),1e-300))
        e=0.5*(np.abs(Pa)**2+np.abs(Pb)**2)*(np.exp(2*alpha*tau)+np.exp(2*beta*tau))
        en2=float(np.linalg.norm(x)**2)
        rec=dict(rank=rank,eig=float(ev[i]),row_consistency=cons,
                 frac_tau_lt_m_logN=float(e[tau<-math.log(N)].sum()/e.sum()),
                 frac_tau_lt_logN_2=float(e[tau<-math.log(N/2)].sum()/e.sum()),
                 frac_tau_lt_0=float(e[tau<0].sum()/e.sum()),
                 cuts={})
        order2=np.argsort(tau)
        rec["psi_spectrum"]=[[float(t),float(v)] for t,v in zip(tau[order2],(e/e.sum())[order2])]
        for c in cs:
            tc=-math.log(c*N)
            Pr,_=band_proj(nt,dt,tc)
            xL=np.zeros_like(x); xL[:nt]=Pr@ha; xL[nt:]=Pr@hb
            xH=x-xL
            nL=float(np.linalg.norm(xL)); nH=float(np.linalg.norm(xH)); nx=math.sqrt(en2)
            qLL=float(np.real(xL.conj()@(M@xL))); qHH=float(np.real(xH.conj()@(M@xH)))
            qLH=float(np.real(xH.conj()@(M@xL)))
            rec["cuts"]["%.3f"%c]=dict(c=c,tau_c=tc,eta=nL**2/nx**2,qLL_over=_ov(qLL,ev[i]),qHH_over=_ov(qHH,ev[i]),
                qLH_over=_ov(2*qLH,ev[i]),rank1=2*math.sqrt(max(nL**2/nx**2,0)*max(nH**2/nx**2,0)),
                blockSV=abs(qLH)/(nL*nH) if nL*nH>1e-300 else None)
        out["rows"].append(rec)
    return out

if __name__=="__main__":
    Ns=[int(a) for a in sys.argv[1:]] or [30030]
    res=[]
    for N in Ns:
        r=analyse(N); res.append(r)
        print("=== N=%d norm=%.6f delta=%.6f norm/delta=%.4f ==="%(N,r["norm"],r["delta"],r["norm"]/r["delta"]))
        for rec in r["rows"]:
            print(" rank%d eig=%+.6f rowcons=%.1e  mass: tau<-logN=%.3f  tau<-log(N/2)=%.3f  tau<0=%.3f"%(
                rec["rank"],rec["eig"],rec["row_consistency"],rec["frac_tau_lt_m_logN"],rec["frac_tau_lt_logN_2"],rec["frac_tau_lt_0"]))
            for cs,b in rec["cuts"].items():
                print("   c=%s tau_c=%+.2f eta=%.4f qLL/lam=%+.3f qHH/lam=%+.3f qLH/lam=%+.3f rank1=%.3f blockSV=%.3f"%(
                    cs,b["tau_c"],b["eta"],b["qLL_over"],b["qHH_over"],b["qLH_over"],b["rank1"],b["blockSV"]))
        sp=r["rows"][0]["psi_spectrum"]
        print(" tau-spectrum rank0 (subsample, mass%):", " ".join("%.0f:%.1f"%(t,100*v) for t,v in sp[::6]))
    json.dump(res,open(ROOT+"/h4/eig_diag.json","w"),indent=1)
