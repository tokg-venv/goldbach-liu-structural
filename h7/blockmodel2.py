"""h7/blockmodel2.py -- 带 g 支撑上界 b_g 的交叉块范数(稠密极限模型)。
F 带 = (tau_c, +inf), tau_c=-log(N c);  G 带 = (tau_min, tau_c), tau_min=-log(N b_g).
扫 (c,b_g) 看 h5 族在稠密极限下的天花板.
"""
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, ROOT+"/h4", ROOT+"/h2/c", ROOT+"/sprint/C", ROOT+"/s/c", ROOT+"/r/n"]: sys.path.insert(0,d)
import numpy as np
import ll_core as LC
import eig_diag as ED

def basis_band(nt, jj):
    k=np.arange(nt)
    B=np.exp(2j*np.pi*np.outer(k,jj)/nt)/math.sqrt(nt)
    return np.hstack([np.vstack([B,np.zeros_like(B)]), np.vstack([np.zeros_like(B),B])])

def cross_band(M,ts,dt,tau_hi,tau_lo=-1e9):
    nt=len(ts); tau=2*np.pi*np.fft.fftfreq(nt,dt)
    jH=np.where(tau>tau_hi)[0]; jL=np.where((tau<tau_hi)&(tau>=tau_lo))[0]
    if len(jH)==0 or len(jL)==0: return 0.0
    AH=basis_band(nt,jH); AL=basis_band(nt,jL)
    B=AL.conj().T@(M@AH)
    return float(np.linalg.svd(B,compute_uv=False)[0])

def run(N, cs=(0.05,0.1,0.2,0.3,0.5), bgs=(3,10,15,30,60,120,200,400), dt=0.1,T=10.0,beta=0.125):
    M,ts,alpha,beta=ED.build_T(N,dt,T,beta)
    norm=float(abs(np.linalg.eigvalsh(M)).max())
    dN=math.sqrt(LC.S_ser(N)/N)*math.log(N)**1.5
    out=dict(N=N,norm=norm,delta=dN,norm_over_delta=norm/dN,table={})
    for c in cs:
        tc=-math.log(c*N)
        row={}
        for bg in bgs:
            tm=-math.log(N*bg)
            sv=cross_band(M,ts,dt,tc,tm)
            row[str(bg)]=dict(bg=bg,tau_min=tm,SV=sv,SV_over_norm=sv/norm,SV_over_delta=sv/dN)
        out["table"]["%.3f"%c]=row
    return out

if __name__=="__main__":
    Ns=[int(a) for a in sys.argv[1:]] or [14002]
    res=[]
    for N in Ns:
        r=run(N); res.append(r)
        print("=== N=%d ||T||=%.6f delta=%.6f ||T||/delta=%.4f"%(N,r["norm"],r["delta"],r["norm_over_delta"]))
        hdr="  c    "+"".join("bg=%-6d"%b for b in [3,10,15,30,60,120,200,400])
        print(hdr)
        for c in [0.05,0.1,0.2,0.3,0.5]:
            row=r["table"]["%.3f"%c]
            print("  %.3f "%c+"".join("%.4f  "%row[str(b)]["SV_over_delta"] for b in [3,10,15,30,60,120,200,400]))
    json.dump(res,open(ROOT+"/h7/blockmodel2.json","w"),indent=1)
