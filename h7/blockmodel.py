"""h7/blockmodel.py -- h5 恒等式族的"稠密极限"模型: 单切点 tau_c=-log(cN) 的交叉块范数。

h5 恒等式(取消 K 条件)下: f 支撑(0,c) => v_f 的 tau 频带 (tau_c,inf), tau_c=-log(cN);
g 支撑(c+eps,b_g) => v_g 频带 (-inf,tau_c). 若两族在各自半轴稠密, 族上确界 =
    sup_{0<c} || P_{tau<tau_c} T_N P_{tau>tau_c} ||   (单切点"交叉块"范数).
本脚本在 h4 的修正 T_N 矩阵(T=10,dt=0.1)上直接算这个交叉块范数随 c 的变化.
"""
import sys, os, math, json
ROOT="/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, ROOT+"/h4", ROOT+"/h2/c", ROOT+"/sprint/C", ROOT+"/s/c", ROOT+"/r/n"]: sys.path.insert(0,d)
import numpy as np
import ll_core as LC
import eig_diag as ED

def basis_band(nt, dt, sel):
    """columns = 每个频率 j in sel, 两行各自的复指数向量 (行块 x 频率)."""
    k=np.arange(nt)
    jj=np.where(sel)[0]
    B=np.exp(2j*np.pi*np.outer(k,jj)/nt)/math.sqrt(nt)
    E=np.vstack([B, np.zeros_like(B)])   # row 0 block
    F=np.vstack([np.zeros_like(B), B])   # row 1 block
    return np.hstack([E,F])

def cross_norm(M, ts, dt, tau_c):
    nt=len(ts)
    tau=2*np.pi*np.fft.fftfreq(nt,dt)
    AH=basis_band(nt,dt,tau>tau_c)
    AL=basis_band(nt,dt,tau<tau_c)
    B=AL.conj().T@(M@AH)
    sv=np.linalg.svd(B,compute_uv=False)
    return float(sv[0])

def run(N, cs=(0.02,0.03,0.05,0.08,0.1,0.15,0.2,0.3,0.4,0.5,0.6,0.8,1.0,1.5,2.0), dt=0.1, T=10.0, beta=0.125):
    M,ts,alpha,beta=ED.build_T(N,dt,T,beta)
    ev=np.linalg.eigvalsh(M); norm=float(abs(ev).max())
    dN=math.sqrt(LC.S_ser(N)/N)*math.log(N)**1.5
    out=dict(N=N,dt=dt,T=T,norm=norm,delta=dN,norm_over_delta=norm/dN,cuts={})
    for c in cs:
        tc=-math.log(c*N)
        sv=cross_norm(M,ts,dt,tc)
        out["cuts"]["%.3f"%c]=dict(c=c,tau_c=tc,SV=sv,SV_over_norm=sv/norm,SV_over_delta=sv/dN)
    return out

if __name__=="__main__":
    Ns=[int(a) for a in sys.argv[1:]] or [14002]
    res=[]
    for N in Ns:
        r=run(N); res.append(r)
        print("=== N=%d  ||T||=%.6f delta=%.6f ||T||/delta=%.4f"%(N,r["norm"],r["delta"],r["norm_over_delta"]))
        for k,b in r["cuts"].items():
            print("  c=%5s tau_c=%+7.3f  crossSV=%.6f  /||T||=%.4f  /delta=%.4f"%(k,b["tau_c"],b["SV"],b["SV_over_norm"],b["SV_over_delta"]))
    json.dump(res,open(ROOT+"/h7/blockmodel.json","w"),indent=1)
