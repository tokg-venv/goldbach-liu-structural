"""refine zero detection: report global min |L| and its height per character."""
import numpy as np, math, json, sys, os
ROOT=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0,ROOT)
import ll_core as L
p=97
if __name__=="__main__":
    CHI,js=L.char_table(p); av=np.arange(1,p)/p
    ts=np.arange(0.0,20.0,0.005)
    M=np.zeros((CHI.shape[0],len(ts)),complex)
    for j,t in enumerate(ts):
        u=0.5+1j*t
        M[:,j]=p**(-u)*(CHI @ L.hurwitz(u,av))
    A=np.abs(M)
    gmin=A.min(axis=1); hmin=ts[A.argmin(axis=1)]
    # count local minima with |L|<0.02
    zeros=[]
    for i in range(CHI.shape[0]):
        a=A[i]
        for j in range(1,len(ts)-1):
            if a[j]<a[j-1] and a[j]<a[j+1] and a[j]<0.02:
                zeros.append(float(ts[j]))
    zeros=sorted(zeros)
    out=dict(global_min_absL_stats=[float(np.min(gmin)),float(np.median(gmin)),float(np.max(gmin))],
             heights_of_global_min=sorted(set(round(float(h),2) for h in hmin))[:20],
             n_zero_minima_below_0p02=len(zeros), first_zero_heights=zeros[:12],
             max_t_scanned=float(ts[-1]))
    print(json.dumps(out,indent=1))
    json.dump(out,open(os.path.join(ROOT,'rig','s2','zeros_probe2.json'),'w'),indent=1)
