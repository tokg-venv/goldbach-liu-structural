"""rig/s2/zeros_probe.py -- where do the g_chi poles sit?
g_chi(s)=L'/L(1/2+s,chi) has poles at s = rho-1/2 where rho are nontrivial zeros of L(.,chi).
Under GRH rho=1/2+i*gamma => pole at s = i*gamma, i.e. Re s = 0 (BOUNDARY of Re s>0,
strictly BELOW the strip 0<alpha<Re s<beta).  So a contour shift alpha -> >1/2 crosses NO zero.
Verify: locate lowest zero ordinates of L(1/2+it,chi) for all 48 odd chi.
"""
import numpy as np, math, json, sys, os
ROOT=os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0,ROOT)
import ll_core as L
p=97
def Lvals(ts, CHI):
    """L(1/2+i t, chi) for all chars, ts array."""
    av=np.arange(1,p)/p
    out=np.zeros((CHI.shape[0],len(ts)),complex)
    for j,t in enumerate(ts):
        u=0.5+1j*t
        out[:,j]=p**(-u)*(CHI @ L.hurwitz(u,av))
    return out
if __name__=="__main__":
    CHI,js=L.char_table(p)
    ts=np.arange(0.05,16.0,0.01)
    M=Lvals(ts,CHI)
    A=np.abs(M)
    # local minima of |L| in t for each char
    first=[]
    for i in range(CHI.shape[0]):
        a=A[i]
        mins=[]
        for j in range(1,len(ts)-1):
            if a[j]<a[j-1] and a[j]<a[j+1] and a[j]<0.35:
                mins.append(float(ts[j]))
        first.append(mins[:4])
    lowest=sorted(x for f in first for x in f)[:12]
    out=dict(n_chars=len(js), lowest_zero_ord_suspects=lowest,
             n_chars_with_zero_below_4=sum(1 for f in first if f and f[0]<4.0),
             count_minima=sum(len(f) for f in first),
             Re_s_of_pole=0.0, strip_alpha=[0.04,0.10])
    print(json.dumps(out,indent=1))
    json.dump(out,open(os.path.join(ROOT,'rig','s2','zeros_probe.json'),'w'),indent=1)
