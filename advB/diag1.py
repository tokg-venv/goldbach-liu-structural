import numpy as np, math, sys
sys.path.insert(0,'h7')
exec(open('h7/lib2.py').read())
z=np.load('rig2/data/pair_bg400.npz')
un=z['un']; dfull=z['d']; N=int(z['N'])
al=1.0/math.log(N); be=0.125; D=be-al
d=dfull[1:-1]
print('len un',len(un),'len d',len(d),'nd',len(un)-2)
p=2*al; q=2*D
u=un; h=np.diff(u); dd=np.diff(dfull)
def Wv(U):
    t=N*U; lt=np.log(t)
    return np.exp(p*lt)*(U**3)/(1.0+np.exp(-q*lt))

# --- vectorized: same formula as h7 build_Mg
xg=np.polynomial.legendre.leggauss(8)
xgl,wgl=xg; tt=(xgl+1)/2; wt=wgl/2
I=np.zeros(len(h))
for k in range(8):
    I+=wt[k]*Wv(u[:-1]+h*tt[k])*h
s=I/(2*math.pi*h*h)
h7style=np.sum(s*dd*dd)
print('vectorized h7-style:',h7style)
# check: sum I*d? 
Mg,_=build_Mg(un,N,al,be)
print('direct build_Mg:',float(d@band_mv(Mg,d)))
print('ab0 sum',Mg[0].sum(),'ab1 sum',Mg[1].sum())
# compare per element: reproduce build_Mg element values quickly for first 5 and last 5
for e in [0,1,2,len(h)-2,len(h)-1]:
    hh=h[e]; m=u[e]+hh*tt
    kap=W_fun(m,N,al,be)
    se=np.sum(hh*wgl/2.0*kap)/(2*math.pi*hh*hh)
    print(e,'s_vec',s[e],'s_formula',se,'ratio',s[e]/se)
