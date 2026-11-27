
import sys, time, numpy as np, math
sys.path.insert(0,'.')
from lib_rig import *
t0=time.time()
z = np.load('rig2/data/pair_bg250.npz')
N=int(z['N']); nodes=z['nodes_bn']; c=z['c']; un=z['un']; d=z['d']
al = IV.mpf(1)/IV.log(IV.mpf(N)); dl = IV.mpf(1)/IV.mpf(8) - al
# 先做 h7 矩阵交叉检查
exec(open('h7/lib2.py').read())
#Mb,_=build_Mb(nodes,N,float(al.a),float(dl.b)+float(al.a))
cint=c[1:-1]; dint=d[1:-1]
#nf2=float(cint@band_mv(Mb,cint)); print('h7 Mb: c^T Mb c =', nf2)
#Mg,_=build_Mg(un,N,float(al.a),float(dl.b)+float(al.a))
#ng2=float(dint@band_mv(Mg,dint)); print('h7 Mg: d^T Mg d =', ng2)
print('timing h7 mats %.1fs'%(time.time()-t0))
nfi, wf, npc, itf = norm_f_interval(nodes, c, N, al, dl, rel_tol=1e-7)
nmid=(float(nfi.a)+float(nfi.b))/2
print('||v_f||^2 =', nfi, 'width_rel', float(nfi.b-nfi.a)/nmid, 'pieces',npc,'it',itf,'%.1fs'%(time.time()-t0))
ngi, ngrel = norm_g_interval(un, d, N, al, dl, rel_tol=1e-8)
print('||v_g||^2 =', ngi, 'rel_err', ngrel, '%.1fs'%(time.time()-t0))
np.savez('rig2/data/part2.npz', nf_a=float(nfi.a), nf_b=float(nfi.b), ng_a=float(ngi.a), ng_b=float(ngi.b))