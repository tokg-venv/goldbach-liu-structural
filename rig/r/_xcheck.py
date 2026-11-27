import sys, os, math, numpy as np
ROOT=os.getcwd(); sys.path.insert(0,os.path.join(ROOT,'certify')); sys.path.insert(0,'rig/r')
import riesz_f as RF
import profiles as PR
N,alpha,beta=194,0.06,0.125
G=RF.GFun(); P=PR.build_profiles(); Gs=P['E_exp']
for t in (20.,40.,80.,160.):
    s=np.array([alpha+1j*t, beta+1j*t])
    vals=[np.abs(RF.v_fun(G,s,N,alpha,beta,ngl=ngl)) for ngl in (400,1000,3000,10000)]
    my=[np.abs(PR.vg_of_s(Gs,s,N,alpha,beta,ngl=ngl)) for ngl in (400,1200,4000)]
    print('t=%5.1f certify(400,1000,3000,1e4) a:'%t, ['%.4e'%x[0] for x in vals])
    print('              certify b:', ['%.4e'%x[1] for x in vals])
    print('              mine(400,1200,4000) a:', ['%.4e'%x[0] for x in my],' b:',['%.4e'%x[1] for x in my])
