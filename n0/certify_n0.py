"""n0/certify_n0.py -- 对任意 N 的显式 (f,g) 对做区间认证 (rig2 方法, 通用 N).
用法: ./.venv/bin/python n0/certify_n0.py n0/pair_N_bg.npz
输出: n0/certify_<N>_<bg>.json
"""
import sys, time, json, math, numpy as np, os
sys.path.insert(0,'.'); sys.path.insert(0,'rig2')
from lib_rig import *
import lib_rig as LR

t00 = time.time()
pairfile = sys.argv[1]
z = np.load(pairfile)
N=int(z['N']); bg=float(z['bg']); Kmax=int(z['Kmax'])
nodes=z['nodes_bn']; c=z['c']; un=z['un']; d=z['d']
Qfloat = float(z['Q']) if 'Q' in z else None
Rmax=int(round(float(nodes[-1])))
print('== certify n0: %s =='%pairfile)
print('N=%d bg=%.4f Kmax=%d  nb=%d ng=%d  Rmax=%d'%(N,bg,Kmax,len(nodes),len(un),Rmax), flush=True)

out = dict(N=N, bg=bg, Kmax=Kmax, nb=len(nodes), ng=len(un), Rmax=Rmax, pairfile=pairfile, Q_float=Qfloat)

# ---------- (1) delta_N 严格区间 ----------
t0=time.time()
C2 = c2_interval(1000000)
delta_iv, S_iv = delta_N_interval(N, C2)
print('\n[1] C_2 = [%.15f, %.15f] width=%.2e'%(float(C2.a),float(C2.b),float(C2.b-C2.a)), flush=True)
print('    S(N) = [%.15f, %.15f] width=%.2e'%(float(S_iv.a),float(S_iv.b),float(S_iv.b-S_iv.a)), flush=True)
print('    delta_N = [%.15f, %.15f] width=%.2e  (%.1fs)'%(float(delta_iv.a),float(delta_iv.b),float(delta_iv.b-delta_iv.a),time.time()-t0), flush=True)
out.update(C2=[float(C2.a),float(C2.b)], S=[float(S_iv.a),float(S_iv.b)],
           delta=[float(delta_iv.a),float(delta_iv.b)], delta_width=float(delta_iv.b-delta_iv.a))

# ---------- (2) 范数 ----------
t0=time.time()
al = IV.mpf(1)/IV.log(IV.mpf(N)); dl = IV.mpf(1)/IV.mpf(8) - al
nf2, nf_werr, npieces, nit = norm_f_interval(nodes, c, N, al, dl, rel_tol=1e-7)
print('\n[2] ||v_f||^2 = [%.12f, %.12f]  (width %.2e, pieces=%d, iters=%d, %.1fs)'%(
    float(nf2.a),float(nf2.b),float(nf2.b-nf2.a),npieces,nit,time.time()-t0), flush=True)
t0=time.time()
ng2, ng_rel = norm_g_interval(un, d, N, al, dl, rel_tol=1e-9)
nf_iv = IV.sqrt(nf2); ng_iv = IV.sqrt(ng2)
print('    ||v_g||^2 = [%.12f, %.12f]  (width %.2e, %.1fs)'%(float(ng2.a),float(ng2.b),float(ng2.b-ng2.a),time.time()-t0), flush=True)
print('    ||v_f||   = [%.12f, %.12f]'%(float(nf_iv.a),float(nf_iv.b)), flush=True)
print('    ||v_g||   = [%.12f, %.12f]'%(float(ng_iv.a),float(ng_iv.b)), flush=True)
out.update(nf2=[float(nf2.a),float(nf2.b)], ng2=[float(ng2.a),float(ng2.b)],
           nf=[float(nf_iv.a),float(nf_iv.b)], ng=[float(ng_iv.a),float(ng_iv.b)],
           nf_pieces=int(npieces), nf_iters=int(nit), ng_relerr=float(ng_rel))

# ---------- (3) 算术 Lambda 和 ----------
t0=time.time()
Lam = sieve_spf(int(bg*N)+10)
ar_iv, nterms, mcount = arith_interval(nodes, c, un, d, N, Rmax, bg, Lam)
print('\n[3] 算术 Lambda 和 = [%.16f, %.16f]  width=%.2e  (#terms=%d, #m=%d, %.1fs)'%(
    float(ar_iv.a),float(ar_iv.b),float(ar_iv.b-ar_iv.a),nterms,mcount,time.time()-t0), flush=True)
out.update(arith=[float(ar_iv.a),float(ar_iv.b)], arith_nterms=int(nterms), arith_nm=int(mcount))

# ---------- (4) 模型项 ----------
t0=time.time()
ks, Jks, Eks, Rks = model_term_arrays(nodes, c, un, d, Kmax, N)
sumRJ = float(np.sum(Rks*Jks))
err_sumRJ = float(np.sum(Eks))
print('\n[4] sum_k R(k)J(k) = %.16e  (误差界 %.2e, maxR=%.4f, %.1fs)'%(sumRJ, err_sumRJ, Rks.max(), time.time()-t0), flush=True)
mod_iv = -(S_iv*IV.mpf([sumRJ-err_sumRJ, sumRJ+err_sumRJ]))
print('    Theta_K = [%.16f, %.16f]  width=%.2e'%(float(mod_iv.a),float(mod_iv.b),float(mod_iv.b-mod_iv.a)), flush=True)
out.update(sumRJ=sumRJ, err_sumRJ=err_sumRJ, model=[float(mod_iv.a),float(mod_iv.b)],
           sum_abs_RJ=float(np.sum(np.abs(Rks*Jks))), sum_abs_J=float(np.sum(np.abs(Jks))))

# ---------- (5) RHS 与 Q ----------
rhs = ar_iv + mod_iv
print('\n[5] <T_N v_g,v_f> = RHS = [%.16f, %.16f]  width=%.2e'%(float(rhs.a),float(rhs.b),float(rhs.b-rhs.a)), flush=True)
if float(rhs.a) >= 0:
    Qlo_iv = rhs.a/(nf_iv.b*ng_iv.b); Qhi_iv = rhs.b/(nf_iv.a*ng_iv.a); sgn=1
else:
    Qlo_iv = (-rhs.b)/(nf_iv.b*ng_iv.b); Qhi_iv = (-rhs.a)/(nf_iv.a*ng_iv.a); sgn=-1
Q_low = float(Qlo_iv.a) - 1e-12
Q_high = float(Qhi_iv.b) + 1e-12
print('    Q = |RHS|/(||v_f|| ||v_g||) = [%.12f, %.12f]  width=%.2e'%(Q_low, Q_high, Q_high-Q_low), flush=True)
out.update(rhs=[float(rhs.a),float(rhs.b)], Q=[Q_low,Q_high])

# ---------- (6) 判据 ----------
delta_hi = float(delta_iv.b) + 1e-12
margin = Q_low - delta_hi
margin_rel = margin/delta_hi
err_abs = Q_high - Q_low
print('\n[6] Q_lo = %.12f  vs  delta_N_hi = %.12f'%(Q_low, delta_hi), flush=True)
print('    余量 = %.6e  (相对 %.4f%%)   Q 区间宽 = %.2e ; 余量/区间宽 = %.1f'%(
    margin, 100*margin_rel, err_abs, (margin/err_abs if err_abs>0 else float('inf'))), flush=True)
verdict = 'CERTIFIED: Q > delta_N' if margin > 0 else 'NOT CERTIFIED'
print('    判决:', verdict, flush=True)
if Qfloat is not None:
    print('    [对照 float 管线] npz Q_float=%.12f  本区间中值=%.12f  diff=%.2e'%(
        Qfloat,(Q_low+Q_high)/2,(Q_low+Q_high)/2-Qfloat), flush=True)
out.update(margin=float(margin), margin_rel=float(margin_rel), Q_width=float(err_abs),
           coverage=(float(margin/err_abs) if err_abs>0 else None), verdict=verdict)
out['secs']=round(time.time()-t00,1)
fn = 'n0/certify_%d_bg%s.json'%(N, ('%g'%bg).replace('.','p'))
json.dump(out, open(fn,'w'), indent=1)
print('\n总耗时 %.1fs; 结果写入 %s'%(time.time()-t00, fn), flush=True)
