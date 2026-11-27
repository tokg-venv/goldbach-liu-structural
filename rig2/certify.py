
"""rig2/certify.py -- 对 h7 的显式 (f,g) 对做认证数值:
   delta_N 严格区间, ||T_N v_g,v_f|| 的严格区间 (经 h5/h6 恒等式 RHS), 范数严格区间,
   输出 Q = <T v_g,v_f>/(||v_f|| ||v_g||) 的严格区间并与 delta_N 比较.
用法: ./.venv/bin/python rig2/certify.py rig2/data/pair_bg250.npz
"""
import sys, time, json, math, numpy as np
sys.path.insert(0,'.'); sys.path.insert(0,'rig2')
from lib_rig import *
import lib_rig as LR

t00 = time.time()
pairfile = sys.argv[1] if len(sys.argv)>1 else 'rig2/data/pair_bg250.npz'
z = np.load(pairfile)
N=int(z['N']); bg=float(z['bg']); Kmax=int(z['Kmax'])
nodes=z['nodes_bn']; c=z['c']; un=z['un']; d=z['d']
Rmax=int(round(float(nodes[-1])))
print('== certify: %s =='%pairfile)
print('N=%d bg=%.4f Kmax=%d  nb=%d ng=%d  Rmax=%d'%(N,bg,Kmax,len(nodes),len(un),Rmax))

out = dict(N=N, bg=bg, Kmax=Kmax, nb=len(nodes), ng=len(un), Rmax=Rmax, pairfile=pairfile)

# ---------- (1) delta_N ----------
C2 = c2_interval(1000000)
delta_iv, S_iv = delta_N_interval(N, C2)
print('\n[1] C_2 =', C2, ' width=%.2e'%float(C2.b-C2.a))
print('    S(N) =', S_iv, ' width=%.2e'%float(S_iv.b-S_iv.a))
print('    delta_N =', delta_iv, ' width=%.2e'%float(delta_iv.b-delta_iv.a))
out.update(C2=[float(C2.a),float(C2.b)], S=[float(S_iv.a),float(S_iv.b)],
           delta=[float(delta_iv.a),float(delta_iv.b)], delta_width=float(delta_iv.b-delta_iv.a))

# ---------- (2) 范数 ----------
al = IV.mpf(1)/IV.log(IV.mpf(N)); dl = IV.mpf(1)/IV.mpf(8) - al
print('\n[2] alpha = 1/log N =', al, '\n    Delta = 1/8-alpha =', dl)
nf2, nf_werr, npieces, nit = norm_f_interval(nodes, c, N, al, dl, rel_tol=1e-7)
ng2, ng_rel = norm_g_interval(un, d, N, al, dl, rel_tol=1e-9)
nf_iv = IV.sqrt(nf2); ng_iv = IV.sqrt(ng2)
print('    ||v_f||^2 = [%.12f, %.12f]  (width %.2e)'%(float(nf2.a),float(nf2.b),float(nf2.b-nf2.a)))
print('    ||v_g||^2 = [%.12f, %.12f]  (width %.2e)'%(float(ng2.a),float(ng2.b),float(ng2.b-ng2.a)))
print('    ||v_f||   = [%.12f, %.12f]'%(float(nf_iv.a),float(nf_iv.b)))
print('    ||v_g||   = [%.12f, %.12f]'%(float(ng_iv.a),float(ng_iv.b)))
out.update(nf2=[float(nf2.a),float(nf2.b)], ng2=[float(ng2.a),float(ng2.b)],
           nf=[float(nf_iv.a),float(nf_iv.b)], ng=[float(ng_iv.a),float(ng_iv.b)],
           nf_pieces=int(npieces), nf_iters=int(nit), ng_relerr=float(ng_rel))

# ---------- (3) 算术 Lambda 和 ----------
Lam = sieve_spf(int(bg*N)+10)
ar_iv, nterms, mcount = arith_interval(nodes, c, un, d, N, Rmax, bg, Lam)
print('\n[3] 算术 Lambda 和 = [%.16f, %.16f]  width=%.2e  (#terms=%d, #m=%d)'%(
    float(ar_iv.a),float(ar_iv.b),float(ar_iv.b-ar_iv.a),nterms,mcount))
out.update(arith=[float(ar_iv.a),float(ar_iv.b)], arith_nterms=int(nterms), arith_nm=int(mcount))

# ---------- (4) 模型项 ----------
ks, Jks, Eks, Rks = model_term_arrays(nodes, c, un, d, Kmax, N)
sumRJ = float(np.sum(Rks*Jks))
err_sumRJ = float(np.sum(Eks))
print('\n[4] 模型项: sum_k R(k)J(k) = %.16e  (误差界 %.2e, maxR=%.4f)'%(sumRJ, err_sumRJ, Rks.max()))
print('    sum |R(k)J(k)| = %.6e   sum |J(k)| = %.6e'%(float(np.sum(np.abs(Rks*Jks))), float(np.sum(np.abs(Jks)))))
mod_iv = -(S_iv*IV.mpf([sumRJ-err_sumRJ, sumRJ+err_sumRJ]))
print('    Theta_K = -S(N)sum R(k)J(k) = [%.16f, %.16f]  width=%.2e'%(
    float(mod_iv.a),float(mod_iv.b),float(mod_iv.b-mod_iv.a)))
out.update(sumRJ=sumRJ, err_sumRJ=err_sumRJ, model=[float(mod_iv.a),float(mod_iv.b)],
           sum_abs_RJ=float(np.sum(np.abs(Rks*Jks))), sum_abs_J=float(np.sum(np.abs(Jks))))

# ---------- (5) RHS 与 Q ----------
rhs = ar_iv + mod_iv
print('\n[5] <T_N v_g,v_f> = RHS = [%.16f, %.16f]  width=%.2e'%(float(rhs.a),float(rhs.b),float(rhs.b-rhs.a)))
# Q = RHS/(nf*ng), RHS>0
Qlo_iv = rhs.a/(nf_iv.b*ng_iv.b)
Qhi_iv = rhs.b/(nf_iv.a*ng_iv.a)
Q_low = float(Qlo_iv.a) - 1e-12     # 端点转 double 的 1ulp 保险
Q_high = float(Qhi_iv.b) + 1e-12
print('    Q = |<T v_g,v_f>|/(||v_f|| ||v_g||) = [%.12f, %.12f]  width=%.2e'%(
    Q_low, Q_high, Q_high-Q_low))
out.update(rhs=[float(rhs.a),float(rhs.b)], Q=[Q_low,Q_high])

# ---------- (6) 判据 ----------
delta_hi = float(delta_iv.b) + 1e-12
print('\n[6] 判据: Q_lo = %.12f  vs  delta_N_hi = %.12f'%(Q_low, delta_hi))
margin = Q_low - delta_hi
margin_rel = margin/delta_hi
print('    余量 = Q_lo - delta_hi = %.6e  (相对 %.4f%%)'%(margin, 100*margin_rel))
err_abs = Q_high - Q_low
print('    Q 区间宽 = %.2e ; 余量/区间宽 = %.1f'%(err_abs, margin/err_abs if err_abs>0 else float('inf')))
verdict = 'CERTIFIED: Q > delta_N' if margin > 0 else 'NOT CERTIFIED'
print('    判决:', verdict)
out.update(margin=margin, margin_rel=float(margin_rel), Q_width=float(err_abs),
           coverage=(float(margin/err_abs) if err_abs>0 else None), verdict=verdict)

# 与 h7 浮点值比较
if abs(bg-400.1) < 0.01:
    h7 = dict(Q=0.29215207307085567, arith=0.29558913106258256, model=-0.0034374253533212286, delta=0.2864662937)
else:
    h7 = dict(Q=0.29196258431317557, arith=0.29543463602050274, model=-0.003472053500836596, delta=0.2864662937)
print('\n[对照 h7/scan2 浮点值]')
print('    Q        h7=%.12f  本区间中值=%.12f  diff=%.2e'%(h7['Q'], (Q_low+Q_high)/2, (Q_low+Q_high)/2-h7['Q']))
print('    arith    h7=%.12f  本区间=%.12f..%.12f'%(h7['arith'], float(ar_iv.a),float(ar_iv.b)))
print('    model    h7=%.12f  本区间=%.12f..%.12f'%(h7['model'], float(mod_iv.a),float(mod_iv.b)))
print('    delta_N  h7=%.10f  本区间=[%.12f,%.12f]'%(h7['delta'], float(delta_iv.a),float(delta_iv.b)))
out['h7_compare']=dict(Q_h7=h7['Q'], Q_diff=(Q_low+Q_high)/2-h7['Q'],
                       arith_h7=h7['arith'], model_h7=h7['model'], delta_h7=h7['delta'])
out['secs']=round(time.time()-t00,1)
fn = 'rig2/data/certify_result_bg%d.json'%int(round(bg))
json.dump(out, open(fn,'w'), indent=1)
print('\n总耗时 %.1fs; 结果写入 %s'%(time.time()-t00, fn))