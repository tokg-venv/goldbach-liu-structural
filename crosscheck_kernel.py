
import time, json
import ll_kernel as K
out={}
for a, T, dt in [(0.10, 20.0, 0.05), (0.06, 20.0, 0.03)]:
    t0=time.time()
    r = K.kernel_matrix(194, alpha=a, T=T, dt=dt)
    out[str(a)] = {k: r[k] for k in ("npts","norm","normP","normD","normK")}
    print(f"alpha={a} T={T} dt={dt} npts={r['npts']} ||T||={r['norm']:.4f} ||P||={r['normP']:.3f} ||D||={r['normD']:.3f} ||K||={r['normK']:.3f} [{time.time()-t0:.1f}s]", flush=True)
json.dump(out, open("crosscheck_kernel.json","w"), indent=1)
