"""h2/b/build_split.py -- rebuild T_N and save its exact split into P / (-D) / (-K) parts.

Usage: ./.venv/bin/python h2/b/build_split.py N [T] [dt]
Writes h2/b/data/split_N{N}_T{T}_dt{dt}.npz with M (full T) and MP, MD, MK such that
    M = MP + MD + MK,   MP = sym(dt*P/den), MD = -sym(dt*D/den), MK = -sym(dt*K/den)
where den = (1+s) (x) conj(1+s).  Paper convention: alpha=1/logN, beta=1/8, pipeline A, gmode fft/direct.
"""
import sys, os, math, time, json
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, os.path.join(ROOT, 's', 'b'))
import sb_core as S

OUT = os.path.join(ROOT, 'h2', 'b', 'data')
os.makedirs(OUT, exist_ok=True)

N = int(sys.argv[1])
T = float(sys.argv[2]) if len(sys.argv) > 2 else 10.0
dt = float(sys.argv[3]) if len(sys.argv) > 3 else 0.1
m = N // 2
def isprime(m):
    if m < 2: return False
    i = 2
    while i * i <= m:
        if m % i == 0: return False
        i += 1
    return True
gmode = 'fft' if (N % 4 == 2 and isprime(m)) else 'direct'

t0 = time.time()
d = S.build_M(N, alpha=None, T=T, dt=dt, gmode=gmode, pipeline='A', verbose=True)
s = d['s']; dtt = d['dt']
den = (1.0 + s)[:, None] * np.conj(1.0 + s)[None, :]
sym = lambda X: 0.5 * (X + X.conj().T)
MP = sym(dtt * d['parts']['P'] / den)
MD = -sym(dtt * d['parts']['D'] / den)
MK = -sym(dtt * d['parts']['K'] / den)
M = MP + MD + MK
err = float(np.abs(M - d['M']).max())
print(f"[{N}] split check max|MP+MD+MK - M| = {err:.3e}", flush=True)
ev = np.linalg.eigvalsh(M)
print(f"[{N}] ||T|| = {np.abs(ev).max():.10f}  (saved build_M normT = {np.abs(np.linalg.eigvalsh(d['M'])).max():.10f})", flush=True)
print(f"[{N}] ||MP||={np.abs(np.linalg.eigvalsh(MP)).max():.6f} ||MD||={np.abs(np.linalg.eigvalsh(MD)).max():.6f} ||MK||={np.abs(np.linalg.eigvalsh(MK)).max():.6f}", flush=True)
tag = f"split_N{N}_T{T:g}_dt{dt:g}"
np.savez_compressed(os.path.join(OUT, tag + '.npz'),
                    M=d['M'], MP=MP, MD=MD, MK=MK, s=s, ts=d['ts'], dt=dtt,
                    alpha=d['alpha'], beta=d['beta'], N=N, SN=d['SN'])
json.dump(dict(N=N, T=T, dt=dt, alpha=d['alpha'], beta=d['beta'], SN=d['SN'],
               split_err=err, normT=float(np.abs(ev).max()),
               normMP=float(np.abs(np.linalg.eigvalsh(MP)).max()),
               normMD=float(np.abs(np.linalg.eigvalsh(MD)).max()),
               normMK=float(np.abs(np.linalg.eigvalsh(MK)).max()),
               secs=time.time() - t0),
          open(os.path.join(OUT, tag + '.json'), 'w'))
print(f"[{N}] DONE {tag} {time.time()-t0:.0f}s", flush=True)
