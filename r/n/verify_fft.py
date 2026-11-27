import numpy as np, math, sys, os
ROOT = "/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想"
for d in [ROOT, os.path.join(ROOT, "r", "n")]: sys.path.insert(0, d)
import ncore as NC
from ncore_fft import g_paper_2p_fft
ss = np.array([0.12497+0.3j, 0.12497+5.1j, 0.12055-2.7j])
gd = NC.g_paper_grid(2986, ss)
gf = g_paper_2p_fft(1493, ss)
print("shapes", gd.shape, gf.shape)
print("max rel diff direct vs FFT route = %.3e" % (np.abs(gd-gf).max()/np.abs(gd).max()))
print("|gd| row0:", np.round(np.abs(gd[0,:4]),6), " |gf| row0:", np.round(np.abs(gf[0,:4]),6))
