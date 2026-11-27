
import numpy as np
M=9; rng=np.random.default_rng(1)
L=rng.normal(size=M)+1j*rng.normal(size=M); R=rng.normal(size=M)+1j*rng.normal(size=M)
direct=[]
for m in range(-(M-1),M):
    j0=max(0,-m); j1=min(M,M-m)
    direct.append(np.sum(L[j0+m:j1+m]*R[j0:j1]))
direct=np.array(direct)
nfft=2*M
variants={
 'ifft(FL*conj(FR))'        : np.fft.ifft(np.fft.fft(L,nfft)*np.conj(np.fft.fft(R,nfft))),
 'ifft(FL*conj(FFT(conjR)))': np.fft.ifft(np.fft.fft(L,nfft)*np.conj(np.fft.fft(np.conj(R),nfft))),
 'ifft(FL*FR)'              : np.fft.ifft(np.fft.fft(L,nfft)*np.fft.fft(R,nfft)),
 'ifft(conj(FL)*FR)'        : np.fft.ifft(np.conj(np.fft.fft(L,nfft))*np.fft.fft(R,nfft)),
}
for name,C in variants.items():
    got=np.array([C[m % nfft] for m in range(-(M-1),M)])
    print(name, ' err=', np.max(np.abs(got-direct)))
