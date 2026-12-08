# Certified moving band for the second bump

Keep the output bump on $[0.001,0.01]$. For $N=30030\cdot 2^j$ with $0\le j\le16$, use the integer fifth root $K=\lfloor N^{1/5}\rfloor$. The arithmetic mean square is $M_N=K^{-1}\sum_{K\le k<2K}|F_k/k|^2$, with $F_k$ the normalized cumulative arithmetic-minus-model mass after shift $k$. The physical input interval is $[K,2K]$. Its complete gaps are exactly those indexed by $K\le k<2K$.

For each gap write $F_k=C_k+H_k$, where $C_k=F_{\min(k,8)}$ and $H_k$ sums shifts after eight. In the initial row $K=7$, so the $k=7$ gap carries $F_7$. All subsequent rows carry $F_8$. The three mean-square columns integrate $(C_k/k)^2$, $(H_k/k)^2$ and $2C_kH_k/k^2$ separately. The cross term retains its sign.

## Results

The table gives outward-rounded intervals. In the last column, $q_{\rm band}$ is the fixed-output optimum over the **whole** continuous interval $[K,2K]$. The CSV also encloses the gap-only optimum and its decomposition, using the physical Hardy weight.

| $j$ | $K$ | $M_N$ | $q_{\rm band}$ |
|---:|---:|---:|---:|
| 0 | 7 | $[8.628,8.631]\times10^{-7}$ | $[7.404,7.445]\times10^{-3}$ |
| 10 | 31 | $[1.906,1.920]\times10^{-9}$ | $[2.326,2.351]\times10^{-4}$ |
| 11 | 36 | $[6.617,6.699]\times10^{-10}$ | $[1.181,1.199]\times10^{-4}$ |
| 12 | 41 | $[9.101,9.399]\times10^{-11}$ | $[5.042,5.180]\times10^{-5}$ |
| 13 | 47 | $[1.166,1.181]\times10^{-9}$ | $[1.643,1.666]\times10^{-4}$ |
| 14 | 54 | $[2.430,2.632]\times10^{-11}$ | $[2.265,2.403]\times10^{-5}$ |
| 15 | 62 | $[5.598,6.645]\times10^{-12}$ | $[1.101,1.236]\times10^{-5}$ |
| 16 | 72 | $[3.266,3.522]\times10^{-11}$ | $[2.371,2.505]\times10^{-5}$ |

The rebound at $j=13$ comes from shifts after eight. Their mean square is about $1.26\times10^{-9}$, the carried part is about $1.77\times10^{-12}$, and the cross term is about $-9.07\times10^{-11}$. At $j=12$ both parts are comparable and their cross term is negative. The moving-band score rebounds again at $j=16$, with the carried mean square under $0.013\%$ of the total. Even at that point $M_N$ is less than $3.1\%$ of its value at $j=13$.

## Continuous certification

The integer sieve retains both primes and proper prime powers. Arithmetic masses are enclosed with Arb. The combined model mass through each shift uses the midpoint remainder bound from the [outer-gap scan](README_BUMP2_OUTER_GAPS.md). The gap-only integral uses the exact reciprocal-weight antiderivative and an interval enclosure for the output norm.

To cover the whole band, subdivide each branch into 256 cells in the affine bump coordinate. The arithmetic mass of each cell is accumulated exactly as a sum of enclosed weights. Enclose each positive model cell mass by four midpoint subcells. For $b(t)\sqrt{k\pm(0.001+0.009t)}$ the second derivative is bounded by $512\sqrt{k+0.01}$, using the bump derivative bounds in the outer-gap scan. If $P$ is the incoming prefix from the outer edge of a cell and $A,M$ are its positive arithmetic and model masses, then the prefix throughout the cell lies in $P+[-A,M]$. For the left branch this is forward integration from $F_{k-1}$. For the right branch it is backward integration from $F_k$. Integrating the enclosure over each cell and adding the exact gap integrals gives the whole-band bracket. The interval between the two branches has constant prefix and is integrated separately.

The fifth-root boundary cases and arithmetic prefix at $j=0,2$ were checked against integer powers and independent dense sieves. The previous outer-gap certificates reproduce at $j=0,8$. Doubling the strip cells at $j=0,6,12$ produces overlapping, narrower whole-band brackets. The [classical uniform bound](../../docs/S-MOVING-BAND.md) is $M_N\ll_f(\log N)^3$ under Dirichlet GRH, with an unconditional $O_f(K^{-2})$ bound for the carried contribution. These estimates and the finite scan leave the existence of a uniformly positive subsequence open.

[Interval results and component breakdown](data/bump2_moving_band.csv)

The [later shift-cross scan](README_BUMP2_SHIFT_CROSS.md) continues through $j=19$ and splits the post-eight contribution into its diagonal and signed cross terms.

With NumPy and python-flint installed, run

```sh
OPENBLAS_NUM_THREADS=1 python3 experiments/fixed_window_scan/certify_bump2_moving_band.py
```
