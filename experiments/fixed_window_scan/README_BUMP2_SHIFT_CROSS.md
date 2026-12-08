# Shift cross terms on the bump-2 moving band

Use $N=30030\cdot 2^j$ and $K=\lfloor N^{1/5}\rfloor$ with no fitted parameters. The primary calculation uses the arithmetic increments $a_h=\sqrt h\,D_{N,h}$ for $h\ge9$. The CSV also records the decomposition using the original increments $F_h-F_{h-1}$, which retain the individual root weights and subtract the continuous model. Both versions use the same $K^{-1}\sum_{K\le k<2K}k^{-2}$ prefix contraction. The complete continuous band $[K,2K]$ is certified using the original cumulative source.

## Certified results

The diagonal and cross columns below refer to the pure arithmetic increments. Endpoints are rounded outwards. $M_N$ includes the original source and the first eight shifts. $q_{\rm band}$ is the fixed-output optimum on the whole continuous band.

| $j$ | $K$ | Arithmetic diagonal | Arithmetic cross | $M_N$ | $q_{\rm band}$ |
|---:|---:|---:|---:|---:|---:|
| 12 | 41 | $[5.280,5.282]\times10^{-10}$ | $[-4.470,-4.468]\times10^{-10}$ | $[9.243,9.257]\times10^{-11}$ | $[5.079,5.143]\times10^{-5}$ |
| 13 | 47 | $[3.157,3.158]\times10^{-10}$ | $[9.460,9.468]\times10^{-10}$ | $[1.172,1.174]\times10^{-9}$ | $[1.648,1.661]\times10^{-4}$ |
| 15 | 62 | $[1.009,1.011]\times10^{-10}$ | $[-9.314,-9.307]\times10^{-11}$ | $[6.099,6.144]\times10^{-12}$ | $[1.149,1.191]\times10^{-5}$ |
| 16 | 72 | $[6.787,6.790]\times10^{-11}$ | $[-3.352,-3.340]\times10^{-11}$ | $[3.388,3.400]\times10^{-11}$ | $[2.418,2.459]\times10^{-5}$ |
| 17 | 82 | $[2.437,2.439]\times10^{-11}$ | $[-2.098,-2.093]\times10^{-11}$ | $[3.526,3.562]\times10^{-12}$ | $[8.872,9.206]\times10^{-6}$ |
| 18 | 95 | $[1.543,1.545]\times10^{-11}$ | $[-8.898,-8.837]\times10^{-12}$ | $[6.858,6.920]\times10^{-12}$ | $[1.128,1.165]\times10^{-5}$ |
| 19 | 109 | $[1.055,1.057]\times10^{-11}$ | $[-8.307,-8.273]\times10^{-12}$ | $[2.132,2.163]\times10^{-12}$ | $[6.862,7.156]\times10^{-6}$ |

At $j=13$, the cross term gains about $1.39\times10^{-9}$ and turns positive, while the diagonal loses about $2.12\times10^{-10}$. At $j=16$, the cross term stays negative but gains about $5.96\times10^{-11}$ because cancellation weakens. The diagonal loses about $3.31\times10^{-11}$. The original source with the model subtracted gives the same attribution for both rebounds. The cross term is negative at all three later moduli. At $j=19$ it cancels about $79\%$ of the arithmetic diagonal.

[Summary intervals](data/bump2_shift_cross.csv) and [certified per-shift increments](data/bump2_shift_cross_increments.csv)

The [lag-band breakdown](README_BUMP2_LAG_BANDS.md) separates pairs with two indices at least $\lceil K/2\rceil$ from pairs touching a smaller index.

## Integer enumeration and certified quadrature

The segmented odd sieve records proper prime-power pairs individually with the two prime bases. Ordinary prime pairs are collected in 4096 cells of the affine bump coordinate $t$. In each cell the sieve records the count and the first two integer moments of $m$ about the first integer in that cell. All moments fit in signed 64-bit integers for $j\le19$. At the largest modulus each cell contains fewer than 35000 consecutive integers, which also bounds the worst possible second moment by $35000^3$.

For each cell, transform the moments to the exact displacement from its midpoint in $t$. Apply Taylor's formula through order two to $b(t)\log(Nx)\log(N(k\pm x))$ times either $\sqrt k$ or $\sqrt{k\pm x}$, where $x=0.001+0.009t$ and $b$ is the bump. Arb encloses all midpoint derivatives and the proper-power weights. A common bound on the third absolute derivative for both weights is

$$
100000\log N\log(N(2K+1))\sqrt{k+0.01}.
$$

For verification, $y=1/(t(1-t))$ gives $|b'''|\le e^{4-y}(y^6+6y^5+12y^4+12y^3)\le32768$, with $|b'|\le16$ and $|b''|\le416$. The normalized derivatives of $\log(Nx)$ through order three are bounded by $(1,1,9,146)$ after dividing by $\log N$. For the other logarithm and the radical, use bounds $(1,1,1,1)$ after dividing by their maxima in the displayed bound. Leibniz's rule gives the stated constant. The per-pair error is this bound times $1/(48\cdot4096^3)$. The singular series is factored out before subtracting branches, so its interval uncertainty applies to their difference. A 2048-panel midpoint enclosure handles the net model mass in each complete shift.

For the complete Hardy band, group the fine cells into the 256 strip cells of the [whole-band certificate](README_BUMP2_MOVING_BAND.md), including proper powers in their respective cells. The off-gap integral uses the same model-cell and prefix enclosures as the earlier certificate. Independent sieves agree on all integer moments and proper powers at $j=0,2$, and on 18 selected cells at $j=19$ including the first, middle and last cells of both branches at three shifts. The new full-band and mean-square brackets overlap the archived results at $j=12,13,15,16$. At $j=19$, doubling the strip cells gives the narrower overlapping bracket $[6.877,7.070]\times10^{-6}$.

## Reproduction

Use a C++17 compiler with OpenMP, plus Python with NumPy and python-flint.

```sh
scan_dir=experiments/fixed_window_scan
moments_dir=$(mktemp -d)
g++ -std=c++17 -O3 -fopenmp "$scan_dir/bump2_pair_moments.cpp" -o "$moments_dir/scan"
for j in 12 13 15 16 17 18 19; do
  OMP_NUM_THREADS=4 "$moments_dir/scan" "$j" > "$moments_dir/pairs-$j.txt"
done
OPENBLAS_NUM_THREADS=1 python3 "$scan_dir/certify_bump2_shift_cross.py" --moments-dir "$moments_dir"
```

The [analytic bounds](../../docs/S-MOVING-BAND-CROSS.md) include an unconditional $O(1)$ for the diagonal, a shift-correlation criterion for decay of the cross term, and a GRH estimate showing that every cross term touching sufficiently early shifts can be discarded in aggregate. The full mean-square decay remains open.
