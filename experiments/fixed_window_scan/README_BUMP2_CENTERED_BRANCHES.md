# Centered positive and negative branches at large shifts

Use the second bump, $N=30030\cdot2^j$, $K=\lfloor N^{1/5}\rfloor$, and the same large-shift cutoff $L=\max(9,\lceil K/2\rceil)$. Each branch is divided by $N\mathfrak S(N)$, centered by the common $\mathfrak S(hN)I_f/\mathfrak S(N)$, and multiplied by $\sqrt h$. Here $I_f$ is the bump integral in its physical coordinate. Call the resulting branch values $X_+(h)$ and $X_-(h)$.

For the diagonal use $w_h X_s(h)X_t(h)$, and for lag bands use $2w_l X_s(h)X_t(l)$ with $L\le h<l<2K$. The $+-$ and $-+$ columns already include the minus sign from expanding the difference. The order of the symbols is the order of the two shift indices. The net intervals intersect the four-term enclosure, a direct enclosure using the difference of the branches, and the earlier [lag-band certificate](README_BUMP2_LAG_BANDS.md).

## Certified values

All entries are in units of $10^{-12}$, rounded outwards.

| $j$ | Range | $++$ | $+-$ | $-+$ | $--$ | Net |
|---:|:---|---:|---:|---:|---:|---:|
| 13 | diagonal | [143.9,144.3] | [4.0,4.3] | [4.0,4.3] | [135.1,135.5] | [287.6,287.7] |
| 13 | $[0,1/8)$ | [111.0,113.4] | [9.3,11.7] | [-18.3,-16.0] | [69.5,71.9] | [176.1,176.5] |
| 13 | $[1/8,1/4)$ | [11.9,14.4] | [-177.1,-174.6] | [-3.6,-1.1] | [44.1,46.5] | [-119.9,-119.5] |
| 16 | diagonal | [29.5,29.7] | [-0.3,-0.1] | [-0.3,-0.1] | [27.3,27.5] | [56.6,56.7] |
| 16 | $[0,1/8)$ | [6.6,8.4] | [-20.0,-18.3] | [5.2,6.9] | [12.2,13.9] | [7.3,7.6] |
| 16 | $[1/8,1/4)$ | [-28.1,-26.4] | [-11.1,-9.4] | [0.6,2.3] | [-2.0,-0.4] | [-37.4,-37.1] |
| 17 | diagonal | [10.1,10.3] | [-1.5,-1.3] | [-1.5,-1.3] | [14.0,14.2] | [21.5,21.6] |
| 17 | $[0,1/8)$ | [-2.1,-0.8] | [-2.1,-0.6] | [2.4,3.9] | [-7.9,-6.4] | [-6.9,-6.7] |
| 17 | $[1/8,1/4)$ | [2.4,3.6] | [0.5,1.8] | [1.7,3.0] | [-5.6,-4.2] | [1.5,1.8] |
| 18 | diagonal | [6.6,6.7] | [-0.5,-0.3] | [-0.5,-0.3] | [7.6,7.7] | [13.4,13.5] |
| 18 | $[0,1/8)$ | [-3.0,-1.9] | [5.3,6.5] | [1.0,2.3] | [-6.4,-5.1] | [-0.7,-0.5] |
| 18 | $[1/8,1/4)$ | [-3.3,-2.2] | [-8.1,-6.9] | [-0.2,0.9] | [1.9,3.1] | [-7.5,-7.3] |
| 19 | diagonal | [4.0,4.1] | [1.0,1.1] | [1.0,1.1] | [3.7,3.9] | [9.9,10.0] |
| 19 | $[0,1/8)$ | [-4.1,-3.0] | [-0.3,0.7] | [-1.0,0.0] | [-3.8,-2.8] | [-7.2,-7.0] |
| 19 | $[1/8,1/4)$ | [-0.5,0.5] | [-1.7,-0.7] | [-0.5,0.5] | [0.4,1.4] | [-0.3,-0.1] |

The diagonal is dominated by $++$ and $--$ at every sampled exponent. The mixed diagonal terms are negative at $j=16,17,18$ and positive at $j=13,19$. In the shortest lag band at $j=18$, the positive $+-$ term nearly cancels the negative $--$ term. At $j=19$ in that band, both $++$ and $--$ are negative and supply the main cancellation against the diagonal. The negative net for $[1/8,1/4)$ at $j=13,18$ gets its largest negative contribution from $+-$, whereas at $j=16$ it comes chiefly from $++$.

[Four product intervals](data/bump2_centered_branches.csv) and [centered branch values by shift](data/bump2_centered_branch_shifts.csv)

## Reproduction

The arithmetic masses use the [certified integer moment scan](README_BUMP2_SHIFT_CROSS.md). The script uses 16384 midpoint panels for the integral of the bump over its physical width $0.009$, with error at most $416\cdot0.009/(24\cdot16384^2)$ from the second derivative in the affine coordinate. An independent rational contraction checked the 60 product intervals and all pair counts. Both branches at $j=13$, $h=47$ also agree with independent segmented prime enumeration and doubled bump quadrature. The theorem for the common singular-series mean and the remaining centered correlations is in the [derivation](../../docs/S-CENTERED-BRANCHES.md).

```sh
scan_dir=experiments/fixed_window_scan
moments_dir=$(mktemp -d)
g++ -std=c++17 -O3 -fopenmp "$scan_dir/bump2_pair_moments.cpp" -o "$moments_dir/scan"
for j in 13 16 17 18 19; do
  OMP_NUM_THREADS=4 "$moments_dir/scan" "$j" > "$moments_dir/pairs-$j.txt"
done
OPENBLAS_NUM_THREADS=1 python3 "$scan_dir/certify_bump2_centered_branches.py" --moments-dir "$moments_dir"
```
