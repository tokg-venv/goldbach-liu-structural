# Certified sample-distance bands for the second bump

Keep the original $K=\lfloor N^{1/5}\rfloor$, the second bump of width $D=0.009$, and the cutoff $h,l\ge\max(9,\lceil K/2\rceil)$. The centered distribution in $m/N$ is the weighted atomic branch minus the common model density $\sqrt h\,\mathfrak S(hN) f(x)/\mathfrak S(N)$. This uses the same branch center as the [earlier certificate](README_BUMP2_CENTERED_BRANCHES.md) at the level of total mass.

The five hard distance bands have endpoints $D(0,1/8,1/4,1/2,3/4,1)$. The point $m=m'$ is excluded from every band, and its signed contribution is recorded separately. For the two short shift-lag bands, the $+-$ and $-+$ terms include their expansion minus signs. The row labelled `distinct_total` covers every positive distance in the bump. Adding `repeated_only` recovers the earlier certified contraction. All values refer to the same discrete moving-band weights, including the diagonal in the shift indices.

## Results

The shortest distance band is $0<|m-m'|/N<0.001125$. Over the five tested exponents it contains **73.8%–93.2%** of the sum of absolute distance contributions from the diagonal $++$ and $--$ terms taken together. Both terms are negative in that band. In the two short shift-lag bands it contains **80.1%–92.5%** of the sum of absolute contributions across all four sign channels and all distances. In each of those ten shortest-distance rows, the equal-sign channels are negative and the mixed-sign channels are positive.

The gross cancellation concentrates at short distances, while its signed remainder can concentrate in the next distance band. For instance in the shift-lag band $[0,1/8)$ at $j=13$, the first distance band contributes about $+64.49\times10^{-12}$ net and the second about $+138.86\times10^{-12}$. At $j=19$ the same two distance bands contribute about $-1.52\times10^{-12}$ and $-3.09\times10^{-12}$.

The table records signed net intervals in units of $10^{-12}$. A shift diagonal with the equal sample removed can be negative. At these finite moduli the removed term remains substantial, despite its asymptotic decay bound.

| $j$ | Distinct samples, shift diagonal | Removed sample coincidence, shift diagonal | Distinct samples, shift lag $[0,1/8)$ | Distinct samples, shift lag $[1/8,1/4)$ |
|---:|---:|---:|---:|---:|
| 13 | [-187.710,-187.709] | [475.354,475.355] | [199.285,199.286] | [-97.930,-97.929] |
| 16 | [-20.971,-20.970] | [77.579,77.580] | [12.688,12.689] | [-34.164,-34.163] |
| 17 | [-20.475,-20.474] | [42.015,42.016] | [-3.394,-3.393] | [2.516,2.517] |
| 18 | [-9.159,-9.158] | [22.624,22.625] | [1.300,1.302] | [-7.002,-7.000] |
| 19 | [-2.284,-2.283] | [12.189,12.191] | [-5.915,-5.912] | [0.104,0.106] |

[All four channels, signed nets, and excluded terms](data/bump2_sample_distance.csv)

## Certification

The C++ scanner reuses the exact segmented sieve for primes and proper powers. The distance query is an integer prefix-range sum, using $8000|m-m'|<9Ne$ for an endpoint $eD/8$. It subtracts the atom at the identical integer before multiplying by the target atom. Rolling sums over eligible earlier shifts give the exact integer contraction of the fixed-point masses. An independent dense sieve and direct Arb pair loop agree on all hard cuts in a small-modulus run. The ordinary moment scanner still reproduces its archived output.

The fixed-point approximation uses degree-five Taylor polynomials for the bump on 8192 affine cells and integrates their polynomials for the primitive. If $b(t)=\exp(4-1/t-1/(1-t))$ and $d=\min(t,1-t)$, then on the complex disc of radius $d/2$ around $t$ the bump modulus is at most $\exp(4-2/(3d))$. Cauchy's estimate gives $\sup|b^{(6)}|/6!<6\times10^6$. The uniform Taylor error in a cell is therefore at most $6\times10^6/(2\cdot8192)^6$. The logarithms of the two prime bases are evaluated by degree-five expansions of $\log(1+u)$ on $|u|<0.002$, together with the integer exponent correction for proper powers.

Arb produces each polynomial and logarithm coefficient within $2\cdot2^{-58}$ of its supplied dyadic value. The scanner uses round-to-nearest `long double` with at least 64 significand bits and no fast-math. In the local Horner coordinate $|z|\le1$, the bump and primitive coefficient sums are bounded by $1.01$ and $0.010$. The elementary-operation rounding bound together with the Taylor remainders gives bump error below $5\times10^{-17}$ and logarithm errors below $10^{-16}$. Since $\sqrt h<15$ and both logarithms are below 30, the unscaled product error is below $10^{-11}$. After division by $N$ and rounding to units of $2^{-62}$, the atom error is bounded by $10^{-11}/N+2^{-63}$. The resulting model primitive difference error is bounded by $10^{-15}$. Output intervals propagate these errors using nonnegative atomic totals before subtracting the models.

The pure model product is an Arb polynomial integral on the same cells. Distance endpoints align with cell widths, so the shifted primitives integrate piecewise with no boundary approximation. The added model integral radius $10^{-20}$ covers the global bump Taylor remainder. To avoid excessive interval width from the common singular series, the script factors out $\prod_{p>2}(1-p^{-2})(1-p^{-3})^2$. With $r=1/p$, the residual local factor is $(1-2r)/[(1-r)^2(1-r^2)(1-r^3)^2]$. The denominator minus $1-2r$ is $3r^4-3r^6+2r^9-r^{10}$ and the logarithm of the ratio is bounded in absolute value by $100r^4$. This gives the displayed script's tail radius at the prime cutoff of one million.

## Reproduction

Use Python with NumPy and python-flint and a C++17 compiler with OpenMP. At $j=19$ the event tables require several gigabytes of memory.

```sh
scan_dir=experiments/fixed_window_scan
run_dir=$(mktemp -d)
g++ -std=c++17 -O3 -fopenmp -fno-fast-math "$scan_dir/bump2_pair_moments.cpp" -o "$run_dir/scan"
python3 "$scan_dir/certify_bump2_distances.py" "$run_dir" --prepare
for j in 13 16 17 18 19; do
  OMP_NUM_THREADS=4 "$run_dir/scan" "$j" "$run_dir/coeff-$j.txt" > "$run_dir/distances-$j.txt"
done
python3 "$scan_dir/certify_bump2_distances.py" "$run_dir"
```

The [analytic derivation](../../docs/S-SAMPLE-DISTANCE.md) matches the distance-local singular-series main term to the continuous model with power-saving error and controls shrinking distance bands unconditionally. The actual fixed-distance four-prime error is still open.
