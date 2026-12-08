#pragma once

#include <cmath>

namespace bump2 {
inline constexpr int base = 30030;
inline constexpr int series_cutoff = 200000;
inline constexpr double lower = 0.001, upper = 0.01;

inline double window_weight(int k, double x) {
    if (x <= lower || x >= upper) return 0;
    const double t = (x-lower)/(upper-lower);
    return std::exp(4 - 1/(t*(1 - t)))*(std::sqrt(k+x) + std::sqrt(k-x))/2;
}

inline void include_series_prime(long double& series, int prime) {
    if (prime <= 2 || prime > series_cutoff) return;
    const long double p = prime;
    series *= 1 - 1 / ((p - 1) * (p - 1));
    if (base % prime == 0) series *= (p - 1) / (p - 2);
}

inline double series_midpoint(long double product) {
    return double(product*(1 - 0.5L/(series_cutoff - 1)));
}
} // namespace bump2
