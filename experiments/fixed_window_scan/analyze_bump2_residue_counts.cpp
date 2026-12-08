// Split the ab <= N Möbius discrepancy by the number of actual sample points.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int base = 30030;
constexpr int units = 5760;
constexpr int series_cutoff = 200000;
constexpr double lower = 0.001, upper = 0.01;
using Wide = std::int64_t;

struct Arithmetic {
    std::vector<std::int8_t> mobius;
    double series;
};

Arithmetic arithmetic_table(int limit) {
    std::vector<std::int8_t> mu(limit + 1, 2);
    mu[0] = 0;
    mu[1] = 1;
    std::vector<int> primes;
    const int prime_limit = std::max(series_cutoff, int(std::sqrt(limit)));
    long double series = 2;
    for (int n = 2; n <= limit; ++n) {
        if (mu[n] == 2) {
            mu[n] = -1;
            if (n <= prime_limit) primes.push_back(n);
            if (n > 2 && n <= series_cutoff) {
                const long double p = n;
                series *= 1 - 1 / ((p - 1) * (p - 1));
                if (base % n == 0) series *= (p - 1) / (p - 2);
            }
        }
        for (int p : primes) {
            const Wide multiple = Wide(n)*p;
            if (multiple > limit) break;
            if (n % p == 0) {
                mu[multiple] = 0;
                break;
            }
            mu[multiple] = -mu[n];
        }
    }
    for (int p : {2, 3, 5, 7, 11, 13}) {
        for (int n = p; n <= limit; n += p) mu[n] = 0;
    }
    return {std::move(mu), double(series*(1 - 0.5L/(series_cutoff - 1)))};
}

struct Window {
    int k;
    double step;
    std::vector<double> nodes, cumulative;

    double weight(double x) const {
        if (x <= lower || x >= upper) return 0;
        const double t = (x - lower)/(upper - lower);
        return std::exp(4 - 1/(t*(1 - t)))*(std::sqrt(k+x) + std::sqrt(k-x))/2;
    }

    Window(int shift, int panels) : k(shift), step((upper-lower)/panels),
                                   nodes(panels+1), cumulative(panels+1) {
        for (int i = 0; i <= panels; ++i) nodes[i] = weight(lower + i*step);
        for (int i = 0; i < panels; ++i) {
            cumulative[i+1] = cumulative[i] + step/6*(nodes[i] + nodes[i+1]
                          + 4*weight(lower + (i+0.5)*step));
        }
    }

    double integral_to(double x) const {
        if (x <= lower) return 0;
        if (x >= upper) return cumulative.back();
        const double location = (x-lower)/step;
        const int i = std::min(int(location), int(nodes.size())-2);
        const double t = location-i;
        const double difference = cumulative[i+1]-cumulative[i];
        return cumulative[i] + t*(step*nodes[i] + t*(3*difference
               - step*(2*nodes[i]+nodes[i+1]) + t*(step*(nodes[i]+nodes[i+1])-2*difference)));
    }
};

struct Interval { double lo, hi; };

Interval full_interval(int n, int k, int side, int ell, int r) {
    const double r_scaled = double(r)/n;
    return {std::max({lower, double(ell)/n, side == 1 ? r_scaled-k : lower}),
            std::min(upper, side == -1 ? k-r_scaled : upper)};
}

double boundary(double x, int k, int side, double product) {
    if (product >= x*(k+side*x)) return x;
    return 2*product/(k + std::sqrt(k*k+4*side*product));
}

using Lists = std::vector<std::vector<int>>;

Lists divisor_lists(int lo, int hi, int cutoff, const std::vector<double>& weights) {
    Lists lists(hi-lo+1);
    for (int cofactor = 1; cofactor <= hi/(cutoff+1); ++cofactor) {
        if (std::gcd(cofactor, base) != 1) continue;
        const int first = std::max(cutoff+1, (lo+cofactor-1)/cofactor);
        for (int d = first; d <= hi/cofactor; ++d) {
            if (weights[d] != 0) lists[d*cofactor-lo].push_back(d);
        }
    }
    return lists;
}

struct Bucket {
    Wide pairs = 0;
    long double actual = 0, density = 0;
};

struct Occupied {
    Bucket total;
    std::array<Bucket, 2> by_mobius{};
};

Occupied occupied(int n, int k, int side, int cutoff, const std::vector<double>& weights,
                  const Window& window, const Lists& left_divisors, bool parity) {
    const int lo = n/1000+1, hi = (n-1)/100, center = k*n;
    const int first = center + (side == 1 ? lo : -hi);
    const int last = center + (side == 1 ? hi : -lo);
    const auto right_divisors = divisor_lists(first, last, cutoff, weights);
    std::vector<double> window_values(hi-lo+1);
    for (int m = lo; m <= hi; ++m) window_values[m-lo] = window.weight(double(m)/n);
    Occupied result{};
    for (int m = lo; m <= hi; ++m) {
        const int other = center+side*m;
        for (int ell : left_divisors[m-lo]) {
            for (int r : right_divisors[other-first]) {
                if (Wide(m/ell)*(other/r) > n) continue;
                const Wide period = Wide(ell)*r;
                // The low-block inequality gives m < ell*r since other > n.
                // This is the only possible positive representative in the period.
                const double product_weight = weights[ell]*weights[r];
                const double actual = product_weight*period*window_values[m-lo];
                const auto bounds = full_interval(n, k, side, ell, r);
                const double top = boundary(bounds.hi, k, side, double(period)/n);
                const double density = product_weight*(window.integral_to(top)
                                                       - window.integral_to(bounds.lo));
                if (parity) {
                    const int t = side == 1 ? r - m/ell : m/ell;
                    if (t <= 0 || t >= r || t % 2 != (side == -1)) {
                        throw std::runtime_error("Occupied pair has inconsistent inverse parity");
                    }
                }
                auto& bucket = parity ? result.by_mobius[product_weight < 0] : result.total;
                ++bucket.pairs;
                bucket.actual += actual;
                bucket.density += density;
            }
        }
    }
    return result;
}

// Full continuous density before the ab cutoff, summed by gcd inversion.
std::array<long double, 8> whole_density(int n, int cutoff, const Arithmetic& arithmetic,
                                        const std::vector<double>& weights,
                                        const std::vector<Window>& windows) {
    std::array<long double, 8> result{};
    for (int d = 1; d <= n/100; ++d) {
        const int mu = arithmetic.mobius[d];
        if (mu == 0) continue;
        const int start = (cutoff/d+1)*d;
        const int left_floor = n/1000;
        double left_initial = 0;
        for (int ell = start; ell <= left_floor; ell += d) left_initial += weights[ell];
        double right_initial = 0;
        int next_right_initial = start;
        for (const auto& window : windows) {
            const int center = window.k*n;
            for (int side : {-1, 1}) {
                const int right_floor = side == 1 ? center+left_floor : center-left_floor-1;
                while (next_right_initial <= right_floor) {
                    right_initial += weights[next_right_initial];
                    next_right_initial += d;
                }
                double left = left_initial, right = right_initial, prefix = 0;
                double value = 0;
                int next_l = (left_floor/d+1)*d;
                int next_r = (right_floor/d+(side == 1))*d;
                while (true) {
                    const int right_change = side*(next_r-center);
                    const int point = std::min(next_l, right_change);
                    if (100*Wide(point) >= n) break;
                    const double antiderivative = window.integral_to(double(point)/n);
                    value += left*right*(antiderivative-prefix);
                    prefix = antiderivative;
                    if (next_l == point) {
                        left += weights[next_l];
                        next_l += d;
                    }
                    if (right_change == point) {
                        right += side*weights[next_r];
                        next_r += side*d;
                    }
                }
                value += left*right*(window.cumulative.back()-prefix);
                result[2*(window.k-2)+(side == -1)] += mu*value;
            }
        }
    }
    return result;
}

// The continuous ab>N complement has ell*r < N*0.01*(k+side*0.01).
long double large_density(int n, int k, int side, int cutoff,
                          const std::vector<double>& weights, const Window& window) {
    const Wide bound = (Wide(n)*(100*k+side)-1)/10000;
    long double result = 0;
    for (int ell = cutoff+1; ell <= bound/(cutoff+1); ++ell) {
        if (weights[ell] == 0) continue;
        for (int r = cutoff+1; r <= bound/ell; ++r) {
            if (weights[r] == 0 || std::gcd(ell, r) != 1) continue;
            const auto interval = full_interval(n, k, side, ell, r);
            const double top = boundary(interval.hi, k, side, double(Wide(ell)*r)/n);
            result += weights[ell]*weights[r]*(window.integral_to(interval.hi)
                       - window.integral_to(std::max(interval.lo, top)));
        }
    }
    return result;
}

void run(int j, int panels, const Arithmetic& arithmetic, bool parity) {
    const int n = base*(1<<j);
    const int cutoff = int(std::pow(n, 0.4));
    const auto fifth = [](Wide r) { return r*r*r*r*r; };
    if (fifth(cutoff) > Wide(n)*n || fifth(cutoff+1) <= Wide(n)*n) {
        throw std::runtime_error("Incorrect divisor cutoff");
    }
    const int lo = n/1000+1, hi = (n-1)/100;
    std::vector<double> weights(5*n+hi+1);
    for (int d = cutoff+1; d < int(weights.size()); ++d) {
        const int mu = arithmetic.mobius[d];
        if (mu) weights[d] = mu*std::log(double(d)/cutoff)/d;
    }
    std::vector<Window> windows;
    for (int k = 2; k <= 5; ++k) windows.emplace_back(k, panels);
    const auto all = parity ? std::array<long double, 8>{}
                            : whole_density(n, cutoff, arithmetic, weights, windows);
    const auto left = divisor_lists(lo, hi, cutoff, weights);
    for (const auto& window : windows) {
        const int k = window.k;
        for (int side : {1, -1}) {
            const auto branch = occupied(n, k, side, cutoff, weights, window, left, parity);
            if (parity) {
                for (int negative : {0, 1}) {
                    const auto& bucket = branch.by_mobius[negative];
                    const auto actual = side*bucket.actual/(n*arithmetic.series);
                    const auto density = side*bucket.density*units/(base*arithmetic.series);
                    std::cout << j << ',' << n << ',' << cutoff << ',' << k << ',' << (side == -1)
                              << ',' << (negative ? -1 : 1) << ',' << bucket.pairs << ','
                              << actual << ',' << density << ',' << actual-density << '\n';
                }
                continue;
            }
            std::array<Bucket, 6> buckets{};
            buckets[1] = branch.total;
            const auto total = all[2*(k-2)+(side == -1)]
                               - large_density(n, k, side, cutoff, weights, window);
            buckets[0].density = total;
            for (int i = 1; i <= 5; ++i) buckets[0].density -= buckets[i].density;
            for (int i = 0; i <= 5; ++i) {
                const auto& bucket = buckets[i];
                const auto actual = bucket.actual/(n*arithmetic.series);
                const auto density = bucket.density*units/(base*arithmetic.series);
                std::cout << j << ',' << n << ',' << cutoff << ',' << k << ',' << side << ',' << i << ',';
                if (i != 0) std::cout << bucket.pairs;
                std::cout << ',' << actual << ',' << density << ',' << actual-density << '\n';
            }
        }
    }
    std::cout.flush();
    std::cerr << "Completed j=" << j << '\n';
}
} // namespace

int main(int argc, char** argv) {
    const bool parity = argc > 1 && std::string(argv[1]) == "--parity";
    const int start = parity ? 2 : 1;
    const int parameters = argc-start;
    if (parameters != 0 && parameters != 3) {
        std::cerr << "Usage: analyze_bump2_residue_counts [--parity] [FIRST_J LAST_J PANELS]\n";
        return 2;
    }
    const int first = parameters ? std::stoi(argv[start]) : 0;
    const int last = parameters ? std::stoi(argv[start+1]) : 12;
    const int panels = parameters ? std::stoi(argv[start+2]) : 8192;
    if (first < 0 || last > 12 || last < first || panels < 2) return 2;
    const int n = base*(1<<last);
    const auto arithmetic = arithmetic_table(std::max(series_cutoff, 5*n+(n-1)/100));
    if (parity) {
        std::cout << "j,N,R,k,t_parity,mobius_product,occupied_pairs,signed_actual,"
                     "signed_density,signed_discrepancy\n";
    } else {
        std::cout << "j,N,R,k,side,points,occupied_pairs,actual,density,discrepancy\n";
    }
    std::cout << std::scientific << std::setprecision(12);
    for (int j = first; j <= last; ++j) run(j, panels, arithmetic, parity);
}
