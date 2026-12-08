// Memory-bounded enumeration of both complementary-divisor blocks.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

#include "bump2_divisor_model.hpp"

namespace {
using bump2::base;
using Wide = std::int64_t;
__extension__ using UInt128 = unsigned __int128;

// Eight distinct primes coprime to 30030 already exceed the scan's maximum.
constexpr int max_factors = 7;

std::vector<int> primes_through(int limit) {
    std::vector<bool> composite(limit+1);
    std::vector<int> primes;
    for (int p = 2; p <= limit; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (Wide multiple = Wide(p)*p; multiple <= limit; multiple += p) {
            composite[multiple] = true;
        }
    }
    return primes;
}

struct Factors {
    std::array<Wide, max_factors> distinct;
    int count = 0;
};

std::vector<Factors> factor_segment(Wide lo, Wide hi, const std::vector<int>& primes,
                                    const std::array<bool, base>& units) {
    const int length = int(hi-lo+1);
    std::vector<Wide> residual(length);
    std::vector<Factors> factors(length);
    for (int i = 0; i < length; ++i) {
        const Wide value = lo+i;
        if (units[value % base]) residual[i] = value;
    }
    for (int p : primes) {
        if (p <= 13) continue;
        if (Wide(p)*p > hi) break;
        for (int i = int((p-lo%p)%p); i < length; i += p) {
            if (residual[i] == 0) continue;
            auto& row = factors[i];
            row.distinct.at(row.count++) = p;
            do residual[i] /= p; while (residual[i] % p == 0);
        }
    }
    for (int i = 0; i < length; ++i) {
        if (residual[i] <= 1) continue;
        auto& row = factors[i];
        row.distinct.at(row.count++) = residual[i];
    }
    return factors;
}

struct Term { Wide cofactor; double coefficient; };
struct Terms {
    std::array<Term, (1<<max_factors)> values;
    int count;
};

void long_divisors(Wide value, const Factors& factors, Wide cutoff, Terms& terms) {
    terms.values[0] = {1, 1};
    terms.count = 1;
    for (int i = 0; i < factors.count; ++i) {
        const int count = terms.count;
        for (int j = 0; j < count; ++j) {
            const auto [divisor, sign] = terms.values[j];
            terms.values[count+j] = {divisor*factors.distinct[i], -sign};
        }
        terms.count *= 2;
    }
    // Replace each surviving squarefree divisor by its complementary divisor
    // and its signed logarithmic weight. The two minus signs in E_R cancel.
    int kept = 0;
    for (int i = 0; i < terms.count; ++i) {
        const auto [divisor, sign] = terms.values[i];
        if (divisor > cutoff) {
            terms.values[kept++] = {value/divisor, sign*std::log(double(divisor)/cutoff)};
        }
    }
    terms.count = kept;
}

struct Block {
    Wide terms = 0;
    long double actual = 0, mass = 0;
};

using Branch = std::array<Block, 2>;

void accumulate(Wide n, Wide lo, Wide hi, Wide cutoff, const std::vector<int>& primes,
                const std::array<bool, base>& units, std::array<Branch, 8>& totals) {
    const auto left = factor_segment(lo, hi, primes, units);
    for (int k = 2; k <= 5; ++k) {
        for (int side : {1, -1}) {
            const Wide center = k*n;
            const Wide first = center + (side == 1 ? lo : -hi);
            const Wide last = center + (side == 1 ? hi : -lo);
            const auto right = factor_segment(first, last, primes, units);
            auto& branch = totals[2*(k-2)+(side == -1)];
            for (Wide m = lo; m <= hi; ++m) {
                const auto& m_factors = left[m-lo];
                if (m_factors.count == 0) continue;
                const Wide other = center+side*m;
                Terms a, b;
                long_divisors(m, m_factors, cutoff, a);
                long_divisors(other, right[other-first], cutoff, b);
                const double weight = bump2::window_weight(k, double(m)/n);
                for (int i = 0; i < a.count; ++i) {
                    for (int j = 0; j < b.count; ++j) {
                        const auto& one = a.values[i];
                        const auto& two = b.values[j];
                        auto& block = branch[one.cofactor*two.cofactor > n];
                        const double contribution = weight*one.coefficient*two.coefficient;
                        ++block.terms;
                        block.actual += contribution;
                        block.mass += std::abs(contribution);
                    }
                }
            }
        }
    }
}

void run(int j, int segment_size, const std::vector<int>& primes, double series,
         const std::array<bool, base>& units) {
    const Wide n = Wide(base)*(1<<j);
    const Wide cutoff = Wide(std::pow(n, 0.4));
    const auto fifth = [](UInt128 r) { return r*r*r*r*r; };
    const auto square = UInt128(n)*n;
    if (fifth(cutoff) > square || fifth(cutoff+1) <= square) {
        throw std::runtime_error("Incorrect divisor cutoff");
    }
    const Wide right = (n-1)/100;
    std::array<Branch, 8> totals{};
    for (Wide lo = n/1000+1; lo <= right; lo += segment_size) {
        accumulate(n, lo, std::min(lo+segment_size-1, right), cutoff, primes, units, totals);
    }
    for (int k = 2; k <= 5; ++k) {
        for (int side : {1, -1}) {
            const auto& [low, high] = totals[2*(k-2)+(side == -1)];
            const auto normalization = n*series;
            std::cout << j << ',' << n << ',' << cutoff << ',' << k << ',' << side << ','
                      << low.terms << ',' << low.actual/normalization << ',' << low.mass/normalization
                      << ',' << high.terms << ',' << high.actual/normalization << ','
                      << high.mass/normalization << '\n';
        }
    }
    std::cout.flush();
    std::cerr << "Completed j=" << j << '\n';
}
} // namespace

int main(int argc, char** argv) {
    if (argc != 1 && argc != 4) {
        std::cerr << "Usage: analyze_bump2_parity_extension [FIRST_J LAST_J SEGMENT_SIZE]\n";
        return 2;
    }
    const int first = argc == 4 ? std::stoi(argv[1]) : 13;
    const int last = argc == 4 ? std::stoi(argv[2]) : 19;
    const int segment = argc == 4 ? std::stoi(argv[3]) : 262144;
    if (first < 0 || last > 19 || last < first || segment < 1 || segment > 1000000) return 2;
    const Wide largest = Wide(base)*(1<<last);
    const Wide max_argument = 5*largest+(largest-1)/100;
    const auto primes = primes_through(std::max(bump2::series_cutoff, int(std::sqrt(max_argument))+1));
    long double product = 2;
    for (int p : primes) bump2::include_series_prime(product, p);
    const double series = bump2::series_midpoint(product);
    std::array<bool, base> units;
    for (int n = 0; n < base; ++n) units[n] = std::gcd(n, base) == 1;
    std::cout << "j,N,R,k,side,ab_le_N_terms,ab_le_N,ab_le_N_absolute_mass,"
                 "ab_gt_N_terms,ab_gt_N,ab_gt_N_absolute_mass\n"
              << std::scientific << std::setprecision(15);
    for (int j = first; j <= last; ++j) run(j, segment, primes, series, units);
}
