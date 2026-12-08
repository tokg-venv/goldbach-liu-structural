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
constexpr int cofactor_scan_max = 256;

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

template <bool cofactor_logs>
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
            const Wide cofactor = value/divisor;
            if constexpr (cofactor_logs) {
                if (cofactor > 1) terms.values[kept++] = {cofactor, sign*std::log(double(cofactor))};
            } else {
                terms.values[kept++] = {cofactor, sign*std::log(double(divisor)/cutoff)};
            }
        }
    }
    terms.count = kept;
}

struct Block {
    Wide terms = 0;
    long double actual = 0, mass = 0;
};

using Branch = std::array<Block, 2>;

template <class Visit>
void visit_positions(Wide n, Wide lo, Wide hi, const std::vector<int>& primes,
                     const std::array<bool, base>& units, const Visit& visit) {
    const auto left = factor_segment(lo, hi, primes, units);
    for (int k = 2; k <= 5; ++k) {
        for (int side : {1, -1}) {
            const Wide center = k*n;
            const Wide first = center + (side == 1 ? lo : -hi);
            const Wide last = center + (side == 1 ? hi : -lo);
            const auto right = factor_segment(first, last, primes, units);
            for (Wide m = lo; m <= hi; ++m) {
                const auto& m_factors = left[m-lo];
                if (m_factors.count == 0) continue;
                const Wide other = center+side*m;
                visit(k, side, m, other, m_factors, right[other-first]);
            }
        }
    }
}

template <bool cofactor_logs, class Record>
void sample_segment(Wide n, Wide lo, Wide hi, Wide cutoff, const std::vector<int>& primes,
                    const std::array<bool, base>& units, const Record& record) {
    visit_positions(n, lo, hi, primes, units,
        [&](int k, int side, Wide m, Wide other, const Factors& left, const Factors& right) {
            Terms a, b;
            long_divisors<cofactor_logs>(m, left, cutoff, a);
            long_divisors<cofactor_logs>(other, right, cutoff, b);
            if (a.count == 0 || b.count == 0) return;
            const double weight = bump2::window_weight(k, double(m)/n);
            for (int i = 0; i < a.count; ++i) {
                for (int j = 0; j < b.count; ++j) {
                    record(k, side, a.values[i], b.values[j], weight);
                }
            }
        });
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
        sample_segment<false>(n, lo, std::min(lo+segment_size-1, right), cutoff, primes, units,
            [&](int k, int side, const Term& one, const Term& two, double weight) {
                auto& block = totals[2*(k-2)+(side == -1)][one.cofactor*two.cofactor > n];
                const double contribution = weight*one.coefficient*two.coefficient;
                ++block.terms;
                block.actual += contribution;
                block.mass += std::abs(contribution);
            });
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

double cofactor_cutoff(double x) {
    if (x <= 0.5) return 1;
    if (x >= 1.0) return 0;
    const double t = 2*x-1;
    const double left = std::exp(-1/t), right = std::exp(-1/(1-t));
    return right/(left+right);
}

struct CofactorSum {
    Wide terms = 0;
    long double net = 0;
};

void run_cofactors(int j, int segment, const std::vector<int>& primes, double series,
                   const std::array<bool, base>& units) {
    const Wide n = Wide(base)*(1<<j);
    // 3/7 = 2/5 + 1/35, and kappa = (1/35)/5 = 1/175.
    const Wide cutoff = Wide(std::pow(n, 3.0/7));
    const auto seventh = [](UInt128 r) { return r*r*r*r*r*r*r; };
    const UInt128 cube = UInt128(n)*n*n;
    if (seventh(cutoff) > cube || seventh(cutoff+1) <= cube) {
        throw std::runtime_error("Incorrect cofactor scan divisor cutoff");
    }
    const double scale = std::pow(n, 174.0/175);
    const Wide right = (n-1)/100;
    constexpr int stride = cofactor_scan_max+1;
    CofactorSum total;
    std::vector<CofactorSum> groups(stride*stride);
    for (Wide lo = n/1000+1; lo <= right; lo += segment) {
        sample_segment<true>(n, lo, std::min(lo+segment-1, right), cutoff, primes, units,
            [&](int, int side, const Term& one, const Term& two, double weight) {
                const Wide a = one.cofactor, b = two.cofactor;
                const double taper = cofactor_cutoff(a*b/scale);
                if (taper == 0) return;
                const double contribution = side*weight*one.coefficient*two.coefficient*taper;
                ++total.terms;
                total.net += contribution;
                if (a <= cofactor_scan_max && b <= cofactor_scan_max) {
                    auto& group = groups[a*stride+b];
                    ++group.terms;
                    group.net += contribution;
                }
            });
    }
    const auto write = [&](int a, int b, const CofactorSum& sum) {
        std::cout << j << ',' << n << ',' << cutoff << ',' << a << ',' << b << ','
                  << sum.terms << ',' << sum.net/(n*series) << '\n';
    };
    write(0, 0, total);
    for (int a = 2; a <= cofactor_scan_max; ++a) {
        if (!units[a]) continue;
        for (int b = 2; b <= cofactor_scan_max; ++b) {
            if (units[b] && std::gcd(a,b) == 1) write(a, b, groups[a*stride+b]);
        }
    }
    std::cout.flush();
    std::cerr << "Completed cofactor scan j=" << j << '\n';
}

void run_prime_pairs(int j, int segment, const std::vector<int>& primes, double series,
                     const std::array<bool, base>& units) {
    const Wide n = Wide(base)*(1<<j);
    const Wide right = (n-1)/100;
    CofactorSum total;
    for (Wide lo = n/1000+1; lo <= right; lo += segment) {
        visit_positions(n, lo, std::min(lo+segment-1, right), primes, units,
            [&](int k, int side, Wide m, Wide, const Factors& left, const Factors& right_factors) {
                if (left.count != 1 || right_factors.count != 1) return;
                const double weight = bump2::window_weight(k, double(m)/n);
                total.net += side*weight*std::log(double(left.distinct[0]))
                             *std::log(double(right_factors.distinct[0]));
                ++total.terms;
            });
    }
    std::cout << j << ',' << n << ',' << total.terms << ',' << total.net/(n*series) << '\n';
    std::cout.flush();
    std::cerr << "Completed direct prime-pair sum j=" << j << '\n';
}
} // namespace

int main(int argc, char** argv) {
    const bool cofactors = argc > 1 && std::string(argv[1]) == "--cofactor-pairs";
    const bool prime_pairs = argc > 1 && std::string(argv[1]) == "--prime-pairs";
    const int option = cofactors || prime_pairs ? 2 : 1;
    const int parameters = argc-option;
    if (parameters != 0 && parameters != 3) {
        std::cerr << "Usage: analyze_bump2_parity_extension [--cofactor-pairs|--prime-pairs]"
                     " [FIRST_J LAST_J SEGMENT_SIZE]\n";
        return 2;
    }
    const int first = parameters ? std::stoi(argv[option]) : (cofactors ? 0 : (prime_pairs ? 16 : 13));
    const int last = parameters ? std::stoi(argv[option+1]) : 19;
    const int segment = parameters ? std::stoi(argv[option+2]) : 262144;
    if (first < 0 || last > 19 || last < first || segment < 1 || segment > 1000000) return 2;
    const Wide largest = Wide(base)*(1<<last);
    const Wide max_argument = 5*largest+(largest-1)/100;
    const auto primes = primes_through(std::max(bump2::series_cutoff, int(std::sqrt(max_argument))+1));
    long double product = 2;
    for (int p : primes) bump2::include_series_prime(product, p);
    const double series = bump2::series_midpoint(product);
    std::array<bool, base> units;
    for (int n = 0; n < base; ++n) units[n] = std::gcd(n, base) == 1;
    std::cout << std::scientific << std::setprecision(15);
    if (cofactors) {
        std::cout << "j,N,R,a,b,terms,net\n";
        for (int j = first; j <= last; ++j) run_cofactors(j, segment, primes, series, units);
    } else if (prime_pairs) {
        std::cout << "j,N,terms,net\n";
        for (int j = first; j <= last; ++j) run_prime_pairs(j, segment, primes, series, units);
    } else {
        std::cout << "j,N,R,k,side,ab_le_N_terms,ab_le_N,ab_le_N_absolute_mass,"
                     "ab_gt_N_terms,ab_gt_N,ab_gt_N_absolute_mass\n";
        for (int j = first; j <= last; ++j) run(j, segment, primes, series, units);
    }
}
