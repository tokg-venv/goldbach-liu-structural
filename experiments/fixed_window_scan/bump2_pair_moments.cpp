// Integer moments of ordinary prime pairs and exact records of proper powers.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Int = std::int64_t;
constexpr int base = 30030;
constexpr int cells = 4096;
constexpr Int segment_odds = 1 << 21;

struct Power { Int value, prime; };
struct Candidate { Int value, prime; int cell; std::uint32_t offset; };
struct Moment { Int count = 0, first = 0, second = 0; };
struct Exception { Int m, first_base, second_base; };
struct Branch {
    std::array<Moment, cells> moments{};
    std::vector<Exception> exceptions;
};

std::vector<int> primes_to(int limit) {
    std::vector<bool> composite(limit + 1);
    std::vector<int> primes;
    for (int p = 3; p <= limit; p += 2) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (Int n = Int(p)*p; n <= limit; n += 2*p) composite[n] = true;
    }
    return primes;
}

std::vector<Power> proper_powers(Int limit, const std::vector<int>& primes) {
    std::vector<Power> powers;
    for (Int p : primes) {
        for (Int n = p*p; n <= limit;) {
            powers.push_back({n, p});
            if (n > limit/p) break;
            n *= p;
        }
    }
    std::sort(powers.begin(), powers.end(), [](Power a, Power b) { return a.value < b.value; });
    return powers;
}

void odd_sieve(Int lo, Int hi, const std::vector<int>& primes, std::vector<unsigned char>& composite) {
    composite.assign((hi - lo)/2 + 1, 0);
    for (Int p : primes) {
        const Int square = p*p;
        if (square > hi) break;
        Int first = std::max(square, ((lo + p - 1)/p)*p);
        if (first % 2 == 0) first += p;
        for (Int index = (first - lo)/2; index < Int(composite.size()); index += p) {
            composite[index] = 1;
        }
    }
}

auto find_power(const std::vector<Power>& powers, Int n) {
    return std::lower_bound(powers.begin(), powers.end(), n,
                            [](Power p, Int value) { return p.value < value; });
}

std::vector<Candidate> left_primes(Int N, Int lo, Int hi, const std::vector<int>& primes,
                                  const std::vector<Power>& powers) {
    std::array<Int, cells> starts;
    for (Int i = 0; i < cells; ++i) {
        starts[i] = ((cells + 9*i)*N + 1000*cells - 1)/(1000*cells);
    }
    std::vector<Candidate> result;
    std::vector<unsigned char> composite;
    for (Int start = lo; start <= hi; start += 2*segment_odds) {
        const Int end = std::min(hi, start + 2*(segment_odds - 1));
        odd_sieve(start, end, primes, composite);
        auto power = find_power(powers, start);
        for (Int m = start; m <= end; m += 2) {
            Int p = composite[(m - start)/2] ? 0 : m;
            if (power != powers.end() && power->value == m) p = (power++)->prime;
            if (!p || std::gcd(m, Int(base)) != 1) continue;
            const int cell = static_cast<int>(((1000*m - N)*cells)/(9*N));
            result.push_back({m, p, cell, static_cast<std::uint32_t>(m - starts[cell])});
        }
    }
    return result;
}

template <class Visit>
void visit_branch(Int center, int side, Int lo, Int hi, const std::vector<int>& primes,
                  const std::vector<Power>& powers, const std::vector<Candidate>& left, Visit visit) {
    std::vector<unsigned char> composite;
    auto first = left.begin();
    for (Int start = lo; start <= hi; start += 2*segment_odds) {
        const Int end = std::min(hi, start + 2*(segment_odds - 1));
        const Int nlo = center + (side == 1 ? start : -end);
        const Int nhi = center + (side == 1 ? end : -start);
        odd_sieve(nlo, nhi, primes, composite);
        auto last = first;
        for (; last != left.end() && last->value <= end; ++last) {
            const auto& [m, p, cell, offset] = *last;
            const Int n = center + side*m;
            if (composite[(n - nlo)/2]) continue;
            visit(last - left.begin(), *last, n);
        }
        for (auto power = find_power(powers, nlo); power != powers.end() && power->value <= nhi; ++power) {
            const Int m = side*(power->value - center);
            auto hit = std::lower_bound(first, last, m,
                                        [](Candidate r, Int value) { return r.value < value; });
            if (hit != last && hit->value == m) visit(hit - left.begin(), *hit, power->prime);
        }
        first = last;
    }
}

void count_branch(Int center, int side, Int lo, Int hi, const std::vector<int>& primes,
                  const std::vector<Power>& powers, const std::vector<Candidate>& left, Branch& result) {
    visit_branch(center, side, lo, hi, primes, powers, left,
                 [&](Int, const Candidate& candidate, Int q) {
        const auto& [m, p, cell, offset] = candidate;
        if (m == p && q == center + side*m) {
            auto& moment = result.moments[cell];
            ++moment.count;
            moment.first += offset;
            moment.second += Int(offset)*offset;
        } else {
            result.exceptions.push_back({m, p, q});
        }
    });
}

#include "bump2_distance_scan.hpp"
}  // namespace

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3) return 2;
    const int j = std::stoi(argv[1]);
    if (j < 0 || j > 19) return 2;
    const Int N = Int(base) << j;
    int K = 1;
    while (Int(K + 1)*(K + 1)*(K + 1)*(K + 1)*(K + 1) <= N) ++K;
    const Int lower = (N/1000 + 1) | 1;
    const Int upper = (((N - 1)/100) - 1) | 1;
    const Int limit = 2*K*N + upper;
    int root = static_cast<int>(std::sqrt(static_cast<long double>(limit)));
    while (Int(root + 1)*(root + 1) <= limit) ++root;
    while (Int(root)*root > limit) --root;
    const auto primes = primes_to(root);
    const auto powers = proper_powers(limit, primes);
    const auto left = left_primes(N, lower, upper, primes, powers);
    if (argc == 3) {
        scan_distances(j, N, K, lower, upper, primes, powers, left, argv[2]);
        return 0;
    }
    std::vector<Branch> branches(4*K);

    #pragma omp parallel for schedule(dynamic)
    for (int index = 0; index < 4*K; ++index) {
        const int k = index/2 + 1;
        const int side = index % 2 == 0 ? 1 : -1;
        count_branch(k*N, side, lower, upper, primes, powers, left, branches[index]);
    }

    std::cout << "bump2 " << j << ' ' << N << ' ' << K << ' ' << cells << '\n';
    for (int index = 0; index < 4*K; ++index) {
        std::cout << "B " << index/2 + 1 << ' ' << (index % 2 == 0 ? 1 : -1) << '\n';
        const auto& branch = branches[index];
        for (int i = 0; i < cells; ++i) {
            const auto& moment = branch.moments[i];
            if (moment.count) {
                std::cout << "M " << i << ' ' << moment.count << ' ' << moment.first << ' ' << moment.second << '\n';
            }
        }
        for (const auto& [m, p, q] : branch.exceptions) std::cout << "P " << m << ' ' << p << ' ' << q << '\n';
    }
    std::cout << "end\n";
}
