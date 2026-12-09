// Hard distance contractions for the shared segmented prime-pair sieve.
__extension__ using Wide = __int128;
constexpr int spatial_cells = 8192;
constexpr std::array<int, 5> distance_eighths = {1, 2, 4, 6, 8};
constexpr long double coefficient_scale = 0x1p-58L;
constexpr long double mass_scale = 0x1p62L;
static_assert(std::numeric_limits<long double>::digits >= 64);

struct BumpCell {
    std::array<long double, 6> bump;
    std::array<long double, 7> integral;
    long double logm;
};
struct BumpPoint {
    long double logm, bump, x;
    std::array<Int, 5> model;
};
struct Event { int index; Int mass; };
struct AtomBranch {
    std::vector<Event> events;
    Wide total = 0;
    std::array<Wide, 5> against_model{};
};
using Ranges = std::array<std::vector<int>, 5>;

std::string decimal(Wide value) {
    if (!value) return "0";
    std::string digits;
    for (; value; value /= 10) digits.push_back(char('0' + value % 10));
    std::reverse(digits.begin(), digits.end());
    return digits;
}

template <std::size_t n>
long double horner(const std::array<long double, n>& coeff, long double z) {
    long double value = 0;
    for (auto it = coeff.rbegin(); it != coeff.rend(); ++it) value = value*z + *it;
    return value;
}

long double log_increment(long double u) {
    return u*(1+u*(-0.5L+u*(1.0L/3+u*(-0.25L+u*0.2L))));
}

int exponent(Int n, Int p) {
    int e = 1;
    for (; n != p; n /= p) ++e;
    return e;
}

void scan_distances(int j, Int N, int K, Int lower, Int upper, const std::vector<int>& primes,
                    const std::vector<Power>& powers, const std::vector<Candidate>& left, const char* path) {
    std::ifstream input(path);
    Int table_N, encoded;
    input >> table_N >> encoded;
    if (!input || table_N != N) throw std::runtime_error("Invalid bump coefficient table");
    const long double full_integral = encoded*coefficient_scale;
    const int H = std::max(9, (K+1)/2), count = 2*K-H;
    std::vector<std::array<long double, 2>> shift(K*2);
    auto read = [&]() {
        if (!(input >> encoded)) throw std::runtime_error("Truncated bump coefficient table");
        return encoded*coefficient_scale;
    };
    for (int h = H; h < 2*K; ++h) shift[h] = {read(), read()}; // sqrt(h), log(hN)
    std::vector<BumpCell> coeff(spatial_cells);
    for (auto& row : coeff) {
        for (auto& b : row.bump) b = read();
        for (auto& f : row.integral) f = read();
        row.logm = read();
    }

    Ranges lows, highs;
    std::vector<BumpPoint> points(left.size());
    #pragma omp parallel for
    for (std::size_t i = 0; i < left.size(); ++i) {
        const Int m = left[i].value;
        const Int scaled = (1000*m-N)*spatial_cells;
        const int c = int(scaled/(9*N));
        const long double z = static_cast<long double>(2*scaled-(2*Int(c)+1)*9*N)/(9*N);
        const long double mid = 0.001L+0.009L*(c+0.5L)/spatial_cells;
        const long double tweak = 0.009L*z/(2*spatial_cells*mid);
        auto& point = points[i];
        point = {(coeff[c].logm+log_increment(tweak))/exponent(m, left[i].prime),
                 std::max(0.0L, horner(coeff[c].bump, z)), static_cast<long double>(m)/N, {}};
        const auto F = [&](int d) { return d<0 ? 0.0L : d>=spatial_cells ? full_integral : horner(coeff[d].integral,z); };
        for (std::size_t b = 0; b < distance_eighths.size(); ++b) {
            const int shift_cells = spatial_cells*distance_eighths[b]/8;
            point.model[b] = std::llround(mass_scale*std::max(0.0L,F(c+shift_cells)-F(c-shift_cells)));
        }
    }
    #pragma omp parallel for
    for (std::size_t b = 0; b < distance_eighths.size(); ++b) {
        const Int cutoff = (9*N*distance_eighths[b]-1)/8000;
        lows[b].resize(left.size());
        highs[b].resize(left.size());
        std::size_t lo = 0, hi = 0;
        for (std::size_t i = 0; i < left.size(); ++i) {
            while (left[lo].value < left[i].value-cutoff) ++lo;
            while (hi < left.size() && left[hi].value <= left[i].value+cutoff) ++hi;
            lows[b][i] = int(lo);
            highs[b][i] = int(hi);
        }
    }

    std::vector<AtomBranch> branches(2*count);
    #pragma omp parallel for schedule(dynamic)
    for (int i = 0; i < 2*count; ++i) {
        const int h = H+i/2, side = i%2 ? -1 : 1;
        auto& row = branches[i];
        const auto [root, center_log] = shift[h];
        visit_branch(h*N,side,lower,upper,primes,powers,left,[&](Int index, const Candidate& m, Int q) {
            const auto& x = points[index];
            const long double logn = (center_log+log_increment(side*x.x/h))/exponent(h*N+side*m.value,q);
            const Int mass = std::llround(mass_scale*root*x.bump*x.logm*logn/N);
            row.events.push_back({int(index),mass});
            row.total += mass;
            for (std::size_t b = 0; b < distance_eighths.size(); ++b) row.against_model[b] += Wide(mass)*x.model[b];
        });
        row.events.shrink_to_fit();
    }
    points.clear();
    points.shrink_to_fit();

    std::cout << "distances " << j << ' ' << N << ' ' << K << '\n';
    for (int i = 0; i < 2*count; ++i) {
        const auto& b = branches[i];
        std::cout << "A " << H+i/2 << ' ' << i%2 << ' ' << b.events.size() << ' ' << decimal(b.total);
        for (Wide value : b.against_model) std::cout << ' ' << decimal(value);
        std::cout << '\n';
    }
    std::cout.flush();

    const int eighth = (K+7)/8, quarter = (K+3)/4;
    const std::array<int, 3> first_lag = {0,1,eighth}, last_lag = {0,eighth-1,quarter-1};
    using Correlation = std::array<Wide, 5>;
    std::vector<std::array<Correlation, 2>> output(6*count);
    #pragma omp parallel for schedule(dynamic)
    for (int task = 0; task < 6; ++task) {
        const int band = task/2, side = task%2;
        const int first = first_lag[band], last = last_lag[band];
        if (last < first) continue;
        std::vector<Wide> running(left.size()), prefix(left.size()+1);
        for (int l = H+first; l < 2*K; ++l) {
            for (const auto& e : branches[2*(l-first-H)+side].events) running[e.index] += e.mass;
            if (l-last-1 >= H) {
                for (const auto& e : branches[2*(l-last-1-H)+side].events) running[e.index] -= e.mass;
            }
            for (std::size_t i = 0; i < running.size(); ++i) prefix[i+1] = prefix[i]+running[i];
            for (int t = 0; t < 2; ++t) {
                const auto& b = branches[2*(l-H)+t];
                if (b.total && prefix.back()>std::numeric_limits<Wide>::max()/b.total) {
                    throw std::overflow_error("Raw distance moment exceeds signed 128-bit range");
                }
                auto& target = output[task*count+l-H][t];
                for (const auto& e : b.events) {
                    const int i = e.index;
                    const Wide repeated = running[i];
                    for (std::size_t d = 0; d < distance_eighths.size(); ++d) {
                        const Wide mass = prefix[highs[d][i]]-prefix[lows[d][i]]-repeated;
                        target[d] += mass*e.mass;
                    }
                }
            }
        }
    }
    for (int task = 0; task < 6; ++task) {
        if (last_lag[task/2] < first_lag[task/2]) continue;
        for (int l = H+first_lag[task/2]; l < 2*K; ++l) {
            for (int side = 0; side < 2; ++side) {
                std::cout << "R " << task/2 << ' ' << l << ' ' << task%2 << ' ' << side;
                for (Wide value : output[task*count+l-H][side]) std::cout << ' ' << decimal(value);
                std::cout << '\n';
            }
        }
    }
    std::cout << "end\n";
}
