"""Check the actual Section 7 nodal windows with integer interval arithmetic.

Run python3 n0/check_window_intervals.py lean/paper/data/*.gbw from the repository.
The optional .npz input uses NumPy for loading the archive. All coordinates, coefficients, integrals,
sums and endpoint comparisons below use integers with directed rounding.
"""

import argparse
import hashlib
import json
from array import array
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from functools import cache
from math import gcd, isqrt
from pathlib import Path

from window_data import read_windows


S = 1 << 96


def ceil_div(a, b):
    return -((-a) // b)


@dataclass(frozen=True)
class Interval:
    """The two integers bound the value after multiplication by S."""

    lo: int
    hi: int

    def __post_init__(self):
        if self.hi < self.lo:
            raise ValueError("reversed interval")

    @staticmethod
    def ratio(n, d=1):
        if d <= 0:
            raise ValueError("denominator must be positive")
        return Interval(n*S // d, ceil_div(n*S, d))

    def __add__(self, other):
        return Interval(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return Interval(self.lo - other.hi, self.hi - other.lo)

    def __mul__(self, other):
        p = (self.lo*other.lo, self.lo*other.hi, self.hi*other.lo, self.hi*other.hi)
        return Interval(min(p) // S, ceil_div(max(p), S))

    def __truediv__(self, other):
        if other.lo <= 0:
            raise ValueError("divisor must be positive")
        return self * Interval(S*S // other.hi, ceil_div(S*S, other.lo))

    def times_ratio(self, n, d=1):
        if d <= 0:
            raise ValueError("denominator must be positive")
        a, b = sorted((self.lo*n, self.hi*n))
        return Interval(a // d, ceil_div(b, d))

    def sqrt(self):
        if self.lo < 0:
            raise ValueError("negative square root")
        return Interval(isqrt(self.lo*S), isqrt(self.hi*S) + 1)

    def absolute(self):
        return Interval(max(0, self.lo, -self.hi), max(-self.lo, self.hi))

    def decimal_bounds(self, places=12):
        scale = 10**places

        def format_scaled(z):
            q, r = divmod(abs(z), scale)
            return ('-' if z < 0 else '') + f'{q}.{r:0{places}d}'

        return [format_scaled(self.lo*scale // S), format_scaled(ceil_div(self.hi*scale, S))]


ZERO = Interval.ratio(0)
ONE = Interval.ratio(1)
# Mathlib Real.pi_gt_d20 / Real.pi_lt_d20 and BandCollapse.twin_constant_certificate.
PI = Interval(Interval.ratio(314159265358979323846, 10**20).lo,
              Interval.ratio(314159265358979323847, 10**20).hi)
TWIN = Interval(Interval.ratio(66016167, 10**8).lo, Interval.ratio(66016184, 10**8).hi)


def log_ratio(t):
    # log((1+t)/(1-t)); the last tail is bounded by 2*t^81/(1-t^2).
    if t.lo < 0 or t.hi >= S:
        raise ValueError("invalid logarithm series argument")
    sq = t*t
    term = t
    total = ZERO
    for i in range(40):
        total = total + term.times_ratio(2, 2*i+1)
        term = term*sq
    tail = term.times_ratio(2)/(ONE-sq)
    return Interval(total.lo, total.hi+tail.hi)


LOG_TWO = log_ratio(Interval.ratio(1, 3))


@cache
def integer_log(n):
    if n < 1:
        raise ValueError("logarithm requires a positive integer")
    k = n.bit_length()-1
    base = 1 << k
    return LOG_TWO.times_ratio(k) + log_ratio(Interval.ratio(n-base, n+base))


def exp_unit(x):
    if not 0 <= x.lo <= x.hi <= S:
        raise ValueError("exponential series requires [0,1]")
    term = ONE
    total = ONE
    for i in range(1, 33):
        term = (term*x).times_ratio(1, i)
        total = total + term
    # From term 33 onwards the ratios are <=1/34, hence the tail is <=2*term_33.
    return Interval(total.lo, total.hi+((term*x).times_ratio(2, 33)).hi)


class WeightTable:
    """Secant bounds on kappa(m)=1/(m^(-2/log N)+m^(-1/4)).

    kappa is concave for both positive exponents <=1. Its chord gives a
    lower affine bound; the preceding chord extended right gives an upper
    bound. Each table node is a dyadic upper bound on a geometric knot.
    """

    def __init__(self, n, maximum):
        logn = integer_log(n)
        if logn.lo <= 2*S:
            raise ValueError("both positive power exponents must be <=1")
        p = exp_unit(LOG_TWO.times_ratio(2)/logn)
        x = Interval.ratio(1, 16)
        a, b = (p*p)*(p*p), Interval.ratio(2)
        step_x, step_a = Interval.ratio(2), ONE/p
        for _ in range(14):
            step_x, step_a = step_x.sqrt(), step_a.sqrt()
        step_b = ONE/step_x.sqrt().sqrt()
        self.knots, self.lo, self.hi = [], [], []
        while True:
            w = ONE/(a+b)
            self.knots.append(x.hi)
            self.lo.append(w.lo)
            # W(t)/t decreases, so W(x.hi/S) <= W(t)*x.hi/x.lo.
            self.hi.append(ceil_div(w.hi*x.hi,x.lo))
            if x.hi >= maximum:
                break
            x, a, b = x*step_x, a*step_a, b*step_b

    def cells(self, a, b):
        k = bisect_right(self.knots,a)-1
        if k < 1 or b > self.knots[-1]:
            raise ValueError("weight table does not bracket the requested interval")
        while a < b:
            left, right = self.knots[k:k+2]
            end = min(b,right)
            lower_a = interpolate_floor(a,left,right,self.lo[k],self.lo[k+1])
            lower_b = interpolate_floor(end,left,right,self.lo[k],self.lo[k+1])
            # For x>=left, upper extrapolation increases with the value
            # at left and decreases with the value at the preceding knot.
            prev = self.knots[k-1]
            rise = self.hi[k]-self.lo[k-1]
            upper_a = self.hi[k]+ceil_div((a-left)*rise,left-prev)
            upper_b = self.hi[k]+ceil_div((end-left)*rise,left-prev)
            yield a,end,lower_a,lower_b,upper_a,upper_b
            a = end
            k += 1


def interpolate_floor(x, a, b, va, vb):
    return va + (x-a)*(vb-va)//(b-a)


@dataclass
class Mesh:
    x: list
    v: list

    def __post_init__(self):
        if len(self.x) != len(self.v) or len(self.x)<2 or self.x[0]<=0:
            raise ValueError("invalid mesh lengths or support")
        if any(b<=a for a,b in zip(self.x, self.x[1:])):
            raise ValueError("mesh must be strictly increasing")
        if self.v[0] or self.v[-1]:
            raise ValueError("zero endpoint values are required")

    def at(self, x):
        if x <= self.x[0] or self.x[-1] <= x:
            return ZERO
        i = bisect_right(self.x, x)-1
        v = interpolate_floor(x, self.x[i], self.x[i+1], self.v[i], self.v[i+1])
        return Interval(v, v+1)


def energies(n, f, g, weights):
    lo = hi = 0
    for a,b,v,w in zip(f.x, f.x[1:], f.v, f.v[1:]):
        width, dv = b-a, w-v
        for y,z,wl,wr,ul,ur in weights.cells(a,b):
            l = (v*width-(a+y)*dv)//(2*width)
            r = (v*width-(a+z)*dv)//(2*width)
            # Integrals of (1-t)*F^2 and t*F^2 on the unit interval,
            # times 12. Both polynomials are nonnegative.
            cross = (l+r)**2
            left, right = 2*l*l+cross, 2*r*r+cross
            # Each endpoint sample differs by <=1 from its integer floor.
            le = 2*(2*abs(l)+1) + 4*abs(l+r)+4
            re = 2*(2*abs(r)+1) + 4*abs(l+r)+4
            lo += (z-y)*(wl*max(0,left-le) + wr*max(0,right-re))
            hi += (z-y)*(ul*(left+le) + ur*(right+re))
    denom = 12*n*S**3
    ef = Interval(lo//denom, ceil_div(hi,denom))/PI.times_ratio(2)
    lo = hi = 0
    for a,b,v,w in zip(g.x, g.x[1:], g.v, g.v[1:]):
        # Work in m=N*u. The slope of chi with respect to u is dv/(b-a).
        slope_square = (w-v)**2
        den = 20*S**4*n**4*(b-a)**2
        for y,z,wl,wr,ul,ur in weights.cells(n*a,n*b):
            y2,z2 = y*y,z*z
            common = (y+z)*(y2+z2)
            left = common+3*y*y2+2*y2*z+y*z2
            right = common+y2*z+2*y*z2+3*z*z2
            factor = (z-y)*slope_square
            lo += (wl*left+wr*right)*factor//den
            hi += ceil_div((ul*left+ur*right)*factor,den)
    eg = Interval(lo,hi)/PI.times_ratio(2)
    return ef, eg


def prime_power_bases(maximum):
    """Entry p^k contains p for k>=1, all other entries are zero."""
    prime = bytearray(b'\x01')*(maximum+1)
    prime[:2] = b'\x00\x00'
    for p in range(2, isqrt(maximum)+1):
        if prime[p]:
            prime[p*p::p] = bytes((maximum-p*p)//p+1)
    bases = array('I', [0])*(maximum+1)
    for p in range(2, maximum+1):
        if prime[p]:
            q = p
            while q <= maximum:
                bases[q] = p
                q *= p
    return bases


def arithmetic(n, f, g, lp, lm):
    mmax = f.x[-1]//S
    bases = prime_power_bases(max(mmax, mmax+lp*n, lm*n))
    top = Mesh([n*y for y in g.x], g.v)
    result = ZERO
    for m in range(1, mmax+1):
        if not bases[m] or gcd(m,n) != 1:
            continue
        fm = f.at(m*S)
        if fm == ZERO:
            continue
        terms = []
        for sign, limit in ((1,lp), (-1,lm)):
            subtotal = ZERO
            for k in range(1, limit+1):
                z = k*n + sign*m
                if z <= 0 or not bases[z]:
                    continue
                chi = top.at(z*S)
                if chi != ZERO:
                    subtotal = subtotal + integer_log(bases[z])*Interval.ratio(z,n).sqrt()*chi
            terms.append(subtotal)
        result = result + integer_log(bases[m])*fm*(terms[0]-terms[1])
    return result.times_ratio(1,n)


def shifted_integral(n, f, top, k, sign):
    """Integrate in X=N*S*(k±u), increasing X for both translates."""
    base = k*n*S
    if sign == 1:
        xs, vs = [base+t for t in f.x], f.v
    else:
        xs, vs = [base-t for t in reversed(f.x)], f.v[::-1]
    ys, ws = top.x, top.v
    x = max(xs[0], ys[0])
    end = min(xs[-1], ys[-1])
    if end <= x:
        return ZERO
    i, j = bisect_right(xs,x)-1, bisect_right(ys,x)-1
    fl = interpolate_floor(x,xs[i],xs[i+1],vs[i],vs[i+1])
    gl = interpolate_floor(x,ys[j],ys[j+1],ws[j],ws[j+1])
    root = isqrt(x*S//n)
    value = error = 0
    while x < end:
        right = min(xs[i+1], ys[j+1])
        fr = interpolate_floor(right,xs[i],xs[i+1],vs[i],vs[i+1])
        gr = interpolate_floor(right,ys[j],ys[j+1],ws[j],ws[j+1])
        rr = isqrt(right*S//n)
        # Interpolate the endpoint square roots. On a cell, sqrt(y)
        # exceeds its true chord by at most (sqrt(b)-sqrt(a))^2/(8*sqrt(a)).
        # Flooring each endpoint adds at most one further scaled unit.
        F, G = max(abs(fl),abs(fr)), max(abs(gl),abs(gr))
        common = (fl+fr)*(gl+gr)
        left_moment, right_moment = common+2*fl*gl, common+2*fr*gr
        length = right-x
        root_error = 1 + ceil_div((rr+1-root)**2, 8*root)
        value += length*(root*left_moment+rr*right_moment)
        error += length*(6*(root+rr)*(F+G+1) + 12*root_error*(F+1)*(G+1))
        if right == xs[i+1]:
            i += 1
        if right == ys[j+1]:
            j += 1
        x, fl, gl, root = right, fr, gr, rr
    denom = 12*n*S**3
    return Interval((value-error)//denom, ceil_div(value+error,denom))


def shifted_primitive_integral(n, f, top, k, sign):
    """Enclose the exact primitive on each segment of one translated branch."""
    denominator = n * S
    base = k * denominator
    if sign == 1:
        xs, values = [base + t for t in f.x], f.v
    elif sign == -1:
        xs, values = [base - t for t in reversed(f.x)], f.v[::-1]
    else:
        raise ValueError("shift sign must be 1 or -1")
    ys = top.x
    x = max(xs[0], ys[0])
    end = min(xs[-1], ys[-1])
    if end <= x:
        return ZERO
    if x <= 0:
        raise ValueError("the model branch requires positive coordinates")

    def affine(nodes, samples, i):
        length = nodes[i + 1] - nodes[i]
        rise = samples[i + 1] - samples[i]
        return samples[i] * length - rise * nodes[i], rise, length

    # With y=X/(n*S), the fixed-point square root is floor(sqrt(X*2^root_shift/n)).
    root_bits = 160
    root_shift = 2*root_bits - (S.bit_length()-1)
    scale = 10**27
    # The two affine factors each contribute S times their cell length.
    # Together with dy=dX/(n*S) and the root scale this gives S^3 * 2^root_bits.
    binary_den = S**3 << root_bits
    common = gcd(scale, binary_den)
    numerator_scale = scale // common
    den_shift = (binary_den // common).bit_length()-1

    def floor_scaled(num, den):
        # An arithmetic right shift rounds down, including for negative num.
        return ((num * numerator_scale) >> den_shift) // den

    lo = hi = 0
    i, j = bisect_right(xs, x) - 1, bisect_right(ys, x) - 1
    c, d, fwidth = affine(xs, values, i)
    e, h, gwidth = affine(ys, top.v, j)
    root = isqrt((x << root_shift) // n)
    while x < end:
        right = min(xs[i + 1], ys[j + 1], end)
        next_root = isqrt((right << root_shift) // n)
        a, b, z = 35*c*e, 21*(c*h + d*e), 15*d*h
        left_coeff = 2*x*(a + x*(b + x*z))
        right_coeff = 2*right*(a + right*(b + right*z))
        central = right_coeff*next_root - left_coeff*root
        den = 105 * n * fwidth * gwidth
        # Each true scaled root lies between the integer root and root+1.
        lower = upper = central
        if right_coeff < 0:
            lower += right_coeff
        else:
            upper += right_coeff
        if left_coeff > 0:
            lower -= left_coeff
        else:
            upper -= left_coeff
        lo += floor_scaled(lower, den)
        hi -= floor_scaled(-upper, den)
        x, root = right, next_root
        if x == end:
            break
        if x == xs[i + 1]:
            i += 1
            c, d, fwidth = affine(xs, values, i)
        if x == ys[j + 1]:
            j += 1
            e, h, gwidth = affine(ys, top.v, j)
    return Interval(lo*S // scale, ceil_div(hi*S, scale))


def singular_series(n):
    value = TWIN.times_ratio(2)
    rest = n
    p = 2
    while p*p <= rest:
        if rest % p == 0:
            if p > 2:
                value = value.times_ratio(p-1,p-2)
            while rest % p == 0:
                rest //= p
        p += 1
    if rest > 2:
        value = value.times_ratio(rest-1,rest-2)
    return value


def check(path, *, model_method="chord"):
    integrate = {"chord": shifted_integral, "primitive": shifted_primitive_integral}[model_method]
    n, (xf,vf,xg,vg) = read_windows(path, S.bit_length()-1)
    f, g = Mesh(xf,vf), Mesh(xg,vg)
    if integer_log(n).lo <= 8*S:
        raise ValueError("the ordered Hardy strip requires 1/log(N) < 1/8")
    if not f.x[-1] < n*g.x[0]:
        raise ValueError("expected positive separated physical supports")
    lp = ceil_div(n*g.x[-1]-f.x[0], n*S)-1
    lm = ceil_div(n*g.x[-1]+f.x[-1], n*S)-1
    wt = WeightTable(n, max(f.x[-1], n*g.x[-1]))
    ef, eg = energies(n, f, g, wt)
    arith = arithmetic(n, f, g, lp, lm)
    top = Mesh([n*x for x in g.x], g.v)
    model = ZERO
    for k in range(1, lm+1):
        j = integrate(n,f,top,k,1) - integrate(n,f,top,k,-1)
        model = model + singular_series(k*n)*j
    q = (arith-model).absolute()/(ef*eg).sqrt()
    logn = integer_log(n)
    delta = (singular_series(n).times_ratio(1,n)*logn*logn*logn).sqrt()
    bounds = {'arithmetic': arith, 'model_to_subtract': model, 'lower_energy': ef,
              'upper_energy': eg, 'Q': q, 'delta': delta, 'margin': q-delta}
    return {'N': n, 'sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
            'positive_shifts': lp, 'negative_shifts': lm,
            **{k:v.decimal_bounds() for k,v in bounds.items()}, 'passed': q.lo > delta.hi}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('windows', type=Path, nargs='+')
    parser.add_argument("--model-method", choices=("chord", "primitive"), default="chord",
                        help="enclose shifted model integrals by chords or by their exact cell primitive")
    args = parser.parse_args()
    cases = [check(path, model_method=args.model_method) for path in args.windows]
    print(json.dumps(cases, indent=2))
    raise SystemExit(0 if all(x['passed'] for x in cases) else 1)
