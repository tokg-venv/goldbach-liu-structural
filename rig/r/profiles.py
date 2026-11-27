"""rig/r/profiles.py -- smooth admissible profiles g for Hexagon identity (3).

Constraint (hard, from Hexagon Lemma 2.1 proof):  g in C_c^inf(4/5,6/5),  g == 1 on [9/10,11/10].
g is C^inf over R => flat (= all derivatives 0) at u=0.8, 0.9, 1.1, 1.2.

Riesz norm:  ||v_g||^2 = (1/2pi) Int (Nu)^{2a} |g/2 - u g'|^2 / (1+(Nu)^{-2(b-a)}) du   (Hexagon (2))

Objective for identity (3): make (i) ||v_g|| small, (ii) v_g concentrated at small |t| so that
the boundary integral <T_N v_g, v_f> = dt sum over both lines converges at feasible T.

v_g(s) = (1/2pi) Int V_g(u) (Nu)^{-s} u^{-1} / [(Nu)^{-2a}+(Nu)^{-2b}] du,  V_g = sqrt(u)(g/2-u g').

Profiles:  S_p(x) = normalized Int_0^x [y(1-y)]^p dy  (p=1: smoothstep C^1; p=2,3,4: flatter)
           E(x)   = normalized exp(-1/(x(1-x)))       (C^inf flat; used by route-d)
           ODE    = variational: h := g/2 - u g' ~ C u^{-3/2} chi(x) with a C^inf flat chi
"""
import numpy as np, math, json, sys

N_DEF = 194
ALPHA = 0.06
BETA = 0.125
LO0, LO1, HI0, HI1 = 0.8, 0.9, 1.1, 1.2


# ---------------------------------------------------------------- transition shapes S(x): 0->1 on [0,1]
def step_power(p, ngl=4000):
    """S_p(x) = Int_0^x [y(1-y)]^p dy / normalisation. Returns (S, S', S'')."""
    # nodes for the cumulative integral (uniform is fine, we only need a table then spline-ish)
    x = np.linspace(0.0, 1.0, 4001)
    f = (x * (1.0 - x)) ** p
    F = np.concatenate([[0.0], np.cumsum(0.5 * (f[1:] + f[:-1]) * np.diff(x))])
    F /= F[-1]
    return lambda y: np.interp(y, x, F)


def step_exp(x):
    """C^inf flat step exp(-1/(x(1-x))) normalised (route-d's)."""
    x = np.asarray(x, dtype=float)
    out = np.zeros_like(x)
    nz = (x > 0) & (x < 1)
    out[nz] = np.exp(-1.0 / (x[nz] * (1.0 - x[nz])))
    return out / math.exp(-4.0)


class Profile:
    """A g defined by an up-step shape and a down-step shape on the two bands."""
    def __init__(self, name, up, down=None, kind='step'):
        self.name = name
        self.up = up
        self.down = down if down is not None else up
        self.kind = kind
        self._cache = {}

    # g, g' as functions of u (vectorised)
    def gd(self, u):
        u = np.asarray(u, dtype=float)
        g = np.zeros_like(u); d = np.zeros_like(u)
        # up band
        m = (u > LO0) & (u < LO1)
        if np.any(m):
            x = (u[m] - LO0) / (LO1 - LO0)
            g[m], d[m] = self._eval_step(self.up, x, 0, (LO1 - LO0))
        m = (u >= LO1) & (u <= HI0)
        g[m] = 1.0
        m = (u > HI0) & (u < HI1)
        if np.any(m):
            x = (u[m] - HI0) / (HI1 - HI0)
            gg, dd = self._eval_step(self.down, x, 0, (HI1 - HI0))
            g[m] = 1.0 - gg; d[m] = -dd
        return g, d

    def _eval_step(self, shape, x, _, width):
        if callable(shape):
            return shape(x), shape(x, deriv=True) / width
        raise RuntimeError("shape object")

    def g(self, u):
        return self.gd(u)[0]

    def dg(self, u):
        return self.gd(u)[1]

    def V(self, u):
        u = np.asarray(u, dtype=float)
        g, dg = self.gd(u)
        return np.sqrt(u) * (g / 2.0 - u * dg)


def make_step_shape(p):
    """return shape(x) and shape(x, deriv=True) for S_p"""
    xg = np.linspace(0.0, 1.0, 8001)
    f = (xg * (1.0 - xg)) ** p
    F = np.concatenate([[0.0], np.cumsum(0.5 * (f[1:] + f[:-1]) * np.diff(xg))])
    norm = F[-1]
    F = F / norm
    f = f / norm
    def S(x, deriv=False):
        x = np.asarray(x, dtype=float)
        if deriv:
            return np.interp(x, xg, f)
        return np.interp(x, xg, F)
    return S


def make_exp_shape():
    def S(x, deriv=False):
        x = np.asarray(x, dtype=float)
        out = np.zeros_like(x)
        nz = (x > 0) & (x < 1)
        y = x[nz]
        e = np.exp(-1.0 / (y * (1.0 - y)))
        if deriv:
            out[nz] = e * ((1.0 - 2.0 * y) / (y * y * (1.0 - y) ** 2)) / math.exp(-4.0)
        else:
            out[nz] = e / math.exp(-4.0)
        return out
    return S


# ---------------------------------------------------------------- ODE-based optimal transition
def make_ode_shape(chi_kind='exp', c_chi='auto'):
    """Optimal (variational) up-step: h := g/2 - u g' = C u^{-3/2} chi(x),  chi C^inf flat 0->1->0.
    Then g(u) = sqrt(u) * (- Int_{LO0}^u h(s) s^{-3/2} ds).  Scale C so g(LO1)=1.
    This makes |g/2-u g'| follow the Euler-Lagrange solution u^{-3/2} in the bulk."""
    # tabulate on a fine grid in the up band
    ug = np.linspace(LO0, LO1, 4001)
    x = (ug - LO0) / (LO1 - LO0)
    if chi_kind == 'exp':
        chi = step_exp(x)
    elif chi_kind == 'sin2':
        chi = np.sin(np.pi * x) ** 2
    else:
        chi = step_exp(x)
    h_shape = ug ** -1.5 * chi
    # g(u) = -sqrt(u) * Int_{LO0}^u h(s) s^{-3/2} ds * C
    integ = np.concatenate([[0.0], np.cumsum(0.5 * (h_shape[1:] + h_shape[:-1]) * np.diff(ug))])
    base = -np.sqrt(ug) * integ
    C = 1.0 / base[-1]
    gtab = C * base
    gt = gtab
    # derivative from the ODE: g' = (g/2 - h)/u, with h = C h_shape
    htab = C * h_shape
    dtab = (gt / 2.0 - htab) / ug
    def S(xq, deriv=False, _ug=ug, _norm=0.0, _gt=gt, _dt=dtab):
        xq = np.asarray(xq, dtype=float)
        uu = LO0 + xq * (LO1 - LO0)
        if deriv:
            return np.interp(uu, _ug, _dt) * (LO1 - LO0)   # dS/dx = g'(u) * du/dx
        return np.interp(uu, _ug, _gt)
    return S


# ---------------------------------------------------------------- norm & v_g
def c_weight(u, N=N_DEF, alpha=ALPHA, beta=BETA):
    return (N * u) ** (2 * alpha) / (1.0 + (N * u) ** (-2 * (beta - alpha)))


def norm2(G, N=N_DEF, alpha=ALPHA, beta=BETA, ngl=600):
    """||v_g||^2 = (1/2pi) Int (Nu)^{2a}|g/2-u g'|^2/(1+(Nu)^{-2(b-a)}) du  via GL on 3 pieces."""
    tot = 0.0
    for (a, b) in [(LO0, LO1), (LO1, HI0), (HI0, HI1)]:
        x, w = np.polynomial.legendre.leggauss(ngl)
        u = 0.5 * (b - a) * x + 0.5 * (b + a); wt = 0.5 * (b - a) * w
        g, dg = G.gd(u)
        tot += np.sum(wt * c_weight(u, N, alpha, beta) * (g / 2.0 - u * dg) ** 2)
    return tot / (2 * math.pi)


def vg_of_s(G, s, N=N_DEF, alpha=ALPHA, beta=BETA, ngl=800):
    """v_g(s) = (1/2pi) Int V_g(u) (Nu)^{-s} u^{-1} / [(Nu)^{-2a}+(Nu)^{-2b}] du."""
    s = np.atleast_1d(np.asarray(s, dtype=np.complex128))
    tot = np.zeros(len(s), dtype=np.complex128)
    for (a, b) in [(LO0, LO1), (LO1, HI0), (HI0, HI1)]:
        x, w = np.polynomial.legendre.leggauss(ngl)
        u = 0.5 * (b - a) * x + 0.5 * (b + a); wt = 0.5 * (b - a) * w
        g, dg = G.gd(u)
        V = np.sqrt(u) * (g / 2.0 - u * dg)
        wH = (N * u) ** (-2 * alpha) + (N * u) ** (-2 * beta)
        ker = V * wt / u / wH
        tot += np.exp(-s[:, None] * np.log(N * u)[None, :]) @ ker
    return tot / (2 * math.pi)


def tail_stats(G, N=N_DEF, alpha=ALPHA, beta=BETA, Tmax=400.0, dt=0.05, ngl=800):
    """cumulative L^2 mass on both lines: M(T) = Int_{-T}^{T}(|v(a+it)|^2+|v(b+it)|^2)dt."""
    n = int(round(Tmax / dt))
    ts = dt * np.arange(-n, n + 1)
    s = np.concatenate([alpha + 1j * ts, beta + 1j * ts])
    v = vg_of_s(G, s, N, alpha, beta, ngl)
    pow2 = np.abs(v) ** 2
    m1 = pow2[:len(ts)]; m2 = pow2[len(ts):]
    cum = np.cumsum(0.5 * (m1[1:] + m1[:-1]) * dt) + np.cumsum(0.5 * (m2[1:] + m2[:-1]) * dt)
    cum = np.concatenate([[0.0], cum])
    tot = cum[-1]
    out = {}
    for T in (10, 20, 40, 80, 160, 320):
        jp = int(round((Tmax + T) / dt)); jm = int(round((Tmax - T) / dt))
        out[T] = float((cum[jp] - cum[jm]) / tot)   # mass fraction inside |t|<=T
    return dict(total=float(tot), tail=out, vmax=float(np.abs(v).max()), ts=ts, v=v)


# ---------------------------------------------------------------- candidate profiles
def build_profiles():
    P = {}
    P['E_exp'] = Profile('E_exp', make_exp_shape())
    for p in (1, 2, 3, 4):
        P[f'S{p}'] = Profile(f'S{p}', make_step_shape(p))
    for kind in ('exp', 'sin2'):
        P[f'ODE_{kind}'] = Profile(f'ODE_{kind}', make_ode_shape(kind), kind='step')
    # mixed: ODE up, S2 down etc.
    P['ODE_exp_up_S2down'] = Profile('ODE_exp_up_S2down', make_ode_shape('exp'), make_step_shape(2))
    P['S2up_ODE_exp_down'] = Profile('S2up_ODE_exp_down', make_step_shape(2), make_ode_shape('exp'))
    return P


if __name__ == '__main__':
    N = N_DEF; alpha = ALPHA; beta = BETA
    P = build_profiles()
    rows = []
    for name, G in P.items():
        n2 = norm2(G, N, alpha, beta)
        st = tail_stats(G, N, alpha, beta, Tmax=400.0, dt=0.1, ngl=600)
        rows.append(dict(name=name, norm2=n2, norm=math.sqrt(n2), frac=st['tail'], total=st['total']))
        print(f"{name:18s} ||v_g||^2={n2:10.6f}  ||v_g||={math.sqrt(n2):8.5f}  "
              f"F20={st['tail'][20]:.4f} F40={st['tail'][40]:.4f} F80={st['tail'][80]:.4f} "
              f"F160={st['tail'][160]:.5f} F320={st['tail'][320]:.6f} total={st['total']:.4f}", flush=True)
    json.dump(rows, open('/Users/vincentcai/ai编程项目/AI编程项目/证明哥德巴赫猜想/rig/r/profiles.json', 'w'), indent=1)
    print("DONE")
