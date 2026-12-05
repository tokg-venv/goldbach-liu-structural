import LiLiu
import QuadForm
import Mathlib

/-!
# The residual operator `T_N`: its kernel blocks

Li and Liu introduce the residual operator

    (T_N h)(s) = integral over Gamma_N of  E_N(s, conj z) / ((1+s)(1+conj z)) h(z) |dz|,

with `E_N = P_N - D_N - K_N` and

    P_N(s, conj z) = (2/phi) * sum over odd chi of g_chi(s) conj (g_chi(z)),
    g_chi(s)      = (L'/L)(1/2 + s, chi),
    D_N(w)        = sum over (n,N)=1 of Lambda(n)^2 n^(-1-w).

This file defines the two blocks that Mathlib can express today: `g_chi`
via the logarithmic derivative of Mathlib's Dirichlet `L`-function, and `P_N`
as the sum over the odd characters.  `D_N` is a Dirichlet series and is
defined as a `tsum`; its convergence is not proved here, and the model term
`K_N` (Li--Liu (2.11)--(2.12)) is not defined at all -- it is a sum of three
Beta integrals that the paper treats as a black box.
-/

open scoped BigOperators
open ArithmeticFunction

namespace BandCollapse

/-- **The Dirichlet series `g_chi` of the paper**: the logarithmic derivative
of the Dirichlet `L`-function at `1/2 + s`. -/
noncomputable def gchi (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ :=
  logDeriv (fun u : ℂ => DirichletCharacter.LFunction χ u) (1 / 2 + s)

/-- **The `P_N` block** of the residual operator: the character average of
`g_chi(s) conj (g_chi(z))` over the odd characters modulo `N`. -/
noncomputable def PN (N : ℕ) [NeZero N] (s z : ℂ) : ℂ := by
  classical
  exact (2 / (Nat.totient N : ℂ)) *
    ∑ χ : DirichletCharacter ℂ N,
      if χ.Odd then gchi N χ s * (starRingEnd ℂ) (gchi N χ z) else 0

/-- **The `D_N` block**: the diagonal Dirichlet series, as a `tsum` over the
integers coprime to `N`. -/
noncomputable def DN (N : ℕ) (w : ℂ) : ℂ :=
  ∑' n : {n : ℕ // Nat.Coprime n N},
    (vonMangoldt (n : ℕ) : ℂ) ^ 2 * (n : ℂ) ^ (-(1 + w))

/-- The kernel of `T_N`, the object the operator integrates against.

**Convention (Round 154).**  The second argument `z` is the paper's own `z`, and
the kernel is the paper's `E_N(s, conj z) / ((1 + s)(1 + conj z))` written out:
The second slot is the paper's `z`.  `PN N s z` is `P_N(s, conj z)` (the conjugation
of `g_chi(z)` is built into `PN`), `DN N (s + conj z)` is `D_N(s + conj z)`,
`K s (conj z)` is `K_N(s, conj z)`, and the weight is `(1 + s)(1 + conj z)`.

Why this matters: with the previous convention (`z` *was* the paper's `conj z`,
and the weight was `(1+s)(1+z)`), the `D` block of the quadratic form came out as
`-sum_n Lambda(n)^2/n * (conj H(n))^2` -- a **square**, not a modulus -- because
the outer conjugation of `TquadForm` then hit the kernel instead of the test
function.  With `conj z` inside the kernel, the same computation gives
`-sum_n Lambda(n)^2/n * K(n) * conj (K(n))`, i.e. the modulus, with no reality
hypothesis.  See `ContourDMirror.DquadForm_eq_tsum` and `hD_of_band`.

Getting this convention wrong is exactly the kind of slip the paper warns about
in its conventions section, so it is recorded explicitly. -/
noncomputable def kernel (N : ℕ) [NeZero N] (K : ℂ → ℂ → ℂ) (s z : ℂ) : ℂ :=
  (PN N s z - DN N (s + starRingEnd ℂ z) - K s (starRingEnd ℂ z))
    / ((1 + s) * (1 + starRingEnd ℂ z))

/-! ## The operator itself

The contour `Gamma_N` is two vertical lines, `alpha + i t` and `beta + i t`.
An element of the contour space is therefore a pair of functions of `t`, one
per line, and the operator is the sum of two one-dimensional integrals:

    (T_N h)(s) = sum over the two lines of
                   int_t E_N(s, conj (line + i t)) / ((1+s)(1+conj (line+it)))
                         * h_line(t) dt.

Defining it needs no analysis -- only the kernel and the one-dimensional
Lebesgue integral -- which is why the operator can exist as a Lean object
even though its boundedness (Li--Liu Proposition 5.3) is a black box. -/

/-- A contour element: one function of `t` per vertical line. -/
abbrev ContourFun :=
  (ℝ → ℂ) × (ℝ → ℂ)

/-- The point `sigma + i t` of the contour. -/
def onLine (sigma t : ℝ) : ℂ :=
  (sigma : ℂ) + t * Complex.I

/-- **The action of the residual operator** `T_N` at the point `s` of the
contour, against the contour element `h`.  The model term `K` is a parameter,
since Li--Liu only give it as a sum of three Beta integrals. -/
noncomputable def Tapply (N : ℕ) [NeZero N] (K : ℂ → ℂ → ℂ) (alpha beta : ℝ)
    (s : ℂ) (h : ContourFun) : ℂ :=
  (∫ t : ℝ, kernel N K s (onLine alpha t) * h.1 t)
    + (∫ t : ℝ, kernel N K s (onLine beta t) * h.2 t)

/-- **The quadratic form of `T_N`** on the contour: the pairing of the
operator's action with the element itself, summed over the two lines. -/
noncomputable def TquadForm (N : ℕ) [NeZero N] (K : ℂ → ℂ → ℂ)
    (alpha beta : ℝ) (h : ContourFun) : ℂ :=
  (∫ t : ℝ, (starRingEnd ℂ) (Tapply N K alpha beta (onLine alpha t) h) * h.1 t)
    + (∫ t : ℝ, (starRingEnd ℂ) (Tapply N K alpha beta (onLine beta t) h) * h.2 t)

/-- The `P_N` part of the same action, which is what Theorem 3.1 is about. -/
noncomputable def Papply (N : ℕ) [NeZero N] (alpha beta : ℝ)
    (s : ℂ) (h : ContourFun) : ℂ :=
  Tapply N (fun _ _ => 0) alpha beta s h

/-! ## The Euler-product side of `g_chi`

Theorem 3.1 passes from the Euler product to the arithmetic double sum by
expanding `L'/L` as a Dirichlet series and then shifting contours.  The
first ingredient is that `L(s, chi)` really is the naive Dirichlet series in
the half-plane `Re s > 1`; Mathlib has exactly that bridge
(`ZMod.LFunction_eq_LSeries`), and it is recorded here in the notation of
the paper. -/

/-- The same statement for the logarithmic derivative, which is the actual
object `g_chi`.  In the half-plane of absolute convergence
`-L'/L (s, chi) = sum_n Lambda(n) chi(n) n^(-s)`; this is the identity that
the paper's expansion starts from, and it is the point at which GRH becomes
relevant (the contour has to be shifted into the region where the series
converges and back, and only GRH guarantees no zero blocks the way).
Only the *statement* is recorded; the proof would need the Euler product in
Mathlib's `LSeries` framework, which Mathlib has for zeta but not yet for
general Dirichlet characters. -/
def LogDerivEulerExpansion (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) : Prop :=
  ∀ s : ℂ, 1 < s.re →
    logDeriv (fun u : ℂ => DirichletCharacter.LFunction χ u) s
      = -∑' n : ℕ, (vonMangoldt n : ℂ) * (χ (n : ZMod N)) / (n : ℂ) ^ s

/-- **`g_chi` is the logarithmic derivative at `1/2 + s`**, restated so that
the Euler expansion can be applied to it directly. -/
theorem gchi_eq_logDeriv {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ) :
    gchi N χ s
      = logDeriv (fun u : ℂ => DirichletCharacter.LFunction χ u) (1 / 2 + s) :=
  rfl

/-! ## Theorem 3.1, conditionally

The one step of Theorem 3.1 that is not formalized is the contour shift:
the passage from the Euler product to the arithmetic double sum, which
moves each contour to `Re s > 1/2` and back and uses `GRH(N)` to keep the
shifted contour clear of zeros.  Stated as a hypothesis, the rest of the
statement is machine-checked. -/

/-- **The contour-shift identity.**  The quadratic form of the `P_N` block
equals the arithmetic double sum over the two congruence classes.  This is the
conclusion of the Euler-product computation of Theorem 3.1; it is stated
as a hypothesis because the contour shift needs `GRH(N)`.

**The function `H` must depend on `h`.**  The line functional
`H(n) = ∫_Γ n^{-s} h(s)/(1+s) |ds|` depends on the test function `h`, and the
`P_N` quadratic form is expressed through it: the block is
`∑_{m,n} Λ(m)Λ(n)/√(mn) H(m) conj H(n) charFactor(m,n)`.  An earlier version of
this definition had `H : ℕ → ℂ` independent of `h`, which makes the right-hand
side constant in `h` while the left-hand side is quadratic in `h`; the identity
would then be false for every non-degenerate contour functional.  The correct
shape is `ContourFun → ℕ → ℂ`, and it is what `ContourQuadForm.P_block_eq_quadForm`
produces. -/
def PNQuadFormIdentity (N M : ℕ) [NeZero N]
    (quad : ContourFun → ℂ) (H : ContourFun → ℕ → ℂ) : Prop :=
  ∀ h : ContourFun, quad h = quadForm M (H h) (charFactorNat N)

/-- **Theorem 3.1, conditionally.**  Assume the contour-shift identity and
the band limit `2M < N`.  Then the quadratic form of `P_N` is the diagonal
sum over the integers coprime to `N`, which is the paper's
`sum_n Lambda(n)^2/n |H(n)|^2`.
The remaining ingredient of the paper's proof -- that `H(n)` vanishes for
`n > e^Xi` -- is what makes the sum finite; here it is built into the
statement by summing over `[1, M]`. -/
theorem PN_collapse {N M : ℕ} [NeZero N] (hN : 0 < N) (hM : 2 * M < N)
    (quad : ContourFun → ℂ) (H : ContourFun → ℕ → ℂ)
    (hshift : PNQuadFormIdentity N M quad H) (h : ContourFun) :
    quad h
      = ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
          (vonMangoldt m : ℂ) ^ 2 / (m : ℂ) * H h m * (starRingEnd ℂ) (H h m) := by
  rw [hshift h]
  exact quadForm_diagonal hN hM (H h)

/-- **The vanishing of the `K_N` block** (Theorem 3.2), as a hypothesis:
below `e^Xi < N^2/2` the model term contributes nothing to the quadratic
form.  The paper proves it from the three Beta identities of Hexagon, which
are not formalized. -/
def KNVanishes (quadK : ContourFun → ℂ) : Prop :=
  ∀ h : ContourFun, quadK h = 0

/-- **Corollary 3.3, conditionally.**  If the `P_N` shift identity holds,
`K_N` vanishes, and the `D_N` block agrees with `P_N` on the band-limited
class, then the quadratic form of `T_N = P_N - D_N - K_N` is zero there.
The agreement of `D_N` with `P_N` is the paper's observation that both equal
the same diagonal sum; the additivity of the quadratic form in the kernel is
taken as a hypothesis because it needs the integrability that Li--Liu
Proposition 5.3 supplies. -/
theorem T_quadForm_vanishes {N M : ℕ} [NeZero N] (hN : 0 < N) (hM : 2 * M < N)
    (quadP quadD quadK quadT : ContourFun → ℂ) (H : ContourFun → ℕ → ℂ)
    (hshift : PNQuadFormIdentity N M quadP H)
    (hD : ∀ h : ContourFun, quadD h
      = ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
          (vonMangoldt m : ℂ) ^ 2 / (m : ℂ) * H h m * (starRingEnd ℂ) (H h m))
    (hK : KNVanishes quadK)
    (hadd : ∀ h : ContourFun, quadT h = quadP h - quadD h - quadK h)
    (h : ContourFun) :
    quadT h = 0 := by
  rw [hadd h, PN_collapse hN hM quadP H hshift h, hD h, hK h]
  ring

end BandCollapse