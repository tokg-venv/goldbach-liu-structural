import LiLiu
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

/-- The kernel of `T_N`, the object the operator integrates against. -/
noncomputable def kernel (N : ℕ) [NeZero N] (K : ℂ → ℂ → ℂ) (s z : ℂ) : ℂ :=
  (PN N s z - DN N (s + z) - K s z) / ((1 + s) * (1 + (starRingEnd ℂ) z))

end BandCollapse
