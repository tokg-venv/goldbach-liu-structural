import Plancherel3
import Mathlib

/-!
# The Schwartz route to the definability bridge for (5.3)

Mathlib's `L^2` Fourier transform is defined abstractly by
`extendOfIsometry`, so matching it with the pointwise transform needs a
density argument.  For Schwartz functions the library supplies the match as
`SchwartzMap.toLp_fourier_eq`; and `f_x = psi * exp (x .)` is Schwartz
whenever `psi` is smooth with compact support, because compact support
survives multiplication by the exponential.

This file proves that support statement, the first step of that route. -/

open MeasureTheory
open scoped FourierTransform

namespace BandCollapse

/-- **Compact support survives multiplication by `exp (x .)`**, stated as a
pointwise multiplication so that it matches `HasCompactSupport.mul_right`. -/
theorem hasCompactSupport_mul_exp {ψ : ℝ → ℂ} (hsupp : HasCompactSupport ψ)
    (x : ℝ) :
    HasCompactSupport ((ψ : ℝ → ℂ) * fun τ : ℝ => Complex.exp ((x : ℂ) * (τ : ℂ))) :=
  hsupp.mul_right

end BandCollapse