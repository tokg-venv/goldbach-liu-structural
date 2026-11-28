import Schwartz2
import Mathlib

/-!
# The weighted function is Schwartz

The weighted function `tau |-> psi tau * exp (x tau)` has compact support
(`Schwartz.hasCompactSupport_mul_exp`) and is smooth, so it is Schwartz.  The
regularity index is written `((top : ENat) : WithTop ENat)`, the form the
library's `HasCompactSupport.toSchwartzMap` expects. -/

open MeasureTheory
open scoped FourierTransform

namespace BandCollapse

/-- Smoothness at the regularity index `toSchwartzMap` uses. -/
theorem contDiff_mul_exp' {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) ψ) (x : ℝ) :
    ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
      ((ψ : ℝ → ℂ) * fun τ : ℝ => Complex.exp ((x : ℂ) * (τ : ℂ))) := by
  apply hψ.mul
  have h2 : ContDiff ℝ ((⊤ : ENat) : WithTop ENat)
      (fun τ : ℝ => (x : ℂ) * (τ : ℂ)) :=
    (contDiff_const (c := (x : ℂ))).mul Complex.ofRealCLM.contDiff
  exact Complex.contDiff_exp.comp h2

/-- **The weighted function is Schwartz.** -/
noncomputable def schwartzMulExp {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) ψ)
    (hsupp : HasCompactSupport ψ) (x : ℝ) : SchwartzMap ℝ ℂ :=
  (hasCompactSupport_mul_exp hsupp x).toSchwartzMap (contDiff_mul_exp' hψ x)

end BandCollapse