import Mathlib

/-!
# Proposition 4.4: the Gamma factor X_1 is holomorphic on the strip

Li--Liu's formula (2.12) writes `K_N` as a product of zeta, a Dirichlet
polynomial and the Gamma ratio

  X_1(s) = Gamma((3/2 - s)/2) / Gamma((3/2 + s)/2).

The Gamma factors are the only part with moving poles, and on `0 < Re s < 3/2`
neither has one: the numerator's poles are at `s = 3/2 + 2m` and the
denominator's at `s = -3/2 - 2m`, both outside the strip.  The denominator is
also nonzero because Gamma has no zeros. -/

open MeasureTheory

namespace BandCollapse

/-- The Gamma ratio of formula (2.12). -/
noncomputable def X1 (s : ℂ) : ℂ :=
  Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)

/-- **`X_1` is holomorphic on the strip `0 < Re s < 3/2`.** -/
theorem X1_differentiableAt {s : ℂ} (h1 : 0 < s.re) (h2 : s.re < 3 / 2) :
    DifferentiableAt ℂ X1 s := by
  have hnum : ∀ m : ℕ, (3 / 2 - s) / 2 ≠ -(m : ℂ) := by
    intro m hcontra
    have hre := congrArg Complex.re hcontra
    simp only [Complex.div_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.natCast_re, Complex.natCast_im,
      Complex.normSq_ofReal] at hre
    norm_num at hre
    nlinarith
  have hden : ∀ m : ℕ, (3 / 2 + s) / 2 ≠ -(m : ℂ) := by
    intro m hcontra
    have hre := congrArg Complex.re hcontra
    simp only [Complex.div_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.neg_re, Complex.natCast_re, Complex.natCast_im,
      Complex.normSq_ofReal] at hre
    norm_num at hre
    nlinarith
  unfold X1
  have hfun1 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma ((3 / 2 - s) / 2)) s :=
    (Complex.differentiableAt_Gamma _ hnum).comp s
      (((differentiableAt_const (c := (3 / 2 : ℂ))).sub differentiableAt_id).div_const 2)
  have hfun2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma ((3 / 2 + s) / 2)) s :=
    (Complex.differentiableAt_Gamma _ hden).comp s
      (((differentiableAt_const (c := (3 / 2 : ℂ))).add differentiableAt_id).div_const 2)
  exact hfun1.div hfun2 (Complex.Gamma_ne_zero hden)

end BandCollapse