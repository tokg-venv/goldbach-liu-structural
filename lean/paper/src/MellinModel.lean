import MellinInversion2
import Beta5

namespace BandCollapse

open MeasureTheory

/-!
# The model objects of Lemma 7.2, equation (7.8)

Li--Liu's conventions, taken from the PDF (docs/refs/LiLiu-conditional-Goldbach-2026-11.pdf):

* (2.5)  `Phi(u) = sqrt(u) * phi(u)`  -- note the SQUARE ROOT.  The OCR text file renders this
  as `Phi(u) = u phi(u)` because the radical glyph is detached from the `u`; `pdftotext
  -layout` shows the radical on the line above.  With the square root, (2.5) is consistent
  with the Lemma 7.2 sentence `insert Mellin inversion for phi(u) = u^(-1/2) Phi(u)`, which the
  OCR text also reproduces and which would otherwise contradict (2.5).
* (2.7)  `PhiTilde(s) = INT_0^inf Phi(u) u^(s-1) du = mellin Phi s`, and the inversion
  `Phi(u) = (1/2pi i) INT_(sigma) PhiTilde(s) u^(-s) ds = mellinInv sigma (mellin Phi) u`.
* (7.4)  `C0(y) = INT_0^inf phi(u) phi(u+y) du`, `J0(y) = INT_0^y phi(u) phi(y-u) du`,
  `H0 = 2 C0 - J0`;  `Htilde0 = mellin H0`.
* K_-(s,z) = B(1/2-s, s+z) + B(1/2-z, s+z) - B(1/2-s, 1/2-z)  -- `Kminus` in Kminus.lean.

The real-valued `C0`, `J0`, `H0`, `cphi` of Beta5.lean are reused; the only new object needed
is `PhiOf`, the companion weight `sqrt(u) * phi(u)` (as a complex-valued function so that
`mellin` applies to it).

Target of the remaining work (4b), stated for reference:

  mellin (fun y => (H0 phi y : C)) w
    = (1/(2*pi)) * INT t, mellin (PhiOf phi) (eta + t*I)
        * mellin (PhiOf phi) (w - (eta + t*I))
        * Kminus (eta + t*I) (w - (eta + t*I))   --  (7.8)
-/

/-- **The companion weight `Phi(u) = sqrt(u) phi(u)` of (2.5)**, as a complex-valued function.

`Real.sqrt` is used (not a complex power) so that the definition is total on `R`; together
with the support of `phi` this agrees with `u^(1/2) phi(u)` on `(0, inf)`. -/
noncomputable def PhiOf (φ : ℝ → ℝ) : ℝ → ℂ := fun u => ((Real.sqrt u : ℝ) : ℂ) * (φ u : ℂ)

/-- On the window, `PhiOf` is `u^(1/2) phi(u)`, i.e. the relation `phi = u^(-1/2) Phi` used in
the Lemma 7.2 derivation. -/
theorem PhiOf_eq_sqrt_mul {φ : ℝ → ℝ} {u : ℝ} (_hu : 0 < u) :
    PhiOf φ u = (Real.sqrt u : ℂ) * (φ u : ℂ) := rfl

/-- **`PhiOf` inherits the support of `phi`.** -/
theorem PhiOf_eq_zero_of_not_mem {φ : ℝ → ℝ} {u : ℝ} (h : u ∉ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp : ∀ x : ℝ, φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) : PhiOf φ u = 0 := by
  rcases eq_or_ne (φ u) 0 with h0 | h0
  · simp [PhiOf, h0]
  · exact absurd (hsupp u h0) h

end BandCollapse
