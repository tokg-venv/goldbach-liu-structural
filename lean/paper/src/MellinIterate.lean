import IntervalIBP2

namespace BandCollapse

open MeasureTheory

/-- **Two integrations by parts for the Mellin transform.**

  mellin Φ s = (s (s+1))⁻¹ · mellin Φ'' (s+2),

obtained by chaining `mellin_deriv_eq` twice.  Needed for the four-fold exchange in (7.8):
after integrating one Mellin factor out, the remaining one must decay faster than `1/|t|`.
No general k-fold induction is involved -- just the k = 2 instance. -/
theorem mellin_deriv_two {Φ : ℝ → ℂ} {s : ℂ} (hs : s ≠ 0) (hs1 : s + 1 ≠ 0)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hsupp' : ∀ x : ℝ, deriv Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (hdiff' : ∀ x : ℝ, HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x)
    (hcd' : Continuous (deriv (deriv Φ))) :
    mellin Φ s = (1 / (s * (s + 1))) * mellin (deriv (deriv Φ)) (s + 2) := by
  rw [mellin_deriv_eq hs hsupp hdiff hcd,
    mellin_deriv_eq (Φ := deriv Φ) (s := s + 1) hs1 hsupp' hdiff' hcd',
    show s + 1 + 1 = s + 2 by ring]
  field_simp
  ring

end BandCollapse
