import Hexagon
import Mathlib

/-!
# The Beta identities behind Li--Liu Lemma 4.1

The paper's proof of Theorem 6.1 cites `[LiLiu, Lemma 4.1, (4.2)]` for three
Beta integral identities, which the Hexagon note reproduces.  That source is
an unpublished preprint (Shandong University, 2026) with no arXiv identifier,
and its text is not available here -- so the *exact* form of (4.2) cannot be
stated faithfully, and nothing here pretends to.

What can be done is the elementary content: the Beta function and the three
standard identities that any such (4.2) is made of.  Mathlib has the Beta
integral and these identities, and they are recorded here in the paper's
notation, together with the scaling identity that connects `B(s,t)` to an
integral over an interval -- which is the shape the K-block actually uses.

This is a partial answer to the task 'formalize the three Beta identities of
Hexagon': the identities available in Mathlib are formalized; the specific
three cannot be, and the reason is recorded above. -/

open MeasureTheory

namespace BandCollapse

/-- **The Beta integral**, in the paper's notation. -/
noncomputable def Beta (s t : ℂ) : ℂ :=
  Complex.betaIntegral s t

/-- **Symmetry.** `B(s,t) = B(t,s)`. -/
theorem Beta_comm (s t : ℂ) : Beta s t = Beta t s := by
  unfold Beta
  exact (Complex.betaIntegral_symm s t).symm

/-- **The recurrence.**  `s B(s, t+1) = t B(s+1, t)`; this is the identity
that shifts the strip in the K-block. -/
theorem Beta_recurrence {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    s * Beta s (t + 1) = t * Beta (s + 1) t := by
  unfold Beta
  exact Complex.betaIntegral_recurrence hs ht

/-- **The Gamma formula** for the Beta integral. -/
theorem Beta_eq_Gamma {s t : ℂ} (hs : 0 < s.re) (ht : 0 < t.re) :
    Beta s t = Complex.Gamma s * Complex.Gamma t / Complex.Gamma (s + t) := by
  unfold Beta
  exact Complex.betaIntegral_eq_Gamma_mul_div s t hs ht

/-- **The scaling identity**, which is the form the K-block uses: the Beta
integral over `[0,a]` is `a^(s+t-1) B(s,t)`. -/
theorem Beta_scaled (s t : ℂ) {a : ℝ} (ha : 0 < a) :
    ∫ x in (0 : ℝ)..a, (x : ℂ) ^ (s - 1) * ((a : ℂ) - x) ^ (t - 1)
      = (a : ℂ) ^ (s + t - 1) * Beta s t := by
  unfold Beta
  exact Complex.betaIntegral_scaled s t ha

end BandCollapse
