import Operator
import Mathlib

/-!
# Band-limited test functions and the vanishing of `H(n)`

Theorem 3.1 of the note needs one analytic fact about the test function: the
transform

  `H(n) = ∫_{Gamma_N} n^{-s} conj (h s) / (1 + s) |ds|`

vanishes for `n > e^Xi`, so that only finitely many `n` contribute and the
arithmetic sum collapses to a finite diagonal.

On a vertical line `s = sigma + i t` the factor `n^{-s}` is
`n^{-sigma} * exp (-i t log n)`, so `H(n)` is the Fourier transform of the
contour function evaluated at frequency `log n`.  This module records the
resulting vanishing in the two forms that are used.

* `BandVanishing.HlineUnweighted` is `∫ t, n^{-(sigma+it)} g t`;
  `HlineUnweighted_eq_zero` proves it vanishes when `g` has frequency support
  in `[-Xi, Xi]` and `e^Xi < n`.
* `BandVanishing.Hweighted` is `∫ t, n^{-(sigma+it)} g t / (1+sigma+it)`,
  the paper's `H(n)` on one line.  `Hweighted_eq_zero` proves the same
  vanishing when the *weighted* function `t ↦ g t/(1+sigma+it)` has frequency
  support in `[-Xi, Xi]`.

The second hypothesis is the precise interface through which the paper's
band-limit condition on `h` is used: the weight `1/(1+s)` is not itself
band-limited as a function of `t`.  The paper's argument expands
`1/(1+s) = ∫_0^∞ e^{-u(1+s)} du` and uses that the shift `u >= 0` preserves
the vanishing at positive frequencies; that expansion and the Fubini step are
not formalised here, and this is recorded as the remaining analytic gap.

Nothing here uses GRH, and nothing here depends on Lemma 3.4.
-/

open MeasureTheory

namespace BandCollapse

/-- The Fourier transform, in `t`, of a function on a vertical line. -/
noncomputable def lineFourier (g : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ∫ t : ℝ, g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))

/-- **Frequency support in `[-Xi, Xi]`**, stated as the vanishing of every
Fourier integral outside the band. -/
def FourierSupported (Ξ : ℝ) (g : ℝ → ℂ) : Prop :=
  ∀ ξ : ℝ, Ξ < |ξ| → lineFourier g ξ = 0

/-- The unweighted transform `H(n)` on one vertical line. -/
noncomputable def HlineUnweighted (σ : ℝ) (g : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ t : ℝ, (n : ℂ) ^ (-(σ + t * Complex.I)) * g t

/-- The weighted transform, i.e. the paper's `H(n)` on one line (the weight
`1/(1+s)` of the contour measure is included). -/
noncomputable def Hweighted (σ : ℝ) (g : ℝ → ℂ) (n : ℕ) : ℂ :=
  ∫ t : ℝ, (n : ℂ) ^ (-(σ + t * Complex.I)) * g t / (1 + (σ : ℂ) + t * Complex.I)

/-- Pointwise rewriting of `n^{-(sigma + it)}` as
`n^{-sigma} * exp (-i t log n)`. -/
lemma cpow_line_eq (σ t : ℝ) {n : ℕ} (hn : 0 < n) :
    (n : ℂ) ^ (-(σ + t * Complex.I))
      = (n : ℂ) ^ (-σ : ℂ) * Complex.exp (-(Complex.I * ((Real.log (n : ℝ) : ℂ) * (t : ℂ)))) := by
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hlogc : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    simpa using Complex.ofReal_log (x := (n : ℝ)) (by exact_mod_cast hn.le)
  rw [Complex.cpow_def_of_ne_zero hn0, Complex.cpow_def_of_ne_zero hn0, hlogc, ← Complex.exp_add]
  congr 1
  ring

/-- **The unweighted band-limited vanishing.**  If `g` has frequency support
in `[-Xi, Xi]` and `e^Xi < n`, then `HlineUnweighted sigma g n = 0`. -/
theorem HlineUnweighted_eq_zero {Ξ σ : ℝ} {g : ℝ → ℂ} (hΞ : 0 < Ξ)
    (hg : FourierSupported Ξ g) {n : ℕ} (hn : Real.exp Ξ < (n : ℝ)) :
    HlineUnweighted σ g n = 0 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos Ξ) hn
  have hn1 : 1 < (n : ℝ) := by
    have h1 : (1 : ℝ) < Real.exp Ξ := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hΞ
    linarith
  have hlog : Ξ < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hnpos).mpr hn
  have habs : Ξ < |Real.log (n : ℝ)| := by
    rwa [abs_of_pos (Real.log_pos hn1)]
  have hfreq : lineFourier g (Real.log (n : ℝ)) = 0 := hg _ habs
  have hpoint : ∀ t : ℝ, (n : ℂ) ^ (-(σ + t * Complex.I)) * g t
      = (n : ℂ) ^ (-σ : ℂ) *
          (g t * Complex.exp (-(Complex.I * ((Real.log (n : ℝ) : ℂ)) * (t : ℂ)))) := by
    intro t
    rw [cpow_line_eq σ t (by exact_mod_cast hnpos)]
    ring
  unfold HlineUnweighted
  rw [show (fun t : ℝ => (n : ℂ) ^ (-(σ + t * Complex.I)) * g t)
      = fun t : ℝ => (n : ℂ) ^ (-σ : ℂ) *
          (g t * Complex.exp (-(Complex.I * ((Real.log (n : ℝ) : ℂ)) * (t : ℂ)))) from
        funext hpoint]
  rw [integral_const_mul]
  have : (∫ t : ℝ, g t * Complex.exp (-(Complex.I * ((Real.log (n : ℝ) : ℂ)) * (t : ℂ))))
      = lineFourier g (Real.log (n : ℝ)) := rfl
  rw [this, hfreq, mul_zero]

/-- **The weighted band-limited vanishing.**  If the weighted function
`t ↦ g t / (1 + sigma + i t)` has frequency support in `[-Xi, Xi]` and
`e^Xi < n`, then `Hweighted sigma g n = 0`. -/
theorem Hweighted_eq_zero {Ξ σ : ℝ} {g : ℝ → ℂ} (hΞ : 0 < Ξ)
    (hg : FourierSupported Ξ (fun t => g t / (1 + (σ : ℂ) + t * Complex.I)))
    {n : ℕ} (hn : Real.exp Ξ < (n : ℝ)) :
    Hweighted σ g n = 0 := by
  have hnpos : (0 : ℝ) < (n : ℝ) := lt_trans (Real.exp_pos Ξ) hn
  have hn1 : 1 < (n : ℝ) := by
    have h1 : (1 : ℝ) < Real.exp Ξ := by
      rw [← Real.exp_zero]
      exact Real.exp_lt_exp.mpr hΞ
    linarith
  have hlog : Ξ < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hnpos).mpr hn
  have habs : Ξ < |Real.log (n : ℝ)| := by
    rwa [abs_of_pos (Real.log_pos hn1)]
  have hfreq : lineFourier (fun t => g t / (1 + (σ : ℂ) + t * Complex.I))
      (Real.log (n : ℝ)) = 0 := hg _ habs
  have hpoint : ∀ t : ℝ, (n : ℂ) ^ (-(σ + t * Complex.I)) * g t
        / (1 + (σ : ℂ) + t * Complex.I)
      = (n : ℂ) ^ (-σ : ℂ) *
          ((g t / (1 + (σ : ℂ) + t * Complex.I)) *
            Complex.exp (-(Complex.I * ((Real.log (n : ℝ) : ℂ)) * (t : ℂ)))) := by
    intro t
    rw [cpow_line_eq σ t (by exact_mod_cast hnpos)]
    ring
  unfold Hweighted
  rw [show (fun t : ℝ => (n : ℂ) ^ (-(σ + t * Complex.I)) * g t
        / (1 + (σ : ℂ) + t * Complex.I))
      = fun t : ℝ => (n : ℂ) ^ (-σ : ℂ) *
          ((g t / (1 + (σ : ℂ) + t * Complex.I)) *
            Complex.exp (-(Complex.I * ((Real.log (n : ℝ) : ℂ)) * (t : ℂ)))) from
        funext hpoint]
  rw [integral_const_mul]
  have : (∫ t : ℝ, (g t / (1 + (σ : ℂ) + t * Complex.I)) *
        Complex.exp (-(Complex.I * ((Real.log (n : ℝ) : ℂ)) * (t : ℂ))))
      = lineFourier (fun t => g t / (1 + (σ : ℂ) + t * Complex.I))
          (Real.log (n : ℝ)) := rfl
  rw [this, hfreq, mul_zero]

end BandCollapse
