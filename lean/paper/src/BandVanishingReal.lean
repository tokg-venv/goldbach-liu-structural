import BandVanishingWeighted
import Mathlib

/-!
# Band-limited weighted vanishing at positive real scales

BandVanishingWeighted.Hweighted_eq_zero_of_integrable proves

  H(n) = ∫_t n^{-(σ+it)} g(t)/(1+σ+it) dt = 0   for  Real.exp Ξ < n

when g is integrable and band-limited with frequency support in [-Ξ, Ξ].
The scale n enters the argument only through log n = ξ, the frequency at
which the Fourier transform of g is evaluated, together with the constant
factor n^{-σ}.  Hence the same proof gives the vanishing at an arbitrary
**positive real scale** A:

  ∫_t A^{-(σ+it)} g(t)/(1+σ+it) dt = 0   for  Real.exp Ξ ≤ A.

Two points are worth recording.

* The real-scale hypothesis is *non-strict*, Real.exp Ξ ≤ A.  The Laplace
  representation 1/(1+σ+it) = ∫_0^∞ e^{-u(1+σ+it)} du shifts the frequency by
  u > 0, so at the endpoint A = Real.exp Ξ the shifted frequency
  log A + u = Ξ + u is still strictly outside the band; only the measure-zero
  slice u = 0 would see the boundary.  (This is in contrast with the
  unweighted functional HlineUnweighted, which needs Real.exp Ξ < A.)
* No regularity on g beyond Integrable g is needed: integrability supplies
  almost-everywhere strong measurability for the Fubini step, exactly as in
  the natural-n case.

Main statements:

* cpow_line_eq_real: the pointwise rewriting
  A^{-(σ+it)} = A^{-σ} exp(-i t log A) for A > 0;
* Hweighted_real_eq_zero: the vanishing in the explicit integral form;
* HweightedReal, HweightedReal_eq_zero: the same as a named functional;
* Hweighted_real_mul_eq_zero: the scale A = x * n with x > 0, n > 0, the form
  needed for the K-block Beta term scales;
* HcontourWeightedReal_eq_zero: the two-line contour version.

The proof is the natural-n proof of Hweighted_eq_zero_of_integrable with
Real.log A in place of Real.log n; the constant factor A^{-σ} is pulled out
of the integral.  The proof is complete, with no new axioms, no GRH and no
Lemma 3.4.
-/

open MeasureTheory Filter
open scoped Topology

namespace BandCollapse

/-! ## Rewriting the scale factor at a positive real scale -/

/-- **Pointwise rewriting at a positive real scale.**  For A > 0 and real
σ, t,

  A^{-(σ+it)} = A^{-σ} exp(-i t log A).

This is the real-scale analogue of cpow_line_eq. -/
lemma cpow_line_eq_real (σ t : ℝ) {A : ℝ} (hA : 0 < A) :
    (A : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))
      = (A : ℂ) ^ (-(σ : ℂ))
        * Complex.exp (-(Complex.I * ((Real.log A : ℂ) * (t : ℂ)))) := by
  have hA0 : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hlogc : Complex.log (A : ℂ) = (Real.log A : ℂ) :=
    (Complex.ofReal_log (x := A) hA.le).symm
  rw [Complex.cpow_def_of_ne_zero hA0, Complex.cpow_def_of_ne_zero hA0, hlogc,
    ← Complex.exp_add]
  congr 1
  ring

/-! ## The weighted vanishing at a positive real scale -/

/-- **The weighted band-limited vanishing at a positive real scale.**  If g is
integrable and band-limited with frequency support in [-Ξ, Ξ], if σ > -1, and
if Real.exp Ξ ≤ A, then

  ∫_t A^{-(σ+it)} g(t)/(1+σ+it) dt = 0.

The endpoint A = Real.exp Ξ is allowed because the Laplace representation of
the weight shifts the frequency by u > 0; see the module docstring. -/
theorem Hweighted_real_eq_zero {Ξ σ : ℝ} (hσ : -1 < σ) {A : ℝ} (hA : 0 < A)
    {g : ℝ → ℂ} (hg : Integrable g) (hb : FourierSupported Ξ g)
    (hAe : Real.exp Ξ ≤ A) :
    (∫ t : ℝ, (A : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) * g t
        / (1 + (σ : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
  set ξ : ℝ := Real.log A with hξdef
  have hξ : Ξ ≤ ξ := by
    rw [hξdef]
    simpa using (Real.log_le_log_iff (Real.exp_pos Ξ) hA).mpr hAe
  -- the joint kernel
  set F : ℝ → ℝ → ℂ := fun u t =>
    Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ))) *
      (g t * Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ)))) with hF
  -- domination by a product of integrable functions
  have hmaj : Integrable (fun z : ℝ × ℝ => Real.exp (-(1 + σ) * z.1) * ‖g z.2‖)
      ((volume.restrict (Set.Ioi 0)).prod volume) := by
    have h1 : Integrable (fun u : ℝ => Real.exp (-(1 + σ) * u))
        (volume.restrict (Set.Ioi 0)) :=
      integrableOn_exp_mul_Ioi (by linarith : -(1 + σ) < 0) 0
    have h2 : Integrable (fun t : ℝ => ‖g t‖) volume := hg.norm
    exact h1.mul_prod h2
  have hint : Integrable (Function.uncurry F) ((volume.restrict (Set.Ioi 0)).prod volume) := by
    refine Integrable.mono' hmaj ?_ ?_
    · have hc1 : Continuous (fun z : ℝ × ℝ =>
          Complex.exp (-((1 + (σ : ℂ)) * (z.1 : ℂ)))) := by fun_prop
      have hc2 : Continuous (fun z : ℝ × ℝ =>
          Complex.exp (-(Complex.I * (((ξ + z.1 : ℝ)) : ℂ) * (z.2 : ℂ)))) := by fun_prop
      have hg' : AEStronglyMeasurable (fun z : ℝ × ℝ => g z.2)
          ((volume.restrict (Set.Ioi 0)).prod volume) :=
        hg.aestronglyMeasurable.comp_snd
      exact hc1.aestronglyMeasurable.mul (hg'.mul hc2.aestronglyMeasurable)
    · filter_upwards with z
      obtain ⟨u, t⟩ := z
      have h1 : ‖Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ)))‖ = Real.exp (-(1 + σ) * u) := by
        simpa using norm_exp_neg_mul_complex (1 + (σ : ℂ)) u
      have h2 : ‖Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ)))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ))).re = 0 := by
          simp [Complex.mul_re, Complex.mul_im]
        rw [hre, Real.exp_zero]
      rw [Function.uncurry_apply_pair, hF, norm_mul, norm_mul, h1, h2, mul_one]
  have hswap := integral_integral_swap (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (ν := volume) (f := F) hint
  -- the inner u-integral reproduces the weight
  have hleft : (∫ t : ℝ, ∫ u : ℝ in Set.Ioi 0, F u t)
      = ∫ t : ℝ, g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))
          / (1 + (σ : ℂ) + (t : ℂ) * Complex.I) := by
    refine integral_congr_ae ?_
    filter_upwards with t
    have hpoint : ∀ u : ℝ, F u t
        = (g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))))
          * Complex.exp (-((1 + (σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) := by
      intro u
      simp only [hF]
      have hexp : Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ)))
            * Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ)))
          = Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))
            * Complex.exp (-((1 + (σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ)))
            * (g t * Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ))))
          = g t * (Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ)))
              * Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ)))) := by ring
        _ = g t * (Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))
              * Complex.exp (-((1 + (σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)))) := by rw [hexp]
        _ = (g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))))
              * Complex.exp (-((1 + (σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) := by ring
    calc ∫ u : ℝ in Set.Ioi 0, F u t
        = ∫ u : ℝ in Set.Ioi 0,
            (g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))))
              * Complex.exp (-((1 + (σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun u _ => hpoint u)
      _ = (g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))))
            * ∫ u : ℝ in Set.Ioi 0,
                Complex.exp (-((1 + (σ : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) := by
          rw [integral_const_mul]
      _ = (g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ))))
            * (1 + (σ : ℂ) + (t : ℂ) * Complex.I)⁻¹ := by
          rw [inv_one_add_eq_laplace σ hσ t]
      _ = g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))
            / (1 + (σ : ℂ) + (t : ℂ) * Complex.I) := by
          rw [div_eq_mul_inv]
  -- the inner t-integral vanishes
  have hright : (∫ t : ℝ, ∫ u : ℝ in Set.Ioi 0, F u t) = 0 := by
    rw [← hswap]
    have hzero : ∀ u ∈ Set.Ioi (0 : ℝ),
        (∫ t : ℝ, F u t) = 0 := by
      intro u hu
      have hu0 : (0 : ℝ) < u := hu
      have hfac : (∫ t : ℝ, F u t)
          = Complex.exp (-((1 + (σ : ℂ)) * (u : ℂ))) *
            (∫ t : ℝ, g t * Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ)))) := by
        simp only [hF]
        rw [integral_const_mul]
      rw [hfac]
      have hinner : (∫ t : ℝ, g t * Complex.exp (-(Complex.I * (((ξ + u : ℝ)) : ℂ) * (t : ℂ))))
          = 0 := by
        have hgt : Ξ < |ξ + u| := by
          have h1 : Ξ < ξ + u := by linarith
          exact lt_of_lt_of_le h1 (le_abs_self (ξ + u))
        exact hb _ hgt
      rw [hinner, mul_zero]
    calc ∫ u : ℝ in Set.Ioi 0, ∫ t : ℝ, F u t
        = ∫ u : ℝ in Set.Ioi 0, 0 := by
          refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => hzero u hu)
      _ = 0 := integral_zero _ _
  -- assemble
  rw [show (fun t : ℝ => (A : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) * g t
        / (1 + (σ : ℂ) + (t : ℂ) * Complex.I))
      = fun t : ℝ => (A : ℂ) ^ (-(σ : ℂ)) *
          (g t * Complex.exp (-(Complex.I * (ξ : ℂ) * (t : ℂ)))
            / (1 + (σ : ℂ) + (t : ℂ) * Complex.I)) from ?_]
  · rw [integral_const_mul, ← hleft, hright, mul_zero]
  · funext t
    rw [cpow_line_eq_real σ t hA, ← hξdef]
    ring_nf

/-- The weighted transform at a positive real scale, the real analogue of
Hweighted. -/
noncomputable def HweightedReal (σ : ℝ) (g : ℝ → ℂ) (A : ℝ) : ℂ :=
  ∫ t : ℝ, (A : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) * g t
    / (1 + (σ : ℂ) + (t : ℂ) * Complex.I)

/-- **The vanishing in named-functional form.** -/
theorem HweightedReal_eq_zero {Ξ σ : ℝ} (hσ : -1 < σ) {A : ℝ} (hA : 0 < A)
    {g : ℝ → ℂ} (hg : Integrable g) (hb : FourierSupported Ξ g)
    (hAe : Real.exp Ξ ≤ A) :
    HweightedReal σ g A = 0 := by
  unfold HweightedReal
  exact Hweighted_real_eq_zero hσ hA hg hb hAe

/-- **The scale A = x * n.**  If x > 0, n > 0, and Real.exp Ξ ≤ x * n, the
weighted functional vanishes at the real scale A = x * (n : ℝ).  This is the
form in which the K-block Beta term scales appear. -/
theorem Hweighted_real_mul_eq_zero {Ξ σ : ℝ} (hσ : -1 < σ) {x : ℝ} (hx : 0 < x)
    {g : ℝ → ℂ} (hg : Integrable g) (hb : FourierSupported Ξ g)
    {n : ℕ} (hn : 0 < n) (hAe : Real.exp Ξ ≤ x * (n : ℝ)) :
    (∫ t : ℝ, ((x * (n : ℝ) : ℝ) : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I)) * g t
        / (1 + (σ : ℂ) + (t : ℂ) * Complex.I)) = 0 := by
  have hA : (0 : ℝ) < x * (n : ℝ) := mul_pos hx (by exact_mod_cast hn)
  exact Hweighted_real_eq_zero hσ hA hg hb hAe

/-! ## The two-line contour at a positive real scale -/

/-- **H(A) on the full two-line contour** Γ_N = (α+iℝ) ⊔ (β+iℝ), at the
positive real scale A: the sum of the two line functionals. -/
noncomputable def HcontourWeightedReal (α β : ℝ) (gα gβ : ℝ → ℂ) (A : ℝ) : ℂ :=
  HweightedReal α gα A + HweightedReal β gβ A

/-- **Vanishing on Γ_N at a positive real scale.**  If both lines are
band-limited with the same radius Ξ, α, β > -1, and Real.exp Ξ ≤ A, the
contour functional vanishes. -/
theorem HcontourWeightedReal_eq_zero {Ξ α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {A : ℝ} (hA : 0 < A) {gα gβ : ℝ → ℂ} (hintα : Integrable gα)
    (hintβ : Integrable gβ) (hbα : FourierSupported Ξ gα)
    (hbβ : FourierSupported Ξ gβ) (hAe : Real.exp Ξ ≤ A) :
    HcontourWeightedReal α β gα gβ A = 0 := by
  unfold HcontourWeightedReal
  rw [HweightedReal_eq_zero hα hA hintα hbα hAe,
    HweightedReal_eq_zero hβ hA hintβ hbβ hAe, add_zero]

end BandCollapse
