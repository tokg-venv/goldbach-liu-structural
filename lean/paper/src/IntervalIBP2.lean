import IntervalIBP

namespace BandCollapse

open MeasureTheory in
/-- **Collapsing a half-line integral to an interval, with a.e. hypotheses.**  If `F` agrees
a.e. with `1_{(a,b]} F`, then

  ∫_{x>0} F x dx = ∫_a^b F x dx.

This is `integral_Ioi_eq_interval` with the pointwise vanishing hypotheses replaced by a.e.
agreement, which is what the endpoint obstruction of rounds 34-36 requires: `Φ'` need not
vanish at the boundary of the weight window, but a single point does not matter. -/
theorem integral_Ioi_eq_interval_ae {F : ℝ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hae : F =ᵐ[volume] (Set.Ioc a b).indicator F) :
    ∫ x in Set.Ioi (0 : ℝ), F x = ∫ x in a..b, F x := by
  have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioc a b = Set.Ioc a b := by
    ext y
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨lt_of_le_of_lt ha h.1, h⟩
  rw [show (∫ x in Set.Ioi (0 : ℝ), F x)
      = ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc a b).indicator F x from
    MeasureTheory.setIntegral_congr_ae measurableSet_Ioi (hae.mono (fun x hx _ => hx))]
  rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
  rw [Set.indicator_indicator, hset, MeasureTheory.integral_indicator measurableSet_Ioc]
  rw [intervalIntegral.integral_of_le hab]


open MeasureTheory in
/-- **`mellin Φ` is an integral over the weight window** (a.e. form). -/
theorem mellin_eq_interval_ae {Φ : ℝ → ℂ} {s : ℂ}
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    mellin Φ s = ∫ t in (1 / 3 : ℝ)..(2 / 3), (t : ℂ) ^ (s - 1) * Φ t := by
  have ha : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hab : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
  have hsuppI : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) :=
    fun x hx => ⟨(hsupp x hx).1.le, (hsupp x hx).2.le⟩
  have hae : (fun t : ℝ => (t : ℂ) ^ (s - 1) * Φ t)
      =ᵐ[volume] (Set.Ioc (1 / 3 : ℝ) (2 / 3)).indicator
          (fun t : ℝ => (t : ℂ) ^ (s - 1) * Φ t) := by
    refine Filter.Eventually.of_forall (fun x => ?_)
    by_cases hmem : x ∈ Set.Ioc (1 / 3 : ℝ) (2 / 3)
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have hxnot : x ∉ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
        rintro ⟨h1, h2⟩
        exact hmem ⟨h1, h2.le⟩
      show (x : ℂ) ^ (s - 1) * Φ x = 0
      rw [eq_zero_of_not_mem_window hsupp hxnot, mul_zero]
  have hbridge := integral_Ioi_eq_interval_ae
    (F := fun t : ℝ => (t : ℂ) ^ (s - 1) * Φ t) ha hab hae
  unfold mellin
  simp only [smul_eq_mul]
  exact hbridge




open MeasureTheory in
/-- **`mellin (deriv Φ)` is an integral over the weight window** (a.e. form).  The exceptional
point is `1/3`: `2/3` lies in `(1/3, 2/3]` but `1/3` does not, and `deriv Φ` need not vanish
there.  One point is a null set, which is exactly why the a.e. form of the bridge is what
makes this work. -/
theorem mellin_deriv_eq_interval_ae {Φ : ℝ → ℂ} {s : ℂ}
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    mellin (deriv Φ) (s + 1)
      = ∫ t in (1 / 3 : ℝ)..(2 / 3), (t : ℂ) ^ s * deriv Φ t := by
  have ha : (0 : ℝ) ≤ 1 / 3 := by norm_num
  have hab : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 / 3 := by
    rw [MeasureTheory.ae_iff]
    simp
  have hae : (fun t : ℝ => (t : ℂ) ^ s * deriv Φ t)
      =ᵐ[volume] (Set.Ioc (1 / 3 : ℝ) (2 / 3)).indicator
          (fun t : ℝ => (t : ℂ) ^ s * deriv Φ t) := by
    refine hne.mono (fun x hx => ?_)
    by_cases hmem : x ∈ Set.Ioc (1 / 3 : ℝ) (2 / 3)
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]
      have hxnot : x ∉ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
        rintro ⟨h1, h2⟩
        exact hmem ⟨lt_of_le_of_ne h1 (Ne.symm hx), h2⟩
      show (x : ℂ) ^ s * deriv Φ x = 0
      rw [deriv_eq_zero_off_window hsupp hxnot, mul_zero]
  have hbridge := integral_Ioi_eq_interval_ae
    (F := fun t : ℝ => (t : ℂ) ^ s * deriv Φ t) ha hab hae
  unfold mellin
  have hsub : ((s + 1) - 1 : ℂ) = s := by ring
  simp only [smul_eq_mul, hsub]
  exact hbridge




open MeasureTheory in
/-- **Mellin integration by parts.**  For a smooth weight supported in `(1/3, 2/3)` and
`s ≠ 0`,

  mellin Φ s = -(1/s) * mellin (deriv Φ) (s+1).

This is the identity behind both the convergence of the (7.8) contour integral and the decay
(7.9).  Iterating it `k` times writes `mellin Φ` as `s^(-k)` times the Mellin transform of
the `k`-th derivative, so a `C^k` weight gives polynomial decay in `|Im s|`. -/
theorem mellin_deriv_eq {Φ : ℝ → ℂ} {s : ℂ} (hs : s ≠ 0)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ)) :
    mellin Φ s = -(1 / s) * mellin (deriv Φ) (s + 1) := by
  have hw0 : Φ (1 / 3) = 0 := (window_endpoint_eq_zero hsupp).1
  have hw1 : Φ (2 / 3) = 0 := (window_endpoint_eq_zero hsupp).2
  have hibp := interval_ibp_cpow hs hdiff hcd hw0 hw1
  have hmain : s * ∫ t in (1 / 3 : ℝ)..(2 / 3), (t : ℂ) ^ (s - 1) * Φ t
      = -∫ t in (1 / 3 : ℝ)..(2 / 3), (t : ℂ) ^ s * deriv Φ t := by
    rw [← intervalIntegral.integral_const_mul]
    simpa [mul_assoc] using hibp
  have hB : -(s * ∫ t in (1 / 3 : ℝ)..(2 / 3), (t : ℂ) ^ (s - 1) * Φ t)
      = ∫ t in (1 / 3 : ℝ)..(2 / 3), (t : ℂ) ^ s * deriv Φ t := by
    rw [hmain]
    ring
  rw [mellin_eq_interval_ae hsupp, mellin_deriv_eq_interval_ae (Φ := Φ) (s := s) hsupp, ← hB]
  field_simp




/-- **A closed support inside the open window forces the derivative to vanish off the window.**

`tsupport Φ ⊆ Ioo (1/3) (2/3)` says Φ is zero on a *neighbourhood* of every point outside the
window, not merely at those points.  So the derivative vanishes there too, which is what the
iteration of `mellin_deriv_eq` needs: the second step applies the identity to `deriv Φ`, and
that requires `support (deriv Φ) ⊆ Ioo`. -/
theorem deriv_support_window {Φ : ℝ → ℂ}
    (hts : tsupport Φ ⊆ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    ∀ x : ℝ, x ∉ Set.Ioo (1 / 3 : ℝ) (2 / 3) → deriv Φ x = 0 := by
  intro x hx
  have hxs : x ∉ tsupport Φ := fun h => hx (hts h)
  have hev : Φ =ᶠ[nhds x] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hxs
  rw [hev.deriv_eq, deriv_const]




/-- **The closed support stays inside the open window under differentiation.**  This is what
lets `mellin_deriv_eq` be iterated: each step applies the identity to the next derivative,
which needs the same support hypothesis, and `tsupport ⊆ Ioo` is preserved because a
function vanishing on a neighbourhood of the boundary has derivatives vanishing there too. -/
theorem tsupport_deriv_subset {Φ : ℝ → ℂ}
    (hts : tsupport Φ ⊆ Set.Ioo (1 / 3 : ℝ) (2 / 3)) :
    tsupport (deriv Φ) ⊆ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
  intro x hx
  by_contra hmem
  have hxs : x ∉ tsupport Φ := fun h => hmem (hts h)
  have hev : Φ =ᶠ[nhds x] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hxs
  have hev2 : deriv Φ =ᶠ[nhds x] (fun _ => 0) := by
    have hy : ∀ᶠ y in nhds x, Φ =ᶠ[nhds y] (fun _ => 0) := hev.eventually_nhds
    filter_upwards [hy] with y hyy
    rw [hyy.deriv_eq, deriv_const]
  exact absurd hx (notMem_tsupport_iff_eventuallyEq.mpr hev2)




/-- **The closed support stays inside the window for every derivative.**  Iterating
`tsupport_deriv_subset` gives the support hypothesis at each step of the Mellin IBP
iteration. -/
theorem tsupport_iterate_deriv_subset {Φ : ℝ → ℂ}
    (hts : tsupport Φ ⊆ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (n : ℕ) :
    tsupport ((deriv^[n]) Φ) ⊆ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
  induction n with
  | zero => simpa using hts
  | succ k ih =>
    have h : (deriv^[k + 1]) Φ = deriv ((deriv^[k]) Φ) :=
      Function.iterate_succ_apply' deriv k Φ
    rw [h]
    exact tsupport_deriv_subset ih

/-- **The support hypothesis in the `support` form needed by `mellin_deriv_eq`.** -/
theorem support_iterate_deriv_subset {Φ : ℝ → ℂ}
    (hts : tsupport Φ ⊆ Set.Ioo (1 / 3 : ℝ) (2 / 3)) (n : ℕ) :
    ∀ x : ℝ, ((deriv^[n]) Φ) x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3) := by
  have h := tsupport_iterate_deriv_subset hts n
  intro x hx
  exact h (subset_tsupport _ hx)




/-- **The `k = 1` decay in norm form.**  One integration by parts already gives the bound
that the (7.8) contour integral needs: `mellin Φ` is `|s|^{-1}` times a Mellin transform of
the compactly supported derivative.  Two such factors give `|t|^{-2}`, which is integrable
along a vertical line, so the full `k`-fold iteration is not needed for convergence -- only
for the sharper `(1+|t|)^{-6}` of (7.9). -/
theorem mellin_deriv_decay_one {Φ : ℝ → ℂ} {s : ℂ} (hs : s ≠ 0)
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3))
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ)) :
    ‖mellin Φ s‖ = ‖s‖⁻¹ * ‖mellin (deriv Φ) (s + 1)‖ := by
  rw [mellin_deriv_eq hs hsupp hdiff hcd, norm_mul, norm_neg]
  congr 1
  simp



end BandCollapse
