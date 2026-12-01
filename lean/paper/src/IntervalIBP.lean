import Beta5

namespace BandCollapse

/-- `x |-> x^s` is continuous on the weight window.  This is
`Complex.continuousAt_ofReal_cpow_const`, which needs only `x != 0` (or `Re s > 0`) and
therefore does not require `s != 0` -- unlike the *derivative* statement. -/
theorem continuousOn_cpow_window (s : ℂ) :
    ContinuousOn (fun t : ℝ => (t : ℂ) ^ s) (Set.uIcc (1 / 3 : ℝ) (2 / 3)) := by
  have hle : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
  intro x hx
  rw [Set.uIcc_of_le hle] at hx
  exact (Complex.continuousAt_ofReal_cpow_const x s
    (Or.inr (ne_of_gt (by linarith [hx.1] : (0:ℝ) < x)))).continuousWithinAt

open MeasureTheory in
/-- **Interval integration by parts for the Mellin kernel.**  On the weight window,

  ∫_{1/3}^{2/3} s t^(s-1) Φ t dt = -∫_{1/3}^{2/3} t^s Φ' t dt.

This is `intervalIntegral.integral_deriv_mul_eq_sub` with u t = t^s and v = Φ; the boundary
terms vanish because Φ is zero at both endpoints.  Working on the window rather than the
line is the point of the round-29 route change: here x^s is genuinely continuous, so the
principal-branch obstruction of round 28 does not appear. -/
theorem interval_ibp_cpow {Φ : ℝ → ℂ} {s : ℂ} (hs : s ≠ 0)
    (hdiff : ∀ x : ℝ, HasDerivAt Φ (deriv Φ x) x)
    (hcd : Continuous (deriv Φ))
    (h0 : Φ (1 / 3) = 0) (h1 : Φ (2 / 3) = 0) :
    ∫ t in (1 / 3 : ℝ)..(2 / 3), s * (t : ℂ) ^ (s - 1) * Φ t
      = -∫ t in (1 / 3 : ℝ)..(2 / 3), (t : ℂ) ^ s * deriv Φ t := by
  have hle : (1 / 3 : ℝ) ≤ 2 / 3 := by norm_num
  have hderiv : ∀ x ∈ Set.uIcc (1 / 3 : ℝ) (2 / 3),
      HasDerivAt (fun t : ℝ => (t : ℂ) ^ s) (s * (x : ℂ) ^ (s - 1)) x := by
    intro x hx
    rw [Set.uIcc_of_le hle] at hx
    exact hasDerivAt_ofReal_cpow_const (ne_of_gt (by linarith [hx.1] : (0:ℝ) < x)) hs
  have hderivΦ : ∀ x ∈ Set.uIcc (1 / 3 : ℝ) (2 / 3), HasDerivAt Φ (deriv Φ x) x :=
    fun x _ => hdiff x
  have hcont1 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (s - 1))
      (Set.uIcc (1 / 3 : ℝ) (2 / 3)) := continuousOn_cpow_window (s - 1)
  have hcont2 : ContinuousOn (fun t : ℝ => (t : ℂ) ^ s) (Set.uIcc (1 / 3 : ℝ) (2 / 3)) :=
    continuousOn_cpow_window s
  have hcontΦ : ContinuousOn Φ (Set.uIcc (1 / 3 : ℝ) (2 / 3)) :=
    fun x _ => (hdiff x).continuousAt.continuousWithinAt
  have hcontdΦ : ContinuousOn (deriv Φ) (Set.uIcc (1 / 3 : ℝ) (2 / 3)) :=
    hcd.continuousOn
  have hint1 : IntervalIntegrable (fun t : ℝ => s * (t : ℂ) ^ (s - 1)) volume
      (1 / 3) (2 / 3) := (hcont1.const_mul s).intervalIntegrable
  have hint2 : IntervalIntegrable (deriv Φ) volume (1 / 3) (2 / 3) :=
    hcontdΦ.intervalIntegrable
  have hA : IntervalIntegrable (fun t : ℝ => s * (t : ℂ) ^ (s - 1) * Φ t) volume
      (1 / 3) (2 / 3) := ((hcont1.const_mul s).mul hcontΦ).intervalIntegrable
  have hB : IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ s * deriv Φ t) volume
      (1 / 3) (2 / 3) := (hcont2.mul hcontdΦ).intervalIntegrable
  have h := intervalIntegral.integral_deriv_mul_eq_sub hderiv hderivΦ hint1 hint2
  simp only [h0, h1, mul_zero, sub_zero] at h
  rw [intervalIntegral.integral_add hA hB] at h
  exact eq_neg_of_add_eq_zero_left h


/-- **`Φ'` vanishes off the window.**  `Φ` is zero on a neighbourhood of every point outside
`[1/3, 2/3]`, so its derivative vanishes there too.  This is what lets the half-line Mellin
integral of `Φ'` be replaced by an interval integral. -/
theorem deriv_eq_zero_off_window {Φ : ℝ → ℂ}
    (hsupp : ∀ x : ℝ, Φ x ≠ 0 → x ∈ Set.Ioo (1 / 3 : ℝ) (2 / 3)) {x : ℝ}
    (hx : x ∉ Set.Icc (1 / 3 : ℝ) (2 / 3)) : deriv Φ x = 0 := by
  have hleft : ∀ y : ℝ, y < 1 / 3 → Φ y = 0 := fun y hy =>
    eq_zero_of_not_mem_window hsupp (by rintro ⟨h1, -⟩; linarith)
  have hright : ∀ y : ℝ, 2 / 3 < y → Φ y = 0 := fun y hy =>
    eq_zero_of_not_mem_window hsupp (by rintro ⟨-, h2⟩; linarith)
  have hcases : x < 1 / 3 ∨ 2 / 3 < x := by
    by_contra h
    push Not at h
    exact hx ⟨h.1, h.2⟩
  rcases hcases with h | h
  · have hev : Φ =ᶠ[nhds x] (fun _ => 0) := by
      filter_upwards [isOpen_Iio.mem_nhds h] with y hy
      exact hleft y hy
    rw [hev.deriv_eq, deriv_const]
  · have hev : Φ =ᶠ[nhds x] (fun _ => 0) := by
      filter_upwards [isOpen_Ioi.mem_nhds h] with y hy
      exact hright y hy
    rw [hev.deriv_eq, deriv_const]



open MeasureTheory in
/-- **Collapsing a half-line integral to an interval.**  If `F` vanishes on `x ≤ 0`, on
`(0, a]` and on `(b, ∞)`, then

  ∫_{x>0} F x dx = ∫_a^b F x dx.

This is the bridge between the half-line definition of `mellin` and the interval form on
which the integration by parts is done.  The route is the indicator one: pointwise
`F = 1_{(a,b]} F` on `(0,∞)`, then `integral_indicator` twice, using
`(0,∞) ∩ (a,b] = (a,b]` which holds because `a ≥ 0`. -/
theorem integral_Ioi_eq_interval {F : ℝ → ℂ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (_hneg : ∀ x : ℝ, x ≤ 0 → F x = 0)
    (hleft : ∀ x : ℝ, 0 < x → x ≤ a → F x = 0)
    (hright : ∀ x : ℝ, b < x → F x = 0) :
    ∫ x in Set.Ioi (0 : ℝ), F x = ∫ x in a..b, F x := by
  have hpt : ∀ x ∈ Set.Ioi (0 : ℝ), F x = (Set.Ioc a b).indicator F x := by
    intro x hx
    by_cases h : x ∈ Set.Ioc a b
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      by_cases hxa : x ≤ a
      · exact hleft x hx hxa
      · push Not at hxa
        have hbx : b < x := by
          by_contra hb
          push Not at hb
          exact h ⟨by linarith [Set.mem_Ioi.mp hx], hb⟩
        exact hright x hbx
  have h1 : ∫ x in Set.Ioi (0 : ℝ), F x
      = ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc a b).indicator F x :=
    setIntegral_congr_fun measurableSet_Ioi hpt
  have h2 : ∫ x in Set.Ioi (0 : ℝ), (Set.Ioc a b).indicator F x
      = ∫ x in Set.Ioc a b, F x := by
    have hset : Set.Ioi (0 : ℝ) ∩ Set.Ioc a b = Set.Ioc a b := by
      ext y
      constructor
      · rintro ⟨-, h⟩
        exact h
      · intro h
        exact ⟨lt_of_le_of_lt ha h.1, h⟩
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    rw [Set.indicator_indicator, hset, MeasureTheory.integral_indicator measurableSet_Ioc]
  rw [h1, h2, intervalIntegral.integral_of_le hab]



end BandCollapse
