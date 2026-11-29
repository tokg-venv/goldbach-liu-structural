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

end BandCollapse
