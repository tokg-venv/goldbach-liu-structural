import Lemma34Identity
import ConditionalGoldbach.Proofs.CharacterGrowth

/-! # A single logarithm, uniform in modulus, on a compact positive strip -/

set_option autoImplicit false
noncomputable section
open ConditionalGoldbach Complex Metric Set
namespace BandCollapse

/-- On any compact positive strip, the constant in the logarithmic derivative
bound is independent of the modulus and character. The zero-free disk stays
to the right of the critical line and its center has real part at least three. -/
theorem gchi_uniform_log {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N], ∀ χ : DirichletCharacter ℂ N, χ ≠ 1 →
      ∀ σ ∈ Icc a b, ∀ t : ℝ, ‖gchi N χ ((σ:ℂ)+(t:ℂ)*I)‖ ≤
        C * Real.log ((N:ℝ)*(|t|+2)) := by
  let c := b+3
  let r := c-1/2-a
  let R := c-1/2-a/2
  let A := 4*c+3
  have hc : 3≤c := by dsimp [c]; linarith
  have hr : 0≤r := by dsimp [r,c]; linarith
  have hRr : r<R := by dsimp [R,r]; linarith
  have hR := hr.trans_lt hRr
  have hA : 1<A := by dsimp [A]; linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogA : 0 ≤ Real.log (2*A) := Real.log_nonneg (by linarith)
  let V := 1+Real.log (2*A)/Real.log 2
  have hV : 0<V := by dsimp [V]; positivity
  refine ⟨(8*R/(R-r)^2)*V,by positivity,?_⟩
  intro N _ χ hn σ hσ t
  let center := (c:ℂ)+(t:ℂ)*I
  let z := ((σ+1/2-c : ℝ):ℂ)
  let f (w : ℂ) := χ.LFunction (w+center)
  let X := (N:ℝ)*(|t|+2)
  have hN : 1≤(N:ℝ) := by exact_mod_cast (NeZero.one_le : 1≤N)
  have hX : 2≤X := by
    dsimp [X]; nlinarith [abs_nonneg t, mul_nonneg (sub_nonneg.mpr hN) (abs_nonneg t)]
  have hcenter : center.re=c := by simp [center]
  have hnorm : ‖center‖ ≤ c+|t| := by
    simpa [center, abs_of_nonneg (show 0≤c by linarith)] using norm_add_le (c:ℂ) ((t:ℂ)*I)
  have hright (w : ℂ) (hw : w∈ball (0:ℂ) R) : 1/2 < (w+center).re := by
    have hw' := mem_ball_zero_iff.mp hw
    have hwr := (neg_le_abs w.re).trans (abs_re_le_norm w)
    rw [add_re,hcenter]
    dsimp [R] at hw'
    linarith
  have upper (w : ℂ) (hw : w∈ball (0:ℂ) R) : ‖f w‖ ≤ A*X := by
    have hwr := hright w hw
    have hq : ‖w+center‖/(w+center).re ≤ 2*‖w+center‖ := by
      apply (div_le_iff₀ (by linarith)).mpr
      nlinarith [mul_nonneg (norm_nonneg (w+center)) (show 0≤(w+center).re-1/2 by linarith)]
    have size : 1+2*‖w+center‖ ≤ A*(|t|+2) := by
      have hw' := mem_ball_zero_iff.mp hw
      have hsum := norm_add_le w center
      dsimp [A,R] at *
      nlinarith [mul_nonneg (show 0≤c by linarith) (abs_nonneg t)]
    have hlinear : 1+‖w+center‖/(w+center).re ≤ A*(|t|+2) := by linarith
    calc
      ‖f w‖ ≤ (N:ℝ)*(1+‖w+center‖/(w+center).re) := LFunction_polynomial_bound χ hn _ (by linarith)
      _ ≤ (N:ℝ)*(A*(|t|+2)) := mul_le_mul_of_nonneg_left hlinear (Nat.cast_nonneg _)
      _ = A*X := by dsimp [X]; ring
  have hz : ‖z‖ ≤ r := by
    simp only [z, norm_real, Real.norm_eq_abs]
    rw [abs_of_nonpos (by dsimp [c]; linarith [hσ.2])]
    dsimp [r]; linarith [hσ.1]
  have hf := χ.differentiable_LFunction hn
  have h := logDerivative_disk_bound f R r (A*X) (1/2) hR hr hRr (by norm_num)
    (by nlinarith) (fun w _ => (hf.analyticAt _).comp (analyticAt_id.add analyticAt_const))
    (fun w hw => grh_dirichletL_nonvanishing _ χ _ (hright w hw) (Or.inl hn))
    (by simpa [f] using LFunction_right_lower_bound χ center (hcenter.symm ▸ hc)) upper z hz
  have zeq : z+center=1/2+((σ:ℂ)+(t:ℂ)*I) := by dsimp [z,center]; push_cast; ring
  have hder : deriv f z = deriv χ.LFunction (z+center) := by
    simpa [f,Function.comp_def] using ((hf _).hasDerivAt.comp z ((hasDerivAt_id z).add_const center)).deriv
  rw [hder,show f z = χ.LFunction (z+center) by rfl,zeq] at h
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) hX
  have hscale := mul_le_mul_of_nonneg_left hl (div_nonneg hlogA hlog2.le)
  rw [div_mul_cancel₀ _ hlog2.ne'] at hscale
  have hlog : Real.log (A*X/(1/2)) ≤ V*Real.log X := by
    rw [show A*X/(1/2)=(2*A)*X by ring, Real.log_mul (by positivity) (by linarith : X≠0)]
    dsimp [V]; linarith
  apply h.trans
  exact (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq (by dsimp [X]; ring)

end BandCollapse
