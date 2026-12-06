import PCharacterDomain
import PLFunctionBounds
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! # Logarithmic derivative bounds on zero-free disks and vertical strips -/

set_option autoImplicit false
noncomputable section
open Metric Set Filter
open scoped Topology LSeries.notation ArithmeticFunction.Moebius
namespace BandCollapse

/-- A uniform bound for the inverse of a Dirichlet L-function on the closed
half-plane of real part at least two, from its twisted Möbius series. -/
theorem exists_bound_inv_LFunction_two :
    ∃ B : ℝ, 0 < B ∧ ∀ {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
      {s : ℂ}, 2 ≤ s.re → ‖(χ.LFunction s)⁻¹‖ ≤ B := by
  let m : ℕ → ℂ := ↗μ
  have h2 : LSeriesSummable m 2 := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by norm_num)
  refine ⟨1 + ∑' n, ‖LSeries.term m 2 n‖, by positivity, ?_⟩
  intro N _ χ s hs
  have hs' : 1 < s.re := by linarith
  let f : ℕ → ℂ := ↗χ * m
  have hfs : LSeriesSummable f s := χ.LSeriesSummable_mul (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs')
  have hprod : χ.LFunction s * LSeries f s = 1 := by
    rw [χ.LFunction_eq_LSeries hs']; exact DirichletCharacter.LSeries.mul_mu_eq_one χ hs'
  rw [inv_eq_of_mul_eq_one_right hprod]
  apply (norm_tsum_le_tsum_norm hfs.norm).trans
  apply le_trans (hfs.norm.tsum_le_tsum (g := fun n => ‖LSeries.term m 2 n‖) _ h2.norm) (by linarith)
  intro n
  refine (LSeries.norm_term_le (f := f) (g := m) s ?_).trans (LSeries.norm_term_le_of_re_le_re m (by simpa using hs) n)
  exact (norm_mul _ _).trans_le (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one n))

/-- Quantitative interior bound for the logarithmic derivative on a zero-free disk.
The two margins of size d leave room for the Cauchy circle and its distance
from the boundary in Borel–Carathéodory. -/
theorem norm_logDeriv_disk {f : ℂ → ℂ} {R d M : ℝ} {z : ℂ} (hd : 0 < d)
    (hz : ‖z‖ + 2*d ≤ R) (hM : 0 < M)
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hn : ∀ w ∈ ball 0 R, f w ≠ 0)
    (hr : ∀ w ∈ ball 0 R, Real.log ‖f w‖ - Real.log ‖f 0‖ ≤ M) :
    ‖logDeriv f z‖ ≤ (2*M*R/d)/d := by
  have hR : 0 < R := by linarith [norm_nonneg z]
  have h0 : (0 : ℂ) ∈ ball 0 R := mem_ball_self hR
  let _ : ContractibleSpace (ball (0:ℂ) R) :=
    (convex_ball (0:ℂ) R).contractibleSpace ⟨0,h0⟩
  have hsc : IsSimplyConnected (ball (0:ℂ) R) := (inferInstance : SimplyConnectedSpace _)
  obtain ⟨F,hFc,hF⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_ball hf.continuousOn
    (by rintro ⟨w,hw,he⟩; exact hn w hw he)
  have hFd (w : ℂ) (hw : w ∈ ball 0 R) : HasDerivAt F (logDeriv f w) w := by
    have he := HasDerivAt.of_comp_left (hFc.continuousAt (isOpen_ball.mem_nhds hw))
      (Complex.hasDerivAt_exp _) ((hf.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt)
      (Complex.exp_ne_zero _) (hF.eventuallyEq_of_mem (isOpen_ball.mem_nhds hw))
    simpa only [← Function.comp_apply (f := Complex.exp) (g := F),hF hw,logDeriv_apply] using he
  let G := fun w => F w - F 0
  have hGd (w : ℂ) (hw : w ∈ ball 0 R) : HasDerivAt G (logDeriv f w) w := (hFd w hw).sub_const _
  have hG : DifferentiableOn ℂ G (ball 0 R) := fun w hw => (hGd w hw).differentiableAt.differentiableWithinAt
  have hre (w : ℂ) (hw : w ∈ ball 0 R) : Real.log ‖f w‖ = (F w).re := by
    rw [← hF hw,Function.comp_apply,Complex.norm_exp,Real.log_exp]
  have hGM : MapsTo G (ball 0 R) {u | u.re ≤ M} := fun w hw => by
    change (F w).re - (F 0).re ≤ M
    simpa only [hre w hw, hre 0 h0] using hr w hw
  have hnorm {w : ℂ} (hw : dist w z ≤ d) : ‖w‖ ≤ R-d := by
    have ht := norm_le_norm_sub_add w z
    rw [← dist_eq_norm] at ht
    linarith
  have hball : closedBall z d ⊆ ball (0:ℂ) R := fun w hw =>
    mem_ball_zero_iff.mpr ((hnorm (mem_closedBall.mp hw)).trans_lt (by linarith))
  have hzc := hball (mem_closedBall_self hd.le)
  rw [← (hGd z hzc).deriv]
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hd (hG.diffContOnCl_ball hball)
  intro w hw
  have hw' := sphere_subset_closedBall hw
  have hnw := hnorm (mem_closedBall.mp hw')
  apply (Complex.borelCaratheodory_zero hM hG hGM hR (hball hw') (sub_self _)).trans
  apply div_le_div₀ (by positivity) _ hd (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)


/-- On each closed positive strip the shifted L'/L of nonprincipal characters
is bounded by a constant times log(2+|t|), uniformly over characters of the
given modulus. The zero-free half-plane is supplied by the audited GRH import. -/
theorem exists_gchi_log_bound_strip {N : ℕ} [NeZero N] {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {χ : DirichletCharacter ℂ N}, χ ≠ 1 → ∀ σ ∈ Icc a b, ∀ t : ℝ,
      ‖gchi N χ ((σ : ℂ)+(t : ℂ)*Complex.I)‖ ≤ C*Real.log (|t|+2) := by
  obtain ⟨B,hB,hInv⟩ := exists_bound_inv_LFunction_two
  let c := max a (max b 2) + 1
  have hca : a ≤ c := by dsimp [c]; linarith [le_max_left a (max b 2)]
  have hcb : b ≤ c := by dsimp [c]; linarith [(le_max_left b 2).trans (le_max_right a (max b 2))]
  have hc2 : 2 ≤ c := by dsimp [c]; linarith [(le_max_right b 2).trans (le_max_right a (max b 2))]
  let d := a/4
  let R := c-a/2
  have hd : 0 < d := by dsimp [d]; positivity
  have hR : 0 < R := by dsimp [R]; linarith
  let A := 2 * Real.sqrt N * (1+Real.log N) / (1/2)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let Q := 1 + (R+c+2) * A * B
  have hQ1 : 1 ≤ Q := by
    have h0 : 0 ≤ R+c+2 := by linarith
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg h0 hA) hB.le)
  have hQ : 0 < Q := zero_lt_one.trans_le hQ1
  let V := (1+Real.log Q)/Real.log 2 + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg hQ1
  have hV : 0 < V := by dsimp [V]; positivity
  let K := 2*R/d/d
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K*V,mul_pos hK hV,?_⟩
  intro χ hχ σ hσ t
  let S := (c+1/2 : ℝ) + (t : ℂ)*Complex.I
  let z := ((σ-c : ℝ) : ℂ)
  let f := fun w : ℂ => χ.LFunction (w+S)
  have hS : S.re = c+1/2 := by simp [S]
  have hz : ‖z‖ = c-σ := by
    simp only [z, Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hσ.2.trans hcb))]
    ring
  have hgap : ‖z‖+2*d ≤ R := by rw [hz]; dsimp [d,R]; linarith [hσ.1]
  have hfd : Differentiable ℂ f := (DirichletCharacter.differentiable_LFunction hχ).comp (differentiable_id.add_const S)
  have hRe (w : ℂ) (hw : w ∈ ball 0 R) : 1/2 < (w+S).re := by
    rw [Complex.add_re,hS]
    have hw1 := mem_ball_zero_iff.mp hw
    dsimp [R] at hw1
    linarith [(neg_le_abs w.re).trans (Complex.abs_re_le_norm w)]
  have hn (w : ℂ) (hw : w ∈ ball 0 R) : f w ≠ 0 := grh_dirichletL_nonvanishing N χ _ (hRe w hw) (.inl hχ)
  have hnormS : ‖S‖ ≤ (c+1/2)+|t| := by
    apply (norm_add_le _ _).trans_eq
    simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ c+1/2 by linarith)]
  let T := |t|+2
  have ht2 : 2 ≤ T := by dsimp [T]; linarith [abs_nonneg t]
  have hT : 0 < T := by linarith
  have hg (w : ℂ) (hw : w ∈ ball 0 R) : ‖f w‖ * ‖(f 0)⁻¹‖ ≤ Q*T := by
    have hw1 := mem_ball_zero_iff.mp hw
    have hnS := (norm_add_le w S).trans (add_le_add hw1.le hnormS)
    have hsize : ‖w+S‖ ≤ (R+c+2)*T := by
      dsimp [T]; nlinarith [abs_nonneg t,mul_nonneg (show 0 ≤ R+c+1 by linarith) (abs_nonneg t)]
    have hi : ‖(f 0)⁻¹‖ ≤ B := by simpa [f] using hInv χ (s := S) (by rw [hS]; linarith)
    have hu := norm_LFunction_le_linear hχ (show (0:ℝ)<1/2 by norm_num) (hRe w hw).le
    calc ‖f w‖ * ‖(f 0)⁻¹‖ ≤ (‖w+S‖*A)*B := mul_le_mul hu hi (norm_nonneg _) (by positivity)
      _ ≤ ((R+c+2)*T*A)*B := by gcongr
      _ ≤ Q*T := by dsimp [Q]; nlinarith
  have hr (w : ℂ) (hw : w ∈ ball 0 R) :
      Real.log ‖f w‖ - Real.log ‖f 0‖ ≤ 1+Real.log (Q*T) := by
    have hwf := norm_pos_iff.mpr (hn w hw)
    have h0f := norm_pos_iff.mpr (hn 0 (mem_ball_self hR))
    rw [← Real.log_div hwf.ne' h0f.ne']
    apply (Real.log_le_log (div_pos hwf h0f) _).trans (by linarith)
    simpa only [norm_inv,div_eq_mul_inv] using hg w hw
  have hM : 0 < 1+Real.log (Q*T) := by have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hQ1 (by linarith : 1 ≤ T)); linarith
  have hlogT := Real.log_le_log (by norm_num : 0 < (2:ℝ)) ht2
  have hTM : 1+Real.log (Q*T) ≤ V*Real.log T := by
    rw [Real.log_mul hQ.ne' hT.ne']
    dsimp [V]
    have hdiv : 0 ≤ (1+Real.log Q)/Real.log 2 := by positivity
    have hle := mul_le_mul_of_nonneg_left hlogT hdiv
    rw [div_mul_cancel₀ _ hlog2.ne'] at hle
    rw [add_mul,one_mul]
    linarith
  have hbound := norm_logDeriv_disk hd hgap hM hfd.differentiableOn hn hr
  have he : z+S = 1/2+((σ:ℂ)+(t:ℂ)*Complex.I) := by dsimp [z,S]; push_cast; ring
  have hf' : deriv f z = deriv χ.LFunction (z+S) := by
    have HH := ((DirichletCharacter.differentiable_LFunction hχ) (z+S)).hasDerivAt.comp z ((hasDerivAt_id z).add_const S)
    simpa [f,Function.comp_def] using HH.deriv
  have heq : logDeriv f z = gchi N χ ((σ:ℂ)+(t:ℂ)*Complex.I) := by
    simp only [logDeriv_apply,hf',f,he,gchi]
  rw [← heq]
  calc _ ≤ (2*(1+Real.log (Q*T))*R/d)/d := hbound
    _ = K*(1+Real.log (Q*T)) := by dsimp [K]; ring
    _ ≤ (K*V)*Real.log T := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hTM hK.le

end BandCollapse
