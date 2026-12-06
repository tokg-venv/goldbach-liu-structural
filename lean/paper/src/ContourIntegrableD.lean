import ContourKernelBlocks
import ContourPBlock

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open MeasureTheory
open scoped Topology BigOperators

namespace BandCollapse

/-!
# Integrability of the D-block kernel on the two-line contour

This file proves the Li--Liu Proposition 5.3 integrability input for the D block:
for band-limited contour data h, the kernel DkernelC N is in the integrability
package KernelIntegrable.

The two halves:

* inner integrability: for base points on either line, the tau-integrand is bounded by
  DNmajorant N (sigma1 + sigma2) times the decay of the line data, using
  H0Seven12Diag.norm_DN_le and the elementary lower bound 1 + sigma <= |1 + s|;
* outer integrability: TapplyKernel DkernelC is the Dirichlet series Dapply, whose
  terms are uniformly bounded by K * Lambda(n)^2 n^(-1-sigma); hence
  |TapplyKernel DkernelC| <= K * DNmajorant N sigma, and the outer integrand inherits
  the (1+|t|)^(-2) decay of the line data.
-/

/-! ## Auxiliary analytic facts -/

/-- D_N is continuous on the open right half-plane. -/
theorem continuousOn_DN (N : Nat) :
    ContinuousOn (fun w : Complex => DN N w) {w : Complex | 0 < w.re} := by
  intro w hw
  have hwpos : (0 : Real) < w.re := by simpa using hw
  have hw' : 1 + 2 * (w.re / 4) < (1 + w).re := by
    have h1 : (1 + w).re = 1 + w.re := by simp
    rw [h1]
    linarith
  exact (DN_differentiableAt (N := N) (eps := w.re / 4) (by linarith) hw').continuousAt.continuousWithinAt

/-- Strengthened lower bound for the Hardy denominator: 1 + Re s <= |1 + s|. -/
theorem one_add_re_le_norm_one_add {s : Complex} (hs : 0 <= s.re) :
    (1 + s.re) <= ‖(1 : Complex) + s‖ := by
  have hre : ((1 : Complex) + s).re = 1 + s.re := by simp
  have h := Complex.abs_re_le_norm ((1 : Complex) + s)
  rw [hre] at h
  rwa [abs_of_nonneg (by linarith)] at h

/-- The same bound on a contour line, for the conjugated denominator. -/
theorem one_add_le_norm_one_add_conj_line {sigma : Real} (hsigma : 0 <= sigma) (t : Real) :
    (1 + sigma) <= ‖(1 : Complex) + starRingEnd Complex (onLine sigma t)‖ := by
  have hconj : (1 : Complex) + starRingEnd Complex (onLine sigma t)
      = starRingEnd Complex ((1 : Complex) + onLine sigma t) := by simp
  rw [hconj, RCLike.norm_conj]
  have hre : ((1 : Complex) + onLine sigma t).re = 1 + sigma := by simp [onLine]
  rw [<- hre]
  exact one_add_re_le_norm_one_add (by simpa [onLine] using hsigma)

/-- 1 + s does not vanish on a contour line with sigma >= 0. -/
theorem one_add_onLine_ne {sigma : Real} (hsigma : 0 <= sigma) (t : Real) :
    (1 : Complex) + onLine sigma t ≠ 0 := by
  intro hcon
  have hre := congrArg Complex.re hcon
  simp [onLine] at hre
  linarith

/-! ## Inner integrability -/

/-- **Inner integrability of the D kernel.**  For a base point s on a line of real
part sigma1 and data on a line of real part sigma2 with sigma1 + sigma2 > 0, the
integrand DkernelC N s (onLine sigma2 tau) * g tau is integrable whenever g is
continuous and decays like (1 + |tau|)^(-2). -/
theorem integrable_DkernelC_mul_line {N : Nat} {sigma1 sigma2 C : Real}
    (hsigma1 : 0 <= sigma1) (hsigma2 : 0 <= sigma2) (h12 : 0 < sigma1 + sigma2)
    {g : Real -> Complex} (hg : Continuous g)
    (hdecay : forall tau : Real, ‖g tau‖ <= C / (1 + |tau|) ^ 2)
    {s : Complex} (hsre : s.re = sigma1) (hs1 : (1 : Complex) + s ≠ 0) :
    Integrable (fun tau : Real => DkernelC N s (onLine sigma2 tau) * g tau) := by
  have hDker_bound : forall tau : Real, ‖DkernelC N s (onLine sigma2 tau)‖
      <= DNmajorant N (sigma1 + sigma2) / ((1 + sigma1) * (1 + sigma2)) := by
    intro tau
    have hwre : (s + starRingEnd Complex (onLine sigma2 tau)).re = sigma1 + sigma2 := by
      simp [onLine, hsre]
    have hDN : ‖DN N (s + starRingEnd Complex (onLine sigma2 tau))‖ <= DNmajorant N (sigma1 + sigma2) := by
      have h := norm_DN_le (N := N) (σ := (sigma1 + sigma2) / 2) (by linarith)
        (w := s + starRingEnd Complex (onLine sigma2 tau)) (by rw [hwre]; ring)
      simpa [show 2 * ((sigma1 + sigma2) / 2) = sigma1 + sigma2 by ring] using h
    have h1s : (1 + sigma1) <= ‖(1 : Complex) + s‖ := by
      simpa [hsre] using one_add_re_le_norm_one_add (s := s) (by rw [hsre]; exact hsigma1)
    have h1z : (1 + sigma2) <= ‖(1 : Complex) + starRingEnd Complex (onLine sigma2 tau)‖ :=
      one_add_le_norm_one_add_conj_line hsigma2 tau
    have hD0 : 0 <= DNmajorant N (sigma1 + sigma2) := DNmajorant_nonneg N (sigma1 + sigma2)
    have hnumpos : (0 : Real) < (1 + sigma1) * (1 + sigma2) := by positivity
    have hdenpos : (0 : Real) < ‖(1 : Complex) + s‖
        * ‖(1 : Complex) + starRingEnd Complex (onLine sigma2 tau)‖ := by
      have h1 : (0 : Real) < ‖(1 : Complex) + s‖ := by linarith
      have h2 : (0 : Real) < ‖(1 : Complex) + starRingEnd Complex (onLine sigma2 tau)‖ := by linarith
      positivity
    have hden_le : (1 + sigma1) * (1 + sigma2)
        <= ‖(1 : Complex) + s‖ * ‖(1 : Complex) + starRingEnd Complex (onLine sigma2 tau)‖ :=
      mul_le_mul h1s h1z (by positivity) (by linarith)
    rw [show DkernelC N s (onLine sigma2 tau)
        = -DN N (s + starRingEnd Complex (onLine sigma2 tau))
            / (((1 : Complex) + s) * ((1 : Complex) + starRingEnd Complex (onLine sigma2 tau))) from rfl,
      norm_div, norm_neg, norm_mul]
    calc ‖DN N (s + starRingEnd Complex (onLine sigma2 tau))‖
          / (‖(1 : Complex) + s‖ * ‖(1 : Complex) + starRingEnd Complex (onLine sigma2 tau)‖)
        <= DNmajorant N (sigma1 + sigma2)
            / (‖(1 : Complex) + s‖ * ‖(1 : Complex) + starRingEnd Complex (onLine sigma2 tau)‖) :=
          div_le_div_of_nonneg_right hDN (le_of_lt hdenpos)
      _ <= DNmajorant N (sigma1 + sigma2) / ((1 + sigma1) * (1 + sigma2)) :=
          div_le_div_of_nonneg_left hD0 hnumpos hden_le
  have hcontfun : Continuous (fun tau : Real => DkernelC N s (onLine sigma2 tau) * g tau) := by
    have hcont_z : Continuous fun tau : Real => onLine sigma2 tau := by unfold onLine; fun_prop
    have hcont_conjz : Continuous fun tau : Real => starRingEnd Complex (onLine sigma2 tau) :=
      Complex.continuous_conj.comp hcont_z
    have hcont_w : Continuous fun tau : Real => s + starRingEnd Complex (onLine sigma2 tau) :=
      continuous_const.add hcont_conjz
    have hwmem : forall tau : Real, s + starRingEnd Complex (onLine sigma2 tau) ∈ {w : Complex | 0 < w.re} := by
      intro tau
      show 0 < (s + starRingEnd Complex (onLine sigma2 tau)).re
      simp [onLine, hsre]
      linarith
    have hDNcont : Continuous fun tau : Real => DN N (s + starRingEnd Complex (onLine sigma2 tau)) :=
      (continuousOn_DN N).comp_continuous hcont_w hwmem
    have hdencont : Continuous fun tau : Real =>
        ((1 : Complex) + s) * ((1 : Complex) + starRingEnd Complex (onLine sigma2 tau)) :=
      continuous_const.mul (continuous_const.add hcont_conjz)
    have hdene : forall tau : Real,
        ((1 : Complex) + s) * ((1 : Complex) + starRingEnd Complex (onLine sigma2 tau)) ≠ 0 := by
      intro tau hprod
      rcases mul_eq_zero.mp hprod with h | h
      · exact hs1 h
      · have hre := congrArg Complex.re h
        simp [onLine] at hre
        linarith
    have hDk : Continuous fun tau : Real =>
        -DN N (s + starRingEnd Complex (onLine sigma2 tau))
          / (((1 : Complex) + s) * ((1 : Complex) + starRingEnd Complex (onLine sigma2 tau))) :=
      hDNcont.neg.div hdencont hdene
    exact hDk.mul hg
  have hKc0 : 0 <= DNmajorant N (sigma1 + sigma2) / ((1 + sigma1) * (1 + sigma2)) :=
    div_nonneg (DNmajorant_nonneg N (sigma1 + sigma2)) (by positivity)
  refine Integrable.mono'
    (integrable_inv_one_add_abs_sq.const_mul
      (DNmajorant N (sigma1 + sigma2) / ((1 + sigma1) * (1 + sigma2)) * C))
    hcontfun.aestronglyMeasurable ?_
  filter_upwards with tau
  have hb := hDker_bound tau
  have hgtau : ‖g tau‖ <= C * ((1 + |tau|) ^ 2)⁻¹ := by
    rw [<- div_eq_mul_inv]
    exact hdecay tau
  calc ‖DkernelC N s (onLine sigma2 tau) * g tau‖
      = ‖DkernelC N s (onLine sigma2 tau)‖ * ‖g tau‖ := norm_mul _ _
    _ <= (DNmajorant N (sigma1 + sigma2) / ((1 + sigma1) * (1 + sigma2))) * (C * ((1 + |tau|) ^ 2)⁻¹) :=
        mul_le_mul hb hgtau (norm_nonneg _) hKc0
    _ = (DNmajorant N (sigma1 + sigma2) / ((1 + sigma1) * (1 + sigma2)) * C) * ((1 + |tau|) ^ 2)⁻¹ := by
        ring

/-! ## The Dirichlet series of the D action -/

/-- The n-th term of the Dirichlet series of the D action on the line sigma. -/
noncomputable def dApplyTerm (N : Nat) (alpha beta sigma : Real) (h : ContourFun)
    (n : Nat) (t : Real) : Complex :=
  -((diagCoeff N n : Complex) * (n : Complex) ^ (-(1 + onLine sigma t)) / (1 + onLine sigma t))
    * KcontourAt h alpha beta n

/-- Uniform bound of the terms of the D-series on the line sigma. -/
theorem norm_dApplyTerm_le {N : Nat} {alpha beta sigma K : Real} (hsigma : 0 <= sigma)
    {h : ContourFun} (hKb : forall n : Nat, ‖KcontourAt h alpha beta n‖ <= K)
    (n : Nat) (t : Real) :
    ‖dApplyTerm N alpha beta sigma h n t‖ <= K * (diagCoeff N n * (n : Real) ^ (-(1 + sigma))) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hcoe : diagCoeff N 0 = 0 := by unfold diagCoeff; simp
    simp [dApplyTerm, hcoe]
  · have hn1 : 1 <= n := hn
    have hnpos : (0 : Real) < (n : Real) := by exact_mod_cast hn
    have hnorm : ‖(n : Complex) ^ (-(1 + onLine sigma t))‖ = (n : Real) ^ (-(1 + sigma)) := by
      rw [norm_cpow_neg_of_one_le hn1]
      congr 1
      simp [onLine]
    have h1s : (1 + sigma) <= ‖(1 : Complex) + onLine sigma t‖ := by
      have hsre : (onLine sigma t).re = sigma := by simp [onLine]
      have h := one_add_re_le_norm_one_add (s := onLine sigma t) (by rw [hsre]; exact hsigma)
      rwa [hsre] at h
    have hcoe0 : ‖(diagCoeff N n : Complex)‖ = diagCoeff N n := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (diagCoeff_nonneg N n)]
    have hA0 : (0 : Real) <= diagCoeff N n * (n : Real) ^ (-(1 + sigma)) :=
      mul_nonneg (diagCoeff_nonneg N n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hnum : ‖(diagCoeff N n : Complex) * (n : Complex) ^ (-(1 + onLine sigma t))‖
        = diagCoeff N n * (n : Real) ^ (-(1 + sigma)) := by
      rw [norm_mul, hcoe0, hnorm]
    have hdenpos : (0 : Real) < ‖(1 : Complex) + onLine sigma t‖ := by linarith
    have hstep : ‖(diagCoeff N n : Complex) * (n : Complex) ^ (-(1 + onLine sigma t))
          / (1 + onLine sigma t)‖ <= diagCoeff N n * (n : Real) ^ (-(1 + sigma)) := by
      rw [norm_div, hnum, div_le_iff₀ hdenpos]
      calc diagCoeff N n * (n : Real) ^ (-(1 + sigma))
          = (diagCoeff N n * (n : Real) ^ (-(1 + sigma))) * 1 := (mul_one _).symm
        _ <= (diagCoeff N n * (n : Real) ^ (-(1 + sigma))) * ‖(1 : Complex) + onLine sigma t‖ :=
            mul_le_mul_of_nonneg_left
              (le_trans (by linarith : (1 : Real) <= 1 + sigma) h1s) hA0
    calc ‖dApplyTerm N alpha beta sigma h n t‖
        = ‖(diagCoeff N n : Complex) * (n : Complex) ^ (-(1 + onLine sigma t))
            / (1 + onLine sigma t)‖ * ‖KcontourAt h alpha beta n‖ := by
          unfold dApplyTerm
          rw [norm_mul, norm_neg]
      _ <= (diagCoeff N n * (n : Real) ^ (-(1 + sigma))) * K :=
          mul_le_mul hstep (hKb n) (norm_nonneg _) hA0
      _ = K * (diagCoeff N n * (n : Real) ^ (-(1 + sigma))) := by ring

/-- Continuity in t of the n-th term of the D-series. -/
theorem continuous_dApplyTerm {N : Nat} {alpha beta sigma : Real} {h : ContourFun}
    (hne : forall t : Real, (1 : Complex) + onLine sigma t ≠ 0) (n : Nat) :
    Continuous (fun t : Real => dApplyTerm N alpha beta sigma h n t) := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hcoe : diagCoeff N 0 = 0 := by unfold diagCoeff; simp
    have hzero : (fun t : Real => dApplyTerm N alpha beta sigma h 0 t) = fun _ => 0 := by
      funext t
      simp [dApplyTerm, hcoe]
    rw [hzero]
    exact continuous_const
  · have hnpos : (0 : Real) < (n : Real) := by exact_mod_cast hn
    have hn0 : (n : Complex) ≠ 0 := by exact_mod_cast hnpos.ne'
    have hlin : Continuous fun t : Real => (-(1 + onLine sigma t)) := by unfold onLine; fun_prop
    have hcp : Continuous fun t : Real => (n : Complex) ^ (-(1 + onLine sigma t)) :=
      hlin.const_cpow (Or.inl hn0)
    have hden : Continuous fun t : Real => (1 : Complex) + onLine sigma t := by
      unfold onLine; fun_prop
    have hall : Continuous fun t : Real =>
        -((diagCoeff N n : Complex) * (n : Complex) ^ (-(1 + onLine sigma t))
            / (1 + onLine sigma t)) * KcontourAt h alpha beta n :=
      (((continuous_const.mul hcp).div hden hne).neg.mul continuous_const)
    exact hall

/-! ## Outer integrability -/

/-- **Outer integrability on one line of the contour.**  The action of the D block is a
Dirichlet series whose terms are uniformly bounded by K * Lambda(n)^2 n^(-1-sigma);
hence its modulus is bounded by K * DNmajorant N sigma, and the outer integrand
inherits the (1+|t|)^(-2) decay of the line data. -/
theorem integrable_conj_TapplyKernel_DkernelC_line {N : Nat} {alpha beta sigma C K : Real}
    (halpha : 0 < alpha) (hbeta : 0 < beta) (halpha1 : -1 < alpha) (hbeta1 : -1 < beta)
    (hsigma : 0 < sigma) (hC : 0 <= C)
    {h : ContourFun} (hcont1 : Continuous h.1) (hcont2 : Continuous h.2)
    (hdecay1 : forall t : Real, ‖h.1 t‖ <= C / (1 + |t|) ^ 2)
    (hdecay2 : forall t : Real, ‖h.2 t‖ <= C / (1 + |t|) ^ 2)
    (hKb : forall n : Nat, ‖KcontourAt h alpha beta n‖ <= K)
    {g : Real -> Complex} (hg : Continuous g)
    (hgdecay : forall t : Real, ‖g t‖ <= C / (1 + |t|) ^ 2) :
    Integrable (fun t : Real =>
      starRingEnd Complex (TapplyKernel (fun s z => DkernelC N s z) alpha beta (onLine sigma t) h)
        * g t) := by
  have hsigma0 : (0 : Real) <= sigma := le_of_lt hsigma
  have hK0 : 0 <= K := le_trans (norm_nonneg _) (hKb 0)
  have hne : forall t : Real, (1 : Complex) + onLine sigma t ≠ 0 :=
    fun t => one_add_onLine_ne hsigma0 t
  have hbase : Summable (fun n : Nat => diagCoeff N n * (n : Real) ^ (-(1 + sigma))) := by
    have h := summable_DNmajorant (N := N) (σ := sigma) hsigma
    simpa [diagCoeff] using h
  have hmaj : Summable (fun n : Nat => K * (diagCoeff N n * (n : Real) ^ (-(1 + sigma)))) :=
    hbase.mul_left K
  have hterm_cont : forall n : Nat,
      Continuous (fun t : Real => dApplyTerm N alpha beta sigma h n t) :=
    fun n => continuous_dApplyTerm hne n
  have hterm_bound : forall (n : Nat) (t : Real),
      ‖dApplyTerm N alpha beta sigma h n t‖ <= K * (diagCoeff N n * (n : Real) ^ (-(1 + sigma))) :=
    fun n t => norm_dApplyTerm_le hsigma0 hKb n t
  have htsum_cont : Continuous (fun t : Real => ∑' n : Nat, dApplyTerm N alpha beta sigma h n t) :=
    continuous_tsum hterm_cont hmaj hterm_bound
  have hDapply_eq : forall t : Real,
      Dapply N alpha beta (onLine sigma t) h = ∑' n : Nat, dApplyTerm N alpha beta sigma h n t := by
    intro t
    have hs : 0 < (onLine sigma t).re := by simpa [onLine] using hsigma
    exact Dapply_eq_tsum (N := N) (α := alpha) (β := beta) (C := C) (h := h)
      halpha1 hbeta1 (le_of_lt halpha) (le_of_lt hbeta) hC hcont1 hcont2 hdecay1 hdecay2
      hs (hne t)
  have hTapply_eq : forall t : Real,
      TapplyKernel (fun s z => DkernelC N s z) alpha beta (onLine sigma t) h
        = ∑' n : Nat, dApplyTerm N alpha beta sigma h n t := by
    intro t
    rw [show TapplyKernel (fun s z => DkernelC N s z) alpha beta (onLine sigma t) h
        = Dapply N alpha beta (onLine sigma t) h from rfl]
    exact hDapply_eq t
  have hTapply_cont : Continuous (fun t : Real =>
      TapplyKernel (fun s z => DkernelC N s z) alpha beta (onLine sigma t) h) :=
    htsum_cont.congr (fun t => (hTapply_eq t).symm)
  have hbound : forall t : Real,
      ‖TapplyKernel (fun s z => DkernelC N s z) alpha beta (onLine sigma t) h‖
        <= K * DNmajorant N sigma := by
    intro t
    rw [hTapply_eq t]
    calc ‖∑' n : Nat, dApplyTerm N alpha beta sigma h n t‖
        <= ∑' n : Nat, K * (diagCoeff N n * (n : Real) ^ (-(1 + sigma))) :=
          tsum_of_norm_bounded hmaj.hasSum (fun n => hterm_bound n t)
      _ = K * DNmajorant N sigma := by
          rw [tsum_mul_left]
          simp [DNmajorant, diagCoeff]
  have hmeas : AEStronglyMeasurable (fun t : Real =>
      starRingEnd Complex (TapplyKernel (fun s z => DkernelC N s z) alpha beta (onLine sigma t) h)
        * g t) volume :=
    ((Complex.continuous_conj.comp hTapply_cont).mul hg).aestronglyMeasurable
  refine Integrable.mono'
    (integrable_inv_one_add_abs_sq.const_mul (K * DNmajorant N sigma * C)) hmeas ?_
  filter_upwards with t
  have hb := hbound t
  have hgt : ‖g t‖ <= C * ((1 + |t|) ^ 2)⁻¹ := by
    rw [<- div_eq_mul_inv]
    exact hgdecay t
  calc ‖starRingEnd Complex
          (TapplyKernel (fun s z => DkernelC N s z) alpha beta (onLine sigma t) h) * g t‖
      = ‖TapplyKernel (fun s z => DkernelC N s z) alpha beta (onLine sigma t) h‖ * ‖g t‖ := by
        rw [norm_mul, RCLike.norm_conj]
    _ <= (K * DNmajorant N sigma) * (C * ((1 + |t|) ^ 2)⁻¹) :=
        mul_le_mul hb hgt (norm_nonneg _) (mul_nonneg hK0 (DNmajorant_nonneg N sigma))
    _ = (K * DNmajorant N sigma * C) * ((1 + |t|) ^ 2)⁻¹ := by ring

/-! ## The integrability package for the D block -/

/-- The six D-block integrals for continuous line data with quadratic decay
and a uniform bound on the arithmetic contour functional. -/
theorem kernelIntegrable_DkernelC_of_lines {N : Nat} {alpha beta C_h2 K : Real} {h : ContourFun}
    (halpha : 0 < alpha) (hbeta : 0 < beta) (hC2 : 0 ≤ C_h2)
    (hcont1 : Continuous h.1) (hcont2 : Continuous h.2)
    (hdecay1 : ∀ t : ℝ, ‖h.1 t‖ ≤ C_h2 / (1 + |t|) ^ 2)
    (hdecay2 : ∀ t : ℝ, ‖h.2 t‖ ≤ C_h2 / (1 + |t|) ^ 2)
    (hKb : ∀ n : ℕ, ‖KcontourAt h alpha beta n‖ ≤ K) :
    KernelIntegrable (DkernelC N) alpha beta h := by
  have halpha1 : -1 < alpha := by linarith
  have hbeta1 : -1 < beta := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact integrable_DkernelC_mul_line (N := N) (sigma1 := alpha) (sigma2 := alpha)
      (C := C_h2) (le_of_lt halpha) (le_of_lt halpha) (by linarith) hcont1 hdecay1
      (by simp [onLine]) (one_add_onLine_ne (le_of_lt halpha) t)
  · intro t
    exact integrable_DkernelC_mul_line (N := N) (sigma1 := alpha) (sigma2 := beta)
      (C := C_h2) (le_of_lt halpha) (le_of_lt hbeta) (by linarith) hcont2 hdecay2
      (by simp [onLine]) (one_add_onLine_ne (le_of_lt halpha) t)
  · intro t
    exact integrable_DkernelC_mul_line (N := N) (sigma1 := beta) (sigma2 := alpha)
      (C := C_h2) (le_of_lt hbeta) (le_of_lt halpha) (by linarith) hcont1 hdecay1
      (by simp [onLine]) (one_add_onLine_ne (le_of_lt hbeta) t)
  · intro t
    exact integrable_DkernelC_mul_line (N := N) (sigma1 := beta) (sigma2 := beta)
      (C := C_h2) (le_of_lt hbeta) (le_of_lt hbeta) (by linarith) hcont2 hdecay2
      (by simp [onLine]) (one_add_onLine_ne (le_of_lt hbeta) t)
  · exact integrable_conj_TapplyKernel_DkernelC_line (N := N) (alpha := alpha) (beta := beta)
      (sigma := alpha) (C := C_h2) (K := K)
      halpha hbeta halpha1 hbeta1 halpha hC2 hcont1 hcont2 hdecay1 hdecay2 hKb
      hcont1 hdecay1
  · exact integrable_conj_TapplyKernel_DkernelC_line (N := N) (alpha := alpha) (beta := beta)
      (sigma := beta) (C := C_h2) (K := K)
      halpha hbeta halpha1 hbeta1 hbeta hC2 hcont1 hcont2 hdecay1 hdecay2 hKb
      hcont2 hdecay2

/-- **The D block is in the integrability package.**  For band-limited contour data whose
two lines lie in the half-plane of holomorphy of D_N, the kernel DkernelC N satisfies all
six integrability conditions of KernelIntegrable. -/
theorem kernelIntegrable_DkernelC {N M : Nat} {alpha beta c C_h2 C_h4 K Xi : Real}
    {Psi : Real -> Complex} {h : ContourFun}
    (B : BandContour M alpha beta c C_h2 C_h4 K Xi Psi h)
    (halpha : 0 < alpha) (hbeta : 0 < beta) (halpha_c : alpha <= c) (hbeta_c : beta <= c)
    (hC2 : 0 <= C_h2) :
    KernelIntegrable (fun s z => DkernelC N s z) alpha beta h :=
  kernelIntegrable_DkernelC_of_lines halpha hbeta hC2
    (bandContour_continuous_line1 B) (bandContour_continuous_line2 B)
    (bandContour_decay_line1 B halpha_c) (bandContour_decay_line2 B hbeta_c) B.Kbound

/-- **Packaged form.**  The integrability of the D block, quantified over all band-limited
contour elements; this is the shape of the hypothesis slot in the final assembly of
Corollary 3.3. -/
theorem kernelIntegrable_DkernelC_forall {N M : Nat} {alpha beta c C_h2 C_h4 K Xi : Real}
    {Psi : Real -> Complex}
    (halpha : 0 < alpha) (hbeta : 0 < beta) (halpha_c : alpha <= c) (hbeta_c : beta <= c)
    (hC2 : 0 <= C_h2) :
    forall h : ContourFun, BandContour M alpha beta c C_h2 C_h4 K Xi Psi h ->
      KernelIntegrable (fun s z => DkernelC N s z) alpha beta h :=
  fun _ B => kernelIntegrable_DkernelC B halpha hbeta halpha_c hbeta_c hC2

end BandCollapse