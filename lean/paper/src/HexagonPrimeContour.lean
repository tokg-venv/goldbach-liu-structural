import HexagonZetaShift
import PrimeNumberTheoremAnd.MediumPNT

/-! # Uniform power-saving contour bounds for the Hexagon short interval -/
set_option autoImplicit false
noncomputable section
open Set Complex MeasureTheory
namespace BandCollapse

/-- GRH permits shifting past the pole to the fixed line of real part 3/4. -/
theorem hexagon_logDeriv_holo_rectangle (T : ℝ) :
    HolomorphicOn (deriv riemannZeta / riemannZeta)
      ((Icc (3/4:ℝ) 2) ×ℂ (Icc (-T) T) \ {1}) := by
  apply LogDerivZetaHoloOn (by simp)
  intro s hs
  have strip : 3/4 ≤ s.re := hs.1.1.1
  simpa only [DirichletCharacter.LFunction_modOne_eq] using
    grh_dirichletL_nonvanishing 1 (1:DirichletCharacter ℂ 1) s (by linarith) (Or.inr hs.2)

/-- Pointwise estimate on the horizontal sides and on the fixed left side. -/
private theorem hexagon_contour_integrand {ν : ℝ → ℝ} (hd : ContDiff ℝ 1 ν)
    (hs : Function.support ν ⊆ Icc (1/2) 2) :
    ∃ A : ℝ, 0<A ∧ ∀ s : ℂ, s.re ∈ Icc (3/4:ℝ) 2 → 1/4 ≤ ‖s-1‖ →
      ∀ ε ∈ Ioo (0:ℝ) 1, ∀ X : ℝ, 0<X →
      ‖SmoothedChebyshevIntegrand ν ε X s‖ ≤
        A*(4+|s.im|)/(ε*‖s‖^2)*X^s.re := by
  obtain ⟨B,bp,mell⟩ := MellinOfSmooth1b hd hs
  obtain ⟨C,cp,zeta⟩ := hexagon_zeta_logDeriv_away
  refine ⟨C*B,mul_pos cp bp,?_⟩
  intro s strip gap ε he X xp
  have zm := zeta s strip gap
  have za : ‖-deriv riemannZeta s / riemannZeta s‖ ≤ C*(4+|s.im|) := by simpa only [neg_div,norm_neg] using zm
  have mm := mell (3/4) (by norm_num) s strip.1 strip.2 ε he.1 he.2
  calc
    _ ≤ (C*(4+|s.im|)) * (B*(ε*‖s‖^2)⁻¹) * X^s.re :=
      norm_mul_le_of_le (norm_mul_le_of_le za mm) (norm_cpow_eq_rpow_re_of_pos xp s).le
    _ = _ := by ring

/-- Both horizontal integrals and the truncated left integral, with constants
uniform in height, smoothing width and argument. -/
theorem hexagon_prime_contour_bounds {ν : ℝ → ℝ} (hd : ContDiff ℝ 1 ν)
    (hs : Function.support ν ⊆ Icc (1/2) 2) :
    ∃ C : ℝ, 0<C ∧ ∀ ε ∈ Ioo (0:ℝ) 1, ∀ X : ℝ, 3<X → ∀ T : ℝ, 3<T →
      ‖I₂ ν ε T X (3/4)‖ ≤ C*X/(ε*T) ∧
      ‖I₈ ν ε T X (3/4)‖ ≤ C*X/(ε*T) ∧
      ‖I₃₇ ν ε T X (3/4)‖ ≤ C*X^(3/4:ℝ)*T^2/ε := by
  obtain ⟨A,ap,point⟩ := hexagon_contour_integrand hd hs
  let k := ‖(1/(2*Real.pi*I):ℂ)‖
  let C := (1+k)*20*A*(1+Real.exp 1)
  have kp : 0≤k := norm_nonneg _
  have eb := Real.exp_pos 1
  have Ce : k*(6*A*Real.exp 1) ≤ C := by
    dsimp only [C]; nlinarith [mul_nonneg kp ap.le,mul_nonneg (mul_nonneg kp ap.le) eb.le,mul_nonneg ap.le eb.le]
  have Cv : k*(12*A) ≤ C := by
    dsimp only [C]; nlinarith [mul_nonneg kp ap.le,mul_nonneg (mul_nonneg kp ap.le) eb.le,mul_nonneg ap.le eb.le]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro ε he X hx T ht
  have xp : 0<X := by linarith
  have tp : 0<T := by linarith
  have epos := he.1
  let b := 1+(Real.log X)⁻¹
  have b1 : 1≤b := by dsimp [b]; linarith [inv_nonneg.mpr (Real.log_nonneg (by linarith : 1≤X))]
  have b2 : b≤2 := (one_add_inv_log hx.le).le
  have ends : (3/4:ℝ)≤b := by linarith
  have xpow : X^b = Real.exp 1*X := by
    dsimp only [b]; rw [Real.rpow_add xp,Real.rpow_one,Real.rpow_inv_log xp (by linarith),mul_comm]
  have hori (σ : ℝ) (hσ : σ∈uIoc (3/4:ℝ) b) :
      ‖SmoothedChebyshevIntegrand ν ε X (σ-T*I)‖ ≤ (3*A*Real.exp 1)*X/(ε*T) := by
    rw [uIoc_of_le ends] at hσ
    let s : ℂ := σ-T*I
    have sr : s.re=σ := by simp [s]
    have si : s.im= -T := by simp [s]
    have sn : T≤‖s‖ := by simpa only [si,abs_neg,abs_of_pos tp] using abs_im_le_norm s
    have gap : 1/4 ≤ ‖s-1‖ := by
      have h := abs_im_le_norm (s-1)
      rw [sub_im,si,one_im,sub_zero,abs_neg,abs_of_pos tp] at h
      linarith
    have bd := point s (by rw [sr]; exact ⟨hσ.1.le,hσ.2.trans b2⟩) gap ε he X xp
    rw [sr,si,abs_neg,abs_of_pos tp] at bd
    have ds := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le sn 2) epos.le
    have num : 4+T ≤ 3*T := by linarith
    have hxσ := (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤X) hσ.2).trans_eq xpow
    calc
      _ ≤ _ := bd
      _ ≤ (A*(3*T)/(ε*T^2))*(Real.exp 1*X) := by
        apply mul_le_mul _ hxσ (Real.rpow_nonneg xp.le _) (by positivity)
        exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left num ap.le) (by positivity) ds
      _ = _ := by field_simp
  have horizontal : ‖I₂ ν ε T X (3/4)‖ ≤ C*X/(ε*T) := by
    unfold I₂
    rw [norm_mul]
    have intb := intervalIntegral.norm_integral_le_of_norm_le_const hori
    have len : |b-3/4| ≤ 2 := by rw [abs_of_nonneg (sub_nonneg.mpr ends)]; linarith
    calc
      _ ≤ k*((3*A*Real.exp 1)*X/(ε*T)*2) :=
        mul_le_mul_of_nonneg_left (intb.trans (mul_le_mul_of_nonneg_left len (by positivity))) kp
      _ = (k*(6*A*Real.exp 1))*X/(ε*T) := by ring
      _ ≤ _ := by gcongr
  refine ⟨horizontal,by rw [I8I2 hx,norm_neg,norm_conj]; exact horizontal,?_⟩
  have vert (t : ℝ) (h : t∈uIoc (-T) T) :
      ‖SmoothedChebyshevIntegrand ν ε X ((3/4:ℝ)+t*I)‖ ≤ 6*A*T/ε*X^(3/4:ℝ) := by
    rw [uIoc_of_le (by linarith)] at h
    let s : ℂ := (3/4:ℝ)+t*I
    have sr : s.re=3/4 := by simp [s]
    have si : s.im=t := by simp [s]
    have sn : 3/4 ≤ ‖s‖ := sr ▸ re_le_norm s
    have gap : 1/4 ≤ ‖s-1‖ := by
      have a := abs_re_le_norm (s-1)
      rw [sub_re,sr,one_re] at a
      norm_num at a ⊢
      exact a
    have bd := point s (by rw [sr]; exact ⟨le_rfl,by norm_num⟩) gap ε he X xp
    rw [sr,si] at bd
    have ab : |t| ≤ T := abs_le.mpr ⟨h.1.le,h.2⟩
    have denom : 1/2 ≤ ‖s‖^2 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3/4) sn 2]
    have ds := mul_le_mul_of_nonneg_left denom epos.le
    refine bd.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg xp.le _))
    calc
      _ ≤ A*(3*T)/(ε*(1/2)) := div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) ap.le) (by positivity) ds
      _ = _ := by ring
  unfold I₃₇
  simp only [norm_mul,norm_I,one_mul]
  have vb := intervalIntegral.norm_integral_le_of_norm_le_const vert
  rw [sub_neg_eq_add,abs_of_nonneg (by linarith)] at vb
  calc
    _ ≤ k*((6*A*T/ε*X^(3/4:ℝ))*(T+T)) := mul_le_mul_of_nonneg_left vb kp
    _ = (k*(12*A))*X^(3/4:ℝ)*T^2/ε := by ring
    _ ≤ _ := by gcongr

end BandCollapse
