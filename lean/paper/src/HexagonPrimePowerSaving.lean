import HexagonPrimeContour

/-! # Power saving for the summatory von Mangoldt function under the verified GRH -/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Chebyshev
namespace BandCollapse

/-- Separate the five contour integrals and the Mellin residue before choosing
the smoothing width and truncation height. -/
private theorem hexagon_psi_contour_error :
    ∃ A : ℝ, 0<A ∧ ∃ e : ℝ, 0<e ∧ ∀ ε ∈ Ioo (0:ℝ) e, ε<1 →
      ∀ X : ℝ, 3<X → 2<X*ε → ∀ T : ℝ, 3<T →
      |Chebyshev.psi X-X| ≤ A*(ε*X*Real.log X + X*Real.log X/(ε*T) +
        X/(ε*T) + X^(3/4:ℝ)*T^2/ε + ε*X) := by
  obtain ⟨ν,dν,nν,sν,mν⟩ := SmoothExistence
  have hd : ContDiff ℝ 1 ν := dν.of_le (by simp)
  have hn : ∀ x>0,0≤ν x := fun x _ => nν x
  have hm : ∫ x in Ioi 0, ν x/x = 1 := by rwa [← integral_Ici_eq_integral_Ioi]
  obtain ⟨a,ap,close⟩ := SmoothedChebyshevClose hd sν hn hm
  obtain ⟨e,b,ep,bp,residue⟩ := MellinOfSmooth1cExplicit hd sν hm
  obtain ⟨c,cp,tail1⟩ := I1Bound sν hd hn hm
  obtain ⟨d,dp,tail9⟩ := I9Bound sν hd hn hm
  obtain ⟨f,fp,inside⟩ := hexagon_prime_contour_bounds hd sν
  let A := a+b+c+d+2*f
  have pa : 0<A := by dsimp [A]; positivity
  refine ⟨A,pa,e,ep,?_⟩
  intro ε he e1 X hx xε T ht
  have xp : 0<X := by linarith
  have tp : 0<T := by linarith
  have εp := he.1
  have lp : 0≤Real.log X := Real.log_nonneg (by linarith)
  obtain ⟨h2,h8,h37⟩ := inside ε ⟨he.1,e1⟩ X hx T ht
  have h1 := tail1 ε he.1 e1 X hx ht
  have h9 := tail9 he.1 e1 X hx ht
  let Z := mellin (fun x => (Smooth1 ν ε x:ℂ)) 1
  have re : ‖Z*(X:ℂ)-X‖ ≤ b*ε*X := by
    rw [show Z*(X:ℂ)-X=(Z-1)*(X:ℂ) by ring,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos xp]
    exact mul_le_mul_of_nonneg_right (residue ε he) xp.le
  have pull := SmoothedChebyshevPull1 he.1 e1 X hx tp (by norm_num : (0:ℝ)<3/4)
    (by norm_num) (hexagon_logDeriv_holo_rectangle T) sν hn hm hd
  have err : ‖SmoothedChebyshev ν ε X - (X:ℂ)‖ ≤
      c*X*Real.log X/(ε*T) + f*X/(ε*T) + f*X^(3/4:ℝ)*T^2/ε +
      f*X/(ε*T) + d*X*Real.log X/(ε*T) + b*ε*X := by
    rw [pull,add_sub_assoc]
    exact norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le
      (norm_add_le_of_le (norm_sub_le_of_le h1 h2) h37) h8) h9) re
  have triangle := norm_sub_le_norm_sub_add_norm_sub (Chebyshev.psi X:ℂ) (SmoothedChebyshev ν ε X) (X:ℂ)
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,norm_sub_rev (↑(Chebyshev.psi X) : ℂ) (SmoothedChebyshev ν ε X)] at triangle
  refine triangle.trans ((add_le_add (close X hx ε he.1 e1 xε) err).trans ?_)
  have ha : a≤A := by dsimp [A]; linarith
  have hb : b≤A := by dsimp [A]; linarith
  have hc : c+d≤A := by dsimp [A]; linarith
  have hf : 2*f≤A := by dsimp [A]; linarith
  have hf' : f≤A := by linarith
  calc
    _ = a*(ε*X*Real.log X)+(c+d)*(X*Real.log X/(ε*T))+
      (2*f)*(X/(ε*T))+ f*(X^(3/4:ℝ)*T^2/ε)+b*(ε*X) := by ring
    _ ≤ A*(ε*X*Real.log X)+A*(X*Real.log X/(ε*T))+
      A*(X/(ε*T))+A*(X^(3/4:ℝ)*T^2/ε)+A*(ε*X) := by gcongr
    _ = _ := by ring

/-- A uniform power saving for the actual summatory von Mangoldt function.
The exponent is chosen for the moving short interval required by Hexagon. -/
theorem hexagon_chebyshev_power_saving :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
      |Chebyshev.psi X-X| ≤ C*X^(63/64:ℝ) := by
  obtain ⟨A,ap,e,ep,bound⟩ := hexagon_psi_contour_error
  refine ⟨A*132,by positivity,?_⟩
  have grow := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/64)
  filter_upwards [grow.eventually_gt_atTop (max 4 (1/e)),eventually_gt_atTop (3:ℝ)] with X hr hx
  let r := X^(1/64:ℝ)
  change max 4 (1/e) < r at hr
  have r4 := (le_max_left 4 (1/e)).trans_lt hr
  have rp : 0<r := by linarith
  have r1 : 1≤r := by linarith
  have xp : 0<X := by linarith
  have xeq : X=r^64 := by
    dsimp only [r]
    rw [← Real.rpow_natCast (X^(1/64:ℝ)) 64,← Real.rpow_mul xp.le]
    norm_num
  have want : X^(63/64:ℝ)=r^63 := by
    dsimp [r]; rw [← Real.rpow_natCast,← Real.rpow_mul xp.le]; norm_num
  have pows {i j : ℕ} (le : i≤j) : r^i ≤ r^j := pow_le_pow_right₀ r1 le
  have εp : 0 < 1/r^2 := by positivity
  have εe : 1/r^2<e := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hr' := (le_max_right 4 (1/e)).trans_lt hr
    have := (div_lt_iff₀ ep).mp hr'
    have := mul_le_mul_of_nonneg_left (show r≤r^2 by simpa using pows (show 1≤2 by decide)) ep.le
    linarith
  have r2 : 1<r^2 := one_lt_pow₀ (by linarith) (by decide)
  have t3 : 3<r^6 := by have h := pows (show 1≤6 by decide); simp only [pow_one] at h; linarith
  have prod : X*(1/r^2) = r^62 := by rw [xeq]; field_simp
  have q : 2<X*(1/r^2) := by rw [prod]; have h := pows (show 1≤62 by decide); simp only [pow_one] at h; linarith
  have x34 : X^(3/4:ℝ) = r^48 := by
    dsimp only [r]; rw [← Real.rpow_natCast,← Real.rpow_mul xp.le]; norm_num
  have logX : Real.log X ≤ 64*r := by
    rw [xeq,Real.log_pow]; norm_num only [Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self rp.le) (by norm_num)
  have h := bound (1/r^2) ⟨εp,εe⟩ ((div_lt_one (by positivity)).mpr r2) X hx q (r^6) t3
  refine h.trans ?_
  rw [want,x34,xeq]
  suffices r^62*Real.log (r^64)+r^60*Real.log (r^64)+r^60+r^62+r^62 ≤ 132*r^63 by
    calc
      _ = A*(r^62*Real.log (r^64)+r^60*Real.log (r^64)+r^60+r^62+r^62) := by field_simp
      _ ≤ A*(132*r^63) := mul_le_mul_of_nonneg_left this ap.le
      _ = _ := by ring
  rw [xeq] at logX
  have l62 := mul_le_mul_of_nonneg_left logX (by positivity : 0≤r^62)
  have l60 := mul_le_mul_of_nonneg_left logX (by positivity : 0≤r^60)
  calc
    _ ≤ 64*r^63+64*r^61+r^60+r^62+r^62 := by linarith
    _ ≤ 132*r^63 := by
      have h60 := pows (show 60≤63 by decide)
      have h61 := pows (show 61≤63 by decide)
      have h62 := pows (show 62≤63 by decide)
      linarith [show 0≤r^63 by positivity]

end BandCollapse
