import RieszWindowMatrix

/-! # Signed congruence classes for two separated windows -/
set_option autoImplicit false
noncomputable section
namespace BandCollapse

private theorem sum_add_shifts {m N M L : ℕ} {w : ℕ → ℝ} (hN : 0 < N)
    (hm : ∀ n, w n ≠ 0 → m < n ∧ n ≤ M)
    (hL : ∀ j, w (m+j*N) ≠ 0 → j ≤ L) :
    (∑ n ∈ (Finset.Icc 1 M).filter (fun n => m ≡ n [MOD N]), w n) =
      ∑ j ∈ Finset.Icc 1 L, w (m+j*N) := by
  let idx := fun n : ℕ => (n-m)/N
  have inv {n : ℕ} (h : m ≡ n [MOD N]) (hw : w n ≠ 0) : m+idx n*N = n := by
    have hmn := (hm _ hw).1.le
    have hd := (Nat.modEq_iff_dvd' hmn).mp h
    dsimp [idx]; rw [Nat.div_mul_cancel hd]; omega
  refine Finset.sum_bij_ne_zero (fun n _ _ => idx n) ?_ ?_ ?_ ?_
  · intro n hn hw
    have he := inv (Finset.mem_filter.mp hn).2 hw
    have hj : idx n ≠ 0 := by intro hx; rw [hx,zero_mul,add_zero] at he; have := (hm _ hw).1; omega
    exact Finset.mem_Icc.mpr ⟨by omega,hL _ (by rwa [he])⟩
  · intro n hn hw n' hn' hw' h
    have e := inv (Finset.mem_filter.mp hn).2 hw
    have e' := inv (Finset.mem_filter.mp hn').2 hw'
    rw [h] at e; omega
  · intro j hj hw
    have hb := hm _ hw
    have hmod := (Nat.modEq_iff_exists_eq_add (show m ≤ m+j*N by omega)).mpr ⟨j,by rw [Nat.mul_comm N j]⟩
    refine ⟨m+j*N,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hb.2⟩,hmod⟩,hw,?_⟩
    simp [idx,Nat.mul_div_cancel _ hN]
  · intro n hn hw; rw [inv (Finset.mem_filter.mp hn).2 hw]

private theorem sum_sub_shifts {m N M L : ℕ} {w : ℕ → ℝ} (hN : 0 < N)
    (hm : ∀ n, w n ≠ 0 → m < n ∧ n ≤ M)
    (hL : ∀ j, w (j*N-m) ≠ 0 → j ≤ L) :
    (∑ n ∈ (Finset.Icc 1 M).filter (fun n => (m+n)%N = 0), w n) =
      ∑ j ∈ Finset.Icc 1 L, w (j*N-m) := by
  let idx := fun n : ℕ => (m+n)/N
  have inv {n : ℕ} (h : (m+n)%N=0) : idx n*N = m+n :=
    Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)
  refine Finset.sum_bij_ne_zero (fun n _ _ => idx n) ?_ ?_ ?_ ?_
  · intro n hn hw
    have he := inv (Finset.mem_filter.mp hn).2
    have hj : idx n ≠ 0 := by intro hx; rw [hx,zero_mul] at he; have := (hm _ hw).1; omega
    exact Finset.mem_Icc.mpr ⟨by omega,hL _ (by rwa [he,Nat.add_sub_cancel_left])⟩
  · intro n hn hw n' hn' hw' h
    have e := inv (Finset.mem_filter.mp hn).2
    have e' := inv (Finset.mem_filter.mp hn').2
    rw [h] at e; omega
  · intro j hj hw
    have hb := hm _ hw
    have he : m+(j*N-m) = j*N := by omega
    refine ⟨j*N-m,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hb.2⟩,by rw [he,Nat.mul_mod_left]⟩,hw,?_⟩
    dsimp [idx]; rw [he,Nat.mul_div_cancel _ hN]
  · intro n hn hw; rw [inv (Finset.mem_filter.mp hn).2,Nat.add_sub_cancel_left]

private theorem charFactorNat_in_row {N m n : ℕ} (hm : m.Coprime N) (hmn : m < n) :
    charFactorNat N n m = (if m ≡ n [MOD N] then 1 else 0) - (if (m+n)%N=0 then 1 else 0) := by
  have hcc : m ≡ n [MOD N] ∨ (m+n)%N=0 → n.Coprime N := by
    rintro (hp | hn)
    · obtain ⟨j,hj⟩ := (Nat.modEq_iff_exists_eq_add hmn.le).mp hp
      rw [hj]; exact (Nat.coprime_add_mul_left_left ..).mpr hm
    · have hd : n.gcd N ∣ m+n := (Nat.gcd_dvd_right n N).trans (Nat.dvd_of_mod_eq_zero hn)
      have hdm : n.gcd N ∣ m := (Nat.dvd_add_iff_left (Nat.gcd_dvd_left n N)).mpr hd
      change n.gcd N = 1
      exact Nat.dvd_one.mp (hm.gcd_eq_one ▸ Nat.dvd_gcd hdm (Nat.gcd_dvd_right n N))
  by_cases h : m ≡ n [MOD N] ∨ (m+n)%N=0
  · simp only [charFactorNat,ite_eq_left ((hcc h).mul_left hm),Nat.add_comm n m]
  · push Not at h
    simp [charFactorNat,Nat.add_comm n m,h.1,h.2]

private theorem lambda_row_decomposition {N M : ℕ} {f g : ℝ → ℝ}
    (hfg : ∀ {m n : ℕ}, f ((m:ℝ)/N) ≠ 0 → g ((n:ℝ)/N) ≠ 0 → m < n) :
    let S := Finset.Icc 1 M
    let a := fun m : ℕ => (ArithmeticFunction.vonMangoldt m:ℝ)*f ((m:ℝ)/N)
    let w := fun n : ℕ => (ArithmeticFunction.vonMangoldt n:ℝ)*g ((n:ℝ)/N)
    windowArithmetic N M (fun u => (f u:ℂ)) (fun u => (g u:ℂ)) =
      (((N:ℝ)⁻¹ * ∑ m ∈ S.filter (fun m => m.Coprime N), a m *
        ((∑ n ∈ S.filter (fun n => m ≡ n [MOD N]), w n) -
        ∑ n ∈ S.filter (fun n => (m+n)%N=0), w n)):ℝ):= by
  dsimp only
  let S := Finset.Icc 1 M
  let a := fun m : ℕ => (ArithmeticFunction.vonMangoldt m:ℝ)*f ((m:ℝ)/N)
  let w := fun n : ℕ => (ArithmeticFunction.vonMangoldt n:ℝ)*g ((n:ℝ)/N)
  let W := fun (n m : ℕ) => (a m:ℂ)*(w n:ℂ)*charFactorNat N n m
  have hsign (m n : ℕ) :
      (if n ≠ m ∧ (n*m).Coprime N ∧ (m ≡ n [MOD N] ∨ (n+m)%N=0) then W n m else 0) = W n m := by
    by_cases hf : f ((m:ℝ)/N) = 0
    · simp [W,a,hf]
    by_cases hg : g ((n:ℝ)/N) = 0
    · simp [W,w,hg]
    have hnm := (hfg hf hg).ne'
    by_cases hc : (n*m).Coprime N
    · by_cases hr : m ≡ n [MOD N] ∨ (n+m)%N=0
      · simp [hnm,hc,hr]
      · push Not at hr
        simp [W,charFactorNat,hnm,hr.1,hr.2]
    · simp [W,charFactorNat,hc]
  have he : windowArithmetic N M (fun u => (f u:ℂ)) (fun u => (g u:ℂ)) =
      (N:ℂ)⁻¹ * ∑ m ∈ S, ∑ n ∈ S, W n m := by
    rw [windowArithmetic,Finset.sum_comm (s := S) (t := S),quantitativePairs,Finset.sum_filter,Finset.sum_product]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro m _
    rw [← hsign m n]
    split_ifs
    · simp only [W,a,w,Complex.conj_ofReal,Complex.ofReal_mul]
      ring
    · rfl
  rw [he,Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]
  congr 1
  rw [Finset.sum_filter,Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hcop
  · rw [Complex.ofReal_mul,Finset.sum_filter,Finset.sum_filter,← Finset.sum_sub_distrib,Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hf : f ((m:ℝ)/N) = 0
    · simp [W,a,hf]
    by_cases hg : g ((n:ℝ)/N) = 0
    · simp [W,w,hg]
    unfold W
    rw [charFactorNat_in_row hcop (hfg hf hg)]
    split_ifs <;> simp [a,w]
  · simp only [Complex.ofReal_zero]
    apply Finset.sum_eq_zero
    intro n _
    have hc : ¬ (n*m).Coprime N := fun h => hcop (h.coprime_dvd_left (dvd_mul_left m n))
    simp [W,charFactorNat,hc]

/-- Reindex the finite congruence sum by positive shifts. Nonzero values
give strict endpoint inequalities even when the supporting intervals are closed. -/
theorem windowArithmetic_eq_lambdaSum {N M : ℕ} {af bf ag bg : ℝ} {f g : ℝ → ℝ}
    (hN : 0 < N) (hM : bg*N ≤ (M:ℝ)+1) (hsep : bf < ag) (hf : Continuous f) (hg : Continuous g)
    (hsf : ∀ u, u ∉ Set.Icc af bf → f u = 0) (hsg : ∀ u, u ∉ Set.Icc ag bg → g u = 0) :
    windowArithmetic N M (fun u => (f u:ℂ)) (fun u => (g u:ℂ)) =
      (lambdaSum N M (⌈bg-af⌉₊-1) (⌈bf+bg⌉₊-1) f g:ℂ) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have hfg {m n : ℕ} (hm : f ((m:ℝ)/N) ≠ 0) (hn' : g ((n:ℝ)/N) ≠ 0) : m < n := by
    have h := ((window_mem_open_of_ne_zero hf hsf hm).2.trans hsep).trans (window_mem_open_of_ne_zero hg hsg hn').1
    exact_mod_cast (div_lt_div_iff_of_pos_right hn).mp h
  rw [lambda_row_decomposition hfg]
  apply congrArg Complex.ofReal
  unfold lambdaSum
  rw [one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  by_cases hfm : f ((m:ℝ)/N) = 0
  · simp only [hfm,mul_zero,zero_mul]
  let w := fun n : ℕ => (ArithmeticFunction.vonMangoldt n:ℝ)*g ((n:ℝ)/N)
  have hg' {n : ℕ} (hw : w n ≠ 0) : g ((n:ℝ)/N) ≠ 0 := fun h => hw (by simp [w,h])
  have hm (n : ℕ) (hw : w n ≠ 0) : m < n ∧ n ≤ M := by
    have h := (div_lt_iff₀ hn).mp (window_mem_open_of_ne_zero hg hsg (hg' hw)).2
    have hi : n < M+1 := by exact_mod_cast h.trans_le hM
    exact ⟨hfg hfm (hg' hw),by omega⟩
  have hc {A : ℝ} {j : ℕ} (h : (j:ℝ) < A) : j ≤ ⌈A⌉₊-1 := by
    have h' : j < ⌈A⌉₊ := by exact_mod_cast h.trans_le (Nat.le_ceil A)
    omega
  have plus (j : ℕ) (hw : w (m+j*N) ≠ 0) : j ≤ ⌈bg-af⌉₊-1 := by
    have hh := (window_mem_open_of_ne_zero hg hsg (hg' hw)).2
    have he : ((m+j*N:ℕ):ℝ)/N = (m:ℝ)/N+j := by push_cast; field_simp
    rw [he] at hh
    exact hc (by linarith [(window_mem_open_of_ne_zero hf hsf hfm).1])
  have minus (j : ℕ) (hw : w (j*N-m) ≠ 0) : j ≤ ⌈bf+bg⌉₊-1 := by
    have hh := (window_mem_open_of_ne_zero hg hsg (hg' hw)).2
    have hsub : m ≤ j*N := by have := (hm _ hw).1; omega
    have he : ((j*N-m:ℕ):ℝ)/N = (j:ℝ)-(m:ℝ)/N := by rw [Nat.cast_sub hsub]; push_cast; field_simp
    rw [he] at hh
    exact hc (by linarith [(window_mem_open_of_ne_zero hf hsf hfm).2])
  rw [sum_add_shifts hN hm plus,sum_sub_shifts hN hm minus]

private theorem lambdaSum_cutoff {N M Lp Lm : ℕ} {bf af : ℝ} {f g : ℝ → ℝ}
    (hn : 0 < (N:ℝ)) (hM : ⌊bf*N⌋₊ ≤ M) (hsf : ∀ u, u ∉ Set.Icc af bf → f u = 0) :
    lambdaSum N M Lp Lm f g = lambdaSum N ⌊bf*N⌋₊ Lp Lm f g := by
  unfold lambdaSum
  congr 1
  symm
  apply Finset.sum_subset
  · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl hM)
  intro n hn' hn''
  obtain ⟨hn1,hcop⟩ := Finset.mem_filter.mp hn'
  have h : ¬ n ≤ ⌊bf*N⌋₊ := fun hc => hn'' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn1).1,hc⟩,hcop⟩)
  have hz : f ((n:ℝ)/N) = 0 := hsf _ (fun hc => h (Nat.le_floor ((div_le_iff₀ hn).mp hc.2)))
  simp [hz]

/-- Theorem 6.1, with the arithmetic term in its two positive shift ranges
and the signed model integral cut off at the strict upper endpoint. -/
theorem riesz_matrix_eq_lambdaSum_sub_modelSum {N : ℕ} [NeZero N] {α β af bf ag bg : ℝ} {f g : ℝ → ℝ}
    (hN : 2 < N) (hα : 0 < α) (hβ : 0 < β) (hα' : α < 1/2) (hβ' : β < 1/2) (hab : α ≠ β)
    (ha : 0 < af) (hfa : af ≤ bf) (hsep : bf < ag) (hgb : ag ≤ bg)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hsf : ∀ u, u ∉ Set.Icc af bf → f u = 0) (hsg : ∀ u, u ∉ Set.Icc ag bg → g u = 0) :
    let p := fun y => (rieszAngularProfile N α β f y : ℂ)
    let q := fun y => (rieszAngularProfile N α β g y : ℂ)
    contourMatrix (kernel N (KNc N)) α β
        (fun t => UH p (onLine α t),fun t => UH p (onLine β t))
        (fun t => UH q (onLine α t),fun t => UH q (onLine β t)) =
      ((lambdaSum N ⌊bf*N⌋₊ (⌈bg-af⌉₊-1) (⌈bf+bg⌉₊-1) f g -
        modelSum N (⌈bf+bg⌉₊-1) (fun j => Jfun f g j) : ℝ):ℂ) := by
  dsimp only
  obtain ⟨B,_,H⟩ := residual_matrix_riesz_windows hN hα hβ hα' hβ' hab ha hfa hsep hgb hf hg hsf hsg
  let Ξ := max B (Real.log (bg*N))
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hbg : 0 < bg := (ha.trans (hfa.trans_lt hsep)).trans_le hgb
  have he : bg*N ≤ Real.exp Ξ := by
    rw [← Real.exp_log (mul_pos hbg hn)]
    exact Real.exp_le_exp.mpr (le_max_right ..)
  have hm : ⌊bf*N⌋₊ ≤ ⌊Real.exp Ξ⌋₊ := Nat.floor_mono ((mul_le_mul_of_nonneg_right (hsep.le.trans hgb) hn.le).trans he)
  rw [H Ξ (le_max_left ..),windowArithmetic_eq_lambdaSum (by omega : 0 < N)
    (he.trans (Nat.lt_floor_add_one _).le) hsep hf.continuous hg.continuous hsf hsg,
    lambdaSum_cutoff hn hm hsf,Complex.ofReal_sub]

end BandCollapse
