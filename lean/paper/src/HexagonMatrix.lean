import HardyWindowNorm

/-! # Matrix elements for a test window affine on each side of a shift -/
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped BigOperators Topology
namespace BandCollapse

/-- The model integral at shift k is a first moment if the two translated
pieces of g are affine. A common constant cancels, including for plateaus. -/
theorem Jfun_affine_shift {f g : ℝ → ℝ} {a b k v p q : ℝ}
    (hs : ∀ u, u ∉ Set.Icc a b → f u=0)
    (hpos : ∀ u ∈ Set.Icc a b, g (k+u) = v+p*u)
    (hneg : ∀ u ∈ Set.Icc a b, g (k-u) = v-q*u) :
    Jfun f g k = (p+q)*∫ u, u*f u := by
  rw [Jfun,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  by_cases h : u ∈ Set.Icc a b
  · rw [add_comm u k,hpos u h,hneg u h]; ring
  simp [hs u h]

/-- The model contribution vanishes when the upper window has the same
plateau on both sides of each allowed integer shift. -/
theorem modelSum_zero_of_plateaus {N K : ℕ} {f g : ℝ → ℝ} {a b : ℝ} (hb : 0 ≤ a)
    (hs : ∀ u, u ∉ Set.Icc a b → f u=0) (v : ℕ → ℝ)
    (hg : ∀ j ∈ Finset.Icc 1 K, ∀ u ∈ Set.Icc ((j:ℝ)-b) (j+b), g u = v j) :
    modelSum N K (fun j => Jfun f g j) = 0 := by
  unfold modelSum
  apply Finset.sum_eq_zero
  intro j hj
  have eqJ := Jfun_affine_shift (g := g) (k := (j:ℝ)) (v := v j) (p := 0) (q := 0) hs
    (fun u hu => by simpa using hg j hj _ ⟨by linarith [hu.1,hu.2],by linarith [hu.2]⟩)
    (fun u hu => by simpa using hg j hj _ ⟨by linarith [hu.2],by linarith [hu.1,hu.2]⟩)
  simp [eqJ]

/-- Exact removal of the upper physical window from the finite arithmetic
sum when it takes a common plateau value around each shift. -/
theorem lambdaSum_plateaus {N M K : ℕ} (hn : 0<N) (hm : M<N) {b : ℝ} (hM : (M:ℝ)/N ≤ b)
    (f g : ℝ → ℝ) (v : ℕ → ℝ)
    (hg : ∀ j ∈ Finset.Icc 1 K, ∀ u ∈ Set.Icc ((j:ℝ)-b) (j+b), g u=v j) :
    lambdaSum N M K K f g = (1/(N:ℝ)) *
      ∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N),
        ArithmeticFunction.vonMangoldt m * f ((m:ℝ)/N) *
          ∑ j ∈ Finset.Icc 1 K, v j*(ArithmeticFunction.vonMangoldt (m+j*N)-
                                     ArithmeticFunction.vonMangoldt (j*N-m)) := by
  unfold lambdaSum
  congr 1
  apply Finset.sum_congr rfl
  intro m hmem
  have hmM := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hn
  have hmr : (m:ℝ)/N ≤ b := (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmM) hNr.le).trans hM
  have hz : 0 ≤ (m:ℝ)/N := by positivity
  rw [← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : m ≤ j*N := (hmM.trans hm.le).trans (Nat.le_mul_of_pos_left N (Finset.mem_Icc.mp hj).1)
  have gp : g (((m+j*N:ℕ):ℝ)/N) = v j := by
    apply hg j hj
    push_cast
    constructor <;> field_simp at hmr ⊢ <;> nlinarith
  have gm : g (((j*N-m:ℕ):ℝ)/N) = v j := by
    apply hg j hj
    rw [Nat.cast_sub hjm,Nat.cast_mul]
    constructor <;> field_simp at hmr ⊢ <;> nlinarith
  rw [gp,gm]; ring

/-- The signed arithmetic sum B_N of the single-shift Hexagon identity.
The input B is evaluated on the integer grid. -/
def hexagonBias (N : ℕ) (B : ℝ → ℝ) : ℝ :=
  ∑ m ∈ (Finset.Icc 1 (N-1)).filter (fun m => Nat.Coprime m N),
    ArithmeticFunction.vonMangoldt m * B m *
      (ArithmeticFunction.vonMangoldt (N-m) - ArithmeticFunction.vonMangoldt (N+m))

/-- The pivotal Hexagon identity on the actual continued contour, with
the m<N range and its sign. A lower window below 1/10 and the plateau on
[9/10,11/10] leave just the two shifts N±m. -/
theorem hexagon_matrix_eq_neg_bias {N : ℕ} [NeZero N] {α β a b : ℝ} {f g : ℝ → ℝ}
    (hN : 2<N) (hα : 0<α) (hβ : 0<β) (hα' : α<1/2) (hβ' : β<1/2) (hab : α≠β)
    (ha : 0<a) (hb : a≤b) (hcut : b≤1/10)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs : ∀ u, u ∉ Set.Icc a b → f u=0)
    (hsg : ∀ u, u ∉ Set.Icc (4/5:ℝ) (6/5) → g u=0)
    (hg1 : ∀ u ∈ Set.Icc (9/10:ℝ) (11/10), g u=1) :
    let p := fun y => (rieszAngularProfile N α β f y:ℂ)
    let q := fun y => (rieszAngularProfile N α β g y:ℂ)
    contourMatrix (kernel N (KNc N)) α β
      (fun t => UH p (onLine α t),fun t => UH p (onLine β t))
      (fun t => UH q (onLine α t),fun t => UH q (onLine β t)) =
      ((-hexagonBias N (fun m => f (m/N))/(N:ℝ) : ℝ):ℂ) := by
  have hn : 0<N := by omega
  have hnR : 0<(N:ℝ) := by exact_mod_cast hn
  let M := ⌊b*(N:ℝ)⌋₊
  have hfloor : (M:ℝ) ≤ b*N := Nat.floor_le (mul_nonneg (ha.le.trans hb) hnR.le)
  have hM : M<N := by
    exact_mod_cast lt_of_le_of_lt hfloor (mul_lt_of_lt_one_left hnR (by linarith))
  have hm : (M:ℝ)/N ≤ b := (div_le_iff₀ hnR).mpr hfloor
  have hp : ⌈(6/5:ℝ)-a⌉₊=2 := (Nat.ceil_eq_iff (by decide)).2 (by push_cast; constructor <;> linarith)
  have hq : ⌈b+(6/5:ℝ)⌉₊=2 := (Nat.ceil_eq_iff (by decide)).2 (by push_cast; constructor <;> linarith)
  have plateau (j : ℕ) (hj : j ∈ Finset.Icc 1 1) (u : ℝ) (hu : u ∈ Set.Icc ((j:ℝ)-b) (j+b)) : g u=1 := by
    simp at hj; subst j
    apply hg1; constructor <;> norm_num at hu ⊢ <;> linarith [hu.1,hu.2]
  have hi := riesz_matrix_eq_lambdaSum_sub_modelSum hN hα hβ hα' hβ' hab ha hb
    (show b < (4/5:ℝ) by linarith) (show (4/5:ℝ) ≤ 6/5 by norm_num) hf hg hs hsg
  dsimp only at hi ⊢
  rw [hi,hp,hq]
  change ((lambdaSum N M 1 1 f g - modelSum N 1 (fun j => Jfun f g j):ℝ):ℂ) = _
  rw [modelSum_zero_of_plateaus ha.le hs (fun _ => (1:ℝ)) plateau,sub_zero,
    lambdaSum_plateaus hn hM hm f g (fun _ => (1:ℝ)) plateau]
  congr 1
  simp only [Finset.Icc_self,Finset.sum_singleton,one_mul]
  let S := fun m : ℕ => ArithmeticFunction.vonMangoldt m * f ((m:ℝ)/N) *
    (ArithmeticFunction.vonMangoldt (N-m)-ArithmeticFunction.vonMangoldt (N+m))
  have he : (∑ m ∈ (Finset.Icc 1 M).filter (fun m => Nat.Coprime m N), S m) =
      hexagonBias N (fun m => f (m/N)) := by
    unfold hexagonBias
    apply Finset.sum_subset
    · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl (by omega))
    intro m hj hm'
    obtain ⟨hR,hcop⟩ := Finset.mem_filter.mp hj
    have hm' : ¬ m≤M := fun h => hm' (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hR).1,h⟩,hcop⟩)
    have hzero : f ((m:ℝ)/N)=0 := hs _ (fun hh => hm' (Nat.le_floor ((div_le_iff₀ hnR).mp hh.2)))
    simp [S,hzero]
  rw [← he,← Finset.sum_neg_distrib,one_div,mul_comm,← div_eq_mul_inv]
  congr 1
  apply Finset.sum_congr rfl
  intro m _
  dsimp [S]
  rw [Nat.add_comm N]
  ring


/-- The finite signed bias is bounded by the norm of the actual Hardy
compression and the two explicit window energies. -/
theorem hexagon_bias_le_hardy_norm {N : ℕ} [NeZero N] {α β a b : ℝ} {f g : ℝ → ℝ}
    (hN : 2<N) (hα : 0<α) (hβ : 0<β) (hα' : α<1/2) (hβ' : β<1/2) (hab : α<β)
    (ha : 0<a) (hb : a≤b) (hcut : b≤1/10)
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hs : ∀ u, u ∉ Set.Icc a b → f u=0)
    (hsg : ∀ u, u ∉ Set.Icc (4/5:ℝ) (6/5) → g u=0)
    (hg1 : ∀ u ∈ Set.Icc (9/10:ℝ) (11/10), g u=1) :
    |hexagonBias N (fun m => f (m/N))| ≤ (N:ℝ) *
      (‖hardyResidualOperator N hα hβ hα' hβ'‖ *
        Real.sqrt (rieszWindowEnergy N α β g) * Real.sqrt (rieszWindowEnergy N α β f)) := by
  have hsep : b < (4/5:ℝ) := by linarith
  have hgR : (4/5:ℝ) ≤ 6/5 := by norm_num
  have he := hexagon_matrix_eq_neg_bias hN hα hβ hα' hβ' hab.ne ha hb hcut hf hg hs hsg hg1
  have hm := riesz_matrix_eq_lambdaSum_sub_modelSum hN hα hβ hα' hβ' hab.ne ha hb hsep hgR hf hg hs hsg
  have hbnd := arithmetic_model_le_hardy_opNorm hN hα hβ hα' hβ' hab ha hb hsep hgR hf hg hs hsg
  dsimp only at he hm
  have eqR := Complex.ofReal_injective (hm.symm.trans he)
  have hn : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hAbsN : |(N:ℝ)|=(N:ℝ) := abs_of_pos hn
  rw [eqR,abs_div,abs_neg,hAbsN] at hbnd
  simpa only [mul_comm (N:ℝ)] using (div_le_iff₀ hn).mp hbnd

end BandCollapse
