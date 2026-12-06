import LiLiuSpectral
import CertificateTwinPrime
import ContourHilbertOperator
import DNNat

/-! # The boundary kernel in the original Li–Liu definitions -/
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open MathlibNt.SieveTheory.SingularSeries
namespace BandCollapse

/-- The Euler product and finite correction in both versions give the same
singular series, with the factor of two included. -/
theorem singularSeries_eq_original (N : ℕ) :
    singularSeries N = ConditionalGoldbach.singularSeries N := by
  classical
  let f := fun n : ℕ => 1+liuBaseDeviation n
  let e := fun p : OddPrime => ((p : Nat.Primes):ℕ)
  have hinj : Function.Injective e := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hon : (f ∘ e) = fun p : OddPrime => 1-primeShiftSq p := by
    funext p
    have ht : 2 < ((p:Nat.Primes):ℕ) := by have := p.1.2.two_le; have := p.2; omega
    simp [f,e,liuBaseDeviation,p.1.2,ht,primeShiftSq,div_eq_mul_inv,inv_pow,sub_eq_add_neg]
  have hoff (n : ℕ) (hn : n ∉ Set.range e) : f n=1 := by
    have no : ¬(n.Prime ∧ 2<n) := fun h => hn ⟨⟨⟨n,h.1⟩,by change n≠2; omega⟩,rfl⟩
    simp [f,liuBaseDeviation,no]
  have prod : HasProd f twinPrimeConstant :=
    (hinj.hasProd_iff hoff).mp (hon ▸ multipliable_twinProduct.hasProd)
  have hC : liuUniversalProduct=twinPrimeConstant := prod.tprod_eq
  have hfin : N.primeFactors.filter (fun p => p≠2)=N.primeFactors.filter (fun p => 2<p) := by
    ext p
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hp,h⟩
    · have := (Nat.prime_of_mem_primeFactors hp).two_le
      exact ⟨hp,by omega⟩
    · exact ⟨hp,by omega⟩
  rw [singularSeries,ConditionalGoldbach.singularSeries,liuSingularSeries,hC,hfin]
  unfold liuCorrection liuCorrectionFactor
  ring

private theorem PNprod_eq_original (N : ℕ) (w : ℂ) :
    PNprod N w = ConditionalGoldbach.densityEulerProduct N w := by
  classical
  let S := {p : ℕ | p.Prime ∧ 2<p ∧ ¬p∣N}
  let F := fun p : ℕ => 1+(p:ℂ)^(-w)/((p:ℂ)-2)
  change (∏' p : S, F (p:ℕ)) = _
  rw [tprod_subtype S F]
  apply tprod_congr
  intro p
  by_cases hp : p∈S <;> simp [Set.mulIndicator,F,S] at hp ⊢

private theorem DN_eq_original (N : ℕ) (w : ℂ) :
    DN N w = ConditionalGoldbach.diagonalSeries N w := by
  rw [DN_eq_tsum_nat,ConditionalGoldbach.diagonalSeries]
  apply tsum_congr
  intro n
  rw [Complex.cpow_neg]
  by_cases h : n.Coprime N
  · by_cases pos : 0<n
    · simp only [pos,true_and,ConditionalGoldbach.mangoldt,div_eq_mul_inv]
      split_ifs
      rfl
    · have zero : n=0 := by omega
      subst n
      simp
  · simp [h]

private theorem PN_eq_original (N : ℕ) [NeZero N] (s z : ℂ) :
    PN N s z = ConditionalGoldbach.characterKernel N s (conj z) := by
  classical
  simp only [PN,ConditionalGoldbach.characterKernel,ConditionalGoldbach.oddCharacters,Finset.sum_filter,
    DirichletCharacter.Odd,gchi,ConditionalGoldbach.logDerivative,logDeriv,starRingEnd_self_apply,Pi.div_apply]
  rfl

/-- On the two open Beta lines the project kernel is pointwise identical to
the original weighted residual kernel, including the conjugated second slot. -/
theorem residualKernel_eq_original {N : ℕ} [NeZero N] {s z : ℂ}
    (hs : 0<s.re) (hs' : s.re<1/2) (hz : 0<z.re) (hz' : z.re<1/2) :
    kernel N (KNc N) s z = ConditionalGoldbach.weightedKernel N s z := by
  have hhalf (t : ℂ) (h : t.re<1/2) : t≠1/2 := by
    intro he
    rw [he] at h
    norm_num at h
  have hsum : s+conj z≠1 := by
    intro he
    have re := congrArg Complex.re he
    simp only [Complex.add_re,Complex.conj_re,Complex.one_re] at re
    linarith
  rw [kernel,ConditionalGoldbach.weightedKernel,ConditionalGoldbach.residual,PN_eq_original,DN_eq_original]
  rw [KNc_eq_212 (NeZero.pos N) hs (by linarith) (hhalf _ hs') (by simpa using hz)
    (by simp only [Complex.conj_re]; linarith) (hhalf _ (by simpa using hz')) hsum]
  rw [singularSeries_eq_original,PNprod_eq_original,ConditionalGoldbach.continuedModel,show 1-(s+conj z)=1-s-conj z by ring]
  rfl

end BandCollapse
