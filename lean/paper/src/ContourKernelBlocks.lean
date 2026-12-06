import ContourKernel
import KModel

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-!
# The three kernel blocks of `T_N`, and `hadd`

The kernel of `T_N` splits pointwise into the three blocks

  `Pkernel + DkernelC + Kkernel = kernel N KN`,

with

* `Pkernel s z = P_N(s, conj z)/((1+s)(1+conj z)) = PN N s z / weight` (the `P` block);
* `DkernelC N s z = -D_N(s+conj z)/weight` (the `D` block, from `ContourDBlock`);
* `Kkernel N s z = -K_N(s, conj z)/weight = -KN N s (conj z)/weight` (the `K` block).

The corresponding quadratic forms are `TquadFormKernel Pkernel`, `DquadForm`, and
`KquadFormBlock`.  `hadd_holds` proves that the quadratic form of `T_N` is their sum,
from the additivity of `TquadFormKernel` (which needs the integrability package
`KernelIntegrable`, the Li--Liu Proposition 5.3 input, on each block).
-/

noncomputable section

open MeasureTheory
open scoped Topology BigOperators

namespace BandCollapse

/-- The `P_N` block of the kernel: `PN N s z` divided by the Hardy weight. -/
noncomputable def Pkernel (N : ℕ) [NeZero N] (s z : ℂ) : ℂ :=
  PN N s z / ((1 + s) * (1 + starRingEnd ℂ z))

/-- The `K_N` block of the kernel: `-K_N(s, conj z)` divided by the Hardy weight. -/
noncomputable def Kkernel (N : ℕ) (s z : ℂ) : ℂ :=
  -KN N s (starRingEnd ℂ z) / ((1 + s) * (1 + starRingEnd ℂ z))

/-- The quadratic form of the `K` block, as a `ContourFun → ℂ` functional. -/
noncomputable def KquadFormBlock (N : ℕ) (α β : ℝ) (h : ContourFun) : ℂ :=
  TquadFormKernel (fun s z => Kkernel N s z) α β h

/-- `DquadForm` is the kernel quadratic form of `DkernelC`. -/
theorem DquadForm_eq_kernel (N : ℕ) (α β : ℝ) (h : ContourFun) :
    DquadForm N α β h = TquadFormKernel (fun s z => DkernelC N s z) α β h := rfl

/-- **Pointwise splitting of the `T_N` kernel** (with model term `KN`). -/
theorem kernel_eq_blocks {N : ℕ} [NeZero N] (s z : ℂ) :
    kernel N (fun s z => KN N s z) s z
      = Pkernel N s z + DkernelC N s z + Kkernel N s z := by
  unfold kernel Pkernel DkernelC Kkernel
  ring

/-- **Closure of the integrability package under addition.** -/
theorem KernelIntegrable.add {A B : ℂ → ℂ → ℂ} {α β : ℝ} {h : ContourFun}
    (hA : KernelIntegrable A α β h) (hB : KernelIntegrable B α β h) :
    KernelIntegrable (fun s z => A s z + B s z) α β h := by
  obtain ⟨hA1, hA2, hA3, hA4, hAo1, hAo2⟩ := hA
  obtain ⟨hB1, hB2, hB3, hB4, hBo1, hBo2⟩ := hB
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hfun : (fun τ : ℝ =>
        (A (onLine α t) (onLine α τ) + B (onLine α t) (onLine α τ)) * h.1 τ)
        = fun τ : ℝ => A (onLine α t) (onLine α τ) * h.1 τ
            + B (onLine α t) (onLine α τ) * h.1 τ := by
      funext τ; ring
    rw [hfun]
    exact (hA1 t).add (hB1 t)
  · intro t
    have hfun : (fun τ : ℝ =>
        (A (onLine α t) (onLine β τ) + B (onLine α t) (onLine β τ)) * h.2 τ)
        = fun τ : ℝ => A (onLine α t) (onLine β τ) * h.2 τ
            + B (onLine α t) (onLine β τ) * h.2 τ := by
      funext τ; ring
    rw [hfun]
    exact (hA2 t).add (hB2 t)
  · intro t
    have hfun : (fun τ : ℝ =>
        (A (onLine β t) (onLine α τ) + B (onLine β t) (onLine α τ)) * h.1 τ)
        = fun τ : ℝ => A (onLine β t) (onLine α τ) * h.1 τ
            + B (onLine β t) (onLine α τ) * h.1 τ := by
      funext τ; ring
    rw [hfun]
    exact (hA3 t).add (hB3 t)
  · intro t
    have hfun : (fun τ : ℝ =>
        (A (onLine β t) (onLine β τ) + B (onLine β t) (onLine β τ)) * h.2 τ)
        = fun τ : ℝ => A (onLine β t) (onLine β τ) * h.2 τ
            + B (onLine β t) (onLine β τ) * h.2 τ := by
      funext τ; ring
    rw [hfun]
    exact (hA4 t).add (hB4 t)
  · have hfun : (fun t : ℝ =>
        (starRingEnd ℂ) (TapplyKernel (fun s z => A s z + B s z) α β (onLine α t) h)
          * h.1 t)
        = fun t : ℝ => (starRingEnd ℂ) (TapplyKernel A α β (onLine α t) h) * h.1 t
            + (starRingEnd ℂ) (TapplyKernel B α β (onLine α t) h) * h.1 t := by
      funext t
      rw [TapplyKernel_add (hA1 t) (hB1 t) (hA2 t) (hB2 t)]
      simp only [map_add]
      ring
    rw [hfun]
    exact hAo1.add hBo1
  · have hfun : (fun t : ℝ =>
        (starRingEnd ℂ) (TapplyKernel (fun s z => A s z + B s z) α β (onLine β t) h)
          * h.2 t)
        = fun t : ℝ => (starRingEnd ℂ) (TapplyKernel A α β (onLine β t) h) * h.2 t
            + (starRingEnd ℂ) (TapplyKernel B α β (onLine β t) h) * h.2 t := by
      funext t
      rw [TapplyKernel_add (hA3 t) (hB3 t) (hA4 t) (hB4 t)]
      simp only [map_add]
      ring
    rw [hfun]
    exact hAo2.add hBo2

set_option maxHeartbeats 2400000 in
/-- Split the contour quadratic form into its P, D, and model blocks. -/
theorem hadd_holds_of_model {N : ℕ} [NeZero N] {α β : ℝ} {h : ContourFun}
    (model : ℂ → ℂ → ℂ)
    (hP : KernelIntegrable (Pkernel N) α β h)
    (hD : KernelIntegrable (DkernelC N) α β h)
    (hK : KernelIntegrable (fun s z => -model s (starRingEnd ℂ z) /
      ((1 + s) * (1 + starRingEnd ℂ z))) α β h) :
    TquadForm N model α β h =
      TquadFormKernel (Pkernel N) α β h + DquadForm N α β h +
        TquadFormKernel (fun s z => -model s (starRingEnd ℂ z) /
          ((1 + s) * (1 + starRingEnd ℂ z))) α β h := by
  let K (s z : ℂ) := -model s (starRingEnd ℂ z) / ((1 + s) * (1 + starRingEnd ℂ z))
  rw [TquadForm_eq_kernel]
  have hsplit : kernel N model = fun s z => Pkernel N s z + (DkernelC N s z + K s z) := by
    funext s z
    unfold kernel Pkernel DkernelC K
    ring
  rw [hsplit]
  have hDK : KernelIntegrable (fun s z => DkernelC N s z + K s z) α β h := hD.add hK
  rw [TquadFormKernel_add hP hDK, TquadFormKernel_add hD hK, DquadForm_eq_kernel]
  ring

/-- Split the contour quadratic form using the original Dirichlet-series model KN. -/
theorem hadd_holds {N : ℕ} [NeZero N] {α β : ℝ} {h : ContourFun}
    (hP : KernelIntegrable (fun s z => Pkernel N s z) α β h)
    (hD : KernelIntegrable (fun s z => DkernelC N s z) α β h)
    (hK : KernelIntegrable (fun s z => Kkernel N s z) α β h) :
    TquadForm N (fun s z => KN N s z) α β h
      = TquadFormKernel (fun s z => Pkernel N s z) α β h
        + DquadForm N α β h
        + KquadFormBlock N α β h :=
  hadd_holds_of_model (KN N) hP hD hK

end BandCollapse
