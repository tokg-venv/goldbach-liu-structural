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
  obtain ⟨hAin, hAo1, hAo2⟩ := hA
  obtain ⟨hBin, hBo1, hBo2⟩ := hB
  refine ⟨fun s => ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · have : (fun t : ℝ => (A s (onLine α t) + B s (onLine α t)) * h.1 t)
          = fun t : ℝ => A s (onLine α t) * h.1 t + B s (onLine α t) * h.1 t := by
        funext t; ring
      rw [this]
      exact (hAin s).1.add (hBin s).1
    · have : (fun t : ℝ => (A s (onLine β t) + B s (onLine β t)) * h.2 t)
          = fun t : ℝ => A s (onLine β t) * h.2 t + B s (onLine β t) * h.2 t := by
        funext t; ring
      rw [this]
      exact (hAin s).2.add (hBin s).2
  · have hfun : (fun t : ℝ =>
        (starRingEnd ℂ) (TapplyKernel (fun s z => A s z + B s z) α β (onLine α t) h)
          * h.1 t)
        = fun t : ℝ => (starRingEnd ℂ) (TapplyKernel A α β (onLine α t) h) * h.1 t
            + (starRingEnd ℂ) (TapplyKernel B α β (onLine α t) h) * h.1 t := by
      funext t
      rw [TapplyKernel_add (hAin (onLine α t)).1 (hBin (onLine α t)).1
        (hAin (onLine α t)).2 (hBin (onLine α t)).2]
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
      rw [TapplyKernel_add (hAin (onLine β t)).1 (hBin (onLine β t)).1
        (hAin (onLine β t)).2 (hBin (onLine β t)).2]
      simp only [map_add]
      ring
    rw [hfun]
    exact hAo2.add hBo2

set_option maxHeartbeats 2400000 in
/-- **`hadd` for the actual `T_N`.**  Under the integrability package for the three
blocks, the quadratic form of `T_N` (with the explicit model term `KN`) is the sum of the
three block quadratic forms. -/
theorem hadd_holds {N : ℕ} [NeZero N] {α β : ℝ} {h : ContourFun}
    (hP : KernelIntegrable (fun s z => Pkernel N s z) α β h)
    (hD : KernelIntegrable (fun s z => DkernelC N s z) α β h)
    (hK : KernelIntegrable (fun s z => Kkernel N s z) α β h) :
    TquadForm N (fun s z => KN N s z) α β h
      = TquadFormKernel (fun s z => Pkernel N s z) α β h
        + DquadForm N α β h
        + KquadFormBlock N α β h := by
  rw [TquadForm_eq_kernel]
  have hsplit : (fun s z => kernel N (fun s z => KN N s z) s z)
      = fun s z => Pkernel N s z + (DkernelC N s z + Kkernel N s z) := by
    funext s z
    rw [kernel_eq_blocks]
    ring
  rw [hsplit]
  have hDK : KernelIntegrable (fun s z => DkernelC N s z + Kkernel N s z) α β h :=
    hD.add hK
  rw [TquadFormKernel_add hP hDK]
  rw [TquadFormKernel_add hD hK]
  rw [DquadForm_eq_kernel]
  unfold KquadFormBlock
  ring

end BandCollapse