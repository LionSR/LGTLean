/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PhaseInfraredBound
import LGTLean.Net.TorusFlow

/-!
# Order of the phases of a kernel of heat type on the torus in at least three dimensions

Let `K` be a kernel of heat type for a phase `χ` (`LGT.IsPhaseKernel`), with the constant `Λ ≥ 1`;
for the heat kernel of `U(1)` at the time `s` it is `Λ = e^{2s}`. On the torus `(ℤ/L)^d`, `L` even,
with the weight `W(g) = Π_{(x, y)} K(g_x, g_y)`:

* `⟨|Σ_e f_e (χ(g_x) - χ(g_y))|²⟩ ≤ (Λ - 1) Σ_e f_e²` for every function `f` of the links
  (`LGT.IsPhaseKernel.integral_sq_flow_torus_le`), in every dimension;
* `⟨Re χ(g_x) χ(g_y)‾⟩ ≥ 1 - 32 d² (Λ - 1)` for `d ≥ 3` and **all** vertices `x`, `y`, uniformly in
  `L` (`LGT.IsPhaseKernel.torus_order`).

*Proof.* The first item is the infrared bound of `LGTLean/Net/PhaseInfraredBound.lean` for the
reflections through the centres of links. For the second one takes for `f` the flow of bounded
energy from `x` to `y` of `LGTLean/Net/TorusFlow.lean`. No Fourier transform on the torus is used.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Finset
open scoped ComplexConjugate

noncomputable section

namespace LGT.IsPhaseKernel

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K κ : X → X → ℝ} {χ ζ : X → ℂ} {Λ : ℝ} (hK : IsPhaseKernel μ K κ χ ζ Λ) {d L : ℕ} [NeZero L]

include hK

/-- **The infrared bound on the torus** `(ℤ/L)^d`, `L` even. -/
theorem integral_sq_flow_torus_le (hΛ : 1 ≤ Λ) (hL : Even L)
    (f : (Fin d → ZMod L) × Fin d → ℝ) :
    ∫ g : (Fin d → ZMod L) → X, kernelWeight K torusSrc torusDst g *
        ‖∑ e, (f e : ℂ) * (χ (g (torusSrc e)) - χ (g (torusDst e)))‖ ^ 2
        ∂Measure.pi (fun _ ↦ μ) ≤
      (Λ - 1) * (∫ g : (Fin d → ZMod L) → X, kernelWeight K torusSrc torusDst g
        ∂Measure.pi fun _ ↦ μ) * ∑ e, f e ^ 2 := by
  refine hK.integral_sq_flow_le hΛ (ι := Fin d × ZMod L)
    (fun p ↦ isLinkReflection_torus hL p.1 p.2) (fun e ↦ ⟨(e.2, e.1 e.2), ?_⟩) f
  obtain ⟨x, i⟩ := e
  have hL0 := NeZero.pos L
  obtain ⟨l, hl⟩ := hL
  have h1 : (x i - (x i + 1)).val = L - 1 := by
    have h2 : x i - (x i + 1) = ((L - 1 : ℕ) : ZMod L) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]
      ring_nf
    rw [h2, ZMod.val_natCast_of_lt (by omega)]
  have h3 : ((x + Pi.single i 1 : Fin d → ZMod L) i - (x i + 1)).val = 0 := by
    rw [Pi.add_apply, Pi.single_eq_same, sub_self, ZMod.val_zero]
  change ¬ ((x i - (x i + 1)).val < L / 2 ↔
    ((x + Pi.single i 1 : Fin d → ZMod L) i - (x i + 1)).val < L / 2)
  rw [h1, h3]
  omega

/-- **Order of the phases in at least three dimensions**, for all pairs of vertices and uniformly in
the size of the torus. -/
theorem torus_order (hΛ : 1 ≤ Λ) (hL : Even L) (hd : 3 ≤ d) (x y : Fin d → ZMod L) :
    (1 - 32 * (d : ℝ) ^ 2 * (Λ - 1)) * ∫ g : (Fin d → ZMod L) → X,
        kernelWeight K torusSrc torusDst g ∂Measure.pi (fun _ ↦ μ) ≤
      ∫ g : (Fin d → ZMod L) → X, kernelWeight K torusSrc torusDst g *
        (χ (g x) * conj (χ (g y))).re ∂Measure.pi (fun _ ↦ μ) := by
  obtain ⟨f, hf, hs⟩ := exists_torusFlow hd x y
  have h1 := hK.integral_sq_flow_torus_le hΛ hL f
  set Z := ∫ g : (Fin d → ZMod L) → X, kernelWeight K torusSrc torusDst g
    ∂Measure.pi (fun _ ↦ μ) with hZ
  have hZ0 : 0 ≤ Z := integral_nonneg fun g ↦ hK.kernelWeight_nonneg _ _ g
  have h2 := h1.trans (mul_le_mul_of_nonneg_left hf (mul_nonneg (sub_nonneg.2 hΛ) hZ0))
  have hW := hK.isBddMeas_kernelWeight (V := Fin d → ZMod L) (torusSrc (D := d) (L := L)) torusDst
  have h3 : ∀ g : (Fin d → ZMod L) → X, kernelWeight K torusSrc torusDst g *
      ‖∑ e, (f e : ℂ) * (χ (g (torusSrc e)) - χ (g (torusDst e)))‖ ^ 2 =
      2 * kernelWeight K torusSrc torusDst g - 2 * (kernelWeight K torusSrc torusDst g *
        (χ (g x) * conj (χ (g y))).re) := fun g ↦ by
    rw [hs fun v ↦ χ (g v), Complex.sq_norm, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, hK.norm_phase, hK.norm_phase]
    ring
  have i1 : Integrable (fun g : (Fin d → ZMod L) → X ↦ kernelWeight K torusSrc torusDst g)
      (Measure.pi fun _ ↦ μ) := (hW.integrable _).re
  have i2 : Integrable (fun g : (Fin d → ZMod L) → X ↦ kernelWeight K torusSrc torusDst g *
      (χ (g x) * conj (χ (g y))).re) (Measure.pi fun _ ↦ μ) := by
    refine ((hW.mul ((hK.isBddMeas_phase x).mul (hK.isBddMeas_phase y).star)).integrable
      (Measure.pi fun _ ↦ μ)).re.congr (.of_forall fun g ↦ ?_)
    exact Complex.re_ofReal_mul _ _
  simp only [h3] at h2
  rw [integral_sub (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul] at h2
  linarith

end LGT.IsPhaseKernel

end
