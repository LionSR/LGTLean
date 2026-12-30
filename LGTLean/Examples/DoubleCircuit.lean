/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.HaarPath
import LGTLean.Models.DualWeights.DoubleTrace
import LGTLean.Models.DualWeights.DeterminantHaar
import LGTLean.Models.YangMills.PhysicalHamiltonian
import LGTLean.Models.YangMills.PlaquetteTriples

/-!
# Going twice around a circuit in SU(N)

For the second-order glueball problem in `mission.yaml` we need both
the square of the trace and the trace of the square. In the first
expression the symmetric and alternating channels have the same sign,
and in the second their signs are opposite.

There is an extra matrix element for four colours. Reversing both traces
there gives a determinant integral. This calculation keeps the two
traces separate from the single trace around the doubled path.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {N : ℕ} [m : MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] {μ : Measure (specialUnitaryGroup (Fin N) ℂ)}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι' : Type*} [Fintype ι']
  {T : ι' → lieAlgebra (specialUnitaryHom (Fin N))} {κ : Type*}
  {b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))} {ev : κ → ℝ} {o : κ} {c : ℝ}
  (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o c)

private theorem double_moments (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (hN : 2 ≤ N) (s : Bool)
    (h4 : s = false → N = 4) :
    let F := specialUnitaryHom (Fin N)
    (∫ U, (F U).trace ^ 2 * orientedTrace F s U ^ 2 ∂μ) = (if s then 2 else 1) ∧
    (∫ U, (F (U * U)).trace * orientedTrace F s U ^ 2 ∂μ) = (if s then 0 else -1) := by
  have hm : m = borel (specialUnitaryGroup (Fin N) ℂ) := BorelSpace.measurable_eq
  subst m
  have hμ : μ = DualWeights.haar N := by
    simpa [DualWeights.haar] using Measure.haarMeasure_unique μ ⊤
  rw [hμ]
  cases s
  · obtain rfl := h4 rfl
    constructor
    · simp only [orientedTrace, Bool.false_eq_true, ↓reduceIte, ← pow_add]
      exact DualWeights.integral_trace_power 4
    · exact DualWeights.integral_trace_sq 2
  · exact ⟨DualWeights.trace_fourth hN, DualWeights.integral_crossed_trace hN⟩

include hb

/-- Two circuits on a loop that visits an edge once. The second matrix
element reconnects the circuits at their common base point. Reversing the
first vector is allowed for four colours, when the four traces have a determinant
contraction. These identities are for the untruncated Wilson operators. -/
theorem IsLinkBasis.inner_loop_twice (hN : 2 ≤ N) {V E : Type*} [Finite V] [Finite E]
    [DecidableEq E] {Λ : Lattice V E} {x : V} (p : Λ.Path x x)
    {e : E} (he : p.linkList.count e = 1) (s : Bool) (h4 : s = false → N = 4) :
    let q := if s then p else p.reverse
    let ψ := hb.loopOperator q.steps (hb.loopOperator q.steps (ketL2 fun _ ↦ o))
    ⟪ψ, hb.loopOperator p.steps (hb.loopOperator p.steps (ketL2 fun _ ↦ o))⟫_ℂ =
      (if s then 2 else 1) ∧
    ⟪ψ, hb.loopOperator (p.steps ++ p.steps) (ketL2 fun _ ↦ o)⟫_ℂ =
      (if s then 0 else -1) := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  have := isOpenPosMeasure_of_mulLeftInvariant_of_compact (μ := μ)
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := V) (E := E) specialUnitaryHom_injective Λ
  obtain ⟨ω, hω, h1⟩ := hb.exists_vacuum_wave hJ
  intro q ψ
  let F := specialUnitaryHom (Fin N)
  have hc : Continuous F := continuous_specialUnitaryHom
  have ht : Continuous (orientedTrace F s) := by
    cases s
    · exact hc.matrix_trace
    · exact (hc.comp continuous_inv).matrix_trace
  have hq (u : E → specialUnitaryGroup (Fin N) ℂ) :
      star (specialUnitaryHom (Fin N) (q.holonomy u)).trace = orientedTrace F s (p.holonomy u) := by
    dsimp only [q]
    cases s
    · simpa only [Bool.false_eq_true, ↓reduceIte, Lattice.Path.holonomy_reverse,
        orientedTrace, Bool.not_true, F] using
        star_orientedTrace specialUnitaryHom_mem_unitaryGroup true (p.holonomy u)
    · exact star_orientedTrace specialUnitaryHom_mem_unitaryGroup false (p.holonomy u)
  have h2 : ω * star ω = 1 := by rw [Complex.star_def, Complex.mul_conj', hω]; norm_num
  have hψ := hb.coeFn_loopOperator hJ q (hb.loopOperator q.steps (ketL2 fun _ ↦ o))
  obtain ⟨ha, hb'⟩ := double_moments μ hN s h4
  constructor
  · rw [← J.inner_map_map, L2.inner_def, ← ha,
      ← integral_holonomy μ p he (f := fun g ↦ (F g).trace ^ 2 * orientedTrace F s g ^ 2)
        ((hc.matrix_trace.pow 2).mul (ht.pow 2))]
    apply integral_congr_ae
    filter_upwards [hψ, hb.coeFn_loopOperator hJ q (ketL2 fun _ ↦ o),
      hb.coeFn_loopOperator hJ p (hb.loopOperator p.steps (ketL2 fun _ ↦ o)),
      hb.coeFn_loopOperator hJ p (ketL2 fun _ ↦ o), h1] with u hu hv hw hz hω'
    dsimp only [ψ]
    rw [hu, hv, hw, hz, hω', RCLike.inner_apply]
    simp only [← Complex.star_def, star_mul, hq]
    linear_combination (F (p.holonomy u)).trace ^ 2 *
      orientedTrace F s (p.holonomy u) ^ 2 * h2
  · rw [← Lattice.Path.steps_append, ← J.inner_map_map, L2.inner_def, ← hb',
      ← integral_holonomy μ p he
        (f := fun g ↦ (F (g * g)).trace * orientedTrace F s g ^ 2)
        ((hc.comp (continuous_id.mul continuous_id)).matrix_trace.mul (ht.pow 2))]
    apply integral_congr_ae
    filter_upwards [hψ, hb.coeFn_loopOperator hJ q (ketL2 fun _ ↦ o),
      hb.coeFn_loopOperator hJ (p.append p) (ketL2 fun _ ↦ o), h1] with u hu hv hw hω'
    dsimp only [ψ]
    rw [hu, hv, hw, hω', RCLike.inner_apply, Lattice.Path.holonomy_append]
    simp only [← Complex.star_def, star_mul, hq]
    linear_combination (F (p.holonomy u * p.holonomy u)).trace *
      orientedTrace F s (p.holonomy u) ^ 2 * h2

end LGT.YangMills
