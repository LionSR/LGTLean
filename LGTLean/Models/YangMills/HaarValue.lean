/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.HaarInner
import LGTLean.Realization.ConfigurationValue

/-!
# The inner product of the lattice gauge theory as an integral over the configurations

A state of the lattice gauge theory of a compact group is a function `u ↦ ψ(u)` of the
configurations `u` of group elements on the links, with values in the states of the matter
(`LGT.RepFunctions.value`). Its components are continuous and measurable functions of `u`, and

`⟨ψ, φ⟩ = ∫ ⟨ψ(u), φ(u)⟩ Π_e dμ(u_e)`  (`LGT.YangMills.latticeInner_eq_integral`),

with the inner product of the matter in which the product basis is orthonormal. The group need not
be second countable.

Source: the Hilbert space of Kogut and Susskind; Zohar, Cirac and Reznik, arXiv:1503.02312v2,
lines 733–744 (`U(1)`, the flux states on the circle) and 640–700 (the Hamiltonian).
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {E : Type*} [Fintype E] [TopologicalSpace G] [IsTopologicalGroup G]

section Components

variable {N : Type*} [AddCommGroup N] [Module ℂ N]

/-- The components of a state are continuous functions of the configuration. -/
theorem continuous_component (hD : Continuous D) (f : Module.Dual ℂ N)
    (ψ : N ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) : Continuous fun u : E → G ↦ f (value u ψ) := by
  induction ψ with
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | tmul m l =>
    induction l using PiTensorProduct.induction_on with
    | smul_tprod r F =>
      simp only [value_tmul, map_smul, linkEval_tprod, smul_eq_mul]
      exact (continuous_const.mul (continuous_finsetProd _ fun e _ ↦
        (continuous hD (F e)).comp (continuous_apply e))).mul continuous_const
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add]
      exact hx.add hy

variable [MeasurableSpace G] [BorelSpace G]

/-- The components of a state are measurable functions of the configuration, for the product of the
Borel structures of the links. -/
theorem measurable_component (hD : Continuous D) (f : Module.Dual ℂ N)
    (ψ : N ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) : Measurable fun u : E → G ↦ f (value u ψ) := by
  induction ψ with
  | add x y hx hy =>
    simp only [map_add]
    exact hx.add hy
  | tmul m l =>
    induction l using PiTensorProduct.induction_on with
    | smul_tprod r F =>
      simp only [value_tmul, map_smul, linkEval_tprod, smul_eq_mul]
      exact (measurable_const.mul (Finset.measurable_prod _ fun e _ ↦
        (continuous hD (F e)).measurable.comp (measurable_pi_apply e))).mul measurable_const
    | add x y hx hy =>
      simp only [TensorProduct.tmul_add, map_add]
      exact hx.add hy

variable [CompactSpace G] (μ : Measure G) [IsFiniteMeasure μ]

/-- The components of a state are square integrable, and in `L^p` for every `p`. -/
theorem memLp_component (hD : Continuous D) (f : Module.Dual ℂ N)
    (ψ : N ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (p : ENNReal) :
    MemLp (fun u : E → G ↦ f (value u ψ)) p (Measure.pi fun _ ↦ μ) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_component hD f ψ).continuousOn
  exact MemLp.of_bound (measurable_component hD f ψ).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun u ↦ hC u (Set.mem_univ u))

theorem integrable_star_component_mul (hD : Continuous D) (f f' : Module.Dual ℂ N)
    (ψ φ : N ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    Integrable (fun u : E → G ↦ star (f (value u ψ)) * f' (value u φ))
      (Measure.pi fun _ ↦ μ) :=
  (memLp_component μ hD f ψ 2).star.integrable_mul (memLp_component μ hD f' φ 2)

end Components

variable {V : Type*} [Fintype V] {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
  [∀ v, Module ℂ (MM v)] {κM : V → Type*} (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The components of a state in the orthonormal basis of the matter. -/
theorem evalConfig_coord (m : ∀ v, κM v) (u : E → G)
    (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    evalConfig (fun v ↦ (bM v).coord (m v)) u ψ =
      (Basis.piTensorProduct bM).coord m (value u ψ) := by
  change _ = ((Basis.piTensorProduct bM).coord m ∘ₗ value u) ψ
  congr 1
  refine TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun x ↦
    PiTensorProduct.ext (MultilinearMap.ext fun l ↦ ?_)))
  change evalConfig (fun v ↦ (bM v).coord (m v)) u
    (PiTensorProduct.tprod ℂ x ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ l) =
      (Basis.piTensorProduct bM).coord m
        (value u (PiTensorProduct.tprod ℂ x ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ l))
  rw [evalConfig, tensorFunctional_tprod, value_tmul_tprod, map_smul, smul_eq_mul, mul_comm,
    Module.Basis.coord_apply, Basis.piTensorProduct_repr_tprod_apply]
  rfl

variable [MeasurableSpace G] [BorelSpace G] [CompactSpace G] (μ : Measure G) [IsFiniteMeasure μ]
  [DecidableEq V] [∀ v, Fintype (κM v)]

/-- **The inner product is the integral over the configurations** of the inner product of the
matter. -/
theorem latticeInner_eq_integral (hD : Continuous D)
    (ψ φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    latticeInner bM μ ψ φ =
      ∫ u : E → G, basisInner (Basis.piTensorProduct bM) (value u ψ) (value u φ)
        ∂Measure.pi fun _ ↦ μ := by
  have h : ∀ u : E → G, basisInner (Basis.piTensorProduct bM) (value u ψ) (value u φ) =
      ∑ m, star ((Basis.piTensorProduct bM).coord m (value u ψ)) *
        (Basis.piTensorProduct bM).coord m (value u φ) := fun u ↦
    basisInner_eq_sum _ (Finset.subset_univ _) _
  simp only [h]
  rw [integral_finsetSum _ fun m _ ↦ integrable_star_component_mul μ hD _ _ ψ φ]
  simp only [latticeInner, evalConfig_coord]

end YangMills

end LGT

end
