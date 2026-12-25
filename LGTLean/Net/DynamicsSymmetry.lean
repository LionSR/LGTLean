/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Adjoint
import LGTLean.Net.Leakage.DiagonalEnd
import LGTLean.Net.StoneTheorem

/-!
# Symmetries of the dynamics on configurations

Let `H` be an operator on the finite combinations of a basis of configurations whose closure on
`ℓ²` is self-adjoint. It has exactly one unitary group `V` (`ManyBody.isGeneratedBy_ofSelfAdjoint`,
`ManyBody.IsGeneratedBy.eq_ofSelfAdjoint`).

* An operator that commutes with `H` on the finite combinations and is bounded in the norm of `ℓ²`
  commutes with `V` (`ManyBody.IsGeneratedBy.extendL2_apply_comm`).
* If `H` commutes with multiplications by functions `φ_i` of the configuration, bounded or not, then
  `V` preserves the space of the states supported on the configurations with given values of all
  `φ_i` (`ManyBody.IsGeneratedBy.preserves_cutoffSpace_of_commute`). This space is the closure of
  the finite combinations in it (`ManyBody.topologicalClosure_map_toL2`).

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT
open scoped lp InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} {V : UnitaryFlow ℓ²(κ, ℂ)}

theorem mem_graph_closure_toL2 (x : M) :
    (toL2 b x, toL2 b (H x)) ∈ (operatorOn (toL2 b) H).closure.graph := by
  have h1 : (operatorOn (toL2 b) H).graph = LinearMap.range ((toL2 b).prod (toL2 b ∘ₗ H)) :=
    Submodule.toLinearPMap_graph_eq _ (by
      rintro _ ⟨y, rfl⟩ hy
      have h2 : y = 0 := toL2_injective b ((show toL2 b y = 0 from hy).trans (map_zero _).symm)
      change toL2 b (H y) = 0
      rw [h2, map_zero, map_zero])
  exact LinearPMap.le_graph_of_le (LinearPMap.le_closure _) (h1 ▸ ⟨x, rfl⟩)

/-- **The time evolution** of a Hamiltonian with self-adjoint closure. -/
theorem isGeneratedBy_ofSelfAdjoint (h : IsSelfAdjoint (operatorOn (toL2 b) H).closure) :
    IsGeneratedBy b (.ofSelfAdjoint h) H := fun x ↦
  (UnitaryFlow.mem_generatorGraph_ofSelfAdjoint h).mpr
    (mem_graph_closure_toL2 x)

/-- An operator on the finite combinations with self-adjoint closure is symmetric. -/
theorem basisInner_symm_of_isSelfAdjoint (h : IsSelfAdjoint (operatorOn (toL2 b) H).closure)
    (x y : M) : basisInner b (H x) y = basisInner b x (H y) := by
  rw [← inner_toL2, ← inner_toL2]
  exact inner_symm_of_mem_generatorGraph (isGeneratedBy_ofSelfAdjoint h) x y

/-- The time evolution of a Hamiltonian with self-adjoint closure is unique. -/
theorem IsGeneratedBy.eq_ofSelfAdjoint (h : IsSelfAdjoint (operatorOn (toL2 b) H).closure)
    (hV : IsGeneratedBy b V H) : V = .ofSelfAdjoint h :=
  UnitaryFlow.generator_injective <| by
    rw [UnitaryFlow.generator_ofSelfAdjoint,
      generator_eq_closure_operatorOn (denseRange_toL2 b) h hV]

namespace IsGeneratedBy

variable (hV : IsGeneratedBy b V H) (h : IsSelfAdjoint (operatorOn (toL2 b) H).closure)
include hV h

/-- **Conserved bounded operators**: an operator that commutes with the Hamiltonian on the finite
combinations and is bounded in the norm of `ℓ²` commutes with the time evolution. -/
theorem extendL2_apply_comm {A : Module.End ℂ M} {C : ℝ} (hA : IsL2Bounded b A C)
    (hc : Commute A H) (t : ℝ) (ψ : ℓ²(κ, ℂ)) :
    extendL2 b A (V t ψ) = V t (extendL2 b A ψ) :=
  apply_comm_of_operatorOn (denseRange_toL2 b) h hV (extendL2_toL2 hA) hc t ψ

theorem preserves_cutoffSpace {p : κ → Prop} [DecidablePred p] (hc : Commute (cutoffEnd b p) H) :
    V.Preserves (cutoffSpace p) := fun t ψ hψ ↦ by
  have h1 := apply_comm_of_operatorOn (B := (cutoffSpace p).starProjection) (denseRange_toL2 b) h hV
    (fun x ↦ (toL2_cutoffEnd p x).symm) hc t ψ
  rw [Submodule.starProjection_eq_self_iff.mpr hψ] at h1
  exact Submodule.starProjection_eq_self_iff.mp h1

end IsGeneratedBy

/-- An operator that commutes with multiplications by functions of the configuration commutes with
the projection onto the configurations with given values of these functions. -/
theorem commute_cutoffEnd_of_commute_diagonalEnd {ι : Type*} {φ : ι → κ → ℂ}
    (hc : ∀ i, Commute (diagonalEnd b (φ i)) H) (z : ι → ℂ)
    [DecidablePred fun k ↦ ∀ i, φ i k = z i] :
    Commute (cutoffEnd b fun k ↦ ∀ i, φ i k = z i) H := by
  refine commute_cutoffEnd_of_iff fun k j hj ↦ ?_
  have h1 : ∀ i, φ i j = φ i k := fun i ↦ by
    have h2 := congrArg (fun x ↦ b.repr x j) (LinearMap.congr_fun (hc i).eq (b k))
    simp only [mul_apply_eq_comp, repr_diagonalEnd, diagonalEnd_basis, map_smul,
      Finsupp.smul_apply, smul_eq_mul] at h2
    exact mul_right_cancel₀ hj h2
  simp only [h1]

/-- **Conserved functions of the configuration**: if the Hamiltonian commutes with the
multiplications by the functions `φ_i`, then the time evolution preserves the space of the states
supported on the configurations with given values of all `φ_i`. The functions need not be
bounded. -/
theorem IsGeneratedBy.preserves_cutoffSpace_of_commute (hV : IsGeneratedBy b V H)
    (h : IsSelfAdjoint (operatorOn (toL2 b) H).closure) {ι : Type*} {φ : ι → κ → ℂ}
    (hc : ∀ i, Commute (diagonalEnd b (φ i)) H) (z : ι → ℂ) :
    V.Preserves (cutoffSpace fun k ↦ ∀ i, φ i k = z i) := by
  classical
  exact hV.preserves_cutoffSpace h (commute_cutoffEnd_of_commute_diagonalEnd hc z)

/-- The closure of the space of the finite combinations of the configurations satisfying `p`. -/
theorem topologicalClosure_map_toL2 {p : κ → Prop} {W : Submodule ℂ M}
    (hW : ∀ x, x ∈ W ↔ ∀ k, ¬p k → b.repr x k = 0) :
    (W.map (toL2 b)).topologicalClosure = cutoffSpace p := by
  classical
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_ (isClosed_cutoffSpace p))
    fun ψ hψ ↦ ?_
  · rintro _ ⟨x, hx, rfl⟩ k hk
    rw [toL2_apply]
    exact (hW x).mp hx k hk
  · rw [← Submodule.starProjection_eq_self_iff.mpr hψ, ← SetLike.mem_coe,
      Submodule.topologicalClosure_coe]
    refine map_mem_closure (cutoffSpace p).starProjection.continuous (denseRange_toL2 b ψ) ?_
    rintro _ ⟨x, rfl⟩
    refine ⟨cutoffEnd b p x, (hW _).mpr fun k hk ↦ ?_, toL2_cutoffEnd p x⟩
    rw [← toL2_apply, toL2_cutoffEnd, starProjection_cutoffSpace_apply, ite_eq_right hk]

end ManyBody

end
