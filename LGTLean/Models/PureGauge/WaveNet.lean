/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.TwoFieldHamiltonian
import LGTLean.Net.MatrixNet
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The local operators on the wave functions of the links

On the wave functions of the configurations `E → G` of the links the operators on a set `S` of links
are those whose matrix is an operator on `S` in the net of matrices
(`LGT.GroupElement.waveNet`).

* `LGT.GroupElement.mem_waveNet`: a criterion: an operator `f ↦ (g ↦ ∑ i, c i g * f (σ i g))` is an
  operator on `S`, if `c i` and the change `σ i` of a configuration concern the links in `S` only.
* `LGT.GroupElement.linkAverage_mem`, `LGT.GroupElement.unitPart_mem`,
  `LGT.GroupElement.flatPart_mem`, `LGT.GroupElement.vertexAverage_mem`: **the projections of the
  Hamiltonian in two fields are local**: on one link, on the links of a plaquette, and on the links
  at a vertex.
* `LGT.GroupElement.norm_id_sub_le`: their complements have a norm of at most one.
-/

open Finset ManyBody
open scoped InnerProductSpace

noncomputable section

namespace LGT.GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]

variable (G E) in
/-- The operators on the wave functions. -/
abbrev WaveOp : Type _ := EuclideanSpace ℂ (E → G) →L[ℂ] EuclideanSpace ℂ (E → G)

variable (G E) in
/-- **The net of the local operators on the wave functions of the links.** -/
def waveNet : LocalNet ℂ E (WaveOp G E) where
  region S := ((matrixNet fun _ : E ↦ G).region S).comap
    (Matrix.toEuclideanCLM (n := E → G) (𝕜 := ℂ)).symm.toAlgEquiv.toAlgHom
  mono _ _ h _ hX := (matrixNet fun _ : E ↦ G).mono h hX
  commute_of_disjoint _ _ h X hX Y hY := by
    have h1 := (matrixNet fun _ : E ↦ G).commute_of_disjoint h hX hY
    exact (Matrix.toEuclideanCLM (n := E → G) (𝕜 := ℂ)).symm.injective (by
      rw [map_mul, map_mul]
      exact h1)

omit [Group G] in
/-- The matrix elements. -/
theorem symm_toEuclideanCLM_apply (X : WaveOp G E) (x y : E → G) :
    (Matrix.toEuclideanCLM (n := E → G) (𝕜 := ℂ)).symm X x y =
      X (EuclideanSpace.single y 1) x := by
  set M := (Matrix.toEuclideanCLM (n := E → G) (𝕜 := ℂ)).symm X with hM
  have hX : X = Matrix.toEuclideanCLM (n := E → G) (𝕜 := ℂ) M :=
    ((Matrix.toEuclideanCLM (n := E → G) (𝕜 := ℂ)).apply_symm_apply X).symm
  have h1 := congrFun (Matrix.ofLp_toEuclideanCLM (𝕜 := ℂ) M (EuclideanSpace.single y 1)) x
  rw [← hX] at h1
  rw [h1]
  simp

omit [Group G] in
/-- **A criterion for a local operator.** -/
theorem mem_waveNet {X : WaveOp G E} {S : Finset E} {I : Type*} [Fintype I]
    {c : I → (E → G) → ℂ} {σ : I → (E → G) → E → G}
    (hX : ∀ f g, X f g = ∑ i, c i g * f (σ i g))
    (hc : ∀ i g g', (∀ e ∈ S, g e = g' e) → c i g = c i g')
    (h1 : ∀ i g, ∀ e ∉ S, σ i g e = g e)
    (h2 : ∀ i g g', (∀ e ∈ S, g e = g' e) → ∀ e ∈ S, σ i g e = σ i g' e) :
    X ∈ (waveNet G E).region S := by
  change (Matrix.toEuclideanCLM (n := E → G) (𝕜 := ℂ)).symm X ∈ supportedOperators (fun _ ↦ G) S
  have h3 : ∀ x y, (Matrix.toEuclideanCLM (n := E → G) (𝕜 := ℂ)).symm X x y =
      ∑ i, c i x * if σ i x = y then 1 else 0 := fun x y ↦ by
    rw [symm_toEuclideanCLM_apply, hX]
    refine sum_congr rfl fun i _ ↦ ?_
    simp
  refine mem_supportedOperators_iff.2 ⟨fun x y ⟨e, he, hne⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [h3]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [ite_eq_right fun h ↦ hne ?_, mul_zero]
    rw [← h, h1 i x e he]
  · rw [h3, h3]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [hc i x x' hx]
    congr 1
    refine if_congr ⟨fun h ↦ funext fun e ↦ ?_, fun h ↦ funext fun e ↦ ?_⟩ rfl rfl
    · by_cases he : e ∈ S
      · rw [← h2 i x x' hx e he, h, hy e he]
      · rw [h1 i x' e he, hxy' e he]
    · by_cases he : e ∈ S
      · rw [h2 i x x' hx e he, h, hy e he]
      · rw [h1 i x e he, hxy e he]

theorem linkAverage_mem (e : E) :
    (linkAverage (G := G) e).toContinuousLinearMap ∈ (waveNet G E).region {e} := by
  refine mem_waveNet (I := G) (c := fun _ _ ↦ (Fintype.card G : ℂ)⁻¹)
    (σ := fun h g ↦ Function.update g e h) (fun f g ↦ ?_) (fun _ _ _ _ ↦ rfl)
    (fun h g e' he ↦ ?_) fun h g g' _ e' he ↦ ?_
  · rw [LinearMap.coe_toContinuousLinearMap', linkAverage_apply, mul_sum]
  · exact Function.update_of_ne (by simpa using he) _ _
  · rw [mem_singleton.1 he, Function.update_self, Function.update_self]

theorem unitPart_mem (e : E) :
    (unitPart (G := G) e).toContinuousLinearMap ∈ (waveNet G E).region {e} := by
  refine mem_waveNet (I := Unit) (c := fun _ g ↦ if g e = 1 then 1 else 0) (σ := fun _ g ↦ g)
    (fun f g ↦ ?_) (fun _ g g' h ↦ by rw [h e (mem_singleton_self e)]) (fun _ _ _ _ ↦ rfl)
    fun _ g g' h e' he ↦ h e' he
  rw [LinearMap.coe_toContinuousLinearMap', unitPart_apply]
  simp

theorem flatPart_mem (Λ : Lattice V E) {x : V} (ℓ : Λ.Path x x) {S : Finset E}
    (hS : ∀ g g' : E → G, (∀ e ∈ S, g e = g' e) → ℓ.holonomy g = ℓ.holonomy g') :
    (flatPart (G := G) Λ ℓ).toContinuousLinearMap ∈ (waveNet G E).region S := by
  refine mem_waveNet (I := Unit) (c := fun _ g ↦ if ℓ.holonomy g = 1 then 1 else 0)
    (σ := fun _ g ↦ g) (fun f g ↦ ?_) (fun _ g g' h ↦ by rw [hS g g' h]) (fun _ _ _ _ ↦ rfl)
    fun _ g g' h e' he ↦ h e' he
  rw [LinearMap.coe_toContinuousLinearMap', flatPart_apply]
  simp

theorem vertexAverage_mem (Λ : Lattice V E) (v : V) {S : Finset E}
    (hS : ∀ e, Λ.src e = v ∨ Λ.dst e = v → e ∈ S) :
    (vertexAverage (G := G) Λ v).toContinuousLinearMap ∈ (waveNet G E).region S := by
  refine mem_waveNet (I := G) (c := fun _ _ ↦ (Fintype.card G : ℂ)⁻¹)
    (σ := fun x g ↦ gaugeAct (Λ := Λ) (Pi.mulSingle v x) g) (fun f g ↦ ?_) (fun _ _ _ _ ↦ rfl)
    (fun x g e he ↦ ?_) fun x g g' h e he ↦ ?_
  · rw [LinearMap.coe_toContinuousLinearMap', vertexAverage_apply, mul_sum]
  · have h1 : Λ.src e ≠ v := fun h ↦ he (hS e (.inl h))
    have h2 : Λ.dst e ≠ v := fun h ↦ he (hS e (.inr h))
    simp [gaugeAct, Pi.mulSingle_eq_of_ne h1, Pi.mulSingle_eq_of_ne h2]
  · simp only [gaugeAct]
    rw [h e he]

/-! ### Norms -/

/-- The complement of a projection. -/
theorem norm_id_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {P : H →ₗ[ℂ] H} (hP : P.IsSymmetric) (hP2 : ∀ x, P (P x) = P x) (x : H) :
    ‖(LinearMap.id - P : H →ₗ[ℂ] H) x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq (norm_sq_projection_le (LinearMap.IsSymmetric.id.sub hP) (fun y ↦ ?_) x)
    (norm_nonneg x)
  simp [hP2]

end LGT.GroupElement

end
