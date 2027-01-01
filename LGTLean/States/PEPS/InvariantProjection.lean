/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.LocalOperator
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import QICLean.ManyBody.Sites.Twirl

/-!
# The projection of a projected entangled pair state onto invariant vectors

Let `U i g` be operators on the sites of a graph, for `i` in a finite set and `g` in any set, such
that the adjoint of `U i g` is some `U i g'`, that `U i g` and `U j g'` commute for `i ≠ j`, and
that the `U i g` with the same `i` act on a site `h i` and on some neighbors `N i` of it. The
example is a gauge transformation at a vertex of the square lattice, whose links are carried by the
vertex and two of its neighbors.

The orthogonal projection onto the vectors that all `U i g` leave invariant is the product of the
projections `P i` for the single `i`. `P i` acts on `h i` and `N i`, since it commutes with all
operators on the other sites. **So the projection of a projected entangled pair state is one, with
bond dimensions that are multiplied by `d²` for every `i` such that the edge is between `h i` and
`N i`** (`LGT.PEPS.exists_invariant_tensor`). The projection does not increase the norm and does not
change the inner products with invariant vectors.

The statement mentions no gauge theory and belongs in TNLean.
-/

open Matrix ManyBody TNLean.PEPS
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace PEPS

/-- **The projection onto the vectors that are fixed by a family of matrices.** If the family is
closed under the adjoint, the projection commutes with every matrix that commutes with the
family. -/
theorem exists_fixedProjection {m γ : Type*} [Fintype m] [DecidableEq m] (U : γ → Matrix m m ℂ)
    (hstar : ∀ g, ∃ g', (U g)ᴴ = U g') :
    ∃ P : Matrix m m ℂ, (∀ g, U g * P = P) ∧ (∀ x : m → ℂ, (∀ g, U g *ᵥ x = x) → P *ᵥ x = x) ∧
      ‖P‖ ≤ 1 ∧ (∀ B : Matrix m m ℂ, (∀ g, Commute B (U g)) → Commute B P) ∧ Pᴴ = P := by
  classical
  let F : Submodule ℂ (EuclideanSpace ℂ m) :=
    { carrier := {x | ∀ g, U g *ᵥ WithLp.ofLp x = WithLp.ofLp x}
      zero_mem' := fun g ↦ by simp
      add_mem' := fun {x y} hx hy g ↦ by simp [mulVec_add, hx g, hy g]
      smul_mem' := fun c x hx g ↦ by simp [mulVec_smul, hx g] }
  let e := toEuclideanCLM (n := m) (𝕜 := ℂ)
  set P : Matrix m m ℂ := e.symm F.starProjection with hP
  have hPe : e P = F.starProjection := e.apply_symm_apply _
  have happly (A : Matrix m m ℂ) (x : EuclideanSpace ℂ m) :
      WithLp.ofLp (e A x) = A *ᵥ WithLp.ofLp x := rfl
  have hmem (x : EuclideanSpace ℂ m) : F.starProjection x ∈ F := F.starProjection_apply_mem x
  have hfix (x : EuclideanSpace ℂ m) (hx : x ∈ F) : F.starProjection x = x :=
    F.starProjection_eq_self_iff.2 hx
  have hext {A B : Matrix m m ℂ} (h : ∀ x : EuclideanSpace ℂ m, e A x = e B x) : A = B :=
    e.injective (ContinuousLinearMap.ext h)
  have hPself : Pᴴ = P := by
    have h1 : star F.starProjection = F.starProjection := (isSelfAdjoint_starProjection F).star_eq
    have h2 : e (star P) = e P := by rw [map_star e P, hPe, h1]
    exact e.injective h2
  have hcomm (B : Matrix m m ℂ) (hB : ∀ g, Commute B (U g)) : P * (B * P) = B * P := by
    refine hext fun x ↦ ?_
    rw [map_mul e P, mul_apply_eq_comp, hPe]
    refine hfix _ fun g ↦ ?_
    rw [map_mul, mul_apply_eq_comp, happly, mulVec_mulVec, ← (hB g).eq,
      ← mulVec_mulVec, hPe, hmem x g]
  refine ⟨P, fun g ↦ hext fun x ↦ ?_, fun x hx ↦ ?_, ?_, fun B hB ↦ ?_, hPself⟩
  · rw [map_mul, mul_apply_eq_comp, hPe]
    exact (WithLp.ofLp_injective 2) (hmem x g)
  · have h1 := congrArg WithLp.ofLp (hfix (WithLp.toLp 2 x) hx)
    rwa [← hPe, happly] at h1
  · have h1 : ‖P‖ = ‖e P‖ := rfl
    rw [h1, hPe]
    exact F.starProjection_norm_le
  · have hB' : ∀ g, Commute Bᴴ (U g) := fun g ↦ by
      obtain ⟨g', hg'⟩ := hstar g
      have h1 := congrArg conjTranspose (hB g').eq
      rw [conjTranspose_mul, conjTranspose_mul, ← hg', conjTranspose_conjTranspose] at h1
      exact h1.symm
    have h2 := congrArg conjTranspose (hcomm Bᴴ hB')
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hPself] at h2
    change B * P = P * B
    rw [← h2, ← hcomm B hB, mul_assoc]

variable {V : Type*} [LinearOrder V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
  [NeZero d]

/-- **The projection of a projected entangled pair state onto invariant vectors.** Let `U i g` act
on a site `h i` and a set `N i` of its neighbors, let the family be closed under the adjoint for
every `i`, and let `U i g` and `U j g'` commute for `i ≠ j`. For every tensor `A` there is a tensor
`B` whose vector is invariant under all `U i g`, is not longer than that of `A`, and has the same
inner products as that of `A` with all invariant vectors. If an operator commutes with all `U i g`
and leaves the vector of `A` invariant, it leaves that of `B` invariant. The bond dimension of `B`
at an edge is that of `A` times `d²` for every `i` such that the edge is between `h i` and
`N i`. -/
theorem exists_invariant_tensor {I : Type*} {γ : I → Type*} [Fintype I] (h : I → V)
    (N : I → Finset V) (hN : ∀ i, ∀ w ∈ N i, G.Adj (h i) w)
    (U : ∀ i, γ i → Matrix (V → Fin d) (V → Fin d) ℂ)
    (hU : ∀ i g, U i g ∈ supportedOperators (fun _ : V ↦ Fin d) (insert (h i) (N i)))
    (hstar : ∀ i g, ∃ g', (U i g)ᴴ = U i g')
    (hcomm : ∀ i j, i ≠ j → ∀ g g', Commute (U i g) (U j g')) (A : Tensor G d) :
    ∃ B : Tensor G d, (∀ e, B.bondDim e = A.bondDim e * ∏ i, spokeDim d (h i) (N i) e) ∧
      (∀ i g, U i g *ᵥ stateCoeff B = stateCoeff B) ∧
      ‖WithLp.toLp 2 (stateCoeff B)‖ ≤ ‖WithLp.toLp 2 (stateCoeff A)‖ ∧
      (∀ ω : (V → Fin d) → ℂ, (∀ i g, U i g *ᵥ ω = ω) →
        star ω ⬝ᵥ stateCoeff B = star ω ⬝ᵥ stateCoeff A) ∧
      ∀ M : Matrix (V → Fin d) (V → Fin d) ℂ, (∀ i g, Commute M (U i g)) →
        M *ᵥ stateCoeff A = stateCoeff A → M *ᵥ stateCoeff B = stateCoeff B := by
  classical
  suffices H : ∀ S : Finset I, ∃ B : Tensor G d,
      (∀ e, B.bondDim e = A.bondDim e * ∏ i ∈ S, spokeDim d (h i) (N i) e) ∧
      (∀ i ∈ S, ∀ g, U i g *ᵥ stateCoeff B = stateCoeff B) ∧
      ‖WithLp.toLp 2 (stateCoeff B)‖ ≤ ‖WithLp.toLp 2 (stateCoeff A)‖ ∧
      (∀ ω : (V → Fin d) → ℂ, (∀ i g, U i g *ᵥ ω = ω) →
        star ω ⬝ᵥ stateCoeff B = star ω ⬝ᵥ stateCoeff A) ∧
      ∀ M : Matrix (V → Fin d) (V → Fin d) ℂ, (∀ i g, Commute M (U i g)) →
        M *ᵥ stateCoeff A = stateCoeff A → M *ᵥ stateCoeff B = stateCoeff B by
    obtain ⟨B, h1, h2, h3⟩ := H Finset.univ
    exact ⟨B, h1, fun i ↦ h2 i (Finset.mem_univ i), h3⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨A, fun e ↦ by simp, by simp, le_rfl, fun _ _ ↦ rfl, fun _ _ h ↦ h⟩
  | insert i S hi ih =>
    obtain ⟨B, h1, h2, h3, h3', h3''⟩ := ih
    obtain ⟨P, hP1, hP2, hP3, hP4, hP5⟩ := exists_fixedProjection (U i) (hstar i)
    have hPs : P ∈ supportedOperators (fun _ : V ↦ Fin d) (insert (h i) (N i)) :=
      mem_supportedOperators_iff_forall_commute.2 fun O hO ↦
        (hP4 O fun g ↦ ((mem_supportedOperators_iff_forall_commute.1 (hU i g)) O hO).symm).symm
    obtain ⟨B', h4, h5⟩ := exists_tensor_mulVec (h i) (N i) (hN i) hPs B
    refine ⟨B', fun e ↦ ?_, fun j hj g ↦ ?_, ?_, fun ω hω ↦ ?_, fun M hM hMA ↦ ?_⟩
    · rw [h4, h1, Finset.prod_insert hi]
      ring
    · rw [h5]
      rcases Finset.mem_insert.1 hj with rfl | hjS
      · rw [mulVec_mulVec, hP1]
      · have hji : j ≠ i := fun h ↦ hi (h ▸ hjS)
        rw [mulVec_mulVec, (hP4 (U j g) fun g' ↦ hcomm j i hji g g').eq, ← mulVec_mulVec,
          h2 j hjS g]
    · rw [h5]
      refine le_trans ?_ h3
      have h7 := l2_opNorm_mulVec P (WithLp.toLp 2 (stateCoeff B))
      exact h7.trans (mul_le_of_le_one_left (norm_nonneg _) hP3)
    · rw [h5, dotProduct_mulVec, ← h3' ω hω]
      congr 1
      have h8 := star_mulVec P ω
      rw [hP5, hP2 ω (hω i)] at h8
      exact h8.symm
    · rw [h5, mulVec_mulVec, (hP4 M (hM i)).eq, ← mulVec_mulVec, h3'' M hM hMA]

end PEPS

end LGT

end
