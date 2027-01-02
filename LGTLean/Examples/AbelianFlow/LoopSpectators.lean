/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.LoopPacking
import LGTLean.Net.RegisterTensor

/-!
# Overlap with the eigenspaces at zero field in the presence of registers

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed, and `G` is nontrivial. Let every link `v` carry in addition a register with a finite set
`Y v` of basis labels, so that the labels of both together are `Z v ≃ G × Y v`. For a vector `z` of
the joint system and a vector `x` of the links, `fidelityAfterDiscard e z x` is the squared fidelity
of the pure state `x` with the state that remains of `z` after discarding the registers.

`ClustersAt (linkGeometry L) x d η` means `|⟨x, A B x⟩ - ⟨x, A x⟩ ⟨x, B x⟩| ≤ η` for all
contractions `A`, `B` supported in regions at distance more than `d`, where the distance
`linkGeometry L` of two links is the sum of the two cyclic distances of their base points. Let `z`
be a unit vector whose correlations beyond distance `D n`, for operators on links and registers, are
at most `dyadicError n` for all `n < l`, where twice the width of the hierarchy of level `l` with
the separations `D n` is at most `L`. Then every unit vector `x` of an eigenspace `S` of the
Hamiltonian at zero fields, `twoFieldMatrix G L 0 b J 0`, satisfies

    fidelityAfterDiscard e z x ≤ dim S · dyadicLoss l,  dyadicLoss l = (19 / 20) exp (-2 ^ l / 20).

The bound does not depend on the dimensions of the registers. For the proof, the fidelity is the
supremum of `|⟨z, x ⊗ a⟩| ^ 2` over unit vectors `a` of the registers. The loop operators preserve
`S ⊗ a`, whose dimension is at most `dim S`, and they are chosen before `a`.

## Main results

* `LGT.AbelianFields.zeroField_dyadic_aux`: the bound.
-/

open Matrix ManyBody ManyBody.SpectralFlow
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] [Nontrivial G]
  {L : ℕ} [NeZero L] {Y Z : TorusLink L L → Type*}
  [∀ v, Fintype (Y v)] [∀ v, DecidableEq (Y v)]
  [∀ v, Fintype (Z v)] [∀ v, DecidableEq (Z v)]
  (e : ∀ v, Z v ≃ G × Y v)

local notation "𝓧" => (TorusLink L L → G)
local notation "𝓨" => Config Y
local notation "𝓩" => Config Z

omit [∀ v, DecidableEq (Y v)] in
/-- **Overlap after discarding the registers.** Let `G` be nontrivial. Let the unit vector `z` of
the links with registers have correlations at most `dyadicError n` beyond distance `D n` for every
`n < l`, and let `2 · dyadicWidth D l ≤ L`. Then for every unit vector `x` of an eigenspace `S` at
zero fields the squared fidelity of `x` with the state of the links is at most
`dim S · dyadicLoss l`. -/
theorem zeroField_dyadic_aux {b J E : ℝ} {l : ℕ} {D : ℕ → ℕ}
    {x : EuclideanSpace ℂ 𝓧} {z : EuclideanSpace ℂ 𝓩}
    (hz : ‖z‖ = 1) (hx : x ∈ groundSpace (twoFieldMatrix G L 0 b J 0) E)
    (hx' : ‖x‖ = 1) (hc : ∀ n < l, ClustersAt (X := Z)
      (linkGeometry L) z (D n) (dyadicError n)) (hL : 2 * dyadicWidth D l ≤ L) :
    fidelityAfterDiscard e z x ≤ Module.finrank ℂ (groundSpace (twoFieldMatrix G L 0 b J 0) E) *
      dyadicLoss l := by
  let : ∀ v, DecidableEq (Y v) := fun _ ↦ Classical.typeDecidableEq _
  let W := groundSpace (twoFieldMatrix G L 0 b J 0) E
  obtain ⟨R, U, hu, hw, hs, he, hd⟩ := exists_parallel_loops_map (G := G) (L := L)
    (padHom (X := fun _ ↦ G) e) b J E hz
  have hp : 0 ≤ dyadicLoss l := by unfold dyadicLoss; positivity
  refine fidelityAfterDiscard_le e (mul_nonneg (Nat.cast_nonneg _) hp) fun a ha ↦ ?_
  let S := W.map (withRegisters e a)
  have hS (i : ZMod L) : S ≤ S.comap (toEuclideanLin (padHom e (U i))) := by
    intro w hw'
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hw'
    rw [Submodule.mem_comap, padHom_withRegisters]
    have hy' : toEuclideanLin (U i) y ∈ W := hw i hy
    exact Submodule.mem_map_of_mem hy'
  have hxS : withRegisters e a x ∈ S := Submodule.mem_map_of_mem hx
  have hn : ‖withRegisters e a x‖ = 1 := by rw [norm_withRegisters, hx', ha, one_mul]
  have h := dyadic_overlap_of_parallel_loops (Z := Z) R (fun i ↦ padHom e (U i))
    (fun i ↦ Unitary.map_mem (padHom (X := fun _ ↦ G) e) (hu i)) hS
    (fun i ↦ padOperator_mem_supportedOperators (β := fun _ ↦ G) e (hs i)) he hd hz hxS hn hc hL
  exact h.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (Submodule.finrank_map_le (withRegisters e a) W)) hp)

end LGT.AbelianFields

end
