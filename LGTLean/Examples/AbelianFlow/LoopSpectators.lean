/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.LoopPacking
import LGTLean.Net.RegisterTensor

/-!
# Parallel loops with auxiliary registers

For a fixed auxiliary vector `a` use the space `W ⊗ a`, of dimension at
most `dim W`. Every physical logical loop preserves this space. The
direction of the loops is chosen from the joint state, before choosing
`a`. In particular no restriction on the correlations of `a` is needed.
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
/-- **Overlap with a zero-field level after discarding all the registers.**
The dimension factor counts states of the original system only. -/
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
