/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.Blocks
import LGTLean.Net.PermutationResolution
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Counting the labels on a link

Central coefficients depend only on the cycle partition. Distinct blocks
annihilate each other, so their coefficient vectors are linearly independent.
The number of compositions therefore bounds the number of blocks. We only
need this inequality, without a classification of the irreducibles.
-/

open Finset PermutationRepresentation

namespace LGT.DualWeights

private theorem block_mul_eq_zero {G : Type*} [Group G] {p q : Block G} (h : p ≠ q) :
    p.val * q.val = 0 := by
  rcases q.property.primitive _ p.property.commute p.property.idem with hq | hq
  · exact hq
  rw [(p.property.commute _).eq]
  rcases p.property.primitive _ q.property.commute q.property.idem with hp | hp
  · exact hp
  exact (h (Subtype.ext (hp.symm.trans ((q.property.commute _).eq.trans hq)))).elim

/-- The number of labels on `m` strands is at most `2^(m-1)`. -/
theorem card_blocks_perm_le (T : Type*) [Fintype T] :
    Fintype.card (Block (Equiv.Perm T)) ≤ 2 ^ (Fintype.card T - 1) := by
  classical
  let S := Set.range (Equiv.Perm.partition (α := T))
  let r (s : S) := s.property.choose
  let v (p : Block (Equiv.Perm T)) (s : S) := p.val.coeff (r s)
  have hi : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c h p
    have hs : ∑ q : Block (Equiv.Perm T), c q • q.val = 0 := by
      ext σ
      let s : S := ⟨σ.partition, σ, rfl⟩
      have he (q : Block (Equiv.Perm T)) : v q s = q.val.coeff σ :=
        central_coeff_eq _ q.property.commute
          (Equiv.Perm.partition_eq_of_isConj.mpr s.property.choose_spec)
      simpa only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_smul,
        MonoidAlgebra.coeff_zero, Finsupp.finsetSum_apply, Finsupp.smul_apply,
        Finsupp.zero_apply, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, he] using congrFun h s
    have h' := congrArg (· * p.val) hs
    rw [sum_mul, sum_eq_single_of_mem p (mem_univ _) (fun q _ hqp ↦ by
      rw [smul_mul_assoc, block_mul_eq_zero hqp, smul_zero]), smul_mul_assoc,
      p.property.idem, zero_mul] at h'
    exact (smul_eq_zero.mp h').resolve_right p.property.ne_zero
  have h := hi.fintype_card_le_finrank
  rw [Module.finrank_pi] at h
  rw [← composition_card]
  exact h.trans ((Fintype.card_le_of_injective (fun s : S ↦ s.val) Subtype.val_injective).trans
    (Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj))

end LGT.DualWeights
