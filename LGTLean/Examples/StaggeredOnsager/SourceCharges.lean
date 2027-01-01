/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredOnsager.Dimensions
import QICLean.Algebra.Combinatorics.HypercubePhasePotential

/-!
# The part of the Onsager charges used in the table

The table of arXiv:2612.10180 refers to "a part of the Onsager charges". For `d ≤ 4` the source
uses one charge for every set `S` of directions, up to sign and a factor `2`: `Q_S` if the shift
`taste S` is a symmetric matrix, and the charge acting by `taste S` on both Majorana components,
which is `½ G_{g,g⁻¹}` for a shift `g` of parity `S`, if it is antisymmetric. These are

* `Q₀, Q₁` for `d = 1`, and `Q₀, Q_x, Q_y, G_{xy}` for `d = 2`;
* `Q₀, Qᵢ, G_{ij}, Q_A` for `d = 3`;
* `Q₀, Qᵢ, Q_{xyzw}, G_{ij}, G_{i,xyzw}` for `d = 4`.

`numberCharge` is this family for every `d`, and `span_numberCharge` says that it spans
`numberFlavor d`, the Lie algebra identified in `numberFlavor_even` and `numberFlavor_odd`.
For `d > 4` the source names no charges, and the family is the reading adopted here.
-/

open Finset Matrix

namespace LGT.StaggeredOnsager

attribute [local instance 100] LieRing.ofAssociativeRing

variable {d : ℕ}

/-- The charge attached to a set `S` of directions: `Q_S` if `taste S` is symmetric, and
`½ G_{g,g⁻¹}` for a shift `g` of parity `S` if it is antisymmetric. -/
def numberCharge (S : Parity d) : Bilinear d :=
  if twist S S = 0 then chargeQ S else fromBlocks (taste ℝ S) 0 0 (taste ℝ S)

/-- For an antisymmetric shift the charge is a combination of the charges `G`. -/
lemma numberCharge_eq_chargeG {S : Parity d} (h : twist S S = 1) :
    numberCharge S = (1 / 2 : ℝ) • (chargeG S 0 - chargeG 0 S) := by
  have hY := taste_transpose_antisymm ⟨S, h⟩
  have e : chargeG S 0 - chargeG 0 S = (2 : ℝ) • fromBlocks (taste ℝ S) 0 0 (taste ℝ S) := by
    simp only [chargeG, hY, taste_zero, transpose_one, sub_eq_add_neg, fromBlocks_neg,
      fromBlocks_add, fromBlocks_smul]
    congr 1 <;> simp [two_smul]
  rw [e, smul_smul, numberCharge, ite_eq_right (by rw [h]; exact one_ne_zero)]
  norm_num

lemma numberCharge_mem (S : Parity d) : numberCharge S ∈ numberFlavor d := by
  rcases Hypercube.zmod_two_eq_zero_or_one (twist S S) with h | h
  · have hS : (taste ℝ S)ᵀ = taste ℝ S := by rw [transpose_taste, h, sgn_zero, one_smul]
    rw [numberCharge, ite_eq_left h, chargeQ, hS]
    exact mem_numberFlavor.2 ⟨⟨rfl, rfl⟩, ⟨by simp, hS⟩,
      fun i ↦ ⟨Commute.zero_left _, taste_commute_velocity _ _⟩⟩
  · rw [numberCharge, ite_eq_right (by rw [h]; exact one_ne_zero)]
    exact mem_numberFlavor.2 ⟨⟨rfl, by simp⟩, ⟨taste_transpose_antisymm ⟨S, h⟩, by simp⟩,
      fun i ↦ ⟨taste_commute_velocity _ _, Commute.zero_left _⟩⟩

lemma numberRow_numberCharge (S : Parity d) :
    numberRow d ⟨numberCharge S, numberCharge_mem S⟩ = Pi.single S 1 := by
  ext T
  change numberCharge S (Sum.inl 0) (Sum.inl T) + numberCharge S (Sum.inl 0) (Sum.inr T) = _
  rcases Hypercube.zmod_two_eq_zero_or_one (twist S S) with h | h <;>
    simp [numberCharge, h, chargeQ, taste_row, Pi.single_apply]

/-- **The charges of the table**: the `2ᵈ` charges `numberCharge S` span the flavor symmetry with
fixed particle number. -/
theorem span_numberCharge (d : ℕ) :
    Submodule.span ℝ (Set.range (numberCharge (d := d))) = (numberFlavor d).toSubmodule := by
  refine le_antisymm (Submodule.span_le.2 (by rintro _ ⟨S, rfl⟩; exact numberCharge_mem S))
    fun X hX ↦ ?_
  have h : (⟨X, hX⟩ : numberFlavor d) =
      ∑ S, numberRow d ⟨X, hX⟩ S • ⟨numberCharge S, numberCharge_mem S⟩ := by
    refine (numberRow_bijective d).1 ?_
    rw [map_sum]
    simp only [map_smul, numberRow_numberCharge]
    ext T; simp [Pi.single_apply]
  have h' := congrArg (numberFlavor d).toSubmodule.subtype h
  rw [map_sum] at h'
  change X = _ at h'
  rw [h']
  exact sum_mem fun S _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨S, rfl⟩)

end LGT.StaggeredOnsager
