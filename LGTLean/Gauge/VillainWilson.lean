/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.VillainFourier
import LGTLean.Net.IntegerGaussian.DisplacementBounds

/-!
# Wilson expectations and spanning sheets

For the Villain integral of Garban and Sepúlveda, arXiv:2107.04021v2,
lines 406–434, an integer current has a strictly positive expectation
if and only if it bounds an integer sheet. In that case the expectation
is the displaced partition sum on closed sheets divided by its value
at zero displacement. A single spanning sheet gives a lower bound,
uniformly in the rest of the lattice.
-/

open Matrix ManyBody.IntegerGaussian
open scoped Real

noncomputable section

namespace LGT.Villain

variable {E F : Type*} [Fintype E] [Fintype F] (D : Matrix E F ℤ)
    {A : Matrix F F ℝ}

/-- The group of integer face fields with no boundary. -/
def closedSheets : AddSubgroup (F → ℤ) := D.mulVecLin.toAddMonoidHom.ker

omit [Fintype E] in
theorem mem_closedSheets {k : F → ℤ} : k ∈ closedSheets D ↔ D *ᵥ k = 0 := Iff.rfl

private def shiftSheets (z : F → ℤ) :
    closedSheets D ≃ {k : F → ℤ | D *ᵥ k = -(D *ᵥ z)} where
  toFun k := ⟨k.val - z, by
    change D *ᵥ (k.val - z) = _
    rw [mulVec_sub, (mem_closedSheets D).mp k.property, zero_sub]⟩
  invFun k := ⟨k.val + z, by
    rw [mem_closedSheets, mulVec_add, show D *ᵥ k.val = _ from k.property, neg_add_cancel]⟩
  left_inv k := Subtype.ext (sub_add_cancel _ _)
  right_inv k := Subtype.ext (add_sub_cancel_right _ _)

/-- Integration over every link enforces cancellation of the inserted
current. Translating by a spanning sheet leaves a sum over closed sheets.
See arXiv:2107.04021v2, lines 406–434. -/
theorem wilsonIntegral_boundary (hA : A.PosDef) (z : F → ℤ) :
    wilsonIntegral D A (D *ᵥ z) = ↑(subgroupMass (closedSheets D) A (embed z)) := by
  rw [wilsonIntegral_eq_sum D hA, ← (shiftSheets D z).tsum_eq (fun k ↦ wt A k.val)]
  apply congrArg Complex.ofReal
  refine tsum_congr fun k ↦ ?_
  change wt A (k.val - z) = _
  rw [wt, embed_sub]
  rfl

theorem wilsonIntegral_zero (hA : A.PosDef) :
    wilsonIntegral D A 0 = ↑(subgroupMass (closedSheets D) A 0) := by
  have hz : embed (0 : F → ℤ) = 0 := by ext; simp [embed]
  simpa only [mulVec_zero, hz] using wilsonIntegral_boundary D hA 0

theorem wilsonIntegral_zero_ne (hA : A.PosDef) : wilsonIntegral D A 0 ≠ 0 := by
  rw [wilsonIntegral_zero D hA]
  exact Complex.ofReal_ne_zero.mpr (subgroupMass_pos _ hA _).ne'

/-- The Wilson expectation as a real number. The imaginary part of
the normalized integral vanishes by `ofReal_wilson`. -/
def wilson (A : Matrix F F ℝ) (J : E → ℤ) : ℝ :=
  (wilsonIntegral D A J / wilsonIntegral D A 0).re

theorem ofReal_wilson (hA : A.PosDef) (J : E → ℤ) :
    (wilson D A J : ℂ) = wilsonIntegral D A J / wilsonIntegral D A 0 := by
  rw [wilson, wilsonIntegral_eq_sum D hA, wilsonIntegral_zero D hA,
    ← Complex.ofReal_div, Complex.ofReal_re]

/-- The normalized Wilson integral of a boundary is the partition
ratio on closed sheets. In particular the ratio is independent of
the spanning sheet. See arXiv:2107.04021v2, lines 406–434. -/
theorem wilson_boundary (hA : A.PosDef) (z : F → ℤ) :
    wilson D A (D *ᵥ z) = subgroupRatio (closedSheets D) A (embed z) := by
  rw [wilson, wilsonIntegral_boundary D hA, wilsonIntegral_zero D hA, ← Complex.ofReal_div,
    Complex.ofReal_re]
  rfl

theorem wilson_zero (hA : A.PosDef) : wilson D A 0 = 1 := by
  rw [wilson, div_self (wilsonIntegral_zero_ne D hA), Complex.one_re]

theorem wilson_eq_zero (hA : A.PosDef) {J : E → ℤ} (h : ¬ ∃ z, D *ᵥ z = J) :
    wilson D A J = 0 := by
  have : IsEmpty {k : F → ℤ | D *ᵥ k = -J} := ⟨fun k ↦ h ⟨-k.val, by
    rw [mulVec_neg, show D *ᵥ k.val = -J from k.property, neg_neg]⟩⟩
  simp [wilson, wilsonIntegral_eq_sum D hA J]

/-- This tests integral boundaries, even in the presence of nontrivial
topology. Merely requiring current conservation would lose this distinction. -/
theorem wilson_pos_iff (hA : A.PosDef) (J : E → ℤ) :
    0 < wilson D A J ↔ ∃ z, D *ᵥ z = J := by
  constructor
  · intro hp
    by_contra h
    exact hp.ne' (wilson_eq_zero D hA h)
  · rintro ⟨z, rfl⟩
    rw [wilson_boundary D hA]
    exact subgroupRatio_pos _ hA _

theorem wilson_mem_Icc (hA : A.PosDef) (J : E → ℤ) : wilson D A J ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : ∃ z, D *ᵥ z = J
  · obtain ⟨z, rfl⟩ := h
    rw [wilson_boundary D hA]
    exact ⟨(subgroupRatio_pos _ hA _).le, subgroupRatio_le_one _ hA _⟩
  · rw [wilson_eq_zero D hA h]
    exact Set.left_mem_Icc.mpr zero_le_one

/-- A lower bound from any integer filling. It includes the full
normalization by the partition function of the gauge field. -/
theorem wt_le_wilson (hA : A.PosDef) (z : F → ℤ) :
    wt A z ≤ wilson D A (D *ᵥ z) := by
  rw [wilson_boundary D hA]
  exact exp_le_subgroupRatio _ hA _

end LGT.Villain
