/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StaggeredOnsager.Taste
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# The Onsager charges span the whole flavor symmetry

A complex staggered fermion is a pair `(a, b)` of Majorana fermions. A bilinear
`(i/4) ∑ X_{xy} γ_x γ_y` in `γ = (a, b)` is recorded by the antisymmetric real matrix `X`, and
commutators of bilinears are given by commutators of matrices. On the zero modes, that is in the
continuum limit, the Onsager charges of arXiv:2612.10180 become

* `chargeQ S`, from `Q_g = (i/2) ∑ ζ_g(r) a(r) b(g(r))`, eq. (def-onsagercharge-Qg-multishift);
* `chargeG S T`, from `G_{g,h} = (i/2) ∑ [ζ_g(r) a(r) a(g(r)) - ζ_h(r) b(r) b(h(r))]`,
  eq. (def-conserved-charge-G).

The symmetries of the kinetic term form the Lie algebra `flavor d` of antisymmetric matrices
commuting with the `d` matrices of the kinetic term. For every `d` it is spanned by the charges
(`span_charges`).
-/

open Finset Matrix

namespace LGT.StaggeredOnsager

attribute [local instance 100] LieRing.ofAssociativeRing

variable {d : ℕ}

/-- Real matrices on the zero modes of the two Majorana components. -/
abbrev Bilinear (d : ℕ) : Type := Matrix (Parity d ⊕ Parity d) (Parity d ⊕ Parity d) ℝ

/-- The charge `Q_g` for a shift `g` of parity `S`, on the zero modes. -/
def chargeQ (S : Parity d) : Bilinear d := fromBlocks 0 (taste ℝ S) (-(taste ℝ S)ᵀ) 0

/-- The charge `G_{g,h}` for shifts of parities `S` and `T`, on the zero modes. -/
def chargeG (S T : Parity d) : Bilinear d :=
  fromBlocks (taste ℝ S - (taste ℝ S)ᵀ) 0 0 (-(taste ℝ T - (taste ℝ T)ᵀ))

/-- The matrix of the kinetic term in the direction `i`, on the two Majorana components. -/
def kinetic (i : Fin d) : Bilinear d :=
  fromBlocks (velocity ℝ (Pi.single i 1)) 0 0 (velocity ℝ (Pi.single i 1))

/-- The relation `[Q_g, Q_h] = i G_{g⁻¹h, hg⁻¹}`, eq. (Onsd-Q-Q), for the matrices. -/
lemma lie_chargeQ (S T : Parity d) :
    ⁅chargeQ S, chargeQ T⁆ = fromBlocks
      (taste ℝ T * (taste ℝ S)ᵀ - taste ℝ S * (taste ℝ T)ᵀ) 0 0
      ((taste ℝ T)ᵀ * taste ℝ S - (taste ℝ S)ᵀ * taste ℝ T) := by
  simp only [Ring.lie_def, chargeQ, fromBlocks_multiply, sub_eq_add_neg, fromBlocks_neg,
    fromBlocks_add]
  congr 1 <;> simp <;> abel

/-- The internal symmetries of the kinetic term: antisymmetric matrices commuting with it. -/
def flavor (d : ℕ) : LieSubalgebra ℝ (Bilinear d) where
  carrier := {X | Xᵀ = -X ∧ ∀ i, Commute X (kinetic i)}
  add_mem' {X Y} hX hY :=
    ⟨by rw [transpose_add, hX.1, hY.1, neg_add], fun i ↦ (hX.2 i).add_left (hY.2 i)⟩
  zero_mem' := ⟨by simp, fun i ↦ Commute.zero_left _⟩
  smul_mem' c X hX := ⟨by rw [transpose_smul, hX.1, smul_neg], fun i ↦ (hX.2 i).smul_left c⟩
  lie_mem' {X Y} hX hY :=
    ⟨by simp [Ring.lie_def, transpose_mul, hX.1, hY.1],
      fun i ↦ ((hX.2 i).mul_left (hY.2 i)).sub_left ((hY.2 i).mul_left (hX.2 i))⟩

lemma mem_flavor {X : Bilinear d} :
    X ∈ flavor d ↔ Xᵀ = -X ∧ ∀ i, Commute X (kinetic i) := Iff.rfl

lemma transpose_taste_commute_velocity (S T : Parity d) :
    Commute (taste ℝ S)ᵀ (velocity ℝ T) := by
  rw [transpose_taste]; exact (taste_commute_velocity S T).smul_left _

lemma commute_kinetic_iff {A B C D : Matrix (Parity d) (Parity d) ℝ} (i : Fin d) :
    Commute (fromBlocks A B C D) (kinetic i) ↔
      (Commute A (velocity ℝ (Pi.single i 1)) ∧ Commute B (velocity ℝ (Pi.single i 1))) ∧
      Commute C (velocity ℝ (Pi.single i 1)) ∧ Commute D (velocity ℝ (Pi.single i 1)) := by
  simp only [Commute, SemiconjBy, kinetic, fromBlocks_multiply, fromBlocks_inj, mul_zero,
    zero_mul, add_zero, zero_add, and_assoc]

lemma chargeQ_mem (S : Parity d) : chargeQ S ∈ flavor d := by
  refine ⟨by simp [chargeQ, fromBlocks_transpose, fromBlocks_neg], fun i ↦ ?_⟩
  exact (commute_kinetic_iff i).2 ⟨⟨Commute.zero_left _, taste_commute_velocity _ _⟩,
    (transpose_taste_commute_velocity _ _).neg_left, Commute.zero_left _⟩

lemma chargeG_mem (S T : Parity d) : chargeG S T ∈ flavor d := by
  refine ⟨by simp [chargeG, fromBlocks_transpose, fromBlocks_neg], fun i ↦ ?_⟩
  exact (commute_kinetic_iff i).2 ⟨⟨(taste_commute_velocity _ _).sub_left
    (transpose_taste_commute_velocity _ _), Commute.zero_left _⟩, Commute.zero_left _,
    ((taste_commute_velocity _ _).sub_left (transpose_taste_commute_velocity _ _)).neg_left⟩

lemma eq_sum_sub_transpose {P : Matrix (Parity d) (Parity d) ℝ} (hP : Pᵀ = -P)
    (hc : ∀ i, Commute P (velocity ℝ (Pi.single i 1))) :
    P = ∑ S, (P 0 S / 2) • (taste ℝ S - (taste ℝ S)ᵀ) := by
  have h := eq_sum_taste hc
  have h' : -P = ∑ S, P 0 S • (taste ℝ S)ᵀ := by
    rw [← hP]; conv_lhs => rw [h]
    simp [transpose_sum]
  have h2 : (2 : ℝ) • P = ∑ S, P 0 S • (taste ℝ S - (taste ℝ S)ᵀ) := by
    simp only [smul_sub, sum_sub_distrib, ← h, ← h']
    rw [two_smul, sub_neg_eq_add]
  calc P = (1 / 2 : ℝ) • (2 : ℝ) • P := by rw [smul_smul]; norm_num
    _ = _ := by
      rw [h2, smul_sum]
      exact sum_congr rfl fun S _ ↦ by rw [smul_smul]; congr 1; ring

/-- **The Onsager charges span the whole flavor symmetry**, in every space dimension `d`: an
antisymmetric matrix commuting with the kinetic term of the zero modes is a real combination of
the charges `Q_g` and `G_{g,h}`. -/
theorem span_charges (d : ℕ) :
    Submodule.span ℝ (Set.range (chargeQ (d := d)) ∪ Set.range fun p : Parity d × Parity d ↦
      chargeG p.1 p.2) = (flavor d).toSubmodule := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun X hX ↦ ?_
  · rintro _ (⟨S, rfl⟩ | ⟨p, rfl⟩)
    exacts [chargeQ_mem S, chargeG_mem _ _]
  obtain ⟨P, R, R', P', rfl⟩ : ∃ A B C D, X = fromBlocks A B C D :=
    ⟨_, _, _, _, (fromBlocks_toBlocks X).symm⟩
  obtain ⟨ht, hc⟩ := mem_flavor.1 hX
  rw [fromBlocks_transpose, fromBlocks_neg, fromBlocks_inj] at ht
  obtain ⟨h1, h2, h3, h4⟩ := ht
  have hc' (i : Fin d) := (commute_kinetic_iff i).1 (hc i)
  have eP := eq_sum_sub_transpose h1 fun i ↦ (hc' i).1.1
  have eP' := eq_sum_sub_transpose h4 fun i ↦ (hc' i).2.2
  have eR := eq_sum_taste fun i ↦ (hc' i).1.2
  have g0 : ∀ S : Parity d, chargeG S 0 = fromBlocks (taste ℝ S - (taste ℝ S)ᵀ) 0 0 0 := by
    simp [chargeG]
  have g1 : ∀ S : Parity d, chargeG 0 S = fromBlocks 0 0 0 (-(taste ℝ S - (taste ℝ S)ᵀ)) := by
    simp [chargeG]
  have key : fromBlocks P R R' P' = ∑ S, (P 0 S / 2) • chargeG S 0 + ∑ S, R 0 S • chargeQ S
      + ∑ S, (-(P' 0 S / 2)) • chargeG 0 S := by
    have hR' : R' = ∑ S, R 0 S • -(taste ℝ S)ᵀ := by
      rw [← neg_eq_iff_eq_neg.2 h3]; conv_lhs => rw [eR]
      simp [transpose_sum, sum_neg_distrib]
    refine Matrix.ext fun x y ↦ ?_
    rcases x with x | x <;> rcases y with y | y
    · conv_lhs => rw [fromBlocks_apply₁₁, eP]
      simp [g0, g1, chargeQ, Matrix.sum_apply]
    · conv_lhs => rw [fromBlocks_apply₁₂, eR]
      simp [g0, g1, chargeQ, Matrix.sum_apply]
    · conv_lhs => rw [fromBlocks_apply₂₁, hR']
      simp [g0, g1, chargeQ, Matrix.sum_apply]
    · conv_lhs => rw [fromBlocks_apply₂₂, eP']
      simp only [Matrix.sum_apply, Matrix.add_apply, g0, g1, chargeQ, Matrix.smul_apply,
        fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, smul_eq_mul, mul_zero,
        sum_const_zero, zero_add, neg_mul_neg]
  have mQ (S : Parity d) := Submodule.subset_span (R := ℝ) (s := Set.range (chargeQ (d := d)) ∪
    Set.range fun p : Parity d × Parity d ↦ chargeG p.1 p.2) (Or.inl ⟨S, rfl⟩)
  have mG (S T : Parity d) := Submodule.subset_span (R := ℝ)
    (s := Set.range (chargeQ (d := d)) ∪
    Set.range fun p : Parity d × Parity d ↦ chargeG p.1 p.2) (Or.inr ⟨(S, T), rfl⟩)
  rw [key]
  exact add_mem (add_mem (sum_mem fun S _ ↦ Submodule.smul_mem _ _ (mG S 0))
    (sum_mem fun S _ ↦ Submodule.smul_mem _ _ (mQ S)))
    (sum_mem fun S _ ↦ Submodule.smul_mem _ _ (mG 0 S))

end LGT.StaggeredOnsager
