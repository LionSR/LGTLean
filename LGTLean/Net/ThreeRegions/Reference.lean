/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Crossing.BasisPin

/-!
# Matching a reference configuration on a union

All probabilities are left unnormalized to allow prior tests.

These finite-register lemmas belong with site placement and channels in QICLean.
-/

open Finset Matrix ManyBody.SpectralFlow ManyBody.Crossing
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.ThreeRegions

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {K S T M N : Finset V}
  {a : Config X} {A A' B C : Matrix (Config X) (Config X) ℂ}
  {z y : EuclideanSpace ℂ (Config X)} {s ε : ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)

/-- Agreement on all sites in a region. -/
abbrev matchOn (a : 𝓧) (K : Finset V) (x : 𝓧) := (fun i : K ↦ x i) = fun i : K ↦ a i

/-- Projection onto the specified input pattern on `K`. -/
def pin (a : 𝓧) (K : Finset V) := basisPin (X := X) (D := K) fun i ↦ a i

theorem projection (a : 𝓧) (K : Finset V) : IsStarProjection (pin a K) :=
  (basisPin_isPin _).proj

theorem pin_mem (a : 𝓧) (K : Finset V) : pin a K ∈ supportedOperators X K :=
  (basisPin_isPin _).mem

omit [Fintype V] [DecidableEq V] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem match_iff {x : 𝓧} : matchOn a K x ↔ ∀ i ∈ K, x i = a i :=
  ⟨fun h i hi ↦ congrFun h ⟨i, hi⟩, fun h ↦ funext fun i ↦ h i i.property⟩

omit [DecidableEq V] [∀ i, Fintype (X i)] in
theorem pin_diag (a : 𝓧) (K : Finset V) :
    pin a K = diagonal (fun x ↦ if matchOn a K x then 1 else 0) := rfl

omit [DecidableEq V] [∀ i, Fintype (X i)] in
theorem pin_empty (a : 𝓧) : pin a ∅ = 1 := by
  simp [pin_diag, match_iff, diagonal_one]

theorem pin_union (a : 𝓧) (S T : Finset V) : pin a (S ∪ T) = pin a S * pin a T := by
  rw [pin_diag, pin_diag, pin_diag, diagonal_mul_diagonal]
  congr 1
  funext x
  have he : matchOn a (S ∪ T) x ↔ matchOn a S x ∧ matchOn a T x := by
    simp only [match_iff, mem_union]
    grind
  rw [if_congr he rfl rfl]
  split_ifs <;> simp
  all_goals grind

theorem pin_contraction (a : 𝓧) (K : Finset V) (z : ℋ) :
    ‖toEuclideanLin (pin a K) z‖ ≤ ‖z‖ :=
  (l2_opNorm_mulVec _ _).trans ((mul_le_mul_of_nonneg_right (projection a K).norm_le
    (norm_nonneg _)).trans_eq (one_mul _))

theorem pin_mono (h : S ⊆ K) (a : 𝓧) (z : ℋ) :
    ‖toEuclideanLin (pin a K) z‖ ≤ ‖toEuclideanLin (pin a S) z‖ := by
  have he := pin_union a K S
  rw [union_eq_left.2 h] at he
  rw [he, toEuclideanLin_mul_apply]
  exact pin_contraction ..

theorem pin_entry (a : 𝓧) (K : Finset V) (z : ℋ) (x : 𝓧) :
    toEuclideanLin (pin a K) z x = if matchOn a K x then z x else 0 := by
  change (pin a K *ᵥ z.ofLp) x = _
  rw [pin_diag, mulVec_diagonal]
  split <;> simp

theorem coordinate (a : 𝓧) (K : Finset V) (z : ℋ) :
    ‖z a‖ ≤ ‖toEuclideanLin (pin a K) z‖ := by
  have he : toEuclideanLin (pin a K) z a = z a := by rw [pin_entry, ite_eq_left rfl]
  rw [← he]
  exact PiLp.norm_apply_le ..

theorem pin_two (a : 𝓧) (S T : Finset V) (z : ℋ) :
    ‖toEuclideanLin (pin a S) z‖ ^ 2 + ‖toEuclideanLin (pin a T) z‖ ^ 2 ≤
      ‖toEuclideanLin (pin a (S ∪ T)) z‖ ^ 2 + ‖z‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, ← sum_add_distrib, pin_entry]
  refine sum_le_sum fun x _ ↦ ?_
  have he : matchOn a (S ∪ T) x ↔ matchOn a S x ∧ matchOn a T x := by
    simp only [match_iff, mem_union]
    grind
  rw [if_congr he rfl rfl]
  split_ifs <;> simp
  grind

end ManyBody.ThreeRegions

end
