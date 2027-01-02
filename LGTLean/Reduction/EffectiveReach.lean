/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EffectiveStar

/-!
# The range of the effective terms up to the fourth order

The configurations are the functions `𝔼 → κ`, and the energies `h b` are nonnegative functions on
them that are zero or at least `J`. For a family `T X` of operators on `ℓ²(𝔼 → κ)`,
`effectiveTerms I hJ hh T X` are the terms of the orders two to four of the effective operator on
the configurations without energy (`LGTLean/Reduction/FluxTwoSteps.lean`). Let `d` be a distance
with integer values on the configurations. An operator `A` has range `k` if `⟨x, A y⟩ ≠ 0` implies
`d x y ≤ k`. This file proves that the effective terms have range four if the operators `T X` have
range one.

The ranges of a product add up, and multiplication by a function of the configuration has range
zero. The projections onto the configurations without energy and the inverse energies are of this
kind. So a matrix element between configurations at a distance above four does not occur up to the
fourth order.

## Main definitions

* `LGT.PatternGap.IsConfigDistance`, `LGT.PatternGap.Reaches`.

## Main results

* `LGT.PatternGap.reaches_effectiveTerms`.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ B : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [Fintype B] {h : B → (𝔼 → κ) → ℝ}
  {I : B → Finset 𝔼} {J : ℝ}

/-- **A distance on the configurations** with values in `ℕ`: it vanishes on the diagonal, is
symmetric and satisfies the triangle inequality. Different configurations may have distance zero. -/
structure IsConfigDistance (d : (𝔼 → κ) → (𝔼 → κ) → ℕ) : Prop where
  /-- The distance of a configuration from itself is zero. -/
  self : ∀ x, d x x = 0
  /-- The distance is symmetric. -/
  comm : ∀ x y, d x y = d y x
  /-- The triangle inequality. -/
  triangle : ∀ x y z, d x z ≤ d x y + d y z

/-- The operator `A` has range `k`: its matrix element between the configurations `x` and `y`
vanishes unless `d x y ≤ k`. -/
def Reaches (d : (𝔼 → κ) → (𝔼 → κ) → ℕ) (k : ℕ) (A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop :=
  ∀ x y, A (ketL2 y) x ≠ 0 → d x y ≤ k

variable {d : (𝔼 → κ) → (𝔼 → κ) → ℕ} {k l : ℕ} {A A' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem Reaches.mono (hA : Reaches d k A) (hkl : k ≤ l) : Reaches d l A :=
  fun x y h ↦ (hA x y h).trans hkl

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem reaches_zero : Reaches d k (0 : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) :=
  fun _ _ h ↦ absurd rfl h

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem Reaches.add (hA : Reaches d k A) (hA' : Reaches d k A') : Reaches d k (A + A') :=
  fun x y h ↦ by
    by_cases h1 : A (ketL2 y) x = 0
    · refine hA' x y fun h2 ↦ h ?_
      change A (ketL2 y) x + A' (ketL2 y) x = 0
      rw [h1, h2, add_zero]
    · exact hA x y h1

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem Reaches.smul (hA : Reaches d k A) (z : ℂ) : Reaches d k (z • A) := fun x y h ↦
  hA x y fun h1 ↦ h (by
    change z * A (ketL2 y) x = 0
    rw [h1, mul_zero])

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem Reaches.sub (hA : Reaches d k A) (hA' : Reaches d k A') : Reaches d k (A - A') := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ A']
  exact hA.add (hA'.smul _)

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem Reaches.sum {ι : Type*} {s : Finset ι} {A : ι → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : ∀ i ∈ s, Reaches d k (A i)) : Reaches d k (∑ i ∈ s, A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reaches_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hA i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ hA j (Finset.mem_insert_of_mem hj))

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- The ranges of two operators add up in their product. -/
theorem Reaches.mul (hd : IsConfigDistance d) (hA : Reaches d k A) (hA' : Reaches d l A') :
    Reaches d (k + l) (A * A') := fun x y h ↦ by
  obtain ⟨w, hw⟩ : ∃ w, A' (ketL2 y) w * A (ketL2 w) x ≠ 0 := by
    by_contra! h0
    exact h ((hasSum_apply_ketL2 A (A' (ketL2 y)) x).unique
      ((hasSum_zero (α := ℂ) (β := 𝔼 → κ)).congr_fun fun w ↦ h0 w))
  exact (hd.triangle x w y).trans (add_le_add (hA x w (right_ne_zero_of_mul hw))
    (hA' w y (left_ne_zero_of_mul hw)))

omit [Fintype 𝔼] [DecidableEq 𝔼] in
theorem Reaches.star (hd : IsConfigDistance d) (hA : Reaches d k A) : Reaches d k (star A) :=
  fun x y h ↦ by
    rw [star_ketL2_apply] at h
    rw [hd.comm]
    exact hA y x fun h1 ↦ h (by rw [h1, star_zero])

omit [Fintype 𝔼] [DecidableEq 𝔼] in
/-- The multiplication by a function of the configuration has range zero. -/
theorem reaches_of_diagonal (hd : IsConfigDistance d) {g : (𝔼 → κ) → ℂ}
    (hA : ∀ ψ x, A ψ x = g x * ψ x) : Reaches d 0 A := fun x y h ↦ by
  classical
  rw [hA, ketL2_apply] at h
  have h1 : x = y := by
    by_contra h0
    exact h (by rw [ite_eq_right h0, mul_zero])
  rw [h1, hd.self]

omit [Fintype 𝔼] [Fintype B] in
theorem reaches_patternCut (hd : IsConfigDistance d) (X : Finset 𝔼) :
    Reaches d 0 (patternCut h I X) :=
  reaches_of_diagonal hd fun ψ x ↦ patternCut_apply_eq ψ x

omit [Fintype 𝔼] [Fintype B] in
theorem Reaches.creatorPart (hd : IsConfigDistance d) (hA : Reaches d k A) (X : Finset 𝔼) :
    Reaches d k (creatorPart h I X A) := by
  have h0 := reaches_patternCut (h := h) (I := I) hd X
  have h1 : Reaches d k (A * patternCut h I X) := hA.mul hd h0
  have h2 := (h0.mul hd hA).mul hd h0
  rw [zero_add, add_zero] at h2
  exact h1.sub h2

variable {S T V : OpFamily 𝔼 κ}

omit [Fintype 𝔼] [Fintype B] in
theorem reaches_creatorPair (hd : IsConfigDistance d) (hT : ∀ X, Reaches d k (T X))
    (X : Finset 𝔼) : Reaches d k (creatorPair h I T X) :=
  ((hT X).creatorPart hd X).add (((hT X).creatorPart hd X).star hd)

omit [Fintype 𝔼] [Fintype B] in
theorem reaches_diagonalPair (hd : IsConfigDistance d) (hT : ∀ X, Reaches d k (T X))
    (X : Finset 𝔼) : Reaches d k (diagonalPair h I T X) :=
  (hT X).sub (reaches_creatorPair hd hT X)

omit [Fintype 𝔼] in
theorem reaches_fluxGenerator (hd : IsConfigDistance d) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : ∀ X, Reaches d k (T X)) (X : Finset 𝔼) :
    Reaches d k (fluxGenerator I hJ hh T X) := by
  have h1 := (reaches_of_diagonal hd fun ψ x ↦ invEnergy_apply (I := I) (X := X) hJ hh ψ x).mul hd
    ((hT X).creatorPart (h := h) (I := I) hd X)
  rw [zero_add] at h1
  exact h1.sub (h1.star hd)

omit [Fintype B] in
theorem reaches_commFamily (hd : IsConfigDistance d) (hS : ∀ X, Reaches d k (S X))
    (hV : ∀ X, Reaches d l (V X)) (Z : Finset 𝔼) : Reaches d (k + l) (commFamily S V Z) :=
  Reaches.sum fun X _ ↦ Reaches.sum fun Y _ ↦ by
    split_ifs
    · have h1 := (hV Y).mul hd (hS X)
      rw [add_comm l k] at h1
      exact ((hS X).mul hd (hV Y)).sub h1
    · exact reaches_zero

/-- **The effective terms of the orders two to four have range four** if the terms `T X` have range
one. -/
theorem reaches_effectiveTerms (hd : IsConfigDistance d) (hJ : 0 < J)
    (hh : ∀ b x, h b x = 0 ∨ J ≤ h b x) (hT : ∀ X, Reaches d 1 (T X)) (X : Finset 𝔼) :
    Reaches d 4 (effectiveTerms I hJ hh T X) := by
  have hS := reaches_fluxGenerator (I := I) hd hJ hh hT
  have hK := reaches_creatorPair (h := h) (I := I) hd hT
  have hR := reaches_diagonalPair (h := h) (I := I) hd hT
  have h2 : ∀ {V : OpFamily 𝔼 κ}, (∀ X, Reaches d 1 (V X)) →
      ∀ X, Reaches d 3 ((commFamily (fluxGenerator I hJ hh T))^[2] V X) := fun hV ↦
    reaches_commFamily hd hS (reaches_commFamily hd hS hV)
  have h3 : ∀ {V : OpFamily 𝔼 κ}, (∀ X, Reaches d 1 (V X)) →
      ∀ X, Reaches d 4 ((commFamily (fluxGenerator I hJ hh T))^[3] V X) := fun hV ↦
    reaches_commFamily hd hS (h2 hV)
  have hA : ∀ X, Reaches d 2 (secondTerms I hJ hh T X) := fun X ↦
    (reaches_commFamily hd hS hR X).add ((reaches_commFamily hd hS hK X).smul _)
  exact ((((reaches_commFamily hd hS hK X).smul _).mono (by norm_num)).add
    ((((h2 hR X).smul _).add ((h2 hK X).smul _)).mono (by norm_num))).add
      (((h3 hR X).smul _).add ((h3 hK X).smul _)) |>.add
        ((reaches_commFamily hd (reaches_fluxGenerator (I := I) hd hJ hh hA)
          (reaches_creatorPair (h := h) (I := I) hd hA) X).smul _)

end PatternGap

end LGT

end
