/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.Scaling

/-!
# Indistinguishability for operators on a small number of links

The cross at `z = (z₁, z₂)` consists of all links with base point in the column `z₁` or in the row
`z₂` (`windingCuts z`), and `clearance z e` is the smaller of the two cyclic distances of the base
point of `e` from that column and that row. `ScalarCompression W O ε` means that there is a number
`m` with `|⟨x, O y⟩ - m ⟨x, y⟩| ≤ ε ‖x‖ ‖y‖` for all `x, y ∈ W`. Let `W` be a subspace of the space
of states on the links of the `L × L` torus with the property `HasBufferedOrder W A c α`: an
operator `O` supported on links with clearance at least `r` from some cross satisfies
`ScalarCompression W O (A L exp (-c r ^ α) ‖O‖)`.

Let `R` be any set of links with `|R| (2 r - 1) < L`. Each of its links excludes at most `2 r - 1`
columns and at most `2 r - 1` rows, so that there is a cross from which all links of `R` have
clearance at least `r`. Hence the error bound applies to every operator supported on `R`, whatever
the shape of `R`.

## Main results

* `LGT.AbelianDuality.exists_clearance_of_card`: the cross.
* `LGT.AbelianFields.HasBufferedOrder.sparse`,
  `LGT.AbelianFields.HasBufferedOrder.sparse_tolerance`: the error for given `r`, and the number of
  links for a given error.
-/

open Finset ManyBody.SpectralFlow
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT.AbelianDuality

variable {L : ℕ} [NeZero L]

/-- On the cycle `ℤ_L` at most `2 r - 1` points have distance less than `r` from a given point. -/
theorem card_cycleDist_lt_le (x : ZMod L) (r : ℕ) :
    (univ.filter fun y ↦ cycleDist x y < r).card ≤ 2 * r - 1 := by
  have hi : Function.Injective fun y ↦ (x - y).valMinAbs := by
    intro a b
    simp
  refine (card_le_card_of_injOn (t := Ioo (-(r : ℤ)) r) _ ?_ hi.injOn).trans ?_
  · intro y hy
    have h := (mem_filter.1 hy).2
    rw [cycleDist] at h
    exact mem_Ioo.2 (by dsimp only; omega)
  · rw [Int.card_Ioo]
    omega

private theorem exists_cut {ι : Type*} (R : Finset ι) (f : ι → ZMod L) {r : ℕ}
    (hR : R.card * (2 * r - 1) < L) :
    ∃ z, ∀ e ∈ R, r ≤ cycleDist (f e) z := by
  let B := fun e ↦ univ.filter fun z ↦ cycleDist (f e) z < r
  have h1 : (R.biUnion B).card < (univ : Finset (ZMod L)).card := by
    rw [card_univ, ZMod.card]
    exact (card_biUnion_le_card_mul R B _ fun e _ ↦ card_cycleDist_lt_le _ _).trans_lt hR
  obtain ⟨z, -, hz⟩ := exists_mem_notMem_of_card_lt_card h1
  exact ⟨z, fun e he ↦ le_of_not_gt fun h ↦ hz (mem_biUnion.2
    ⟨e, he, mem_filter.2 ⟨mem_univ _, h⟩⟩)⟩

/-- If `|R| (2 r - 1) < L`, there is a cross from which every link of `R` has clearance at least
`r`. -/
theorem exists_clearance_of_card {R : Finset (TorusLink L L)} {r : ℕ}
    (hR : R.card * (2 * r - 1) < L) :
    ∃ z : ZMod L × ZMod L, ∀ e ∈ R, r ≤ clearance z e := by
  obtain ⟨x, hx⟩ := exists_cut R (fun e ↦ e.1.1) hR
  obtain ⟨y, hy⟩ := exists_cut R (fun e ↦ e.1.2) hR
  exact ⟨(x, y), fun e he ↦ le_min (hx e he) (hy e he)⟩

end LGT.AbelianDuality

namespace LGT.AbelianFields.HasBufferedOrder

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))} {A c α ε : ℝ}
  {R : Finset (TorusLink L L)} {O : LinkMatrix G L}

/-- An operator `O` supported on a set `R` of links with `|R| (2 r - 1) < L` is scalar on `W` up to
the error `A L exp (-c r ^ α) ‖O‖`. -/
theorem sparse (h : HasBufferedOrder W A c α) {r : ℕ} (hR : R.card * (2 * r - 1) < L)
    (hO : O ∈ (linkNet G L).region R) :
    ScalarCompression W O (A * L * Real.exp (-(c * (r : ℝ) ^ α)) * ‖O‖) := by
  obtain ⟨z, hz⟩ := exists_clearance_of_card hR
  exact h z r R hz O hO

/-- **Few links at a given accuracy.** Let `A, c, α, ε > 0` and
`|R| (2 · requiredBuffer A c α ε L - 1) < L`. Every operator `O` supported on `R` is scalar on `W`
up to the error `ε ‖O‖`. -/
theorem sparse_tolerance (h : HasBufferedOrder W A c α)
    (hA : 0 < A) (hc : 0 < c) (hα : 0 < α) (hε : 0 < ε)
    (hR : R.card * (2 * requiredBuffer A c α ε L - 1) < L)
    (hO : O ∈ (linkNet G L).region R) : ScalarCompression W O (ε * ‖O‖) :=
  (h.sparse hR hO).mono (mul_le_mul_of_nonneg_right
    ((requiredBuffer_le_iff hA hc hα hε L _).1 le_rfl) (norm_nonneg _))

end LGT.AbelianFields.HasBufferedOrder

end
