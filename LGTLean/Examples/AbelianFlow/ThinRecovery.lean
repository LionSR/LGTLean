/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.CutAverage
import LGTLean.Examples.AbelianFlow.CutDecoder

/-!
# Decoders on thin crosses and after the loss of some links

The cross at `z = (z₁, z₂)` consists of all links with base point in the column `z₁` or in the row
`z₂` (`windingCuts z`), and `clearance z e` is the smaller of the two cyclic distances of the base
point of `e` from that column and that row. `HasDecoder X (G × G) W K ε` means that operators
supported in `K` define an isometry that maps every unit vector of `W` to a state of a register of
dimension `|G| ^ 2` times one fixed residual state, up to an error `ε` in norm. Let `W` be a
subspace of the states on the links of the `L × L` torus with the property `HasCutDecoder W A a α`:
for every region `K` containing a cross it has a decoder on `K` whose error is `A` times the sum of
`exp (-a (dist x y) ^ α)` over the links `x` of the cross and `y ∉ K`.

The thick cross of radius `r` consists of the links with clearance less than `r` from `z`, at most
`4 L (2 r - 1)` of them. For `A ≥ 0`, `a, α > 0` and `C = recoveryCost A a α`:

* `W` has a decoder on every thick cross of radius `r ≥ 1` with the error
  `C L exp (-(a / 2) r ^ α)`.
* Let `R` be a set of lost links with `4 |R| (2 t - 1) ≤ L`, `t ≥ 1`. Then there is a `u ∈ ℤ_L` such
  that for every `r ≥ 1` the subspace `W` has a decoder on the thick cross at `(u, u)` without the
  links of `R`, with the error `C (L exp (-(a / 2) r ^ α) + (|R| / L) exp (-(a / 2) t ^ α))`.

In the second case the position of the cross is chosen by averaging.

## Main definitions

* `LGT.AbelianDuality.thickCross`: the thick cross.
* `LGT.AbelianFields.recoveryCost`: the constant `C`.

## Main results

* `LGT.AbelianFields.HasCutDecoder.thin`, `LGT.AbelianFields.HasCutDecoder.avoiding`: the two
  statements.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow

noncomputable section

namespace LGT.AbelianDuality

variable {L : ℕ} [NeZero L] {r : ℕ}

/-- The links whose clearance from the cross at `z` is less than `r`. -/
def thickCross (z : ZMod L × ZMod L) (r : ℕ) : Finset (TorusLink L L) :=
  univ.filter fun e ↦ clearance z e < r

theorem mem_thickCross {z : ZMod L × ZMod L} {e : TorusLink L L} :
    e ∈ thickCross z r ↔ clearance z e < r := by simp [thickCross]

/-- The thick cross of radius `r` has at most `4 L (2 r - 1)` links. -/
theorem card_thickCross_le (z : ZMod L × ZMod L) (r : ℕ) :
    (thickCross z r).card ≤ 4 * L * (2 * r - 1) := by
  let B (u : ZMod L) := univ.filter fun v ↦ cycleDist u v < r
  have he : thickCross z r = ((B z.1 ×ˢ univ) ∪ (univ ×ˢ B z.2)) ×ˢ univ := by
    ext e
    simp only [mem_thickCross, clearance, min_lt_iff, B, mem_product, mem_union, mem_filter,
      mem_univ, and_true, true_and, cycleDist_comm e.1.1 z.1, cycleDist_comm e.1.2 z.2]
  rw [he, card_product, card_univ, Fintype.card_bool]
  have h := card_union_le (B z.1 ×ˢ univ) (univ ×ˢ B z.2)
  rw [card_product, card_product, card_univ, ZMod.card] at h
  refine (Nat.mul_le_mul_right _ (h.trans (Nat.add_le_add
    (Nat.mul_le_mul_right L (card_cycleDist_lt_le z.1 r))
    (Nat.mul_le_mul_left L (card_cycleDist_lt_le z.2 r))))).trans_eq ?_
  ring

/-- For `r ≥ 1` the thick cross contains the cross. -/
theorem windingCuts_subset_thickCross (z : ZMod L × ZMod L) (hr : 1 ≤ r) :
    windingCuts z ⊆ thickCross z r := fun _ he ↦
  mem_thickCross.2 (by rw [clearance_eq_zero he]; exact hr)

private theorem cut_distance (z : ZMod L × ZMod L) (r : ℕ)
    (e : TorusLink L L) (he : e ∈ windingCuts z)
    (f : TorusLink L L) (hf : f ∈ (thickCross z r)ᶜ) :
    (r : ℝ) ≤ (linkGeometry L).dist e f := by
  have h := le_of_not_gt (mt mem_thickCross.2 (mem_compl.1 hf))
  rw [clearance, le_min_iff] at h
  apply Nat.cast_le.2
  rw [Geometry.symm]
  change r ≤ cycleDist f.1.1 e.1.1 + cycleDist f.1.2 e.1.2
  rcases mem_windingCuts.1 he with he | he
  · rw [he]
    exact h.1.trans (Nat.le_add_right ..)
  · rw [he]
    exact h.2.trans (Nat.le_add_left ..)

/-- For `a, α > 0`, the sum of `exp (-a (dist x y) ^ α)` over the links `x` of the cross at `z` and
the links `y` outside the thick cross of radius `r` is at most
`4 L · weightMass 8 2 (a / 2) α · exp (-(a / 2) r ^ α)`. -/
theorem sum_weights_outside_cross {a α : ℝ} (ha : 0 < a) (hα : 0 < α)
    (z : ZMod L × ZMod L) (r : ℕ) :
    ∑ x ∈ windingCuts z, ∑ y ∈ (thickCross z r)ᶜ, weight ((linkGeometry L).dist x) a α y ≤
      4 * L * (weightMass 8 2 (a / 2) α * Real.exp (-(a / 2 * (r : ℝ) ^ α))) := by
  have he := (linkGeometry L).sum_weight_tail_le (by norm_num) ha hα (Nat.cast_nonneg r)
    _ _ (cut_distance z r)
  rw [sum_comm] at he
  have hm := weightMass_pos (by norm_num : (0 : ℝ) < 8) 2 (half_pos ha) hα
  refine le_trans ?_ (he.trans (mul_le_mul_of_nonneg_right
    (show ((windingCuts z).card : ℝ) ≤ 4 * L by exact_mod_cast card_windingCuts_le z)
    (by positivity)))
  refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ le_of_eq ?_
  rw [weight, weight, Geometry.symm]

end LGT.AbelianDuality

namespace LGT.AbelianFields

open AbelianDuality

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {A a α : ℝ} {r t : ℕ} {R : Finset (TorusLink L L)}

/-- The constant `4 A · weightMass 8 2 (a / 2) α` in the error of the decoders. -/
def recoveryCost (A a α : ℝ) := 4 * A * weightMass 8 2 (a / 2) α

/-- **A decoder on a thin cross.** Let `HasCutDecoder W A a α` with `A ≥ 0` and `a, α > 0`. For
every `z` and `r ≥ 1` the subspace `W` has a decoder on the thick cross of radius `r`, with the
error `recoveryCost A a α * L * exp (-(a / 2) r ^ α)`. -/
theorem HasCutDecoder.thin (h : HasCutDecoder W A a α)
    (hA : 0 ≤ A) (ha : 0 < a) (hα : 0 < α) (z : ZMod L × ZMod L) (hr : 1 ≤ r) :
    HasDecoder (fun _ ↦ G) (G × G) W (thickCross z r)
      (recoveryCost A a α * L * Real.exp (-(a / 2 * (r : ℝ) ^ α))) := by
  refine (h z _ (windingCuts_subset_thickCross z hr)).mono (Subset.refl _)
    (mul_nonneg hA (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ weight_nonneg ..)) ?_
  exact (mul_le_mul_of_nonneg_left (sum_weights_outside_cross ha hα z r) hA).trans_eq
    (by unfold recoveryCost; ring)

/-- **A decoder that avoids given links.** Let `HasCutDecoder W A a α` with `A ≥ 0` and `a, α > 0`,
and let `R` be a set of links with `4 |R| (2 t - 1) ≤ L`, `t ≥ 1`. There is a `u` such that for
every `r ≥ 1` the subspace `W` has a decoder on the thick cross of radius `r` at `(u, u)` without
the links of `R`, with the error `C (L exp (-(a / 2) r ^ α) + (|R| / L) exp (-(a / 2) t ^ α))`,
`C = recoveryCost A a α`. -/
theorem HasCutDecoder.avoiding (h : HasCutDecoder W A a α)
    (hA : 0 ≤ A) (ha : 0 < a) (hα : 0 < α) (ht : 1 ≤ t)
    (hR : 4 * (R.card * (2 * t - 1)) ≤ L) :
    ∃ u : ZMod L, ∀ r : ℕ, 1 ≤ r →
      HasDecoder (fun _ ↦ G) (G × G) W (thickCross (u, u) r \ R)
        (recoveryCost A a α * (L * Real.exp (-(a / 2 * (r : ℝ) ^ α)) +
          R.card / (L : ℝ) * Real.exp (-(a / 2 * (t : ℝ) ^ α)))) := by
  obtain ⟨u, hu, hsum⟩ := exists_cut_weight_le ha hα hR
  let z := (u, u)
  refine ⟨u, fun r hr ↦ ?_⟩
  let K := thickCross z r
  have hsub : windingCuts z ⊆ K \ R := by
    intro e he
    refine mem_sdiff.2 ⟨windingCuts_subset_thickCross z hr he, fun he' ↦ ?_⟩
    have h1 := hu e he'
    rw [clearance_eq_zero he] at h1
    omega
  refine (h z _ hsub).mono (Subset.refl _)
    (mul_nonneg hA (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ weight_nonneg ..)) ?_
  let w := fun x y ↦ weight ((linkGeometry L).dist x) a α y
  have h1 (x) : ∑ y ∈ (K \ R)ᶜ, w x y ≤ ∑ y ∈ Kᶜ, w x y + ∑ y ∈ R, w x y := by
    rw [← sum_union_inter, show (K \ R)ᶜ = Kᶜ ∪ R by ext; simp; tauto]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ weight_nonneg ..)
  have h2 := sum_le_sum (s := windingCuts z) (fun x _ ↦ h1 x)
  rw [sum_add_distrib] at h2
  have h3 := h2.trans (add_le_add (sum_weights_outside_cross ha hα z r) hsum)
  exact (mul_le_mul_of_nonneg_left h3 hA).trans_eq (by unfold recoveryCost; ring)

end LGT.AbelianFields

end
