/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.SlabLayer

/-!
# Counting the exit bonds of a rectangle by planes

The weights retained below can vary over either temporal plane. At a
spatial face only the elementary count of the possible endpoints is
needed.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

section Box

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℕ} [∀ i, NeZero (M i)]

theorem exit_faces {c r : ι → ℕ} {a : ι → ℝ} (hr : ∀ i, r i < c i)
    (hM : ∀ i, 2 * c i ≤ M i) (x : Box M)
    {b : Box M → ι → ℝ} (hb : ∀ v i, 0 ≤ b v i)
    (hu : ∀ v i, (v i = (c i : ZMod (M i)) + r i ∨ v i = (c i : ZMod (M i)) - r i) →
      a i * mean (bsrc _) (bdst _) (Ising.inner (bsrc _) (bdst _) (centredBox M c r)
        (dirCoupling M a)) (fun σ ↦ spin {x} σ * spin {v} σ) ≤ b v i) :
    exitWeight M a (centredBox M c r) x ≤ ∑ i, ∑ v : Box M,
      ((if v i = (c i : ZMod (M i)) + r i then b v i else 0) +
       (if v i = (c i : ZMod (M i)) - r i then b v i else 0)) := by
  let S := centredBox M c r
  let g (v : Box M) (i : ι) := a i * mean (bsrc _) (bdst _)
    (Ising.inner (bsrc _) (bdst _) S (dirCoupling M a)) (fun σ ↦ spin {x} σ * spin {v} σ)
  rw [exitWeight, sum_leaving_box S g, sum_comm (f := fun i v ↦
    (if v i = (c i : ZMod (M i)) + r i then b v i else 0) +
      (if v i = (c i : ZMod (M i)) - r i then b v i else 0))]
  refine le_trans (sum_le_sum fun v hv ↦ sum_le_sum fun i _ ↦ ?_)
    (sum_le_univ_sum_of_nonneg fun v ↦ sum_nonneg fun i _ ↦ ?_)
  · obtain ⟨hl, hr'⟩ := centredBox_step hr hM hv i
    refine add_le_add ?_ ?_
    · by_cases h : v + Pi.single i 1 ∈ S
      · rw [ite_eq_left h]
        split
        · exact hb _ _
        exact le_rfl
      have he : v i = (c i : ZMod (M i)) + r i := by
        rw [← ZMod.natCast_zmod_val (v i), hl h, Nat.cast_add]
      rw [ite_eq_right h, ite_eq_left he]
      exact hu v i (.inl he)
    · by_cases h : v - Pi.single i 1 ∈ S
      · rw [ite_eq_left h]
        split
        · exact hb _ _
        exact le_rfl
      have he : v i = (c i : ZMod (M i)) - r i := by
        rw [eq_sub_iff_add_eq, ← ZMod.natCast_zmod_val (v i), ← Nat.cast_add, hr' h]
      rw [ite_eq_right h, ite_eq_left he]
      exact hu v i (.inr he)
  · split_ifs <;> exact add_nonneg (by first | exact hb _ _ | exact le_rfl)
      (by first | exact hb _ _ | exact le_rfl)

end Box

open GroupElement (sides)

variable {L N : ℕ} [NeZero L] [NeZero N]
local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)

theorem time_face (s : ZMod N) (f : 𝕍 → ℝ) :
    (∑ v : 𝔹, if ((columnEquiv L N).symm v).2 = s then f (fun i ↦ v (some i)) else 0) =
      ∑ p, f p := by
  rw [← Equiv.sum_comp (columnEquiv L N), Fintype.sum_prod_type]
  change ∑ p, ∑ z : ZMod N, (if z = s then f p else 0) = _
  simp

theorem space_face (i : Fin 2) (s : ZMod L) (c : ℝ) :
    (∑ v : 𝔹, if ((columnEquiv L N).symm v).1 i = s then c else 0) = (L : ℝ) * N * c := by
  rw [← Equiv.sum_comp (layerSite L N), Fintype.sum_prod_type]
  fin_cases i
  · change ∑ x : ZMod L, ∑ _ : ZMod L × ZMod N, (if x = s then c else 0) = _
    simp [Fintype.card_prod]
  · change ∑ _ : ZMod L, ∑ p : ZMod L × ZMod N, (if p.1 = s then c else 0) = _
    simp only [Fintype.sum_prod_type]
    rw [sum_comm (s := (univ : Finset (ZMod L))) (t := (univ : Finset (ZMod N)))]
    simp [mul_assoc]

end LGT.Ising.Boundary
