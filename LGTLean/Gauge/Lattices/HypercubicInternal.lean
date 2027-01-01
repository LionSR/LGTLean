/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicNeighbourForm

/-!
# Several internal states on each plaquette

The terms of the quadratic form compare all internal states on a plaquette
and on every pair of neighbouring plaquettes. Restricting to one state for
each pair of directions recovers the old lower bound. One may choose those
states separately for each pair of directions.
-/

open Finset

noncomputable section

namespace LGT

variable {L D : ℕ} [NeZero L] {R : Type*} [Fintype R]

open Classical in
/-- The sum of squared differences for equal or neighbouring plaquettes. -/
def internalNeighbourForm (χ : (Fin D → ZMod L) → ℂ)
    (v : {μν : Fin D × Fin D // μν.1 < μν.2} × R → ℂ) : ℝ :=
  ∑ z, ∑ i, ∑ j, if (z, i.1) = (0, j.1) ∨ IsNeighbour z i.1 j.1 then
    ‖v i - χ z * v j‖ ^ 2 else 0

theorem internalNeighbourForm_nonneg (χ : (Fin D → ZMod L) → ℂ)
    (v : {μν : Fin D × Fin D // μν.1 < μν.2} × R → ℂ) :
    0 ≤ internalNeighbourForm χ v := by
  unfold internalNeighbourForm
  exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by
    split_ifs <;> positivity

/-- Select one internal label for each direction pair. -/
theorem neighbourForm_le_internal (χ : (Fin D → ZMod L) → ℂ)
    (v : {μν : Fin D × Fin D // μν.1 < μν.2} × R → ℂ)
    (f : {μν : Fin D × Fin D // μν.1 < μν.2} → R) :
    neighbourForm χ (fun q ↦ v (q, f q)) ≤ internalNeighbourForm χ v := by
  classical
  let e := fun q ↦ (q, f q)
  have he : Function.Injective e := fun _ _ h ↦ congrArg Prod.fst h
  rw [neighbourForm, internalNeighbourForm]
  refine sum_le_sum fun z _ ↦ sum_le_sum_of_injOn e he.injOn (subset_univ _)
    (fun q _ ↦ ?_) fun _ _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  refine sum_le_sum_of_injOn e he.injOn (subset_univ _) (fun q' _ ↦ ?_) fun _ _ _ ↦ by
    split_ifs <;> positivity
  dsimp only [e]
  split_ifs with h h'
  · exact le_rfl
  · exact (h' (.inr h)).elim
  · positivity
  · exact le_rfl

/-- A difference between two states on the same square occurs at displacement zero. -/
theorem le_internalNeighbourForm {χ : (Fin D → ZMod L) → ℂ} (h0 : χ 0 = 1)
    (v : {μν : Fin D × Fin D // μν.1 < μν.2} × R → ℂ) (i j) (h : i.1 = j.1) :
    ‖v i - v j‖ ^ 2 ≤ internalNeighbourForm χ v := by
  classical
  let f := fun (z : Fin D → ZMod L) (i j : {μν : Fin D × Fin D // μν.1 < μν.2} × R) ↦
    if (z, i.1) = (0, j.1) ∨ IsNeighbour z i.1 j.1 then ‖v i - χ z * v j‖ ^ 2 else 0
  have hp : ∀ z i j, 0 ≤ f z i j := fun z i j ↦ by dsimp [f]; split_ifs <;> positivity
  calc _ = f 0 i j := by simp [f, h0, h]
    _ ≤ ∑ j', f 0 i j' := single_le_sum (fun j' _ ↦ hp 0 i j') (mem_univ _)
    _ ≤ ∑ i', ∑ j', f 0 i' j' := single_le_sum
      (fun i' _ ↦ sum_nonneg fun j' _ ↦ hp 0 i' j') (mem_univ _)
    _ ≤ ∑ z, ∑ i', ∑ j', f z i' j' := single_le_sum
      (fun z _ ↦ sum_nonneg fun i' _ ↦ sum_nonneg fun j' _ ↦ hp z i' j') (mem_univ _)
    _ = _ := by unfold internalNeighbourForm; rfl

/-- A bound for the scalar form with constant `C` gives a bound for the
form with `m` internal indices in total, with constant `(m + m²) C`. -/
theorem sum_le_internalNeighbourForm {χ : (Fin D → ZMod L) → ℂ} (h0 : χ 0 = 1)
    {s C : ℝ} (hs : 0 ≤ s) (hC : 1 ≤ C)
    (h : ∀ w : {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ,
      s * ∑ q, ‖w q‖ ^ 2 + ∑ q, ∑ q', ‖w q - w q'‖ ^ 2 ≤ C * neighbourForm χ w)
    (v : {μν : Fin D × Fin D // μν.1 < μν.2} × R → ℂ) :
    let m : ℝ := Fintype.card ({μν : Fin D × Fin D // μν.1 < μν.2} × R)
    s * ∑ i, ‖v i‖ ^ 2 + ∑ i, ∑ j, ‖v i - v j‖ ^ 2 ≤
      (m + m ^ 2) * C * internalNeighbourForm χ v := by
  classical
  intro m
  have hc : 0 ≤ C := by linarith
  set P := internalNeighbourForm χ v with hP
  have h1 : ∀ f : {μν : Fin D × Fin D // μν.1 < μν.2} → R,
      s * ∑ q, ‖v (q, f q)‖ ^ 2 + ∑ q, ∑ q', ‖v (q, f q) - v (q', f q')‖ ^ 2 ≤ C * P :=
    fun f ↦ (h _).trans (mul_le_mul_of_nonneg_left (neighbourForm_le_internal χ v f) hc)
  have h2 : ∀ i, s * ‖v i‖ ^ 2 ≤ C * P := fun ⟨q, r⟩ ↦ by
    refine le_trans ?_ (h1 fun _ ↦ r)
    exact (mul_le_mul_of_nonneg_left
      (single_le_sum (f := fun q' ↦ ‖v (q', r)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ q)) hs).trans
      (le_add_of_nonneg_right (by positivity))
  have h3 : ∀ i j, ‖v i - v j‖ ^ 2 ≤ C * P := fun ⟨q, r⟩ ⟨q', r'⟩ ↦ by
    by_cases hq : q = q'
    · exact (le_internalNeighbourForm h0 v _ _ hq).trans
        (le_mul_of_one_le_left (internalNeighbourForm_nonneg χ v) hC)
    let f := fun u ↦ if u = q then r else r'
    have h4 : v (q, r) = v (q, f q) := by simp [f]
    have h5 : v (q', r') = v (q', f q') := by simp [f, Ne.symm hq]
    rw [h4, h5]
    refine le_trans ?_ (h1 f)
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    calc _ ≤ ∑ t, ‖v (q, f q) - v (t, f t)‖ ^ 2 :=
          single_le_sum (fun _ _ ↦ sq_nonneg _) (mem_univ q')
      _ ≤ _ := single_le_sum (f := fun u ↦ ∑ t, ‖v (u, f u) - v (t, f t)‖ ^ 2)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ q)
  rw [Finset.mul_sum]
  refine (add_le_add (sum_le_sum fun i _ ↦ h2 i)
    (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ h3 i j)).trans_eq ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, m]
  ring

end LGT
