/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.ExitFaces
import LGTLean.Examples.IsingBoundary.SlabBox
import LGTLean.Examples.IsingBoundary.SlabMass

/-!
# Comparing a slab with the finite criterion

At temporal radius t the two time faces contribute at most twice
the total response at depth t. Thus, if the response is at most 1/8
and the criterion fails, at least one of the four spatial faces carries
a contribution greater than 1/16.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (sides)

variable {L N : ℕ} [NeZero L] [NeZero N] {w τ α : ℝ} {K r t : ℕ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)
local notation "B" => centredBox (sides L N) (sides K (t + 1)) (sides r t)

variable (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 ≤ τ) (ht' : τ < 1)

include hw hw' ht ht'

private theorem temporal (hn : 2 * t + 2 < N) (p q : 𝕍) (s : ZMod N)
    (hs : s = (t + 1 : ℕ) + (t : ZMod N) ∨ s = (t + 1 : ℕ) - (t : ZMod N)) :
    w * freePair w τ B (pt L N p (t + 1 : ℕ)) (pt L N q s) ≤
      faceResponse L N w τ t (p - q) := by
  have hc : freePair w τ B (pt L N p (t + 1 : ℕ)) (pt L N q s) ≤
      slabPair L N w τ (pt L N p t) (pt L N q 0) := by
    rcases hs with h | h
    · have he : s = (2 * t + 1 : ℕ) := by rw [h]; push_cast; ring
      rw [he]
      exact box_upper hw hw' ht ht' hn _ _
    have he : s - 1 = 0 := by rw [h]; push_cast; ring
    exact (box_lower hw hw' ht ht' _ _ _).trans_eq (by rw [he])
  refine (mul_le_mul_of_nonneg_left hc hw).trans ?_
  refine (mul_le_of_le_one_left (slab_nonneg hw hw' ht ht' _ _) hw'.le).trans_eq ?_
  rw [slab_comm]
  simpa only [zero_add, sub_add_cancel, faceResponse] using
    (slab_add (w := w) (τ := τ) 0 (p - q) q 0 (t : ZMod N))

private theorem spatial (ha : ∀ (s : ZMod N) (p : 𝕍) (i : Fin 2), p i = r ∨ p i = -r →
      slabPair L N w τ (pt L N 0 t) (pt L N p s) ≤ α)
    (p q : 𝕍) (s : ZMod N) (i : Fin 2) (hs : q i = p i + r ∨ q i = p i - r) :
    τ * freePair w τ B (pt L N p (t + 1 : ℕ)) (pt L N q s) ≤ τ * α := by
  refine mul_le_mul_of_nonneg_left ((box_lower hw hw' ht ht' _ _ _).trans ?_) ht
  have he := slab_add (w := w) (τ := τ) 0 (q - p) p (t : ZMod N) (s - 1)
  rw [zero_add, sub_add_cancel] at he
  rw [he]
  refine ha _ _ i ?_
  rw [Pi.sub_apply]
  rcases hs with h | h
  · left
    rw [h, add_sub_cancel_left]
  right
  rw [h]
  abel

theorem exit_slab (hk : r < K) (hl : 2 * K ≤ L) (hn : 2 * t + 2 < N)
    (hα : 0 ≤ α)
    (ha : ∀ (s : ZMod N) (p : 𝕍) (i : Fin 2), p i = r ∨ p i = -r →
      slabPair L N w τ (pt L N 0 t) (pt L N p s) ≤ α) :
    exitWeight (sides L N) (spaceTime τ w) B (pt L N (fun _ ↦ K) (t + 1 : ℕ)) ≤
      2 * faceMass L N w τ t + 4 * L * N * τ * α := by
  let p : 𝕍 := fun _ ↦ K
  let f (q : 𝕍) := faceResponse L N w τ t (p - q)
  let b (v : 𝔹) (i : Option (Fin 2)) := i.elim (f (fun j ↦ v (some j))) (fun _ ↦ τ * α)
  have hb (v i) : 0 ≤ b v i := by
    cases i
    · exact slab_nonneg hw hw' ht ht' _ _
    exact mul_nonneg ht hα
  have hr (i) : sides r t i < sides K (t + 1) i := by
    cases i
    exacts [Nat.lt_succ_self _, hk]
  have hm (i) : 2 * sides K (t + 1) i ≤ sides L N i := by
    cases i
    · change 2 * (t + 1) ≤ N
      omega
    exact hl
  refine le_trans (exit_faces hr hm _ hb ?_) ?_
  · rintro v i
    obtain ⟨⟨q, s⟩, rfl⟩ := (columnEquiv L N).surjective v
    cases i with
    | none => exact temporal hw hw' ht ht' hn p q s
    | some i => exact spatial hw hw' ht ht' ha p q s i
  have hf : ∑ q, f q = faceMass L N w τ t := by
    exact Equiv.sum_comp (Equiv.subLeft p) (faceResponse L N w τ t)
  rw [Fintype.sum_option, Fin.sum_univ_two]
  simp only [sum_add_distrib]
  have hv (s : ZMod N) : (∑ v : 𝔹, if ((columnEquiv L N).symm v).2 = s then b v none else 0) =
      faceMass L N w τ t := (time_face s f).trans hf
  have hs (i : Fin 2) (s : ZMod L) :
      (∑ v : 𝔹, if ((columnEquiv L N).symm v).1 i = s then b v (some i) else 0) =
        (L : ℝ) * N * (τ * α) := space_face i s _
  erw [hv, hv, hs, hs, hs, hs]
  exact le_of_eq (by ring)

end LGT.Ising.Boundary
