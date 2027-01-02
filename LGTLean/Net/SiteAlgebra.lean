/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.Placement.PlaceAlong

/-!
# Testing an algebra on the individual sites

For finite local Hilbert spaces every operator supported in a region
belongs to any subalgebra containing the individual one-site operators.
This general fact belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {B : Subalgebra ℂ (Matrix (Config X) (Config X) ℂ)} {D : Finset V}

private theorem piKronecker_mem_of_placeAt (h : ∀ v ∈ D,
    ∀ m : Matrix (X v) (X v) ℂ, placeAt (X := X) v m ∈ B)
    (m : (v : V) → Matrix (X v) (X v) ℂ) (hm : ∀ v ∉ D, m v = 1) :
    piKronecker m ∈ B := by
  induction D using Finset.induction_on generalizing m with
  | empty =>
    rw [show m = (fun v ↦ 1) from funext fun v ↦ hm v (notMem_empty _), piKronecker_one]
    exact B.one_mem
  | @insert v D _ ih =>
    have h1 := h v (mem_insert_self ..) (m v)
    rw [placeAt_eq_piKronecker] at h1
    have h2 := ih (fun w hw ↦ h w (mem_insert_of_mem hw)) (Function.update m v 1) (by
      intro w hw
      by_cases he : w = v
      · subst w; rw [Function.update_self]
      rw [Function.update_of_ne he, hm w (by simp [hw, he])])
    have h3 := B.mul_mem h1 h2
    rw [piKronecker_mul] at h3
    convert h3 using 2
    funext w
    by_cases he : w = v
    · subst w
      simp
    simp [he]

theorem supportedOperators_le_of_placeAt (h : ∀ v ∈ D,
    ∀ m : Matrix (X v) (X v) ℂ, placeAt (X := X) v m ∈ B) :
    (supportedOperators X D).toSubalgebra ≤ B := by
  intro A hA
  change A ∈ supportedOperators X D at hA
  induction hA using supportedOperators_induction with
  | prod m hm => exact piKronecker_mem_of_placeAt h m hm
  | add _ _ _ _ h₁ h₂ => exact B.add_mem h₁ h₂
  | smul c _ _ h₁ => exact B.smul_mem h₁ c

end ManyBody

end
