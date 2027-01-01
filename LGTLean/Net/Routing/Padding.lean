/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Product

/-!
# Clean local memory for symbol-valued physical sites

Keep the physical value in slot zero and all other symbols fixed to
the identity. The same padding is used for every observable state.

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset

noncomputable section

namespace ManyBody.Routing

variable {S G : Type*} [One G] {b : ℕ}

/-- A symbol with its unused registers cleared. -/
def pad (b : ℕ) (g : G) (i : Fin b) : G := if i.val = 0 then g else 1

theorem pad_injective (hb : 0 < b) : Function.Injective (pad (G := G) b) := by
  intro x y h
  simpa [pad] using congrFun h ⟨0, hb⟩

/-- Pad all sites independently. -/
def embed (b : ℕ) (y : S → G) := fun i ↦ pad b (y i)

theorem embed_injective (hb : 0 < b) : Function.Injective (embed (S := S) (G := G) b) :=
  fun _ _ h ↦ funext fun i ↦ pad_injective hb (congrFun h i)

/-- Extend an amplitude by zero off the subspace with clean memory. -/
def clean (b : ℕ) (v : (S → G) → ℂ) : (S → Fin b → G) → ℂ :=
  Function.extend (embed b) v (fun _ ↦ 0)

theorem clean_embed (hb : 0 < b) (v : (S → G) → ℂ) (y : S → G) :
    clean b v (embed b y) = v y :=
  (embed_injective hb).extend_apply _ _ _

theorem clean_support {v : (S → G) → ℂ} {x : S → Fin b → G}
    (h : clean b v x ≠ 0) : ∃ y, embed b y = x := by
  by_contra hn
  exact h (Function.extend_apply' _ _ _ hn)

end ManyBody.Routing

end
