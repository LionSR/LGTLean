/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Product

/-!
# Registers with one symbol in use

Let `G` be an alphabet with a distinguished symbol `1`. A site holds `b` symbols, that is, a word
`Fin b → G`. The word `pad b g` has the symbol `g` in the slot zero and the symbol `1` in all
other slots, and `embed b y` does this at every site of a configuration `y : S → G`. For `b ≥ 1`
both maps are injective.

A wave function `v` on the configurations `S → G` is extended to `clean b v` on the configurations
of the larger registers, with the value `v y` at `embed b y` and zero elsewhere. These are the
states in which all unused slots are in the basis state `1`.

## Main definitions

* `ManyBody.Routing.pad`, `ManyBody.Routing.embed`, `ManyBody.Routing.clean`.

## Main results

* `ManyBody.Routing.clean_embed`, `ManyBody.Routing.clean_support`: values and support of
  `clean b v`.
-/

open Finset

noncomputable section

namespace ManyBody.Routing

variable {S G : Type*} [One G] {b : ℕ}

/-- The word of length `b` with the symbol `g` in the slot zero and the symbol `1` in every other
slot. -/
def pad (b : ℕ) (g : G) (i : Fin b) : G := if i.val = 0 then g else 1

/-- For `b ≥ 1` the symbol in the slot zero can be recovered from the padded word. -/
theorem pad_injective (hb : 0 < b) : Function.Injective (pad (G := G) b) := by
  intro x y h
  simpa [pad] using congrFun h ⟨0, hb⟩

/-- The configuration `y` with every symbol padded to a word of length `b`. -/
def embed (b : ℕ) (y : S → G) := fun i ↦ pad b (y i)

/-- For `b ≥ 1` a configuration can be recovered from its padded form. -/
theorem embed_injective (hb : 0 < b) : Function.Injective (embed (S := S) (G := G) b) :=
  fun _ _ h ↦ funext fun i ↦ pad_injective hb (congrFun h i)

/-- The wave function on words of length `b` at every site that has the value `v y` at the padded
configuration `embed b y` and vanishes at all other configurations. -/
def clean (b : ℕ) (v : (S → G) → ℂ) : (S → Fin b → G) → ℂ :=
  Function.extend (embed b) v (fun _ ↦ 0)

/-- For `b ≥ 1` the extended wave function has the value `v y` at the padded configuration of `y`.
-/
theorem clean_embed (hb : 0 < b) (v : (S → G) → ℂ) (y : S → G) :
    clean b v (embed b y) = v y :=
  (embed_injective hb).extend_apply _ _ _

/-- The extended wave function vanishes outside the padded configurations. -/
theorem clean_support {v : (S → G) → ℂ} {x : S → Fin b → G}
    (h : clean b v x ≠ 0) : ∃ y, embed b y = x := by
  by_contra hn
  exact h (Function.extend_apply' _ _ _ hn)

end ManyBody.Routing

end
