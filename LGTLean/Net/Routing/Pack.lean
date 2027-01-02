/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# Storing a bounded number of symbols in one register

Let `G` be a nonempty finite alphabet and let `v i : Ω → G`, `i ∈ T`, be functions of an input in
`Ω`. For a finite set `s` of indices with at most `b` elements, the function
`pack b v s : Ω → (Fin b → G)` stores the values `v i x`, `i ∈ s`, in a word of length `b`. It
uses an arbitrary injection of `G ^ s` into `G ^ b`, so that two inputs have the same word exactly
when they agree on all `v i` with `i ∈ s`. If `s` has more than `b` elements, the function is
constant.

## Main definitions

* `ManyBody.Routing.pack`: the encoding.

## Main results

* `ManyBody.Routing.pack_eq`: the encoding is faithful if `s` has at most `b` elements.
-/

open Finset

noncomputable section

namespace ManyBody.Routing

variable {T Ω G : Type*} [Finite G] [Nonempty G]

private theorem pack_exists (s : Finset T) (b : ℕ) (h : s.card ≤ b) :
    Nonempty ((s → G) ↪ (Fin b → G)) := by
  classical
  let := Fintype.ofFinite G
  refine Function.Embedding.nonempty_of_card_le ?_
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  exact Nat.pow_le_pow_right Fintype.card_pos h

/-- The values `v i x`, for `i` in the finite set `s`, encoded in a word of length `b` by a fixed
injection. If `s` has more than `b` elements the value is a constant word. -/
def pack (b : ℕ) (v : T → Ω → G) (s : Finset T) (x : Ω) : Fin b → G :=
  if h : s.card ≤ b then Classical.choice (pack_exists s b h) (fun i ↦ v i.val x)
  else fun _ ↦ Classical.choice inferInstance

/-- If `s` has at most `b` elements, two inputs have the same word exactly when they agree on
`v i` for every `i ∈ s`. -/
theorem pack_eq {s : Finset T} {b : ℕ} (v : T → Ω → G) (h : s.card ≤ b) (x y : Ω) :
    pack b v s x = pack b v s y ↔ ∀ i ∈ s, v i x = v i y := by
  let e : (s → G) ↪ (Fin b → G) := Classical.choice (pack_exists s b h)
  rw [pack, pack, dite_eq_left h, dite_eq_left h, e.injective.eq_iff]
  exact ⟨fun he i hi ↦ congrFun he ⟨i, hi⟩, fun he ↦ funext fun i ↦ he _ i.property⟩

end ManyBody.Routing

end
