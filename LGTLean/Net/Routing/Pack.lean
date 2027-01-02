/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# A physical register for a bounded list of symbols

Arbitrary injective packing is sufficient. There is no assumption
that the signals are independent or uniformly distributed.

This finite-register construction belongs with the unitary circuit model in QICLean.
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

/-- Encode a finite set of signals in `b` symbols, using the default
value only outside the promised capacity bound. -/
def pack (b : ℕ) (v : T → Ω → G) (s : Finset T) (x : Ω) : Fin b → G :=
  if h : s.card ≤ b then Classical.choice (pack_exists s b h) (fun i ↦ v i.val x)
  else fun _ ↦ Classical.choice inferInstance

theorem pack_eq {s : Finset T} {b : ℕ} (v : T → Ω → G) (h : s.card ≤ b) (x y : Ω) :
    pack b v s x = pack b v s y ↔ ∀ i ∈ s, v i x = v i y := by
  let e : (s → G) ↪ (Fin b → G) := Classical.choice (pack_exists s b h)
  rw [pack, pack, dite_eq_left h, dite_eq_left h, e.injective.eq_iff]
  exact ⟨fun he i hi ↦ congrFun he ⟨i, hi⟩, fun he ↦ funext fun i ↦ he _ i.property⟩

end ManyBody.Routing

end
