/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Record
import LGTLean.Net.Routing.Pack
import Mathlib.Data.Finset.Sum

/-!
# Storing gauge data in a fixed register

Each record packs vertex labels, input controls and output symbols
without imposing any independence assumption on their values.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable (l : Layout V E I M) [Finite G]

/-- A concrete record of the symbols in `a`. -/
def encode (b : ℕ) (a : Bag V E M) (x : l.Input G) : Fin b → G :=
  pack b (Sum.elim (fun v x ↦ x.1.val v) (Sum.elim (fun m x ↦ x.2 m)
    (fun e x ↦ l.result x e))) (a.vertices.disjSum (a.controls.disjSum a.links)) x

theorem encode_eq {b : ℕ} (a : Bag V E M) (h : a.fits b) (x y : l.Input G) :
    l.encode b a x = l.encode b a y ↔ l.agrees a x y := by
  have ht : (a.vertices.disjSum (a.controls.disjSum a.links)).card ≤ b := by
    rw [card_disjSum, card_disjSum, ← add_assoc]
    exact h
  rw [encode, encode, pack_eq _ ht]
  simp only [Sum.forall, inl_mem_disjSum, inr_mem_disjSum, Sum.elim_inl, Sum.elim_inr, agrees]


omit [Finite G] in
private theorem agrees_refl (a : Bag V E M) (x : l.Input G) : l.agrees a x x :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

omit [Finite G] in
private theorem agrees_iff {a : Bag V E M} {x y : l.Input G} (h : l.agrees a x y)
    (z : l.Input G) : l.agrees a x z ↔ l.agrees a y z :=
  ⟨fun h' ↦ ⟨fun v hv ↦ (h.1 v hv).symm.trans (h'.1 v hv),
      fun m hm ↦ (h.2.1 m hm).symm.trans (h'.2.1 m hm),
      fun e he ↦ (h.2.2 e he).symm.trans (h'.2.2 e he)⟩,
   fun h' ↦ ⟨fun v hv ↦ (h.1 v hv).trans (h'.1 v hv),
      fun m hm ↦ (h.2.1 m hm).trans (h'.2.1 m hm),
      fun e he ↦ (h.2.2 e he).trans (h'.2.2 e he)⟩⟩

/-- Select a representative of the *requested* record before encoding
a sufficient list. This prevents leaking extra information when that
list distinguishes more inputs than the record. -/
private def representative (a : Bag V E M) (x : l.Input G) :=
  Classical.choose (show ∃ z, l.agrees a x z from ⟨_, l.agrees_refl _ x⟩)

omit [Finite G] in
private theorem agreed (a : Bag V E M) (x : l.Input G) :
    l.agrees a x (l.representative a x) :=
  Classical.choose_spec (show ∃ z, l.agrees a x z from ⟨_, l.agrees_refl _ x⟩)

omit [Finite G] in
private theorem representative_eq {a : Bag V E M} {x y : l.Input G} (h : l.agrees a x y) :
    l.representative a x = l.representative a y := by
  have hh : l.agrees a x = l.agrees a y := funext fun z ↦ propext (l.agrees_iff h z)
  unfold representative
  congr

open scoped Classical in
/-- A fixed codebook in the budget, independent of the logical input state. -/
def compact (b : ℕ) (a : Bag V E M) (x : l.Input G) : Fin b → G :=
  if h : l.Small b a then l.encode b h.choose (l.representative a x) else 1

theorem compact_eq {b : ℕ} (a : Bag V E M) (h : l.Small b a) (x y : l.Input G) :
    l.compact b a x = l.compact b a y ↔ l.agrees a x y := by
  rw [compact, compact, dite_eq_left h, dite_eq_left h, l.encode_eq _ h.choose_spec.1]
  constructor
  · intro he
    have ha := h.choose_spec.2 _ _ he
    exact (l.agrees_iff (l.agreed a x) y).2 ((l.agrees_iff ha y).2
      ((l.agrees_iff (l.agreed a y) y).1 (l.agrees_refl a y)))
  intro he
  rw [l.representative_eq he]
  exact l.agrees_refl ..

end LGT.GaugeSweep.Layout

end
