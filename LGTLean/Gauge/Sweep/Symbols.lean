/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Record
import LGTLean.Net.Routing.Pack
import Mathlib.Data.Finset.Sum

/-!
# Storing a record in a register of `b` group elements

The setting is a layout `l : LGT.GaugeSweep.Layout V E I M`: a directed graph with vertices `V`,
links `E` and a root vertex, in which a link may carry a mark `m : M`; a division of the vertices
into blocks `i : I`; a finite set `l.core` of vertices, called boundary vertices here; and one
chosen link for every block, its pivot. For a group `G`, an input `x = (k, c)` consists of a gauge
transformation `k : V → G` with `k root = 1` and of a control value `c m : G` for every mark. The
value of the link `e` is

  `u e = k (src e) * c (mark e) * (k (dst e))⁻¹`   (`LGT.GaugeSweep.Layout.result`),

without the middle factor if `e` has no mark. A link with both ends at boundary vertices is a
boundary link, every other link an interior link. The home block is the block of the root.

A record (`LGT.GaugeSweep.Bag`) is a list of vertices, marks and links; a site with this record
knows the values `k v`, `c m` and `u e` of its entries. So far the record is only described by the
inputs that it distinguishes. For a finite group `G` this file gives actual contents of a register
`Fin b → G`. A record with at most `b` entries is encoded by the list of its values
(`LGT.GaugeSweep.Layout.encode`). A record `a` that is only determined by some other record `a'`
with at most `b` entries must be encoded such that nothing else in `a'` becomes visible. This is
done by replacing the input with a representative of its class under "same content of `a`" before
`a'` is encoded (`LGT.GaugeSweep.Layout.compact`).

## Main definitions

* `LGT.GaugeSweep.Layout.encode` — the contents of a register for a record with `b` entries.
* `LGT.GaugeSweep.Layout.compact` — the contents for a record determined by `b` group elements.

## Main results

* `LGT.GaugeSweep.Layout.encode_eq`, `LGT.GaugeSweep.Layout.compact_eq` — the register has the same
  contents for two inputs if and only if the record does not distinguish them.
-/

open Finset ManyBody.Routing

noncomputable section

namespace LGT.GaugeSweep.Layout

variable {V E I M G : Type} [Group G]

variable (l : Layout V E I M) [Finite G]

/-- The contents of a register of `b` group elements that stores the values in the record `a` for
the input `x`. It is meaningful only if `a` has at most `b` entries. -/
def encode (b : ℕ) (a : Bag V E M) (x : l.Input G) : Fin b → G :=
  pack b (Sum.elim (fun v x ↦ x.1.val v) (Sum.elim (fun m x ↦ x.2 m)
    (fun e x ↦ l.result x e))) (a.vertices.disjSum (a.controls.disjSum a.links)) x

/-- If `a` has at most `b` entries, then the register has the same contents for the inputs `x` and
`y` if and only if all values in the record `a` agree. -/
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

/-- A chosen input with the same content of the record `a` as `x`. Encoding the representative
instead of `x` keeps a longer list of values from revealing more than `a` does. -/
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
/-- The contents of a register of `b` group elements for a record `a` that is determined by `b`
group elements; the constant `1` if `a` is not. -/
def compact (b : ℕ) (a : Bag V E M) (x : l.Input G) : Fin b → G :=
  if h : l.Small b a then l.encode b h.choose (l.representative a x) else 1

/-- If `a` is determined by `b` group elements, then the register `l.compact b a` has the same
contents for the inputs `x` and `y` if and only if all values in the record `a` agree. -/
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
