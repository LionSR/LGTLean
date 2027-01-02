/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Local
import LGTLean.Net.Routing.Clean

/-!
# A circuit of two-site unitary gates that computes the link values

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
knows the values `k v`, `c m` and `u e` of its entries. A reversible program
(`ManyBody.Routing.Path`) changes the records of one site at no cost, or of two sites at cost one,
such that the sites involved together determine the same data before and after; the costs in the
statements are upper bounds. At all times the record of each site is determined by at most `b` group
elements (`LGT.GaugeSweep.Layout.Small`). In this file there is one site for each link.

For a finite group `G` a program of cost `n` from the initial records to the records with `u e` at
the site of each link `e` is turned into a unitary circuit on registers of `b` group elements at
each link, with at most `n` two-site gates. For a function `f` of the control values let
`t.feed b f` be the product vector over the sites in which only the factor at the pivot of the home
block depends on `f`. The circuit maps `t.feed b f` to the vector with the amplitudes `v` on the
link configurations, all other memory being `1`, if and only if `v (u x) = f c` for all inputs
`x = (k, c)` and `v` vanishes on configurations that are not of the form `u x`
(`ManyBody.Routing.ImageWave`). One circuit serves for all `f`.

## Main definitions

* `LGT.GaugeSweep.Layout.Timing.feed` — the product input with the amplitudes `f`.

## Main results

* `LGT.GaugeSweep.Layout.Timing.compile_route` — the circuit of a given program.
* `LGT.GaugeSweep.Layout.Timing.compile` — a circuit with at most `l.cost` gates.
-/

open Finset ManyBody.Routing Matrix

noncomputable section

namespace LGT.GaugeSweep.Layout.Timing

variable {V E I M G : Type} [Group G]
variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq I]
  {t : l.Timing} {S : Finset E}

variable [Fintype M] [Fintype G] [Fintype I] [DecidableEq G]

/-- The input vector with the amplitudes `f` of the control values: a product over the sites of the
links in which only the factor at the pivot of the home block depends on `f`. -/
def feed (t : l.Timing) (b : ℕ) (f : (M → G) → ℂ) :=
  product (t.start b) (l.pivot l.home) Prod.snd f

omit [Fintype I] in
/-- Let the layout be valid, `t.Width b` and `b ≥ 1`. A program of cost `n` from the initial
records of the sweep to the value `u e` at the site of each link gives a unitary circuit `c` with
at most `n` two-site gates, on `b` group elements per site, such that for all `f` and `v`: `c` maps
the product vector `t.feed b f` to `v` with all other memory equal to `1` if and only if
`v (u x) = f c` for each input `x = (k, c)` and `v` vanishes off the image of `u`. -/
theorem compile_route {n : ℕ} (hl : l.Valid) (hw : t.Width b) (hb : 0 < b)
    (hp : l.Route G b n (t.running ∅) output) :
    ∃ c : QuantumCircuit.UnitaryCircuit (ManyBody.Routing.pairs E) (fun _ ↦ Fin b → G),
      c.gateCount ≤ n ∧ ∀ (f : (M → G) → ℂ) (v : (E → G) → ℂ),
        c.op *ᵥ t.feed b f = clean b v ↔ ImageWave l.result Prod.snd f v := by
  have hh : Moves n (t.start b) (embed b ∘ l.result (G := G)) := by
    refine hp.endpoints (l.compact b) (l.compact_eq)
      (fits hw hb ⟨empty_subset _, by simp⟩) ?_ (start_eq hw hb) ?_
    · intro i
      apply l.small
      simpa [output, Bag.fits] using (show 1 ≤ b from hb)
    intro i x y
    simp [embed, agrees, output, (pad_injective (G := G) hb).eq_iff]
  exact hh.encoder hb ⟨combine hw hb, fun h ↦ controls hl hw hb h⟩

variable (G) in
/-- **A circuit for the link values.** If the layout is valid, readable, connected and rooted, and
`l.Room b`, `t.Width b` and `b ≥ 1`, then there is a circuit as in `compile_route` with at most
`l.cost` two-site gates. -/
theorem compile (hl : l.Valid) (h : l.Room b) (hw : t.Width b) (hb : 0 < b)
    (hr : l.Readable) (hc : l.Connected) {level : I → ℕ} (ht : l.Rooted level) :
    ∃ c : QuantumCircuit.UnitaryCircuit (ManyBody.Routing.pairs E) (fun _ ↦ Fin b → G),
      c.gateCount ≤ l.cost ∧ ∀ (f : (M → G) → ℂ) (v : (E → G) → ℂ),
        c.op *ᵥ t.feed b f = clean b v ↔ ImageWave l.result Prod.snd f v :=
  compile_route hl hw hb (route G hl h hw hb hr hc ht)

end LGT.GaugeSweep.Layout.Timing

end
