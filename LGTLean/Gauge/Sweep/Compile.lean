/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Sweep.Local
import LGTLean.Net.Routing.Clean

/-!
# From block widths to an exact two-site unitary encoder

The input is a product over the physical links. Only one factor
receives the control wave function. Every unused output register
returns to the identity.
-/

open Finset ManyBody.Routing Matrix

noncomputable section

namespace LGT.GaugeSweep.Layout.Timing

variable {V E I M G : Type} [Group G]
variable {l : Layout V E I M} {i : I} {e : E} {u v : V} {b : ℕ}
variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [DecidableEq I]
  {t : l.Timing} {S : Finset E}

variable [Fintype M] [Fintype G] [Fintype I] [DecidableEq G]

/-- Product input to the unitary, with the logical state at the home site. -/
def feed (t : l.Timing) (b : ℕ) (f : (M → G) → ℂ) :=
  product (t.start b) (l.pivot l.home) Prod.snd f

omit [Fintype I] in
/-- Compile any route ending in the link basis. -/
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
/-- The actual unitary acts on `b` group symbols per site. -/
theorem compile (hl : l.Valid) (h : l.Room b) (hw : t.Width b) (hb : 0 < b)
    (hr : l.Readable) (hc : l.Connected) {level : I → ℕ} (ht : l.Rooted level) :
    ∃ c : QuantumCircuit.UnitaryCircuit (ManyBody.Routing.pairs E) (fun _ ↦ Fin b → G),
      c.gateCount ≤ l.cost ∧ ∀ (f : (M → G) → ℂ) (v : (E → G) → ℂ),
        c.op *ᵥ t.feed b f = clean b v ↔ ImageWave l.result Prod.snd f v :=
  compile_route hl hw hb (route G hl h hw hb hr hc ht)

end LGT.GaugeSweep.Layout.Timing

end
