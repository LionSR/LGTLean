/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Slots
import LGTLean.Models.PureGauge.SeamCoordinates

/-!
# Stages of the computation that reads the windings on a cross

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. Fix a vertex `r`. The cross `region r` consists of the `4 L - 2` links that start
in the column or in the row of `r`. At the vertex `axis r b j`, which is `j` steps below `r` for
`b = true` and `j` steps to the left of `r` for `b = false`, start the longitudinal link
`line r b j` in the direction of the axis and the transverse link `bar r b j`. The transverse links
are called marked; both links at `r` are among them (`LGTLean.Models.PureGauge.Double.Cross.Axes`).
Let `u` be a gauge transformation with `u r = 1` and `i : Bool → G`. The configuration `field r u i`
is the gauge transform by `u` of the one with the value `i b` on the marked links of the direction
`b` and `1` on all others. The elements `i false` and `i true` are called the windings.

A reversible computation on the links of the cross takes `field r u i` through the following
configurations, in which all values outside the cross remain unchanged.

* `lifted`: the longitudinal links that do not start at `r` carry the gauge `u` at their source.
* `reduced`: the marked links `e` carry `i b * (u (dst e))⁻¹`, where `b` is the direction of `e`.
* `shortened`: on the marked links that do not start at `r`, the difference with the neighboring
  marked link removes the winding, and leaves a value that depends on `u` only.
* `visible`: the two links at `r` carry the windings `i false` and `i true`, and all other values
  depend on `u` only.

This file defines these configurations and the function `residue` of `u` for the values off `r`. The
steps between them are in the files `RecoverGauge`, `Cancel`, `Shorten` and `Corner` of this
directory. Every flat configuration is a `field r u i` (`LGT.QuantumDouble.Cross.flat_field`), but
flatness and the commutation of `i false` and `i true` are not assumed here.

## Main definitions

* `LGT.QuantumDouble.Cross.seed`, `LGT.QuantumDouble.Cross.field`, `LGT.QuantumDouble.Cross.lifted`,
  `LGT.QuantumDouble.Cross.reduced`, `LGT.QuantumDouble.Cross.shortened`,
  `LGT.QuantumDouble.Cross.residue`, `LGT.QuantumDouble.Cross.visible`.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic

noncomputable section

namespace LGT.QuantumDouble.Cross

variable {L t k : ℕ} [NeZero L] {G : Type} [Group G] {r : ZMod L × ZMod L}
  {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝕐" => (ℰ → G)

open scoped Classical in
/-- The configuration with the value `i b` on the marked links of the direction `b` and `1` on
all other links. -/
def seed (r : 𝒱) (i : Bool → G) (e : ℰ) : G := if marked r e then i e.2 else 1

/-- The gauge transform by `u` of the configuration with the windings `i` on the marked links. -/
def field (r : 𝒱) (u : 𝒱 → G) (i : Bool → G) : 𝕐 :=
  gaugeAct (Λ := squareTorus L) u (seed r i)

open scoped Classical in
/-- The first stage: `field r u i`, with the values on the unmarked links of the cross replaced
by the gauge `u` at the source of the link. -/
def lifted (r : 𝒱) (u : 𝒱 → G) (i : Bool → G) (e : ℰ) : G :=
  if e ∈ region r ∧ ¬marked r e then u e.1 else field r u i e

open scoped Classical in
/-- The second stage: as `lifted`, with the gauge at the source removed from the value on each
marked link. -/
def reduced (r : 𝒱) (u : 𝒱 → G) (i : Bool → G) (e : ℰ) : G :=
  if marked r e then i e.2 * (u ((squareTorus L).dst e))⁻¹ else lifted r u i e

open scoped Classical in
/-- The values of `visible` off the vertex `r`, which do not depend on the windings. On a marked
link it is a difference of the gauges at the targets of two neighboring marked links. -/
def residue (r : 𝒱) (u : 𝒱 → G) (e : ℰ) : G :=
  if marked r e then u ((squareTorus L).dst (Seam.step e)) * (u ((squareTorus L).dst e))⁻¹
  else lifted r u 1 e

/-- The third stage: as `reduced`, with the winding removed from the marked links that do not
start at `r`. -/
def shortened (r : 𝒱) (u : 𝒱 → G) (i : Bool → G) (e : ℰ) : G :=
  if e.1 = r then i e.2 * (u ((squareTorus L).dst e))⁻¹ else residue r u e

/-- The final stage: the windings `i` on the two links that start at `r`, and values that depend
only on `u` on all other links. -/
def visible (r : 𝒱) (u : 𝒱 → G) (i : Bool → G) (e : ℰ) : G :=
  if e.1 = r then i e.2 else residue r u e

variable {u : ZMod L × ZMod L → G} {i : Bool → G}

/-- If `u r = 1`, then in the configuration `lifted` the register at the position `j` of a
longitudinal chain gives the gauge at `axis r b j`, where the value at the position `0` is
read as `1`. -/
theorem lifted_line (hu : u r = 1) (i : Bool → G) (b : Bool) {j : ℕ} (hj : j ≤ L - 1) :
    Chain.operand (fun _ _ ↦ 1) b j (lifted r u i (line r b j)) = u (axis r b j) := by
  cases j with
  | zero => simp [Chain.operand, hu]
  | succ j =>
    rw [Chain.operand, ite_eq_right (Nat.succ_ne_zero _), lifted,
      ite_eq_left ⟨line_mem .., line_unmarked r b hj⟩]
    rfl

/-- On unmarked links `lifted r u i` does not depend on the windings `i`. -/
theorem lifted_unmarked {e : ℰ} (h : ¬marked r e) :
    lifted r u i e = lifted r u 1 e := by
  simp only [lifted, field, gaugeAct, seed, h, ↓reduceIte]

/-- Every unmarked link of the cross is a longitudinal link at one of the positions
`1, …, L - 1`. -/
theorem line_cover {e : ℰ} (h : e ∈ region r) (hm : ¬marked r e) :
    ∃ b j, j < L - 1 ∧ e = line r b (j + 1) := by
  let f := (e.1, !e.2)
  have hf : marked r f := by
    rw [mem_region] at h
    unfold f
    simp only [marked] at hm ⊢
    cases hd : e.2 <;> simp_all
  have hne : f.1 ≠ r := by
    intro he
    apply hm
    change e.1 = r at he
    simp [marked, he]
  obtain ⟨b, j, hj, he⟩ := bar_other hf hne
  have hh := congrArg (fun z : ℰ ↦ (z.1, !z.2)) he
  exact ⟨b, j, hj, by simpa [f, line, bar] using hh⟩

omit [NeZero L] in
/-- The neighbor in the direction of `Seam.step` of the transverse link at the position `j + 1`
is the one at the position `j`. -/
theorem bar_step (r : 𝒱) (b : Bool) (j : ℕ) :
    Seam.step (bar r b (j + 1)) = bar r b j := by
  cases b <;> simp [bar, Seam.step, axis] <;> abel

end LGT.QuantumDouble.Cross

end
