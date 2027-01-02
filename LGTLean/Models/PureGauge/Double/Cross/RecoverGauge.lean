/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Cross.Field
import LGTLean.Net.Routing.ChainRegion

/-!
# Reading the gauges along the two axes of a cross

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

On a longitudinal link `line r b (j + 1)` the configuration `field r u i` has the value
`u (axis r b (j + 1)) * (u (axis r b j))⁻¹`. The first step of the computation replaces these
differences by the gauges `u (axis r b (j + 1))` themselves, for `j < L - 1`, starting from
`u r = 1`. Its inverse takes differences along two chains, so the circuit for differences along
chains can be used in reverse. The links at `r` are the initial positions of the chains and are not
changed.

`Localized Γ S d n F` means that a unitary circuit of depth at most `d` and gate count at most `n`,
acting only on the registers in `S`, realizes the map `F` of configurations on the basis vectors.
Pairs of links of the cross at distance at most `t` are allowed as gates (`allowed`). With
`2 ^ k ≤ t` the step has depth at most `Chain.depth (L - 1) k = (L - 1) / 2 ^ k + 2 k` and at most
`2 (2 (L - 1) - (L - 1) / 2 ^ k)` gates, with quotients of natural numbers.

## Main definitions

* `LGT.QuantumDouble.Cross.allowed`: the pairs of links on which gates may act.

## Main results

* `LGT.QuantumDouble.Cross.recover`: the circuit from `field` to `lifted`.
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

/-- The links `e` and `f` belong to the cross at `r` and have distance at most `t`. -/
def allowed (r : 𝒱) (t : ℕ) (e f : ℰ) : Prop :=
  e ∈ region r ∧ f ∈ region r ∧ near t e f

/-- For `2 ^ k ≤ t` the longitudinal links are two chains in which positions differing by at most
`2 ^ k` are allowed pairs. -/
theorem line_allowed (r : 𝒱) (ht : 2 ^ k ≤ t) :
    Chain.Fits (line r) (L - 1) k (allowed r t) where
  inj := (line_fit r ht).inj
  near b _ _ hl hu hk :=
    ⟨line_mem .., line_mem .., (line_fit r ht).near b _ _ hl hu hk⟩

/-- For `2 ^ k ≤ t` the transverse links are two chains in which positions differing by at most
`2 ^ k` are allowed pairs. -/
theorem bar_allowed (r : 𝒱) (ht : 2 ^ k ≤ t) :
    Chain.Fits (bar r) (L - 1) k (allowed r t) where
  inj := (bar_fit r ht).inj
  near b _ _ hl hu hk :=
    ⟨bar_mem .., bar_mem .., (bar_fit r ht).near b _ _ hl hu hk⟩

variable [Fintype G] [DecidableEq G]

variable (G) in
/-- For `2 ^ k ≤ t`, a circuit on the cross of depth at most `Chain.depth (L - 1) k` with at most
`2 * Chain.work (L - 1) k` gates maps `field r u i` to `lifted r u i` for all `i` and all `u` with
`u r = 1`. -/
theorem recover (hΓ : HasBlocks Γ (Pair (allowed r t))) (ht : 2 ^ k ≤ t) :
    ∃ F : 𝕐 → 𝕐, Localized Γ (region r) (Chain.depth (L - 1) k)
      (2 * Chain.work (L - 1) k) F ∧
      ∀ (u : 𝒱 → G), u r = 1 → ∀ i, F (field r u i) = lifted r u i := by
  obtain ⟨H, hc, he⟩ := (line_allowed r ht).localized hΓ (wrapDiff G) (fun _ _ ↦ 1)
    (fun _ _ _ ↦ line_mem ..)
  rw [Fintype.card_bool] at hc
  obtain ⟨F, hd, hf⟩ := hc.inverse
  refine ⟨F, hd, fun u hu i ↦ ?_⟩
  suffices h : H (lifted r u i) = field r u i by rw [← h, hf _]
  funext e
  by_cases hl : e ∈ region r ∧ ¬marked r e
  · obtain ⟨b, j, hj, rfl⟩ := line_cover hl.1 hl.2
    rw [he.set _ b j (mem_range.2 hj), Chain.Difference.edge, lifted_line hu i b hj.le]
    change lifted r u i _ * _ = _
    rw [lifted, ite_eq_left hl, field, gaugeAct, seed, ite_eq_right hl.2,
      mul_one, line_dst]
  rw [he.keep, lifted, ite_eq_right hl]
  intro b j hj h
  exact hl (h.symm ▸ And.intro (line_mem ..) (line_unmarked _ _ (mem_range.1 hj)))

end LGT.QuantumDouble.Cross

end
