/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.SweepRank
import LGTLean.Net.Wiring.Contraction
import LGTLean.Net.Wiring.BooleanCuts

/-!
# The number of wires across a cut of a circuit that prepares a ground state

The links of the `L × L` torus `LGT.squareTorus L` are the horizontal ones `((x, y), false)` from
`(x, y)` to `(x + 1, y)` and the vertical ones `((x, y), true)` from `(x, y)` to `(x, y + 1)`,
`x, y : ZMod L`. The ground space of the quantum double of a finite group `G`
(`LGT.GroupElement.doubleCode`) consists of the functions of the configurations `links → G` that are
gauge invariant and vanish unless the product around every plaquette is `1`. At each vertex `v`
there are three positions `s : LGT.SquareTorus.Bend` of a corner, a pair `s.links v` of a horizontal
and a vertical link that meet at `v`, of which at most one ends there. Both are sides of the
plaquette at `s.base v`. A wiring diagram `d` (`QuantumCircuit.Wiring.Diagram`) is the graph of one
branch of a circuit: the nodes are gates and terminals, the edges are wires, and `d.output` assigns
a node to each link. For a labeling `p` of the nodes, `splits d.ends p` is the number of wires with
different labels at their ends.

Let `L ≥ 10`, and let `u` be a unit vector whose Schmidt rank across every cut of the links that is
induced by a labeling `p` of the nodes with two labels is at most `(|G| ^ b) ^ splits d.ends p`.
This holds if `u` is the output of the branch and all wires have dimension at most `|G| ^ b`. If `u`
has overlap `|⟨u, v⟩|² > |G| ^ (-(k + 1))` with a normalized ground state `v`, then for every
position `s` and every such `p`

    4 * splits s.links (p ∘ d.output) ≤ 5 * (k + b * splits d.ends p).

On the left is the number of vertices at which the two links of the corner in the position `s` have
different labels. The factor `5 / 4` comes from the omission of one row and one column in
`LGT.QuantumDouble.sweep_rank`, which costs a factor of at most `(L / (L - 1)) ^ 2 ≤ 5 / 4`.

The displayed inequality for all `s` and `p` is called `BoundaryCost d b k`.

## Main results

* `LGT.QuantumDouble.boundary_cost`: the inequality follows from the overlap.
* `LGT.QuantumDouble.BoundaryCost.parts`: the same for any finite set of labels, with `2 k` in place
  of `k`.
-/

open Finset Matrix ManyBody LGT.GroupElement LGT.SquareTorus
open QuantumCircuit QuantumCircuit.Cut QuantumCircuit.Wiring
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble

variable {L : ℕ} [NeZero L] {G : Type} [Group G] [Fintype G] [DecidableEq G]
  {D : Finset ((ZMod L × ZMod L) × Bool)}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)
local notation "𝓚" => EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)

variable {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}
  {K : Finset ((ZMod L × ZMod L) × Bool) → (((ZMod L × ZMod L) × Bool) → Type) →
    (((ZMod L × ZMod L) × Bool) → Type) → Type 1}
  [QuantumCircuit.GateFamily K] {X : ((ZMod L × ZMod L) × Bool) → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {u v : EuclideanSpace ℂ (((ZMod L × ZMod L) × Bool) → G)}
  {m w : ℕ}

variable {b k : ℕ} {d : Diagram ((ZMod L × ZMod L) × Bool)}

private theorem rank_exponent {F q : ℝ} (hq : 1 ≤ q) (hf : (q ^ (k + 1))⁻¹ < F)
    (h : q ^ m * F ≤ q ^ b) : m ≤ k + b := by
  by_contra! hn
  have hpos : 0 < q := zero_lt_one.trans_le hq
  have hle := pow_le_pow_right₀ hq (show b + (k + 1) ≤ m by omega)
  rw [pow_add] at hle
  have hF : 0 < F := lt_trans (by positivity) hf
  rw [inv_lt_iff_one_lt_mul₀ (by positivity)] at hf
  have ht := (mul_lt_mul_of_pos_left hf (pow_pos hpos b))
  rw [mul_one, mul_comm F, ← mul_assoc] at ht
  exact ht.not_ge ((mul_le_mul_of_nonneg_right hle hF.le).trans h)

/-- For each of the three positions `s` of a corner and each labeling `p` of the nodes of the
diagram with two labels, the number `n` of vertices at which the two links in the position
`s` have different labels satisfies `4 n ≤ 5 (k + b m)`, where `m` is the number of wires
whose ends have different labels. -/
def BoundaryCost (d : Diagram ℰ) (b k : ℕ) : Prop :=
  ∀ (s : Bend) (p : d.Node → Bool),
    4 * splits s.links (p ∘ d.output) ≤ 5 * (k + b * splits d.ends p)

/-- Let `L ≥ 10`, and let `u` be a unit vector whose Schmidt rank across the cut given by a
two-valued labeling `p` of the nodes is at most `(|G| ^ b) ^ m`, with `m` the number of
wires whose ends have different labels. If `|⟨u, v⟩|² > |G| ^ (-(k + 1))` for a normalized
ground state `v`, then `BoundaryCost d b k` holds. -/
theorem boundary_cost (hL : 10 ≤ L)
    (h : ∀ p : d.Node → Bool, cutRank (side (p ∘ d.output)) u.ofLp ≤
      (Fintype.card G ^ b) ^ splits d.ends p)
    (hu : ‖u‖ = 1) (hv : v ∈ 𝓦) (hn : ‖v‖ = 1)
    (hf : ((Fintype.card G : ℝ) ^ (k + 1))⁻¹ < ‖⟪u, v⟫_ℂ‖ ^ 2) :
    BoundaryCost d b k := by
  intro s p
  let f := p ∘ d.output
  let S := univ.filter fun w ↦ f (s.links w).1 ≠ f (s.links w).2
  have hc (w) (hw : w ∈ S) : ¬ ((s.links w).1 ∈ side f ↔ (s.links w).2 ∈ side f) := by
    have he := (mem_filter.1 hw).2
    simp only [side, mem_filter, mem_univ, true_and]
    exact fun h ↦ he (Bool.eq_iff_iff.2 h)
  have hq : (1 : ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have ht : (L - 1) ^ 2 * S.card ≤ L ^ 2 * (k + b * splits d.ends p) := by
    refine omit_lines S (fun x y ↦ rank_exponent hq hf ?_)
    refine (sweep_rank (by omega) hc x y hv hn hu).trans ?_
    rw [pow_mul]
    exact_mod_cast h p
  have hl : 4 * L ^ 2 ≤ 5 * (L - 1) ^ 2 := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hL
    rw [hr, show 10 + r - 1 = 9 + r by omega]
    nlinarith
  rw [splits_eq]
  have hp : 0 < L - 1 := by omega
  refine Nat.le_of_mul_le_mul_left ?_ (pow_pos hp 2)
  rw [mul_left_comm _ 4, mul_left_comm _ 5, ← mul_assoc 5]
  exact (Nat.mul_le_mul_left 4 ht).trans (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hl)

/-- Under `BoundaryCost d b k`, for a labeling of the nodes by any finite set, the number `n` of
split corners in the position `s` and the number `m` of wires with different labels at their
ends satisfy `4 n ≤ 5 (2 k + b m)`. -/
theorem BoundaryCost.parts (h : BoundaryCost d b k) (s : Bend)
    {A : Type*} [Finite A] [DecidableEq A] (g : d.Node → A) :
    4 * splits s.links (g ∘ d.output) ≤ 5 * (2 * k + b * splits d.ends g) := by
  let a := fun v : 𝒱 ↦ (d.output (s.links v).1, d.output (s.links v).2)
  have hh (p : d.Node → Bool) : 4 * splits a p ≤ 5 * k + (5 * b) * splits d.ends p := by
    rw [mul_assoc, ← mul_add]
    exact h s p
  rw [mul_add, mul_left_comm 5 2, ← mul_assoc 5 b]
  exact split_bound a d.ends hh g

end LGT.QuantumDouble

end
