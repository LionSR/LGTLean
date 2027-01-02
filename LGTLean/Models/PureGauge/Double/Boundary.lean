/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.SweepRank
import LGTLean.Net.Wiring.Contraction
import LGTLean.Net.Wiring.BooleanCuts

/-!
# Fidelity implies a cut inequality for every labeling of the gates

The orientation loss is bounded by `5/4` for `L ≥ 10`. Only the additive
term depends on the fidelity, even after passing to arbitrary labels.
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

/-- A tradeoff between the number of cut corners and the wires crossing
a labeling, with a shared budget for the whole lattice. -/
def BoundaryCost (d : Diagram ℰ) (b k : ℕ) : Prop :=
  ∀ (s : Bend) (p : d.Node → Bool),
    4 * splits s.links (p ∘ d.output) ≤ 5 * (k + b * splits d.ends p)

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
