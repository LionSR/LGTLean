/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Flux tubes: the electric energy of an integer flux between two charges

An integer flux `l : E → ℤ` on the links of a lattice whose divergence is `δ_x - δ_y` carries one
unit of flux from the vertex `x` to the vertex `y`: it is the electric field allowed by the Gauss
law between a static charge at `x` and its opposite at `y`. In the strong-coupling limit its
energy is proportional to `Σ_e l_e²`.

This file proves the two facts behind the strong-coupling flux tube:

* the flow of a path that follows no link twice has `Σ_e flow_e² = length`, so the flux tube
  along it has energy proportional to its length;
* for every integer flux of divergence `δ_x - δ_y` and every potential `φ` that changes by at most
  one along every link, `φ(y) - φ(x) ≤ Σ_e |l_e| ≤ Σ_e l_e²`.

Hence a flux tube along a path of length `φ(y) - φ(x)` minimizes the electric energy among all
fluxes allowed by the Gauss law; for two charges at distance `R` on a straight line of the square
lattice, with `φ` the coordinate along the line, it is the straight tube of energy `∝ R`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1131–1157: "The minimal energy is
obtained for the direct line", and `E₀ = g²/2 · C₂ · R`. The source asserts the minimality; the
argument by a potential is ours.

## Main results

* `LGT.Lattice.Path.sum_flow_sq_eq_length` — `Σ_e flow_e² = length` for a path with distinct
  links.
* `LGT.Lattice.sub_le_sum_abs_of_div` — `φ(y) - φ(x) ≤ Σ_e |l_e|`.
* `LGT.Lattice.Path.sum_flow_sq_le` — the flux tube minimizes `Σ_e l_e²`.
-/

namespace LGT

namespace Lattice

variable {V E : Type*} {Λ : Lattice V E} [DecidableEq E]

namespace Path

theorem flow_eq_zero_of_notMem_links : ∀ {x y : V} (p : Λ.Path x y) {e : E},
    e ∉ p.links → p.flow e = 0
  | _, _, .nil _, _, _ => rfl
  | _, _, .forward e' p, e, he => by
    simp only [links, Finset.mem_insert, not_or] at he
    simp [flow, he.1, flow_eq_zero_of_notMem_links p he.2]
  | _, _, .backward e' p, e, he => by
    simp only [links, Finset.mem_insert, not_or] at he
    simp [flow, he.1, flow_eq_zero_of_notMem_links p he.2]

theorem links_append : ∀ {x y z : V} (p : Λ.Path x y) (q : Λ.Path y z),
    (p.append q).links = p.links ∪ q.links
  | _, _, _, .nil _, q => by simp [append, links]
  | _, _, _, .forward e p, q => by
    simp [append, links, links_append p q, Finset.insert_union]
  | _, _, _, .backward e p, q => by
    simp [append, links, links_append p q, Finset.insert_union]

theorem card_links_le_length : ∀ {x y : V} (p : Λ.Path x y), p.links.card ≤ p.length
  | _, _, .nil _ => by simp [links, length]
  | _, _, .forward e p => by
    simp only [links, length]
    exact (Finset.card_insert_le _ _).trans (by have := card_links_le_length p; omega)
  | _, _, .backward e p => by
    simp only [links, length]
    exact (Finset.card_insert_le _ _).trans (by have := card_links_le_length p; omega)

theorem notMem_links_of_card {x y : V} (p : Λ.Path x y) (e : E)
    (h : (insert e p.links).card = p.length + 1) : e ∉ p.links ∧ p.links.card = p.length := by
  have hle := card_links_le_length p
  by_cases he : e ∈ p.links
  · rw [Finset.insert_eq_of_mem he] at h
    omega
  · rw [Finset.card_insert_of_notMem he] at h
    exact ⟨he, by omega⟩

variable [Fintype E]

/-- The flow of a path has `Σ_e |flow_e| ≤ length`. -/
theorem sum_abs_flow_le_length : ∀ {x y : V} (p : Λ.Path x y), ∑ e, |p.flow e| ≤ p.length
  | _, _, .nil _ => by simp [flow, length]
  | _, _, .forward e p => by
    have h : ∑ e', |(Pi.single e 1 : E → ℤ) e'| = 1 := by
      rw [Finset.sum_eq_single e (fun e' _ he' ↦ by simp [Pi.single_eq_of_ne he']) (by simp)]
      simp
    refine (Finset.sum_le_sum fun e' _ ↦ abs_add_le _ _).trans ?_
    rw [Finset.sum_add_distrib, h, length, Nat.cast_succ, add_comm]
    exact add_le_add_left (sum_abs_flow_le_length p) 1
  | _, _, .backward e p => by
    have h : ∑ e', |(-Pi.single e 1 : E → ℤ) e'| = 1 := by
      rw [Finset.sum_eq_single e (fun e' _ he' ↦ by simp [Pi.single_eq_of_ne he']) (by simp)]
      simp
    refine (Finset.sum_le_sum fun e' _ ↦ abs_add_le _ _).trans ?_
    rw [Finset.sum_add_distrib, h, length, Nat.cast_succ, add_comm]
    exact add_le_add_left (sum_abs_flow_le_length p) 1

/-- **A path that follows no link twice has `Σ_e flow_e² = length`.** -/
theorem sum_flow_sq_eq_length : ∀ {x y : V} (p : Λ.Path x y),
    p.links.card = p.length → ∑ e, p.flow e ^ 2 = p.length
  | _, _, .nil _, _ => by simp [flow, length]
  | _, _, .forward e p, h => by
    obtain ⟨he, hp⟩ := notMem_links_of_card p e h
    have h0 := flow_eq_zero_of_notMem_links p he
    have ih := sum_flow_sq_eq_length p hp
    simp only [flow, length, Pi.add_apply, add_sq, Finset.sum_add_distrib, Nat.cast_add, ih,
      Nat.cast_one]
    simp [Pi.single_apply, h0, Finset.sum_ite_eq', add_comm]
  | _, _, .backward e p, h => by
    obtain ⟨he, hp⟩ := notMem_links_of_card p e h
    have h0 := flow_eq_zero_of_notMem_links p he
    have ih := sum_flow_sq_eq_length p hp
    simp only [flow, length, Pi.add_apply, add_sq, Finset.sum_add_distrib, Nat.cast_add, ih,
      Nat.cast_one]
    simp [Pi.single_apply, h0, Finset.sum_ite_eq', add_comm]

end Path

omit [DecidableEq E] in
theorem sum_abs_le_sum_sq [Fintype E] (l : E → ℤ) : ∑ e, |l e| ≤ ∑ e, l e ^ 2 :=
  Finset.sum_le_sum fun e _ ↦ by
    rw [← sq_abs]
    exact Int.le_self_sq _

variable [DecidableEq V] [Fintype E]

omit [DecidableEq E] in
/-- The divergence of a flux, `Σ_{out} l_e - Σ_{in} l_e`, paired with a potential is the flux
paired with the gradient of the potential. -/
theorem sum_potential_mul_div [Fintype V] (l : E → ℤ) (φ : V → ℤ) :
    ∑ v, φ v * ((∑ e, if Λ.src e = v then l e else 0) - ∑ e, if Λ.dst e = v then l e else 0) =
      ∑ e, l e * (φ (Λ.src e) - φ (Λ.dst e)) := by
  simp only [mul_sub, Finset.mul_sum, mul_ite, mul_zero, Finset.sum_sub_distrib]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun v e ↦ if Λ.dst e = v then φ v * l e else 0)]
  simp [Finset.sum_ite_eq, mul_comm]

omit [DecidableEq E] in
/-- **The flux between two charges is at least the change of any potential of slope at most
one**: if `l` has divergence `δ_x - δ_y` and `|φ(src e) - φ(dst e)| ≤ 1` on every link, then
`φ(y) - φ(x) ≤ Σ_e |l_e|`. -/
theorem sub_le_sum_abs_of_div [Finite V] (l : E → ℤ) {x y : V}
    (hdiv : ∀ v, (∑ e, if Λ.src e = v then l e else 0) - (∑ e, if Λ.dst e = v then l e else 0) =
      (if x = v then 1 else 0) - if y = v then 1 else 0)
    (φ : V → ℤ) (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1) :
    φ y - φ x ≤ ∑ e, |l e| := by
  have := Fintype.ofFinite V
  have key : ∑ e, l e * (φ (Λ.src e) - φ (Λ.dst e)) = φ x - φ y := by
    rw [← sum_potential_mul_div]
    simp_rw [hdiv]
    simp [mul_sub, Finset.sum_sub_distrib, mul_ite]
  have hneg : φ y - φ x = ∑ e, l e * (φ (Λ.dst e) - φ (Λ.src e)) := by
    have : ∑ e, l e * (φ (Λ.dst e) - φ (Λ.src e)) = -∑ e, l e * (φ (Λ.src e) - φ (Λ.dst e)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this, key]
    ring
  rw [hneg]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  have h1 : |φ (Λ.dst e) - φ (Λ.src e)| ≤ 1 := by
    rw [abs_sub_comm]
    exact hφ e
  calc l e * (φ (Λ.dst e) - φ (Λ.src e)) ≤ |l e * (φ (Λ.dst e) - φ (Λ.src e))| := le_abs_self _
    _ = |l e| * |φ (Λ.dst e) - φ (Λ.src e)| := abs_mul _ _
    _ ≤ |l e| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |l e| := mul_one _

/-- **The flux tube minimizes the electric energy.** Let `p` be a path from `x` to `y` that
follows no link twice, and `φ` a potential of slope at most one with `φ(y) - φ(x) = length p`.
Then every integer flux of divergence `δ_x - δ_y` has `Σ_e l_e² ≥ Σ_e flow_e² = length p`.
Source: arXiv:1503.02312v2, lines 1131–1137. -/
theorem Path.sum_flow_sq_le [Finite V] {x y : V} (p : Λ.Path x y) (hp : p.links.card = p.length)
    (φ : V → ℤ) (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1) (hφp : φ y - φ x = p.length)
    (l : E → ℤ)
    (hdiv : ∀ v, (∑ e, if Λ.src e = v then l e else 0) - (∑ e, if Λ.dst e = v then l e else 0) =
      (if x = v then 1 else 0) - if y = v then 1 else 0) :
    ∑ e, p.flow e ^ 2 ≤ ∑ e, l e ^ 2 := by
  rw [p.sum_flow_sq_eq_length hp, ← hφp]
  exact (sub_le_sum_abs_of_div l hdiv φ hφ).trans (sum_abs_le_sum_sq l)

end Lattice

end LGT
