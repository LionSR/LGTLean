/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Mixtures

/-!
# Depth lower bounds for nonadaptive quantum channels

Let `V` be a finite set of sites with output configurations `Config X`, and let `Γ` be a circuit
geometry, the family of cells on which gates act. A protocol of depth at most `d` is a circuit of
trace preserving local maps in which no gate depends on an earlier outcome, so there is neither
feedforward of measurement results nor conditioning on a successful outcome. `Achieves Γ X Y f d`
says that for some finite input labels some protocol of depth at most `d`, applied to a normalized
finite mixture of product states, gives a state of weight at least `f` in the subspace `Y`.

Let `Y ≤ W` with `dim W ≥ 2`, and let `A j`, for `j` in a nonempty finite type `I`, be sets of
sites. Assume

* `Coverage Γ A d m`: there are at least `m` sets `A j`, and in every circuit of depth at most `d`
  the forward light cone of each site is disjoint from at least `m` of them;
* `Private X W (A j) (δ j)` with `δ j ≥ 0`: observables of norm at most one acting outside `A j`,
  and arbitrarily on an environment, distinguish joint vectors with components in `W` and equal
  reduced states on the environment with advantage at most `δ j`.

Then `Achieves Γ X Y f d` implies

    m ≤ |I| (1 - f) + ∑ j, δ j.

The coverage hypothesis is derived from a bound on the number of sites in a cell, or on the
diameter of a cell.

## Main definitions

* `ManyBody.Visibility.Dilation.Achieves`: the weight `f` in `Y` is reached by a protocol of depth
  `d`.

## Main results

* `ManyBody.Visibility.Dilation.Achieves.bound`: the displayed inequality.
* `ManyBody.Visibility.Dilation.size_coverage`, `ManyBody.Visibility.Dilation.range_coverage`:
  sufficient conditions for coverage.
* `ManyBody.Visibility.Dilation.depth_window`: least depths of channels and of unitary circuits.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] {X F : V → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)] {S K : Finset V} {A : I → Finset V}
  {W : Submodule ℂ (EuclideanSpace ℂ (Config X))} {ε : ℝ} {δ : I → ℝ}

local notation "𝓧" => Config X
local notation "ℋ" => EuclideanSpace ℂ (Config X)
local notation "𝕋" => Config (fun i ↦ X i × F i)

variable {Γ : QuantumCircuit.Geometry V} {B : V → Type}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  {m d : ℕ}

local notation "𝔹" => Config B
local notation "ℰ" => EuclideanSpace ℂ 𝕋
local notation "𝒟" => Circuit Γ KrausGate B (fun i ↦ X i × F i)

variable {Y : Submodule ℂ (EuclideanSpace ℂ (Config X))}
  {Φ : Matrix (Config B) (Config B) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ}
  {ρ : Matrix (Config B) (Config B) ℂ} {b f : ℝ}

open ManyBody.Crossing

/-- For some nonempty finite sets of input labels, some protocol of depth at most `d`, applied to
some normalized finite mixture of product states, gives a state of weight at least `f` in the
subspace `Y`. The sizes of the input sets and of the systems inside the protocol are not
restricted. -/
inductive Achieves (Γ : QuantumCircuit.Geometry V) (X : V → Type)
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    (Y : Submodule ℂ (EuclideanSpace ℂ (Config X))) (f : ℝ) (d : ℕ) : Prop where
  /-- The data of a preparation: the channel `Φ` of a protocol of depth at most `d`, a normalized
  mixture `ρ` of product states, and the bound `f ≤ Re tr (P_Y Φ(ρ))`. -/
  | protocol {B : V → Type} [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)] [∀ i, Nonempty (B i)]
      {Φ : Matrix (Config B) (Config B) ℂ →ₗ[ℂ] Matrix (Config X) (Config X) ℂ}
      {ρ : Matrix (Config B) (Config B) ℂ} (h : IsProtocol Γ d Φ)
      (hp : ProductMixture B ρ) (hn : ρ.trace = 1)
      (hf : f ≤ (Y.starProjectionMatrix * Φ ρ).trace.re) : Achieves Γ X Y f d

/-- A weight reached by a unitary circuit of depth at most `d` on the sites of the system is
reached by a protocol of depth at most `d`. -/
theorem Achieves.of_unitary [∀ i, Nonempty (X i)] (h : Attains Γ X Y f d) :
    Achieves Γ X Y f d := by
  obtain ⟨c, hd, ρ, hp, hn, hf⟩ := h
  exact .protocol (unitary_protocol c hd) hp hn (by rw [Routing.unitary_map]; exact hf)

/-- **Few accessible readouts bound the weight reached by a shallow protocol.** Let `Y ≤ W` with
`dim W ≥ 2`, and let the sets `A j`, `j ∈ I`, satisfy `Coverage Γ A d m` and
`Private X W (A j) (δ j)` with `δ j ≥ 0`. If a protocol of depth at most `d` reaches the weight
`f` in `Y`, then `m ≤ |I| (1 - f) + ∑ j, δ j`. The sizes of the input and of the discarded systems
do not enter. -/
theorem Achieves.bound [Nonempty I] (h : Achieves Γ X Y f d)
    (hW : 1 < Module.finrank ℂ W) (hY : Y ≤ W)
    (hc : Coverage Γ A d m) (hδ : ∀ j, 0 ≤ δ j) (ha : ∀ j, Private X W (A j) (δ j)) :
    (m : ℝ) ≤ Fintype.card I * (1 - f) + ∑ j, δ j := by
  cases h with
  | protocol h hp hn hf =>
    have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [← sub_le_iff_le_add, mul_comm, ← div_le_iff₀ hi, le_sub_comm]
    refine hf.trans (basis_to_mixture h hp hn ?_)
    intro Ψ hΨ a
    rw [le_sub_comm, div_le_iff₀ hi, mul_comm, sub_le_iff_le_add]
    exact hc.basis hW hY hδ ha hΨ a

/-- Let every cell have at most `a` sites and every cell of cost zero at most one. If `m ≤ |I|`
and every set of at most `a ^ d` sites is disjoint from at least `m` of the sets `A j`, then
`Coverage Γ A d m` holds. -/
theorem size_coverage (h : Fan Γ a) (hm : m ≤ Fintype.card I)
    (hA : ∀ S : Finset V, S.card ≤ a ^ d → m ≤ (missed A S).card) :
    Coverage Γ A d m := by
  refine ⟨hm, fun c hd p i ↦ hA _ ?_⟩
  have hh := forward_size h c p {i}
  rw [card_singleton, mul_one] at hh
  exact hh.trans (Nat.pow_le_pow_right h.pos hd)

/-- Let every cell have diameter at most `t`, and diameter zero if its cost is zero. If `m ≤ |I|`
and every set of sites contained in a ball of radius `t d` is disjoint from at least `m` of the
sets `A j`, then `Coverage Γ A d m` holds. -/
theorem range_coverage {D : ℝ} {s t : ℕ} {g : ManyBody.SpectralFlow.Geometry V D s}
    (h : RangeBound Γ g t) (hm : m ≤ Fintype.card I)
    (hA : ∀ (i : V) (S : Finset V), (∀ x ∈ S, g.dist i x ≤ t * d) →
      m ≤ (missed A S).card) :
    Coverage Γ A d m := by
  refine ⟨hm, fun c hd p i ↦ hA i _ ?_⟩
  exact fun _ hx ↦ (forward_range h c p hx).trans (Nat.mul_le_mul_left _ hd)


/-- Let the weight `f` in `Y` be reached by a unitary circuit of depth at most `d`, and let `P n`
be a necessary condition for reaching it by a protocol of depth at most `n`. Then the least depth
`n` of a protocol and the least depth `u` of a unitary circuit that reach `f` exist, and `P n` and
`n ≤ u ≤ d` hold. -/
theorem depth_window [∀ i, Nonempty (X i)] (h : Attains Γ X Y f d) {P : ℕ → Prop}
    (lower : ∀ n, Achieves Γ X Y f n → P n) :
    ∃ n u, IsLeast {k | Achieves Γ X Y f k} n ∧ IsLeast {k | Attains Γ X Y f k} u ∧
      P n ∧ n ≤ u ∧ u ≤ d := by
  classical
  have ht : ∃ k, Attains Γ X Y f k := ⟨_, h⟩
  have hv : ∃ k, Achieves Γ X Y f k := ⟨_, .of_unitary h⟩
  have hu := Nat.find_spec ht
  have hn := Nat.find_spec hv
  exact ⟨_, _, ⟨hn, fun _ h ↦ Nat.find_min' hv h⟩, ⟨hu, fun _ h ↦ Nat.find_min' ht h⟩,
    lower _ hn, Nat.find_min' hv (.of_unitary hu), Nat.find_min' ht h⟩

end ManyBody.Visibility.Dilation

end
