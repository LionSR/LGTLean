/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Output

/-!
# The weight of a protocol output on a basis state

Let `V` be a finite set of sites and `Γ` a circuit geometry. A protocol of depth at most `d`
(`IsProtocol Γ d Φ`) is a circuit of trace preserving local maps in which no gate depends on an
earlier outcome; `Φ` is the resulting channel, from a system with configurations `Config B` to one
with configurations `Config X`. Let `W` be a subspace of dimension at least two of the output
space, and let `A j`, for `j` in a finite type `I`, be sets of sites, called readouts.

* `Coverage Γ A d m` says that `m ≤ |I|` and that in every circuit of depth at most `d` the
  forward light cone of every input site is disjoint from at least `m` of the readouts.
* `Private X W (A j) (δ j)` says that observables of norm at most one acting outside `A j`, and
  arbitrarily on an environment, have an advantage of at most `δ j` in distinguishing joint
  vectors with components in `W` and equal reduced states on the environment.

Under these hypotheses, with `δ j ≥ 0`, every basis configuration `a` and every subspace `Y ≤ W`
satisfy

    m ≤ |I| (1 - Re tr (P_Y Φ(|e_a⟩⟨e_a|))) + ∑ j, δ j.

Proof: the protocol has a dilation of the same depth, in which an environment in a basis state is
adjoined, a circuit of unitary gates is applied and the environment is discarded. The bound for
unitary circuits with an environment applies to it.

## Main definitions

* `ManyBody.Visibility.Dilation.Coverage`: the geometric hypothesis.

## Main results

* `ManyBody.Visibility.Dilation.Coverage.basis`: the displayed bound.
* `ManyBody.Visibility.Dilation.trace_protocol`: a protocol preserves the trace.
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

/-- There are at least `m` readouts `A j`, and in every circuit of depth at most `d`, with
arbitrary basis labels at the sites, the forward light cone of each input site is disjoint from at
least `m` of them. -/
structure Coverage (Γ : QuantumCircuit.Geometry V) (A : I → Finset V) (d m : ℕ) : Prop where
  /-- There are at least `m` readouts. -/
  size : m ≤ Fintype.card I
  /-- Along every branch of a circuit of depth at most `d`, the cone of each site misses at least
  `m` readouts. -/
  misses : ∀ {B Z : V → Type} (c : Circuit Γ KrausGate B Z), c.depth ≤ d →
    ∀ (p : c.Index) (i : V), m ≤ (missed A (forward c p {i})).card

omit [∀ i, DecidableEq (X i)] in
/-- The channel of a protocol preserves the trace of every matrix. -/
theorem trace_protocol (h : IsProtocol Γ d Φ) (ρ : Matrix 𝔹 𝔹 ℂ) :
    (Φ ρ).trace = ρ.trace := by
  obtain ⟨c, hc, _, rfl, _⟩ := h
  exact c.trace_map _ hc ρ

/-- The projection onto a basis vector has trace one. -/
theorem atom_trace (a : 𝔹) : (atom a).trace = 1 := by
  rw [atom, trace_vecMulVec]
  simp [dotProduct, Pi.single_apply]

/-- Let `W` have dimension at least two, let `Y ≤ W`, and let the readouts satisfy
`Coverage Γ A d m` and `Private X W (A j) (δ j)` with `δ j ≥ 0`. For every protocol `Φ` of depth
at most `d` and every basis configuration `a`,
`m ≤ |I| (1 - Re tr (P_Y Φ(|e_a⟩⟨e_a|))) + ∑ j, δ j`. -/
theorem Coverage.basis [∀ i, Nonempty (B i)] (hc : Coverage Γ A d m)
    (hW : 1 < Module.finrank ℂ W) (hY : Y ≤ W)
    (hδ : ∀ j, 0 ≤ δ j) (ha : ∀ j, Private X W (A j) (δ j))
    (h : IsProtocol Γ d Φ) (a : 𝔹) :
    (m : ℝ) ≤ Fintype.card I * (1 - (Y.starProjectionMatrix * Φ (atom a)).trace.re) +
      ∑ j, δ j := by
  obtain ⟨E, F, _, _, _, _, e, c, _, _, hu, _, hd, rfl⟩ := h.isUnitaryDilation
  obtain ⟨u⟩ := Circuit.nonempty_unique_index KrausGate.ev (hu.mono fun _ g ↦ g.1)
  let b := pair B E (a, e)
  let U := c.kraus KrausGate.ev default
  let v := toEuclideanLin U (EuclideanSpace.single b (1 : ℂ))
  have he : c.map KrausGate.ev (atom b) = vecMulVec v.ofLp (star v.ofLp) := by
    rw [Circuit.map_eq_of_subsingleton _ _ default, atom, mul_vecMulVec, vecMulVec_mul,
      ← star_mulVec]
    rfl
  rw [LinearMap.comp_apply, LinearMap.comp_apply, atom_prepare, he, mass_eq]
  refine (weight hW hc.size hδ ha c hu default (hc.misses c hd default) b).trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left (sub_le_sub_left (mass_mono hY v) _)
    (Nat.cast_nonneg _)) _

end ManyBody.Visibility.Dilation

end
