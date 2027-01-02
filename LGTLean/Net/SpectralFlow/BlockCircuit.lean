/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.BlockCover
import LGTLean.Net.SpectralFlow.Factorization
import LGTLean.Net.SpectralFlow.PairBound
import LGTLean.Net.SpectralFlow.Circuit

/-!
# Approximating a local unitary by a circuit in operator norm

Let `V` be a finite set of sites and `X v` the finite set of basis labels at `v`. The Hilbert space
has the orthonormal basis `Config X = ∏ v, X v`, and `supportedOperators X S` is the algebra of the
operators that act as the identity outside `S ⊆ V`. Let `W R` be unitaries supported in the regions
`R` that act locally with respect to sets `B x` and weights `ω x` (`IsLocalAction B ω E (b τ) W`),
and let `ω ≥ 0`, `ω x x ≥ 1`, `x ∈ B x` and `∑ y ∉ B x, ω x y ≤ τ` for every `x`. Suppose that `K`
has an ordered cover by `d` batches with `n` blocks (`BlockCover`), all of them gates of cost at
most one. The blocks of a batch form one layer, and the resulting circuit approximates the action of
`W K` on observables at each site (`BlockCover.compile`). Here we turn this into an operator norm
bound: there is a unitary circuit `c` inside `K`, of depth at most `d` and with at most `n` gates,
such that

    ‖W K - c.op‖ ≤ 6 (coverCost E b d + b) |V| τ.

The circuit acts on the original sites, without additional registers, and the bound does not depend
on the local dimensions. The step from observables to operators uses that a unitary which nearly
commutes with every operator on a single site is close to a phase, and a phase is part of the data
of a circuit.

A circuit geometry `Γ : QuantumCircuit.Geometry V` lists the cells, that is, the sets of sites on
which a single gate may act, and the cost of each. The depth of a circuit is the number of layers
with a gate of positive cost, and its gate count is the sum of the costs of its gates. In the
geometry `blocks g t` the cells are the nonempty sets of diameter at most `t`, and each costs one.

## Main definitions

* `ManyBody.SpectralFlow.Regional.Small`: sets of diameter at most `t`.
* `ManyBody.SpectralFlow.Regional.blocks`: the circuit geometry of these sets.

## Main results

* `ManyBody.SpectralFlow.Regional.with_phase`: a unitary is determined up to a phase, with control
  of the error, by its action on operators at single sites.
* `ManyBody.SpectralFlow.Regional.BlockCover.compile_norm`: the bound above.
-/

open Finset Matrix QuantumCircuit QuantumCircuit.UnitaryCircuit
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow.Regional

variable {V : Type} [Fintype V] [DecidableEq V] {X : V → Type}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {Γ : QuantumCircuit.Geometry V} [∀ v, Nonempty (X v)]
  {B : V → Finset V} {ω : V → V → ℝ} {E τ : ℝ}
  {W : Finset V → Matrix (Config X) (Config X) ℂ}
  {K : Finset V} {P : Finset V → Prop} {b : ℝ} {d n : ℕ}

/-- Let `c` be a circuit inside `K` and `U` a unitary such that the conjugates by `c` and `U` of
every unitary on the site `x` differ by at most `ε x`, for every `x`. Then the circuit `u` obtained
from `c` by changing the global phase, with the same depth and gate count, satisfies
`‖U - u.op‖ ≤ 3 ∑ x, ε x`. -/
theorem with_phase {c : UnitaryCircuit Γ X} (hc : c.IsIn K)
    {U : Matrix (Config X) (Config X) ℂ} (hU : U ∈ unitary (Matrix (Config X) (Config X) ℂ))
    (ε : V → ℝ) (he : ∀ x, ∀ O ∈ supportedOperators X {x},
      O ∈ unitary (Matrix (Config X) (Config X) ℂ) → ‖act c.op O - act U O‖ ≤ ε x) :
    ∃ u : UnitaryCircuit Γ X, u.IsIn K ∧ u.depth = c.depth ∧ u.gateCount = c.gateCount ∧
      ‖U - u.op‖ ≤ 3 * ∑ x, ε x := by
  have hv : c.op ∈ unitary (Matrix (Config X) (Config X) ℂ) := c.op_mem_unitaryGroup
  obtain ⟨Z, hz, hZ, h⟩ := exists_local_unitary (mul_mem (Unitary.star_mem hv) hU) ∅ ε
    (fun x _ O hO ho ↦ (norm_commutator_relative hU hv O).trans_le (he x O hO ho))
  obtain ⟨z, rfl⟩ := scalar_of_empty_support hz
  have hn : ‖z‖ = 1 := by
    simpa only [norm_smul, norm_one, mul_one] using CStarRing.norm_of_mem_unitary hZ
  have hi : (ofPhase (Γ := Γ) (X := X) z hn).IsIn K := fun _ hL ↦ absurd hL List.not_mem_nil
  refine ⟨(ofPhase z hn).comp c, hi.comp hc, by simp [depth_comp], by simp [gateCount_comp], ?_⟩
  rw [op_comp, op_ofPhase, ← CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hv),
    Matrix.mul_sub, ← Matrix.mul_assoc (star c.op) c.op, Unitary.star_mul_self_of_mem hv, one_mul]
  simpa only [compl_empty] using h

/-- **Circuit approximation in operator norm.** Let `W` act locally with the constants `E` and
`b τ`, let `ω ≥ 0`, `ω x x ≥ 1`, `x ∈ B x` and `∑ y ∉ B x, ω x y ≤ τ` for every `x`. If `K` has an
ordered cover by `d` batches with `n` blocks, all of them gates of `Γ`, there is a unitary circuit
`c` inside `K` of depth at most `d` with at most `n` gates such that
`‖W K - c.op‖ ≤ 6 (coverCost E b d + b) |V| τ`. -/
theorem BlockCover.compile_norm (hc : BlockCover B P K d n)
    (hΓ : HasBlocks Γ P) (hB : ∀ x, x ∈ B x) (hn : ∀ x y, 0 ≤ ω x y)
    (h0 : ∀ x, 1 ≤ ω x x) (ht : ∀ x, ∑ y ∈ (B x)ᶜ, ω x y ≤ τ)
    (h : IsLocalAction B ω E (b * τ) W) :
    ∃ c : UnitaryCircuit Γ X, c.IsIn K ∧ c.depth ≤ d ∧ c.gateCount ≤ n ∧
      ‖W K - c.op‖ ≤ 6 * (coverCost E b d + b) * Fintype.card V * τ := by
  obtain ⟨c, h1, hd, hg, he⟩ := hc.compile hΓ hB ht h
  obtain ⟨u, hu, hud, hug, hbound⟩ := with_phase h1 (h.isUnitary K)
    (fun _ ↦ (coverCost E b d + b) * τ * 2) (by
      intro x O hO ho
      have htO := hasTail_of_mem (hn x) (fun y hy ↦ by
        rw [mem_singleton.1 hy]
        exact h0 x) (mem_matrixNet_region.2 hO)
      rw [CStarRing.norm_of_mem_unitary ho, mul_one] at htO
      refine (norm_sub_le_norm_sub_add_norm_sub _ (act (W (K ∩ B x)) O) _).trans ?_
      rw [norm_sub_rev _ (act (W K) _), add_mul, add_mul]
      exact add_le_add (he x (by norm_num) htO) (h.test K x (by norm_num) htO).2.2)
  refine ⟨u, hu, hud.trans_le hd, hug.trans_le hg, hbound.trans_eq ?_⟩
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

variable {D : ℝ} {m : ℕ}

/-- Any two sites of `S` have distance at most `t`. -/
def Small (g : ManyBody.SpectralFlow.Geometry V D m) (t : ℕ) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, g.dist x y ≤ t

/-- The circuit geometry whose cells are the nonempty sets of sites of diameter at most `t`, each
with the cost one. -/
def blocks (g : ManyBody.SpectralFlow.Geometry V D m) (t : ℕ) : QuantumCircuit.Geometry V where
  Cell := {S : Finset V // S.Nonempty ∧ Small g t S}
  cell := Subtype.val
  cost := fun _ ↦ 1

variable (g : ManyBody.SpectralFlow.Geometry V D m) (t : ℕ)

instance : Finite (blocks g t).Cell := by
  change Finite {S : Finset V // S.Nonempty ∧ Small g t S}
  infer_instance

/-- Every nonempty set of diameter at most `t` is a gate of the geometry `blocks g t`. -/
theorem hasBlocks : HasBlocks (blocks g t) (Small g t) :=
  ⟨fun b ↦ b.property.1, fun S hS hne ↦ ⟨⟨S, hne, hS⟩, rfl, le_rfl⟩⟩

/-- The cells of `blocks g t` have diameter at most `t`. -/
theorem blocks_diameter : CellDiameterLE g (blocks g t) t := fun b ↦ b.property.2

theorem blocks_cost (b : (blocks g t).Cell) : (blocks g t).cost b = 1 := rfl

end ManyBody.SpectralFlow.Regional

end
