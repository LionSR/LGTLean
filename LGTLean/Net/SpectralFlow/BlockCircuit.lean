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
# Operator-norm circuit simulation from local comparisons

Correct the global phase using the conditional expectation and local polar estimate
on the empty set. This last operation costs no layer or gate. The resulting estimate
holds on the entire Hilbert space and is independent of the local dimensions.

This belongs with spectral flow in QICLean once the local net interface settles.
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

/-- Single-site tests fix an entire unitary up to a phase, with additive cost.
The phase is included in the output circuit. -/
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

/-- **Ancilla-free synthesis in operator norm.** The prefactor is linear in the
number of sites, regardless of the number of gates and the dimensions of the registers. -/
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

/-- All pairs of sites of the given block are within distance `t`. -/
def Small (g : ManyBody.SpectralFlow.Geometry V D m) (t : ℕ) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, g.dist x y ≤ t

/-- Circuit geometry in which each nonempty block of diameter at most `t` costs one
gate. Gates can be arbitrary unitaries on the block. -/
def blocks (g : ManyBody.SpectralFlow.Geometry V D m) (t : ℕ) : QuantumCircuit.Geometry V where
  Cell := {S : Finset V // S.Nonempty ∧ Small g t S}
  cell := Subtype.val
  cost := fun _ ↦ 1

variable (g : ManyBody.SpectralFlow.Geometry V D m) (t : ℕ)

instance : Finite (blocks g t).Cell := by
  change Finite {S : Finset V // S.Nonempty ∧ Small g t S}
  infer_instance

theorem hasBlocks : HasBlocks (blocks g t) (Small g t) :=
  ⟨fun b ↦ b.property.1, fun S hS hne ↦ ⟨⟨S, hne, hS⟩, rfl, le_rfl⟩⟩

theorem blocks_diameter : CellDiameterLE g (blocks g t) t := fun b ↦ b.property.2

theorem blocks_cost (b : (blocks g t).Cell) : (blocks g t).cost b = 1 := rfl

end ManyBody.SpectralFlow.Regional

end
