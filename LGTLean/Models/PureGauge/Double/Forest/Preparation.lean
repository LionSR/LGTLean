/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Forest.Vacuum
import LGTLean.Models.PureGauge.Double.Pinned.Energy
import LGTLean.Net.Visibility.Attains

/-!
# Preparing a pinned state by a physical circuit

Initialize the forest links in uniform superposition, and all
remaining links in the identity basis state. A single scalar
normalizes the whole product.
-/

open Finset Matrix ManyBody ManyBody.Reversible LGT.GroupElement LGT.AbelianDuality
open ManyBody.SpectralFlow.Regional ManyBody.Routing
open LGT.QuantumDouble.TreeRegisters LGT.QuantumDouble.TreeRegisters.Dyadic
open QuantumCircuit QuantumCircuit.UnitaryCircuit ManyBody.Visibility

noncomputable section

namespace LGT.QuantumDouble.Forest

variable {L r : ℕ} [NeZero L] {G : Type} [Group G]

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝕏" => (fun _ : ℰ ↦ G)

variable {k t : ℕ} {Γ : QuantumCircuit.Geometry ((ZMod L × ZMod L) × Bool)}
variable [Fintype G] [DecidableEq G] {d w : ℕ} {c : QuantumCircuit.UnitaryCircuit Γ (fun _ ↦ G)}

local notation "𝓚" => EuclideanSpace ℂ (ℰ → G)
local notation "𝓦" => doubleCode G (squareTorusPlaquettes L)
local notation "𝓗" => twoFieldHamiltonian (G := G) (squareTorus L) (squareTorusPlaquettes L) 0 1 1 0
local notation "ψ" => Pinned.state G (squareTorus L)
local notation "ρ" => Pinned.density G (squareTorus L)

/-- Unnormalized product for the trivial residual connection. -/
def initial (r : ℕ) (e : ℰ) (x : G) : ℂ := if e ∈ forest L r ∨ x = 1 then 1 else 0

omit [Fintype G] in
theorem on_basis (hi : Function.Injective (encode (L := L) (G := G) r)) (x : ℰ → G) :
    Pinned.wave G (squareTorus L) (roots L r) (encode r x) =
      productVector (X := 𝕏) (initial r) x := by
  rw [productVector]
  simp only [initial, prod_boole, mem_univ, forall_const]
  by_cases h : ∀ e, e ∈ forest L r ∨ x e = 1
  · exact (Pinned.wave_eq ((allowed_iff hi x).2 ((clear_iff x).2 h))).trans (ite_eq_left h).symm
  exact (Pinned.wave_zero fun hc ↦ h ((clear_iff x).1 ((allowed_iff hi x).1 hc))).trans
    (ite_eq_right h).symm

theorem from_product (hc : Implements c.op (encode r)) :
    ∃ p : ℰ → G → ℂ, (ψ (roots L r)).ofLp = c.op *ᵥ productVector (X := 𝕏) p := by
  let x : ℰ := ((0, 0), false)
  let a := (‖Pinned.wave G (squareTorus L) (roots L r)‖ : ℂ)⁻¹
  let f := initial (L := L) (G := G) r
  refine ⟨Function.update f x (a • f x), ?_⟩
  have hi := hc.bijective c.op_mem_unitaryGroup
  rw [← smul_productVector, mulVec_smul]
  funext y
  obtain ⟨u, rfl⟩ := hi.surjective y
  change a * Pinned.wave G (squareTorus L) (roots L r) (encode r u) =
    a * (c.op *ᵥ productVector (X := 𝕏) f) (encode r u)
  rw [hc.apply c.op_mem_unitaryGroup, on_basis hi.injective]

/-- Exact state preparation, in the full link Hilbert space. -/
theorem prepare (h : Costed Γ d w (encode (G := G) r)) :
    ∃ c : UnitaryCircuit Γ 𝕏, c.depth ≤ d ∧ c.gateCount ≤ w ∧
      ∃ p : ℰ → G → ℂ, (ψ (roots L r)).ofLp = c.op *ᵥ productVector (X := 𝕏) p := by
  obtain ⟨c, hd, hw, hc⟩ := h
  exact ⟨c, hd, hw, from_product hc⟩

/-- The same preparation with a trace-one separable input. -/
theorem output (h : Costed Γ d w (encode (G := G) r)) :
    ∃ (c : UnitaryCircuit Γ 𝕏) (A : Matrix (ℰ → G) (ℰ → G) ℂ),
      c.depth ≤ d ∧ c.gateCount ≤ w ∧ Crossing.ProductMixture 𝕏 A ∧ A.trace = 1 ∧
        c.op * A * c.opᴴ = ρ (roots L r) := by
  obtain ⟨c, hd, hw, p, he⟩ := prepare h
  let u := productVector (X := 𝕏) p
  let A := vecMulVec u (star u)
  have hh : c.op * A * c.opᴴ = ρ (roots L r) := by
    unfold A u
    rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, ← he]
    rfl
  refine ⟨c, A, hd, hw, ⟨1, fun _ ↦ 1, fun _ ↦ p, ?_⟩, ?_, hh⟩
  · rw [Fintype.sum_unique, one_smul]
    rfl
  have := congrArg Matrix.trace hh
  rwa [trace_mul_cycle, c.conjTranspose_op_mul_op, Matrix.one_mul, Pinned.trace_density] at this

end LGT.QuantumDouble.Forest

end
