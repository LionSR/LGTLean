/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Step
import LGTLean.Net.Routing.Discard
import QICLean.Circuit.Model.Channel

/-!
# From clean unitary encoders to physical channels

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible

noncomputable section

namespace ManyBody.Routing

variable {S G : Type} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  [One G] {b : ℕ}

local notation "𝕏" => (fun _ : S ↦ G)
local notation "𝕐" => (fun _ : S ↦ Fin b → G)


variable {Γ : QuantumCircuit.Geometry S}

/-- Run a unitary circuit and release the temporary registers. -/
def terminal (hb : 0 < b) (c : UnitaryCircuit Γ 𝕐) : Circuit Γ KrausGate 𝕐 𝕏 :=
  c.toCircuit.comp (.ofLayer (.ofOnsite fun _ ↦ discard G hb))

omit [Fintype S] in
theorem terminal_tp (hb : 0 < b) (c : UnitaryCircuit Γ 𝕐) :
    (terminal hb c).Forall KrausGate.ev KrausFamily.IsTP := by
  apply Circuit.Forall.comp _ c.forall_isTP
  rw [Circuit.ofLayer, Circuit.Forall]
  refine ⟨⟨fun i ↦ ?_, fun _ ↦ isTP_discard hb⟩, fun _ ↦ trivial⟩
  exact (notMem_empty _ i.property).elim

theorem terminal_count (hb : 0 < b) (c : UnitaryCircuit Γ 𝕐) :
    (terminal hb c).gateCount ≤ c.gateCount := by
  refine (Circuit.gateCount_comp _ _).trans ?_
  apply le_of_eq
  change _ + _ = c.toCircuit.gateCount
  apply add_eq_left.mpr
  simp [Circuit.gateCount, Circuit.ofLayer, Circuit.total, Layer.gateCount_eq_sum, Layer.ofOnsite]

theorem unitary_map {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (c : UnitaryCircuit Γ X) (ρ : Matrix (Config X) (Config X) ℂ) :
    c.toCircuit.map KrausGate.ev ρ = c.op * ρ * c.opᴴ := by
  rw [Circuit.map_eq_of_subsingleton _ _ default, UnitaryCircuit.op, conjTranspose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
    Complex.star_mul_self_of_norm_eq_one c.norm_phase, one_smul]

/-- The same circuit works for off-diagonal terms too. -/
theorem terminal_map (hb : 0 < b) (c : UnitaryCircuit Γ 𝕐)
    {x y : (S → Fin b → G) → ℂ} {v w : (S → G) → ℂ}
    (hx : c.op *ᵥ x = clean b v) (hy : c.op *ᵥ y = clean b w) :
    (terminal hb c).map KrausGate.ev (vecMulVec x (star y)) = vecMulVec v (star w) := by
  rw [terminal, Circuit.map_comp, LinearMap.comp_apply, unitary_map, mul_vecMulVec,
    vecMulVec_mul, ← star_mulVec, hx, hy, Circuit.map_ofLayer_ofOnsite]
  exact forget_clean hb v w

end ManyBody.Routing

end
