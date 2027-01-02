/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Step
import LGTLean.Net.Routing.Discard
import QICLean.Circuit.Model.Channel

/-!
# Unitary circuits followed by the discarding of auxiliary symbols

Each site of a finite set `S` holds a word of `b ≥ 1` symbols of a finite alphabet `G` with a
distinguished symbol `1`. For a unitary circuit `c` on these registers, `terminal hb c` is the
circuit `c` followed by the partial trace, at every site, over all symbols except the one in the
slot zero. Its output is a state on the configurations `S → G`. It is trace preserving, and the
partial trace adds no gate to the count, since it acts at single sites.

Let `clean b v` be the state with the wave function `v` in the slots zero and all other slots in
the basis state `1`. If `c` maps `x` to `clean b v` and `y` to `clean b w`, then the channel of
`terminal hb c` maps `|x⟩⟨y|` to `|v⟩⟨w|`.

## Main definitions

* `ManyBody.Routing.terminal`: the circuit with the final partial trace.

## Main results

* `ManyBody.Routing.terminal_tp`, `ManyBody.Routing.terminal_count`: trace preservation and the
  number of gates.
* `ManyBody.Routing.unitary_map`: the channel of a unitary circuit is `ρ ↦ c.op ρ c.opᴴ`.
* `ManyBody.Routing.terminal_map`: the output of `terminal hb c`.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible

noncomputable section

namespace ManyBody.Routing

variable {S G : Type} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  [One G] {b : ℕ}

local notation "𝕏" => (fun _ : S ↦ G)
local notation "𝕐" => (fun _ : S ↦ Fin b → G)


variable {Γ : QuantumCircuit.Geometry S}

/-- The unitary circuit `c` followed by the partial trace, at every site, over all slots except
the slot zero. -/
def terminal (hb : 0 < b) (c : UnitaryCircuit Γ 𝕐) : Circuit Γ KrausGate 𝕐 𝕏 :=
  c.toCircuit.comp (.ofLayer (.ofOnsite fun _ ↦ discard G hb))

omit [Fintype S] in
/-- All local maps of `terminal hb c` are trace preserving. -/
theorem terminal_tp (hb : 0 < b) (c : UnitaryCircuit Γ 𝕐) :
    (terminal hb c).Forall KrausGate.ev KrausFamily.IsTP := by
  apply Circuit.Forall.comp _ c.forall_isTP
  rw [Circuit.ofLayer, Circuit.Forall]
  refine ⟨⟨fun i ↦ ?_, fun _ ↦ isTP_discard hb⟩, fun _ ↦ trivial⟩
  exact (notMem_empty _ i.property).elim

/-- The final partial trace does not increase the gate count. -/
theorem terminal_count (hb : 0 < b) (c : UnitaryCircuit Γ 𝕐) :
    (terminal hb c).gateCount ≤ c.gateCount := by
  refine (Circuit.gateCount_comp _ _).trans ?_
  apply le_of_eq
  change _ + _ = c.toCircuit.gateCount
  apply add_eq_left.mpr
  simp [Circuit.gateCount, Circuit.ofLayer, Circuit.total, Layer.gateCount_eq_sum, Layer.ofOnsite]

/-- The channel of a unitary circuit `c` maps `ρ` to `c.op ρ c.opᴴ`. -/
theorem unitary_map {X : S → Type} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
    (c : UnitaryCircuit Γ X) (ρ : Matrix (Config X) (Config X) ℂ) :
    c.toCircuit.map KrausGate.ev ρ = c.op * ρ * c.opᴴ := by
  rw [Circuit.map_eq_of_subsingleton _ _ default, UnitaryCircuit.op, conjTranspose_smul]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul,
    Complex.star_mul_self_of_norm_eq_one c.norm_phase, one_smul]

/-- If the circuit `c` maps `x` and `y` to the states `clean b v` and `clean b w`, in which the
unused slots are in the basis state `1`, then `terminal hb c` maps `|x⟩⟨y|` to `|v⟩⟨w|`. -/
theorem terminal_map (hb : 0 < b) (c : UnitaryCircuit Γ 𝕐)
    {x y : (S → Fin b → G) → ℂ} {v w : (S → G) → ℂ}
    (hx : c.op *ᵥ x = clean b v) (hy : c.op *ᵥ y = clean b w) :
    (terminal hb c).map KrausGate.ev (vecMulVec x (star y)) = vecMulVec v (star w) := by
  rw [terminal, Circuit.map_comp, LinearMap.comp_apply, unitary_map, mul_vecMulVec,
    vecMulVec_mul, ← star_mulVec, hx, hy, Circuit.map_ofLayer_ofOnsite]
  exact forget_clean hb v w

end ManyBody.Routing

end
