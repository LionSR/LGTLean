/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Terminal
import LGTLean.Net.Wiring.Contraction

/-!
# Wire dimensions in the two-site model

This finite-register construction belongs with the unitary circuit model in QICLean.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible QuantumCircuit.Wiring

noncomputable section

namespace ManyBody.Routing

variable {S G : Type} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  [One G] {b : ℕ}

local notation "𝕏" => (fun _ : S ↦ G)
local notation "𝕐" => (fun _ : S ↦ Fin b → G)

omit [Fintype S] in
theorem pairs_charge (i : (pairs S).Cell) :
    ((pairs S).cell i).card ≤ (pairs S).cost i * 1 + 1 := by
  rcases i with ⟨x, y⟩
  by_cases h : x = y
  · simp [h]
  simp [h]

omit [Fintype S] in
theorem pairs_size (i : (pairs S).Cell) : ((pairs S).cell i).card ≤ 2 := by
  refine (pairs_charge i).trans ?_
  change (if i.1 = i.2 then 0 else 1) * 1 + 1 ≤ 2
  split <;> decide

omit [Fintype S] in
theorem terminal_fits {χ : ℕ} (hb : 0 < b) (hχ : Fintype.card G ^ b ≤ χ)
    (c : UnitaryCircuit (pairs S) 𝕐) :
    ∀ z, Fits 2 χ (terminal hb c) z := by
  have hh : Fintype.card (Fin b → G) ≤ χ := by simpa using hχ
  have hg : Fintype.card G ≤ χ := by
    exact (Nat.le_self_pow (by omega) _).trans hχ
  unfold terminal UnitaryCircuit.toCircuit
  induction c.layers with
  | nil =>
    intro z
    exact ⟨fun i hi ↦ (notMem_empty i hi).elim, fun _ ↦ hg, trivial⟩
  | cons l ls ih =>
    intro z
    exact ⟨fun i _ ↦ pairs_size i, fun _ ↦ hh, ih z.2⟩

end ManyBody.Routing

end
