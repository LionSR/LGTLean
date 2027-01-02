/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Terminal
import LGTLean.Net.Wiring.Contraction

/-!
# Arity of the gates and dimension of the wires in circuits of two-site gates

In the circuit geometry `pairs S` a cell is a set `{i, j}` of two sites, at cost one, or a single
site, at cost zero. Every cell has at most two sites, and a cell of cost `k` has at most `k + 1`.

Each site holds a word of `b ≥ 1` symbols of a finite alphabet `G`. Let `terminal hb c` be a
unitary circuit `c` on these registers followed by the partial trace over all symbols but one at
every site. The property `Fits 2 χ C z` of a branch `z` of a circuit `C` says that all its gates
act on at most two sites and that after every layer the dimension at each site is at most `χ`. It
holds for `terminal hb c` with every `χ ≥ |G| ^ b`.

## Main results

* `ManyBody.Routing.pairs_charge`, `ManyBody.Routing.pairs_size`: the size of the cells.
* `ManyBody.Routing.terminal_fits`: the bound on arity and dimension.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible QuantumCircuit.Wiring

noncomputable section

namespace ManyBody.Routing

variable {S G : Type} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  [One G] {b : ℕ}

local notation "𝕏" => (fun _ : S ↦ G)
local notation "𝕐" => (fun _ : S ↦ Fin b → G)

omit [Fintype S] in
/-- In the geometry of all pairs of sites, a cell has at most one site more than its cost. -/
theorem pairs_charge (i : (pairs S).Cell) :
    ((pairs S).cell i).card ≤ (pairs S).cost i * 1 + 1 := by
  rcases i with ⟨x, y⟩
  by_cases h : x = y
  · simp [h]
  simp [h]

omit [Fintype S] in
/-- In the geometry of all pairs of sites every cell has at most two sites. -/
theorem pairs_size (i : (pairs S).Cell) : ((pairs S).cell i).card ≤ 2 := by
  refine (pairs_charge i).trans ?_
  change (if i.1 = i.2 then 0 else 1) * 1 + 1 ≤ 2
  split <;> decide

omit [Fintype S] in
/-- Along every branch of a circuit of two-site unitaries on registers of `b ≥ 1` symbols,
followed by the partial trace over all symbols but one, the gates have at most two sites and the
dimension at a site after each layer is at most `χ`, if `|G| ^ b ≤ χ`. -/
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
