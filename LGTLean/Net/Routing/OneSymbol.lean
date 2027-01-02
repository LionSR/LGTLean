/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Routing.Preparation

/-!
# Preparation by a unitary circuit on the original registers

Let `S` be a finite set of sites and `G` a finite alphabet, and let `W` be a subspace of the
Hilbert space with orthonormal basis `S → G`. The proposition `CanReach W b F post w` says that a
circuit of trace preserving gates on at most two sites prepares, from a mixture of product states,
a state of weight at least `F` in `W` at cost `w`, with at most `b` symbols of memory at each
site; if `post` is true, a set of outcomes of positive probability may be selected.

If a unitary circuit of at most `w` two-site gates on the registers `G` themselves maps a product
vector to a unit vector of `W`, then `CanReach W b F post w` holds for every `b ≥ 1`, every
`F ≤ 1` and both values of `post`. No auxiliary register and no partial trace is used.

## Main results

* `ManyBody.Routing.physical_fits`: gates and dimensions of such a circuit.
* `ManyBody.Routing.CanReach.of_unitary`: the statement above.
-/

open Finset Matrix QuantumCircuit ManyBody.Reversible
open QuantumCircuit.Wiring QuantumCircuit.Cut ManyBody.Crossing

noncomputable section

namespace ManyBody.Routing

variable {S G : Type} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  {b w : ℕ} {F : ℝ} {post : Bool}
  {W : Submodule ℂ (EuclideanSpace ℂ (S → G))}

local notation "𝕏" => (fun _ : S ↦ G)

omit [Fintype S] in
/-- For `b ≥ 1`, a circuit of two-site unitaries on the registers `G` has gates on at most two
sites and dimension at most `|G| ^ b` at every site after each layer. -/
theorem physical_fits (hb : 0 < b) (c : UnitaryCircuit (pairs S) 𝕏) :
    ∀ z, Fits 2 (Fintype.card G ^ b) c.toCircuit z := by
  unfold UnitaryCircuit.toCircuit
  induction c.layers with
  | nil =>
    intro z
    exact trivial
  | cons l ls ih =>
    intro z
    exact ⟨fun i _ ↦ pairs_size i, fun _ ↦ Nat.le_self_pow hb.ne' _, ih z.2⟩

/-- If a unitary circuit of at most `w` two-site gates maps a product vector to a unit vector
`v ∈ W`, then the weight `F` in `W` is reached at cost `w` for every `F ≤ 1` and every memory
bound `b ≥ 1`, with and without the selection of outcomes. -/
theorem CanReach.of_unitary (hb : 0 < b) (hF : F ≤ 1)
    {c : UnitaryCircuit (pairs S) 𝕏} (hc : c.gateCount ≤ w)
    {v : EuclideanSpace ℂ (S → G)} (hv : v ∈ W) (hn : ‖v‖ = 1)
    {p : S → G → ℂ} (he : v.ofLp = c.op *ᵥ fun x ↦ ∏ i, p i (x i)) :
    CanReach W b F post w := by
  let y : (S → G) → ℂ := fun x ↦ ∏ i, p i (x i)
  let ρ := vecMulVec y (star y)
  have hx : ProductMixture 𝕏 ρ := by
    refine ⟨1, fun _ ↦ 1, fun _ ↦ p, ?_⟩
    rw [Fintype.sum_unique, one_smul]
  have hi : c.toCircuit.map KrausGate.ev ρ = vecMulVec v.ofLp (star v.ofLp) := by
    rw [unitary_map, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, he]
  have htr : ρ.trace = 1 := by
    rw [← c.toCircuit.trace_map KrausGate.ev c.forall_isTP, hi, trace_pure hn]
  refine .of_circuit c.toCircuit univ c.forall_isTP hx htr
    (fun z _ ↦ physical_fits hb c z) ?_ (fun _ ↦ ⟨rfl, hc⟩) ?_ ?_
  · intro z _
    have hj := work_le_gateCount (w := joinCost (pairs S)) (t := 1)
      (fun j ↦ Nat.sub_le_iff_le_add.2 (pairs_charge j)) c.toCircuit z
    rw [mul_one] at hj
    exact hj.trans hc
  · rw [selectBranches_univ, hi, trace_pure hn]
    exact zero_lt_one
  rw [selectBranches_univ, hi, trace_pure hn, weight_pure hv hn, Complex.one_re, mul_one]
  exact hF

end ManyBody.Routing

end
