/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.BranchWork

/-!
# A small number of gates gives small overlap with a band, at any depth

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed, and `G` is nontrivial in the main results. `HasDressedCode W a b J h g M` means that `W` is
the span of `|G| ^ 2` orthonormal low-energy states of `twoFieldMatrix G L a b J h`, that along the
whole ray `(t a, b, J, t h)`, `0 < t ≤ 1`, the Hamiltonian has `|G| ^ 2` levels in some interval
`[e, e + g / 4]` and all others at least `e + g` (`HasRayGap` with `s = g / 4`), and that
`|a| + |b| + |J| + |h| ≤ M`. A circuit geometry `Γ : QuantumCircuit.Geometry V` lists the cells,
that is, the sets of sites on which a single gate may act, and the cost of each. The depth of a
circuit is the number of layers with a gate of positive cost, and its gate count is the sum of the
costs of its gates.

Let all gates have positive cost and diameter at most `t`, let `r ≥ testRadius (g / 4) M`, and let
`N` be the gate count of a circuit with `8 N (1 + r + t) ^ 2 ≤ L ^ 2`. Then every unit vector `u`
obtained from a product state satisfies, for every unit vector `v ∈ W`,

    |⟨u, v⟩| ^ 2 ≤ C exp (-c L / (1 + log (1 + L))) = gateLoss |G| (g / 4) M r L.

So any fixed squared overlap requires at least of order `L ^ 2 / (1 + t) ^ 2` gates for large `L`,
without any assumption on the depth. The statement holds for unitary circuits and for every branch
of an adaptive circuit with measurements, after normalization, whatever its probability and the
dimensions of the input spaces.

## Main definitions

* `LGT.AbelianFields.gateRate`, `LGT.AbelianFields.gateLoss`: the rate `c` and the bound.

## Main results

* `LGT.AbelianFields.HasDressedCode.postselection`: the bound for one branch.
* `LGT.AbelianFields.HasDressedCode.gate_fidelity`: the bound for unitary circuits.
* `LGT.AbelianFields.HasDressedCode.gate_count`: the lower bound on the number of gates.
-/

open Finset Matrix ManyBody ManyBody.SpectralFlow ManyBody.SpectralFlow.Regional SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality Crossing QuantumCircuit.Cut

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
  {W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G))}
  {a b J h g M s x : ℝ} {p r n t : ℕ} {I : Finset (TorusLink L L)}

local notation "𝓚" => EuclideanSpace ℂ (TorusLink L L → G)

variable {Γ : QuantumCircuit.Geometry (TorusLink L L)}
  {K : Finset (TorusLink L L) → (TorusLink L L → Type) → (TorusLink L L → Type) → Type 1}
  [QuantumCircuit.GateFamily K] {X : TorusLink L L → Type}
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {u v : EuclideanSpace ℂ (TorusLink L L → G)} {F : ℝ}
  {w : Config X → ℂ} {E : Finset (TorusLink L L)}

/-- The rate `crossingRate / packingCost s M r`. -/
def gateRate (s M : ℝ) (r : ℕ) := crossingRate / packingCost s M r

theorem gateRate_pos (s M : ℝ) (r : ℕ) : 0 < gateRate s M r :=
  div_pos crossingRate_pos (by exact_mod_cast packingCost_pos s M r)

/-- The bound `crossingPrefactor q * exp (-gateRate s M r * L / (1 + log (1 + L)))`, where
`q = |G|`. -/
def gateLoss (q : ℕ) (s M : ℝ) (r L : ℕ) :=
  crossingPrefactor q * Real.exp (-(gateRate s M r * nearLinear L))

private theorem gateLoss_le (q : ℕ) (s M : ℝ) (r L : ℕ) :
    crossingLoss q ((L : ℝ) / packingCost s M r) ≤ gateLoss q s M r L := by
  let C := (packingCost s M r : ℝ)
  have hC : 1 ≤ C := by
    unfold C
    exact_mod_cast (show 1 ≤ packingCost s M r from packingCost_pos ..)
  have h1 := mul_nearLinear_le (Nat.cast_nonneg L) (show 0 ≤ 1 / C by positivity)
    (one_div_le_one_div_of_le zero_lt_one hC |>.trans (by norm_num))
  unfold crossingLoss gateLoss gateRate
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_))
    (by unfold crossingPrefactor; positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 crossingRate_pos.le
  simp only [C, div_eq_mul_inv, one_mul, mul_comm, mul_left_comm] at h2 ⊢
  exact h2

variable [Nontrivial G]

/-- Let `G` be nontrivial, `HasDressedCode W a b J h g M` and `r ≥ testRadius (g / 4) M`. If the
unit vector `u` is pinned on the balls of radius `r` about all links with at most `L ^ 2`
exceptions, then `|⟨u, v⟩| ^ 2 ≤ gateLoss |G| (g / 4) M r L` for every unit vector `v ∈ W`. -/
theorem PureExcept.gate_loss (hP : PureExcept u r n) (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r) (hn : n ≤ L ^ 2)
    (hu : ‖u‖ = 1) (hv : v ∈ W) (hv' : ‖v‖ = 1) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ gateLoss (Fintype.card G) (g / 4) M r L := by
  refine (hP.overlap H hr (by positivity) ?_ hu hv hv').trans (gateLoss_le ..)
  have h : (0 : ℝ) < packingCost (g / 4) M r := by exact_mod_cast packingCost_pos (g / 4) M r
  rw [mul_comm _ (L : ℝ), mul_assoc, mul_div_cancel₀ _ h.ne']
  linarith only [show (n : ℝ) ≤ (L : ℝ) ^ 2 by exact_mod_cast hn]

/-- **One branch of an adaptive circuit.** Let `G` be nontrivial, `HasDressedCode W a b J h g M` and
`r ≥ testRadius (g / 4) M`. Let the gates have positive cost and diameter at most `t`, and let the
gate count `N` of the circuit satisfy `8 N (1 + r + t) ^ 2 ≤ L ^ 2`. If the unit vector `u` is a
multiple of the output of some branch for a product input, then
`|⟨u, v⟩| ^ 2 ≤ gateLoss |G| (g / 4) M r L` for every unit vector `v ∈ W`. -/
theorem HasDressedCode.postselection (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r)
    (hp : ∀ b, 0 < Γ.cost b) (hd : CellDiameterLE (linkGeometry L) Γ t)
    (ev : QuantumCircuit.Interpretation K) (c : QuantumCircuit.Circuit Γ K X (fun _ ↦ G))
    (hn : c.gateCount * (8 * (1 + (r + t)) ^ 2) ≤ L ^ 2)
    (z : c.Index) (α : ℂ) (f : ∀ i, X i → ℂ)
    (hw : u.ofLp = α • (c.kraus ev z *ᵥ fun y ↦ ∏ i, f i (y i)))
    (hu : ‖u‖ = 1) (hv : v ∈ W) (hv' : ‖v‖ = 1) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ gateLoss (Fintype.card G) (g / 4) M r L :=
  (pureExcept_gates hp hd ev c z α f hw r).gate_loss H hr hn hu hv hv'

/-- **Unitary circuits of any depth.** Under the same hypotheses on the gates and the gate count,
the unit vector `u` prepared from a product state by a unitary circuit satisfies
`|⟨u, v⟩| ^ 2 ≤ gateLoss |G| (g / 4) M r L` for every unit vector `v ∈ W`. -/
theorem HasDressedCode.gate_fidelity (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r)
    (hp : ∀ b, 0 < Γ.cost b) (hd : CellDiameterLE (linkGeometry L) Γ t)
    (c : QuantumCircuit.UnitaryCircuit Γ (fun _ ↦ G))
    (hn : c.gateCount * (8 * (1 + (r + t)) ^ 2) ≤ L ^ 2)
    (f : TorusLink L L → G → ℂ) (hw : u.ofLp = c.op *ᵥ fun y ↦ ∏ i, f i (y i))
    (hu : ‖u‖ = 1) (hv : v ∈ W) (hv' : ‖v‖ = 1) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ gateLoss (Fintype.card G) (g / 4) M r L :=
  (pureExcept_unitary hp hd c f hw r).gate_loss H hr hn hu hv hv'

/-- **A lower bound on the number of gates.** Let `G` be nontrivial, `HasDressedCode W a b J h g M`,
`r ≥ testRadius (g / 4) M` and `purityBudget |G| (g / 4) M r F ≤ L`. Let the gates have positive
cost and diameter at most `t`. If a unitary circuit with the gate count `N` prepares from a product
state a unit vector with squared overlap at least `F > 0` with some unit vector of `W`, then
`L ^ 2 < 8 N (1 + r + t) ^ 2`. -/
theorem HasDressedCode.gate_count (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r)
    (hL : purityBudget (Fintype.card G) (g / 4) M r F ≤ L)
    (hp : ∀ b, 0 < Γ.cost b) (hd : CellDiameterLE (linkGeometry L) Γ t)
    (c : QuantumCircuit.UnitaryCircuit Γ (fun _ ↦ G))
    (f : TorusLink L L → G → ℂ) (hw : u.ofLp = c.op *ᵥ fun y ↦ ∏ i, f i (y i))
    (hu : ‖u‖ = 1) (hv : v ∈ W) (hv' : ‖v‖ = 1)
    (hF : 0 < F) (he : F ≤ ‖⟪u, v⟫_ℂ‖ ^ 2) :
    L ^ 2 < c.gateCount * (8 * (1 + (r + t)) ^ 2) := by
  have h' := (pureExcept_unitary hp hd c f hw r).necessary H hr hu hv hv' hF he
  linarith only [h', Nat.mul_le_mul_right L hL]

end LGT.AbelianFields

end
