/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.BranchFidelity

/-!
# Lower bounds on the gates used along one branch

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed, and `G` is nontrivial in the main results. `HasDressedCode W a b J h g M` means that `W` is
the span of `|G| ^ 2` orthonormal low-energy states of `twoFieldMatrix G L a b J h`, that along the
whole ray `(t a, b, J, t h)`, `0 < t ≤ 1`, the Hamiltonian has `|G| ^ 2` levels in some interval
`[e, e + g / 4]` and all others at least `e + g` (`HasRayGap` with `s = g / 4`), and that
`|a| + |b| + |J| + |h| ≤ M`.

Consider an adaptive circuit on the links, possibly with larger input spaces, and a sequence `z` of
measurement outcomes. Let the unit vector `u` be a multiple of the vector that this branch produces
from a product state. Suppose that `|⟨u, v⟩| ^ 2 ≥ F > 0` for some unit vector `v ∈ W`. With
`r ≥ testRadius (g / 4) M` and `B = purityBudget |G| (g / 4) M r F` we prove

    2 L ^ 2 < ∑ (gates of the branch) cutCharge r S + B L,

where `S` is the set of links of the gate and `cutCharge r S` is the smaller of `8 |S| (1 + r) ^ 2`
and `8 (1 + r + diam S) ^ 2`, or zero for gates on one link. In particular the total number of links
entering the gates, counted with multiplicity, is at least of order `L ^ 2`. The probability of the
branch does not enter, and it may be arbitrarily small.

For gates of diameter at most `t` and positive cost the output is a product across all balls of
radius `r` with at most `8 (1 + r + t) ^ 2` exceptions for each gate.

## Main definitions

* `LGT.AbelianFields.branchCharge`: the sum over the gates of a branch.

## Main results

* `LGT.AbelianFields.HasDressedCode.branch_work`, `LGT.AbelianFields.HasDressedCode.wire_work`: the
  lower bounds.
* `LGT.AbelianFields.pureExcept_gates`, `LGT.AbelianFields.pureExcept_unitary`: the number of
  exceptions in terms of the gate count.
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

/-- The sum of `cutCharge r S` over the gates along the branch `z`, where `S` is the set of links on
which the gate acts. -/
def branchCharge (r : ℕ) (c : QuantumCircuit.Circuit Γ K X (fun _ ↦ G)) (z : c.Index) : ℕ :=
  work (fun b ↦ cutCharge r (Γ.cell b)) c z

variable [Nontrivial G]

/-- **A lower bound in terms of the size and the diameter of the gates.** Let `G` be nontrivial,
`HasDressedCode W a b J h g M` and `r ≥ testRadius (g / 4) M`. Let the unit vector `u` be a multiple
of the output of the branch `z` for an input that is a product across the boundary of the ball of
radius `r` about every link outside `E`. If `|⟨u, v⟩| ^ 2 ≥ F > 0` for a unit vector `v ∈ W`, then
`2 L ^ 2 < |E| + branchCharge r c z + purityBudget |G| (g / 4) M r F * L`. -/
theorem HasDressedCode.branch_work (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r)
    (ev : QuantumCircuit.Interpretation K) (c : QuantumCircuit.Circuit Γ K X (fun _ ↦ G))
    (z : c.Index) (α : ℂ) (hw : u.ofLp = α • (c.kraus ev z *ᵥ w))
    (hE : ∀ o ∉ E, Factors X (testBlock L r o) w)
    (hu : ‖u‖ = 1) (hv : v ∈ W) (hv' : ‖v‖ = 1)
    (hF : 0 < F) (he : F ≤ ‖⟪u, v⟫_ℂ‖ ^ 2) :
    2 * L ^ 2 < E.card + branchCharge r c z +
      purityBudget (Fintype.card G) (g / 4) M r F * L := by
  have h1 : (covered (testBlock L r) c z).card ≤ branchCharge r c z :=
    covered_card_le (fun b ↦ crossed_le_charge r (Γ.cell b)) c z
  exact ((pureExcept_branch ev c z α hw hE).mono (Nat.add_le_add_left h1 E.card)).necessary
    H hr hu hv hv' hF he

/-- **A lower bound on the number of gate inputs.** Under the same hypotheses, for a product input,
let `N` be the sum over the gates of the branch of the numbers of links on which they act. Then
`2 L ^ 2 < 8 (1 + r) ^ 2 N + purityBudget |G| (g / 4) M r F * L`, whatever the diameters of the
gates. -/
theorem HasDressedCode.wire_work (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r)
    (ev : QuantumCircuit.Interpretation K) (c : QuantumCircuit.Circuit Γ K X (fun _ ↦ G))
    (z : c.Index) (α : ℂ) (f : ∀ i, X i → ℂ)
    (hw : u.ofLp = α • (c.kraus ev z *ᵥ fun y ↦ ∏ i, f i (y i)))
    (hu : ‖u‖ = 1) (hv : v ∈ W) (hv' : ‖v‖ = 1)
    (hF : 0 < F) (he : F ≤ ‖⟪u, v⟫_ℂ‖ ^ 2) :
    2 * L ^ 2 < work (fun b ↦ (Γ.cell b).card) c z * (8 * (1 + r) ^ 2) +
      purityBudget (Fintype.card G) (g / 4) M r F * L := by
  have h1 := covered_card_le (Γ := Γ) (C := testBlock L r)
    (w := fun b ↦ (Γ.cell b).card * (8 * (1 + r) ^ 2))
    (fun b ↦ crossed_sites r (Γ.cell b)) c z
  rw [work_mul] at h1
  exact ((pureExcept_product_branch ev c z α f hw r).mono h1).necessary H hr hu hv hv' hF he

omit [Nontrivial G] in
/-- Let all gates have positive cost and diameter at most `t`. The normalized output of any branch
of an adaptive circuit for a product input is pinned on all balls of radius `r` with at most
`8 (1 + r + t) ^ 2` exceptions for each gate. -/
theorem pureExcept_gates (hp : ∀ b, 0 < Γ.cost b) (hd : CellDiameterLE (linkGeometry L) Γ t)
    (ev : QuantumCircuit.Interpretation K) (c : QuantumCircuit.Circuit Γ K X (fun _ ↦ G))
    (z : c.Index) (α : ℂ) (f : ∀ i, X i → ℂ)
    (hw : u.ofLp = α • (c.kraus ev z *ᵥ fun y ↦ ∏ i, f i (y i))) (r : ℕ) :
    PureExcept u r (c.gateCount * (8 * (1 + (r + t)) ^ 2)) :=
  (pureExcept_product_branch ev c z α f hw r).mono
    (covered_gateCount_le (crossed_cost hp hd r) c z)

omit [Nontrivial G] in
/-- The same bound for the output of a unitary circuit on the links. -/
theorem pureExcept_unitary (hp : ∀ b, 0 < Γ.cost b) (hd : CellDiameterLE (linkGeometry L) Γ t)
    (c : QuantumCircuit.UnitaryCircuit Γ (fun _ ↦ G)) (f : TorusLink L L → G → ℂ)
    (hw : u.ofLp = c.op *ᵥ fun y ↦ ∏ i, f i (y i)) (r : ℕ) :
    PureExcept u r (c.gateCount * (8 * (1 + (r + t)) ^ 2)) := by
  rw [c.op_eq_smul_kraus default, Matrix.smul_mulVec] at hw
  exact pureExcept_gates hp hd QuantumCircuit.KrausGate.ev c.toCircuit default c.phase f hw r

end LGT.AbelianFields

end
