/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.BranchFidelity

/-!
# Lower bounds on gate work along a successful branch

Every cell is charged the lesser of two bounds, one depending on its
number of sites and the other on its diameter. A branch may be selected
with arbitrarily small probability. The resource obstruction concerns
what must actually happen along that branch.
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

/-- Work needed to account for all affected centres on this branch. -/
def branchCharge (r : ℕ) (c : QuantumCircuit.Circuit Γ K X (fun _ ↦ G)) (z : c.Index) : ℕ :=
  work (fun b ↦ cutCharge r (Γ.cell b)) c z

variable [Nontrivial G]

/-- **A joint arity and diameter lower bound.** A product input allows
the exception set E to be empty. The cells may mix arbitrary diameters
on every branch. No assumption on the user's gate pricing is necessary. -/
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

/-- Diameter-independent lower bound on the total number of inputs to
gates, counting repeated participation. -/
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
theorem pureExcept_gates (hp : ∀ b, 0 < Γ.cost b) (hd : CellDiameterLE (linkGeometry L) Γ t)
    (ev : QuantumCircuit.Interpretation K) (c : QuantumCircuit.Circuit Γ K X (fun _ ↦ G))
    (z : c.Index) (α : ℂ) (f : ∀ i, X i → ℂ)
    (hw : u.ofLp = α • (c.kraus ev z *ᵥ fun y ↦ ∏ i, f i (y i))) (r : ℕ) :
    PureExcept u r (c.gateCount * (8 * (1 + (r + t)) ^ 2)) :=
  (pureExcept_product_branch ev c z α f hw r).mono
    (covered_gateCount_le (crossed_cost hp hd r) c z)

omit [Nontrivial G] in
theorem pureExcept_unitary (hp : ∀ b, 0 < Γ.cost b) (hd : CellDiameterLE (linkGeometry L) Γ t)
    (c : QuantumCircuit.UnitaryCircuit Γ (fun _ ↦ G)) (f : TorusLink L L → G → ℂ)
    (hw : u.ofLp = c.op *ᵥ fun y ↦ ∏ i, f i (y i)) (r : ℕ) :
    PureExcept u r (c.gateCount * (8 * (1 + (r + t)) ^ 2)) := by
  rw [c.op_eq_smul_kraus default, Matrix.smul_mulVec] at hw
  exact pureExcept_gates hp hd QuantumCircuit.KrausGate.ev c.toCircuit default c.phase f hw r

end LGT.AbelianFields

end
