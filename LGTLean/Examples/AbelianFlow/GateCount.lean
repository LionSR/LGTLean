/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.BranchWork

/-!
# Nearly exponential fidelity loss at low gate count

At every fixed positive fidelity and at arbitrary circuit depth, a
diameter budget t necessitates order L²/(1+t)² gates. If the number
of gates is below a fixed fraction of this scale the squared fidelity
is at most a constant times exp(-c L / (1 + log(1+L))).
The argument includes postselection on any nonzero branch.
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

/-- Positive rate depending on the spectral and interaction bounds and the test radius. -/
def gateRate (s M : ℝ) (r : ℕ) := crossingRate / packingCost s M r

theorem gateRate_pos (s M : ℝ) (r : ℕ) : 0 < gateRate s M r :=
  div_pos crossingRate_pos (by exact_mod_cast packingCost_pos s M r)

/-- Size-dependent upper bound on squared fidelity below the gate threshold. -/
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

theorem PureExcept.gate_loss (hP : PureExcept u r n) (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r) (hn : n ≤ L ^ 2)
    (hu : ‖u‖ = 1) (hv : v ∈ W) (hv' : ‖v‖ = 1) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ gateLoss (Fintype.card G) (g / 4) M r L := by
  refine (hP.overlap H hr (by positivity) ?_ hu hv hv').trans (gateLoss_le ..)
  have h : (0 : ℝ) < packingCost (g / 4) M r := by exact_mod_cast packingCost_pos (g / 4) M r
  rw [mul_comm _ (L : ℝ), mul_assoc, mul_div_cancel₀ _ h.ne']
  linarith only [show (n : ℝ) ≤ (L : ℝ) ^ 2 by exact_mod_cast hn]

/-- No ancilla-size or branch-probability dependence. The input may be
on arbitrary sites of larger local dimension, with the same gate geometry. -/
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

/-- **Unitary circuits of any depth.** Normalized superpositions in the
band are included, with one common threshold for all of them. -/
theorem HasDressedCode.gate_fidelity (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r)
    (hp : ∀ b, 0 < Γ.cost b) (hd : CellDiameterLE (linkGeometry L) Γ t)
    (c : QuantumCircuit.UnitaryCircuit Γ (fun _ ↦ G))
    (hn : c.gateCount * (8 * (1 + (r + t)) ^ 2) ≤ L ^ 2)
    (f : TorusLink L L → G → ℂ) (hw : u.ofLp = c.op *ᵥ fun y ↦ ∏ i, f i (y i))
    (hu : ‖u‖ = 1) (hv : v ∈ W) (hv' : ‖v‖ = 1) :
    ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ gateLoss (Fintype.card G) (g / 4) M r L :=
  (pureExcept_unitary hp hd c f hw r).gate_loss H hr hn hu hv hv'

/-- Fixed-overlap version with an explicit finite-size condition. -/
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
