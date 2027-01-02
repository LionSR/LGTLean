/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.GateCount
import LGTLean.Net.Crossing.Mixture

/-!
# Preparing the band by adaptive measurements

The probability estimate holds for arbitrary local ancilla dimensions,
unlimited classical branching and a finite mixture of product inputs.
Only the selected outcomes need obey the budget. No lower bound on
their total probability is imposed.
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

variable [Nontrivial G] {ρ : Matrix (Config X) (Config X) ℂ}

/-- **Postselection on an arbitrary set of outcomes.** The mass in the
band is bounded by the gate loss times the success probability. -/
theorem HasDressedCode.selected_weight (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r)
    (ev : QuantumCircuit.Interpretation K) (c : QuantumCircuit.Circuit Γ K X (fun _ ↦ G))
    (S : Finset c.Index) (hn : ∀ z ∈ S, (covered (testBlock L r) c z).card ≤ L ^ 2)
    (hρ : ProductMixture X ρ) :
    BandWeightLE W (gateLoss (Fintype.card G) (g / 4) M r L) (selectBranches ev c S ρ) := by
  refine BandWeightLE.of_branches (by unfold gateLoss crossingPrefactor; positivity)
    ev c S hρ ?_
  intro z hz α f u hw hu v hv hv'
  exact (pureExcept_product_branch ev c z α f hw r).gate_loss H hr (hn z hz) hu hv hv'

/-- **An adaptive channel from a separable state.** The output probability
is for the entire band. Cells may have arbitrary shape and unit or larger cost. -/
theorem HasDressedCode.channel_weight (H : HasDressedCode W a b J h g M)
    (hr : testRadius (g / 4) M ≤ r)
    (hp : ∀ b, 0 < Γ.cost b) (hd : CellDiameterLE (linkGeometry L) Γ t)
    (ev : QuantumCircuit.Interpretation K) (c : QuantumCircuit.Circuit Γ K X (fun _ ↦ G))
    (hn : c.gateCount * (8 * (1 + (r + t)) ^ 2) ≤ L ^ 2)
    (ht : c.Forall ev KrausFamily.IsTP) (hρ : ProductMixture X ρ) (htr : ρ.trace = 1) :
    (W.starProjectionMatrix * c.map ev ρ).trace.re ≤ gateLoss (Fintype.card G) (g / 4) M r L := by
  have h := H.selected_weight hr ev c univ (fun z _ ↦
    (covered_gateCount_le (crossed_cost hp hd r) c z).trans hn) hρ
  rw [selectBranches_univ] at h
  exact h.probability ((c.trace_map ev ht ρ).trans htr)

end LGT.AbelianFields

end
