/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.GateCount
import LGTLean.Net.Crossing.Mixture

/-!
# The weight in a band of states prepared with measurements

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed, and `G` is nontrivial in the main results. `HasDressedCode W a b J h g M` means that `W` is
the span of `|G| ^ 2` orthonormal low-energy states of `twoFieldMatrix G L a b J h`, that along the
whole ray `(t a, b, J, t h)`, `0 < t ≤ 1`, the Hamiltonian has `|G| ^ 2` levels in some interval
`[e, e + g / 4]` and all others at least `e + g` (`HasRayGap` with `s = g / 4`), and that
`|a| + |b| + |J| + |h| ≤ M`. Let `P` be the projection onto `W`.

Consider an adaptive circuit, in which gates may depend on earlier measurement outcomes, applied to
a finite mixture `ρ` of product states (`ProductMixture X ρ`). The input spaces at the links may
have any finite dimension. Let `r ≥ testRadius (g / 4) M`, and let `ε = gateLoss |G| (g / 4) M r L`,
which decays like `exp (-c L / (1 + log (1 + L)))`.

* Let `S` be a set of outcomes whose branches cut at most `L ^ 2` of the balls of radius `r` about
  the links. Let `ρ'` be the unnormalized output for these outcomes. Then `tr (P ρ') ≤ ε tr ρ'`:
  given that one of the outcomes in `S` occurs, the probability to find the state in `W` is at most
  `ε`.
* If all gates have positive cost and diameter at most `t`, the gate count `N` satisfies
  `8 N (1 + r + t) ^ 2 ≤ L ^ 2`, the circuit preserves the trace and `tr ρ = 1`, then the weight of
  the output in `W` is at most `ε`.

## Main results

* `LGT.AbelianFields.HasDressedCode.selected_weight`,
  `LGT.AbelianFields.HasDressedCode.channel_weight`.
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

/-- **Selecting a set of outcomes.** Let `G` be nontrivial, `HasDressedCode W a b J h g M` and
`r ≥ testRadius (g / 4) M`. Let `S` be a set of outcomes of an adaptive circuit whose branches cut
at most `L ^ 2` of the balls of radius `r`. For every finite mixture `ρ` of product states, the
output `ρ'` restricted to the outcomes in `S` satisfies
`Re tr (P ρ') ≤ gateLoss |G| (g / 4) M r L * Re tr ρ'`, where `P` is the projection onto `W`. -/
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

/-- **Trace preserving adaptive circuits.** Let `G` be nontrivial, `HasDressedCode W a b J h g M`
and `r ≥ testRadius (g / 4) M`. Let the gates have positive cost and diameter at most `t`, and let
the gate count `N` satisfy `8 N (1 + r + t) ^ 2 ≤ L ^ 2`. For a normalized finite mixture `ρ` of
product states, the output has weight at most `gateLoss |G| (g / 4) M r L` in `W`. -/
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
