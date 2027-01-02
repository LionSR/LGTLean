/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.CompactPotential
import LGTLean.Models.PureGauge.TwoFieldSymmetry

/-!
# The symmetries of a lattice for a compact group

The theory in two fields of a compact group on a finite lattice, in the coordinates of a Hilbert
basis of `L²` of a link (`LGTLean/Models/PureGauge/CompactPotential.lean`).

`LGT.CompactGroup.placeOp_weightedOp`: **a symmetry of the lattice preserves the energy.**
-/

open Finset Function MeasureTheory ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT.CompactGroup

open FluxTail GroupElement PlacedL2 TwoFieldSymmetry

variable {G κ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (b : HilbertBasis κ ℂ (Lp ℂ 2 μ))
  {w : G → ℝ} {B : Set G}
  {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {Λ : Lattice V E} {plaq : P → Σ x, Λ.Path x x} (σ : LatticeSymmetry G Λ plaq)

/-! ### Symmetries -/

omit [SecondCountableTopology G] [Fintype V] [DecidableEq V] [Fintype P] in
theorem placeOp_fluxFree (e : E) : placeOp σ.link.toEmbedding
    (coordOp b E (fluxFree μ e).starProjection) =
      coordOp b E (fluxFree μ (σ.link e)).starProjection :=
  (coordOp_invariantL2 b (η := σ.link.toEmbedding) _ _ (fun k U ↦ funext fun e' ↦ by
    change (Pi.mulSingle (σ.link e) k : E → G) (σ.link e') * U (σ.link e') =
      (Pi.mulSingle e k : E → G) e' * U (σ.link e')
    simp only [Pi.mulSingle_apply, σ.link.injective.eq_iff]) fun _ _ s hs ↦
      (hs (σ.link.surjective s)).elim).symm

omit [SecondCountableTopology G] [Fintype V] [DecidableEq E] [Fintype P] in
theorem placeOp_chargeFree (v : V) : placeOp σ.link.toEmbedding
    (coordOp b E (chargeFree μ Λ v).starProjection) =
      coordOp b E (chargeFree μ Λ (σ.vertex v)).starProjection :=
  (coordOp_invariantL2 b (η := σ.link.toEmbedding) _ _ (fun k U ↦ funext fun e' ↦ by
    change gaugeAct (Pi.mulSingle (σ.vertex v) k) U (σ.link e') =
      gaugeAct (Pi.mulSingle v k) (U ∘ σ.link) e'
    simp only [gaugeAct, σ.src_link, σ.dst_link, Pi.mulSingle_apply, σ.vertex.injective.eq_iff,
      comp_apply]) fun _ _ s hs ↦ (hs (σ.link.surjective s)).elim).symm

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [BorelSpace G] [μ.IsMulLeftInvariant] [Fintype V] [DecidableEq V] [DecidableEq E] [Fintype P] in
theorem placeOp_nearlyAligned (hB : MeasurableSet B) (e : E) : placeOp σ.link.toEmbedding
    (coordOp b E (nearlyAligned μ B e).starProjection) =
      coordOp b E (nearlyAligned μ B (σ.link e)).starProjection :=
  (coordOp_supportedL2 b (η := σ.link.toEmbedding) (measurable_pi_apply e hB)).symm

omit [CompactSpace G] [μ.IsMulLeftInvariant] [Fintype V] [DecidableEq V] [DecidableEq E]
  [Fintype P] in
theorem placeOp_holonomyWeight (hw : IsWeight w) (p : P) : placeOp σ.link.toEmbedding
    (coordOp b E (holonomyWeight μ Λ plaq w p)) =
      coordOp b E (holonomyWeight μ Λ plaq w (σ.square p)) := by
  refine (coordOp_eq_placeOp b (η := σ.link.toEmbedding) (.id _) (.id _) (fun U ↦ rfl)
    (fun _ _ _ ↦ rfl) (φ := fun U ↦ (w ((plaq p).2.holonomy U) : ℂ))
      (fun f ↦ coeFn_weightL2 (hw.comp (measurable_holonomy _)) f) fun f ↦ ?_).symm
  filter_upwards [coeFn_weightL2 (hw.comp (measurable_holonomy (plaq (σ.square p)).2)) f] with U hU
  rw [holonomyWeight, hU]
  change _ = (w ((plaq p).2.holonomy (U ∘ σ.link)) : ℂ) * f U
  rw [σ.holonomy_eq]

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsMulLeftInvariant] [DecidableEq E] in
/-- A permutation of the cells. -/
theorem placeOp_sum_one_sub {ι : Type*} [Fintype ι] (τ : Equiv.Perm E) (s : Equiv.Perm ι) (x : ℝ)
    (T : ι → Lp ℂ 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))
    (h : ∀ i, placeOp τ.toEmbedding (coordOp b E (T i)) = coordOp b E (T (s i))) :
    placeOp τ.toEmbedding (coordOp b E ((x : ℂ) • ∑ i, (1 - T i))) =
      coordOp b E ((x : ℂ) • ∑ i, (1 - T i)) := by
  rw [← sum_one_sub_placeOp, ← sum_one_sub_coordOp]
  simp only [h]
  exact Equiv.sum_comp s fun i ↦ (x : ℂ) • (1 - coordOp b E (T i))

/-- **A symmetry of the lattice preserves the energy.** -/
theorem placeOp_weightedOp (hw : IsWeight w) (hB : MeasurableSet B) (a c J h : ℝ) :
    placeOp σ.link.toEmbedding (coordOp b E (weightedOp μ Λ plaq w B a c J h)) =
      coordOp b E (weightedOp μ Λ plaq w B a c J h) := by
  have h1 : ∀ S T, coordOp b E (S + T) = coordOp b E S + coordOp b E T :=
    map_add (StarAlgHom.ofClass (coordOp b E))
  have e1 := placeOp_sum_one_sub b σ.link σ.link a (fun e ↦ (fluxFree μ e).starProjection)
    (placeOp_fluxFree b σ)
  have e2 := placeOp_sum_one_sub b σ.link σ.square c _ (placeOp_holonomyWeight b σ hw)
  have e3 := placeOp_sum_one_sub b σ.link σ.vertex J (fun v ↦ (chargeFree μ Λ v).starProjection)
    (placeOp_chargeFree b σ)
  have e4 := placeOp_sum_one_sub b σ.link σ.link h (fun e ↦ (nearlyAligned μ B e).starProjection)
    (placeOp_nearlyAligned b σ hB)
  rw [weightedOp, h1, h1, h1, map_add, map_add, map_add]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) e1 e2) (congrArg₂ (· + ·) e3 e4)

end LGT.CompactGroup

end
