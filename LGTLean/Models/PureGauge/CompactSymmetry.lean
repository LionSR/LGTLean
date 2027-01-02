/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.CompactPotential
import LGTLean.Models.PureGauge.TwoFieldSymmetry

/-!
# The symmetries of a lattice and nearly lowest vectors for a compact group

The theory in two fields of a compact group on a finite lattice, in the coordinates of a Hilbert
basis of `L²` of a link (`LGTLean/Models/PureGauge/CompactPotential.lean`).

* `LGT.CompactGroup.placeOp_twoFieldOp`: **a symmetry of the lattice preserves the energy.**
* `LGT.CompactGroup.norm_twoFieldOp_sub_sq_le`: **a unit vector with an energy of at most `E₀ + η`,
  `E₀` the infimum, satisfies `‖H f - E₀ f‖² ≤ C η`, `C` the sum of all couplings.**
-/

open Finset Function MeasureTheory ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT.CompactGroup

open FluxTail GroupElement PlacedL2 TwoFieldSymmetry

variable {G κ : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (b : HilbertBasis κ ℂ (Lp ℂ 2 μ)) {B : Set G}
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
theorem placeOp_nearlyFlat (hB : MeasurableSet B) (p : P) : placeOp σ.link.toEmbedding
    (coordOp b E (nearlyFlat μ Λ plaq B p).starProjection) =
      coordOp b E (nearlyFlat μ Λ plaq B (σ.square p)).starProjection := by
  refine (coordOp_supportedL2 b (η := σ.link.toEmbedding)
    (S := {U | (plaq p).2.holonomy U ∈ B}) (measurable_holonomy _ hB)).symm.trans ?_
  have h1 : {U : E → G | U ∘ σ.link.toEmbedding ∈ {U : E → G | (plaq p).2.holonomy U ∈ B}} =
      {U | (plaq (σ.square p)).2.holonomy U ∈ B} := by
    ext U
    change (plaq p).2.holonomy (U ∘ σ.link) ∈ B ↔ _
    rw [σ.holonomy_eq]
    exact Iff.rfl
  rw [h1]
  rfl

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [BorelSpace G] [μ.IsMulLeftInvariant] [DecidableEq E] in
/-- A permutation of the excitations. -/
theorem placeOp_excitedOp {ι : Type*} [Fintype ι] (τ : Equiv.Perm E) (s : Equiv.Perm ι) (x : ℝ)
    (N : ι → Submodule ℂ (Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)))
    [∀ i, (N i).HasOrthogonalProjection] (h : ∀ i, placeOp τ.toEmbedding
      (coordOp b E (N i).starProjection) = coordOp b E (N (s i)).starProjection) :
    placeOp τ.toEmbedding (coordOp b E ((x : ℂ) • excitedOp N)) =
      coordOp b E ((x : ℂ) • excitedOp N) := by
  rw [← sum_one_sub_placeOp, ← sum_one_sub_coordOp]
  simp only [h]
  exact Equiv.sum_comp s fun i ↦ (x : ℂ) • (1 - coordOp b E (N i).starProjection)

/-- **A symmetry of the lattice preserves the energy.** -/
theorem placeOp_twoFieldOp (hB : MeasurableSet B) (a c J h : ℝ) : placeOp σ.link.toEmbedding
    (coordOp b E (twoFieldOp μ Λ plaq B a c J h)) =
      coordOp b E (twoFieldOp μ Λ plaq B a c J h) := by
  have h1 : ∀ S T, coordOp b E (S + T) = coordOp b E S + coordOp b E T :=
    map_add (StarAlgHom.ofClass (coordOp b E))
  rw [twoFieldOp, h1, h1, h1, map_add, map_add, map_add,
    placeOp_excitedOp b σ.link σ.link a _ (placeOp_fluxFree b σ),
    placeOp_excitedOp b σ.link σ.square c _ (placeOp_nearlyFlat b σ hB),
    placeOp_excitedOp b σ.link σ.vertex J _ (placeOp_chargeFree b σ),
    placeOp_excitedOp b σ.link σ.link h _ (placeOp_nearlyAligned b σ hB)]

/-! ### Nearly lowest vectors -/

omit [SecondCountableTopology G] in
theorem isSymmetric_twoFieldOp (a c J h : ℝ) :
    (twoFieldOp μ Λ plaq B a c J h).toLinearMap.IsSymmetric := by
  have h1 : ∀ x : ℝ, (starRingEnd ℂ) (x : ℂ) = x := Complex.conj_ofReal
  exact ((isSymmetric_excitedOp.smul (h1 a)).add (isSymmetric_excitedOp.smul (h1 c))).add
    ((isSymmetric_excitedOp.smul (h1 J)).add (isSymmetric_excitedOp.smul (h1 h)))

omit [SecondCountableTopology G] in
/-- **A vector with nearly the lowest energy is nearly an eigenvector.** -/
theorem norm_twoFieldOp_sub_sq_le {a c J h C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hJ : 0 ≤ J)
    (hh : 0 ≤ h) (hC0 : 0 < C) (hC : a * Fintype.card E + c * Fintype.card P +
      (J * Fintype.card V + h * Fintype.card E) ≤ C) {η : ℝ}
    {f : Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)} (hf : ‖f‖ = 1)
    (hη : twoFieldForm μ Λ plaq B a c J h f ≤ lowestEnergy μ Λ plaq B ⊤ a c J h + η) :
    ‖twoFieldOp μ Λ plaq B a c J h f - (lowestEnergy μ Λ plaq B ⊤ a c J h : ℂ) • f‖ ^ 2 ≤
      C * η := by
  have h0 := twoFieldForm_nonneg (μ := μ) (Λ := Λ) (plaq := plaq) (B := B) ha hc hJ hh
  have h1 := norm_sub_smul_sq_le (isSymmetric_twoFieldOp (μ := μ) (Λ := Λ) (plaq := plaq) (B := B)
    a c J h) (lowestValue_nonneg h0) hC0 (fun x ↦ by
      rw [re_inner_twoFieldOp]
      exact lowestValue_mul_le (W := ⊤) h0 trivial) (fun x ↦ by
      rw [re_inner_twoFieldOp, twoFieldForm]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (sq_nonneg ‖x‖))
      have e1 := mul_excitedForm_le (fluxFree (E := E) μ) ha x
      have e2 := mul_excitedForm_le (nearlyFlat μ Λ plaq B) hc x
      have e3 := mul_excitedForm_le (chargeFree μ Λ) hJ x
      have e4 := mul_excitedForm_le (nearlyAligned (E := E) μ B) hh x
      linarith) f
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ hC0.le)
  rw [re_inner_twoFieldOp, hf, one_pow, mul_one]
  exact sub_le_iff_le_add'.2 hη

end LGT.CompactGroup

end
