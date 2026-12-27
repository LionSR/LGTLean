/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PlaquetteTriples
import LGTLean.Realization.ConjugateLink
import LGTLean.Reduction.BandCovariance

/-!
# Charge conjugation of the pure gauge theory

Let `θ` be an endomorphism of a compact group of matrices with `D(θ g) = (D(g)⁻¹)ᵀ`, for `SU(N)` the
entrywise complex conjugation. The charge conjugation of the gauge field is the operator
`(C ψ)(U) = ψ(θ(U))` on the wave functions of the group elements of the links
(`LGT.YangMills.IsLinkBasis.IsFieldConjugation`). It is linear, not antilinear. It

* is an isometry with `C² = 1` and fixes the state without flux;
* preserves the gauge-invariant states and commutes with the electric energy;
* exchanges `tr U_p` and `tr U_p†` (`LGT.YangMills.IsLinkBasis.IsFieldConjugation.loopOperator`), so
  that it commutes with the magnetic energy if the couplings are real
  (`LGT.YangMills.IsLinkBasis.IsFieldConjugation.isEnergySymmetry`).

With fermions see `LGTLean/Examples/ChargeConjugation.lean`.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

section Lattice

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  {κ V E : Type*} [Fintype V] [Fintype E] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G}
  [IsProbabilityMeasure μ] {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {T : ι → lieAlgebra D₀} {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ}
  {θ : G →* G}

variable (V) in
/-- **The charge conjugation of the gauge field**: `(C ψ)(U) = ψ(θ(U))`, where the states are
identified with the square-integrable functions of the group elements of the links. -/
def IsLinkBasis.IsFieldConjugation (_hb : IsLinkBasis μ hD hU T b ev o c) (θ : G →* G)
    (C : ConfigL2 E κ →L[ℂ] ConfigL2 E κ) : Prop :=
  ∃ J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ),
    (∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ) ∧
      ∀ ψ, J (C ψ) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦ J ψ fun e ↦ θ (u e)

/-- A continuous surjective endomorphism preserves the measure on the configurations. -/
theorem measurePreserving_mapConfig [μ.IsMulLeftInvariant] (hθ : Continuous θ)
    (hs : Function.Surjective θ) : MeasurePreserving (fun (u : E → G) e ↦ θ (u e))
      (Measure.pi fun _ : E ↦ μ) (Measure.pi fun _ : E ↦ μ) := by
  have hμ : μ.IsHaarMeasure := by
    refine Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ ?_ ?_ ?_
    · simp
    · simp
    · simp
  exact measurePreserving_pi _ _ fun _ ↦ θ.measurePreserving hθ hs rfl

/-- **The charge conjugation exists** for a faithful representation. -/
theorem IsLinkBasis.exists_isFieldConjugation [DecidableEq V] [DecidableEq E]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hb : IsLinkBasis μ hD hU T b ev o c)
    (hinj : Function.Injective D₀) (Λ : Lattice V E) (hθ : Continuous θ)
    (hs : Function.Surjective θ) :
    ∃ C : ConfigL2 E κ →L[ℂ] ConfigL2 E κ, hb.IsFieldConjugation V θ C := by
  obtain ⟨J, hJ⟩ := hb.exists_waveIso (V := V) (E := E) hinj Λ
  refine ⟨(J.symm.toLinearIsometry.comp ((Lp.compMeasurePreservingₗᵢ ℂ _
    (measurePreserving_mapConfig (μ := μ) (E := E) hθ hs)).comp
      J.toLinearIsometry)).toContinuousLinearMap, J, hJ, fun ψ ↦ ?_⟩
  change J (J.symm (Lp.compMeasurePreserving _ _ (J ψ))) =ᵐ[_] _
  rw [J.apply_symm_apply]
  exact Lp.coeFn_compMeasurePreserving _ _

namespace IsLinkBasis.IsFieldConjugation

variable [μ.IsMulLeftInvariant] {hb : IsLinkBasis μ hD hU T b ev o c}
  {C : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hC : hb.IsFieldConjugation V θ C) (hθ : Continuous θ)
  (hs : Function.Surjective θ)

include hC hθ hs

theorem inner (ψ ψ' : ConfigL2 E κ) : ⟪C ψ, C ψ'⟫_ℂ = ⟪ψ, ψ'⟫_ℂ := by
  obtain ⟨J, -, h⟩ := hC
  have hm := measurePreserving_mapConfig (μ := μ) (E := E) hθ hs
  have h1 : ∀ ψ, J (C ψ) = Lp.compMeasurePreservingₗᵢ ℂ _ hm (J ψ) := fun ψ ↦
    Lp.ext ((h ψ).trans (Lp.coeFn_compMeasurePreserving _ _).symm)
  rw [← J.inner_map_map, h1, h1, LinearIsometry.inner_map_map, J.inner_map_map]

/-- `C² = 1`. -/
theorem apply_apply (hinv : ∀ g, θ (θ g) = g) (ψ : ConfigL2 E κ) : C (C ψ) = ψ := by
  obtain ⟨J, -, h⟩ := hC
  refine J.injective (Lp.ext ?_)
  filter_upwards [h (C ψ), (measurePreserving_mapConfig (μ := μ) (E := E) hθ
    hs).quasiMeasurePreserving.ae (h ψ)] with u h1 h2
  rw [h1, h2]
  simp only [hinv]

/-- The state without flux has a constant wave function, so `C` fixes it. -/
theorem vacuum : C (ketL2 fun _ ↦ o) = ketL2 fun _ ↦ o := by
  classical
  obtain ⟨J, hJ, h⟩ := hC
  refine J.injective (Lp.ext ?_)
  obtain ⟨r, hr⟩ := hb.vacuum
  have h1 : J (ketL2 fun _ ↦ o) = waveLp V E μ hD (configBasis b V E fun _ ↦ o) := by
    rw [← hJ, toL2_basis_eq_ketL2]
  have h2 : ∀ u : E → G, wave (configBasis b V E fun _ ↦ o) u = ∏ _e : E, r := fun u ↦ by
    rw [configBasis_eq_productState, wave_productState]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [hr]
    simp [Algebra.algebraMap_eq_smul_one]
  have h3 : J (ketL2 fun _ ↦ o) =ᵐ[Measure.pi fun _ : E ↦ μ] fun _ ↦ ∏ _e : E, r := by
    rw [h1]
    exact (coeFn_waveLp (μ := μ) hD _).trans (.of_forall h2)
  filter_upwards [h (ketL2 fun _ ↦ o), h3, (measurePreserving_mapConfig (μ := μ) (E := E) hθ
    hs).quasiMeasurePreserving.ae h3] with u k1 k2 k3
  rw [k1, k2, k3]

/-- **The charge conjugation preserves the gauge-invariant states.** -/
theorem apply_mem_invariantLinks [DecidableEq V] [DecidableEq E] [μ.IsOpenPosMeasure]
    {Λ : Lattice V E} {ψ : ConfigL2 E κ} (hψ : ψ ∈ invariantLinks b Λ) :
    C ψ ∈ invariantLinks b Λ := by
  obtain ⟨J, hJ, h⟩ := hC
  have hm := measurePreserving_mapConfig (μ := μ) (E := E) hθ hs
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  refine mem_invariantLinks.2 fun g ↦ J.injective (Lp.ext ?_)
  have h1 : J (linksGaugeL2 b Λ g (C ψ)) = CompactGroup.gaugeL2 μ Λ g (J (C ψ)) :=
    hb.waveIso_gauge hJ g _
  have h2 : CompactGroup.gaugeL2 μ Λ (θ ∘ g) (J ψ) = J ψ := by
    rw [← hb.waveIso_gauge hJ (θ ∘ g) ψ]
    exact congrArg J (mem_invariantLinks.1 hψ _)
  rw [h1]
  have h3 := CompactGroup.coeFn_gaugeL2 μ Λ (θ ∘ g) (J ψ)
  rw [h2] at h3
  filter_upwards [CompactGroup.coeFn_gaugeL2 μ Λ g (J (C ψ)),
    (CompactGroup.measurePreserving_gaugeAct μ Λ g⁻¹).quasiMeasurePreserving.ae (h ψ),
    hm.quasiMeasurePreserving.ae h3, h ψ] with u k1 k2 k3 k4
  have k5 : GroupElement.gaugeAct (Λ := Λ) g⁻¹ u =
      fun e ↦ (g (Λ.src e))⁻¹ * u e * g (Λ.dst e) := funext fun e ↦ by
    rw [GroupElement.gaugeAct, Pi.inv_apply, Pi.inv_apply, inv_inv]
  rw [k5] at k2
  rw [k1, k2, k4, k3]
  congr 1
  funext e
  simp only [map_mul, map_inv, Function.comp_apply]

/-- **The charge conjugation commutes with the electric energy.** -/
theorem electric [DecidableEq ι] (hT : IsColourBasis T) (hd : IsDualHom D₀ θ) (a : ℝ)
    {ψ w : ConfigL2 E κ} (hw : ∀ x, w x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * ψ x) (x : E → κ) :
    C w x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * C ψ x := by
  obtain ⟨J, hJ, h⟩ := hC
  refine hb.electric_of_productState (V := V) (Equiv.refl E)
    (fun y e ↦ dualLink hd (b (y e))) (fun y ↦ ?_) (fun y e ↦ ?_) a hw x
  · refine J.injective (Lp.ext ?_)
    rw [hJ]
    have h3 : J (ketL2 y) = waveLp V E μ hD (configBasis b V E y) := by
      classical
      rw [← hJ, toL2_basis_eq_ketL2]
    have h4 := (measurePreserving_mapConfig (μ := μ) (E := E) hθ hs).quasiMeasurePreserving.ae
      (coeFn_waveLp (μ := μ) hD (configBasis b V E y))
    filter_upwards [h (ketL2 y), h4, coeFn_waveLp (μ := μ) hD
      (productState V fun e ↦ dualLink hd (b (y e)))] with u k1 k2 k3
    rw [k1, h3, k2, k3, configBasis_eq_productState, wave_productState, wave_productState]
    rfl
  · have h1 := LinearMap.congr_fun (commute_dualLink_casimir hd hT).eq (b (y e))
    change dualLink hd (casimir T (b (y e))) = casimir T (dualLink hd (b (y e))) at h1
    change casimir T (dualLink hd (b (y e))) = _
    rw [← h1, hb.casimir_eq, map_smul]
    rfl

end IsLinkBasis.IsFieldConjugation

end Lattice

section Torus

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D₀ : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {L D : ℕ} [NeZero L] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D₀} {hU : ∀ g, D₀ g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D₀} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D₀)} {ev : κ → ℝ} {o : κ} {c : ℝ} {θ : G →* G}
  {hb : IsLinkBasis μ hD hU T b ev o c}
  {C : ConfigL2 ((Fin D → ZMod L) × Fin D) κ →L[ℂ] ConfigL2 ((Fin D → ZMod L) × Fin D) κ}
  (hC : hb.IsFieldConjugation (Fin D → ZMod L) θ C) (hθ : Continuous θ)
  (hs : Function.Surjective θ) (hd : IsDualHom D₀ θ)

include hC hθ hs hd

/-- **The charge conjugation exchanges the two orientations of a plaquette.** -/
theorem IsLinkBasis.IsFieldConjugation.loopOperator (p : PlaquetteIndex L D) (s : Bool)
    (ψ : ConfigL2 ((Fin D → ZMod L) × Fin D) κ) :
    C (hb.loopOperator (orientedSteps p s) ψ) = hb.loopOperator (orientedSteps p !s) (C ψ) := by
  obtain ⟨J, hJ, h⟩ := hC
  refine J.injective (Lp.ext ?_)
  filter_upwards [h (hb.loopOperator (orientedSteps p s) ψ), h ψ,
    (measurePreserving_mapConfig (μ := μ) (E := (Fin D → ZMod L) × Fin D) hθ
      hs).quasiMeasurePreserving.ae (hb.coeFn_loopOperator_orientedSteps hJ p s ψ),
    hb.coeFn_loopOperator_orientedSteps hJ p (!s) (C ψ)] with u k1 k2 k3 k4
  rw [k1, k3, k4, k2]
  congr 1
  have h1 : (hypercubicSquares L D p).2.holonomy (fun e ↦ θ (u e)) =
      θ ((hypercubicSquares L D p).2.holonomy u) := Lattice.Path.holonomy_map θ u _
  have h2 : ∀ g, (D₀ (θ g)).trace = (D₀ g⁻¹).trace := fun g ↦ by
    rw [hd g, Matrix.trace_transpose]
  rw [plaquetteTrace, plaquetteTrace, h1]
  cases s <;> simp [orientedTrace, h2, ← map_inv]

/-- **The charge conjugation is a symmetry of the Hamiltonian** if the couplings are real. -/
theorem IsLinkBasis.IsFieldConjugation.isEnergySymmetry [μ.IsOpenPosMeasure] [DecidableEq ι]
    (hT : IsColourBasis T) (a : ℝ) {β : PlaquetteIndex L D → ℂ} (hβ : ∀ p, star (β p) = β p) :
    IsEnergySymmetry (fun x ↦ ∑ e, a * ev (x e)) (∑ p : PlaquetteIndex L D,
      hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps)
      (invariantLinks b (hypercubicTorus L D)) C := by
  have hm : ∀ ψ, C ((∑ p : PlaquetteIndex L D,
      hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) ψ) = (∑ p : PlaquetteIndex L D,
        hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (C ψ) := fun ψ ↦ by
    rw [_root_.sum_apply, _root_.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have h1 := hC.loopOperator hθ hs hd p false ψ
    have h2 := hC.loopOperator hθ hs hd p true ψ
    simp only [orientedSteps, Bool.false_eq_true, ite_false, ite_true, Bool.not_false,
      Bool.not_true] at h1 h2
    rw [IsLinkBasis.magneticOperator, _root_.add_apply, _root_.add_apply, _root_.smul_apply,
      _root_.smul_apply, _root_.smul_apply, _root_.smul_apply, map_add, map_smul, map_smul, h1, h2,
      hβ, add_comm]
  refine ⟨hC.inner hθ hs, fun w hw ↦ hC.apply_mem_invariantLinks hθ hs hw, fun ψ z hz x ↦ ?_⟩
  have h2 := hC.electric hθ hs hT hd a (ψ := ψ) (w := z - (∑ p : PlaquetteIndex L D,
    hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) ψ) (fun x ↦ by
      rw [lp.coeFn_sub, Pi.sub_apply, hz, add_sub_cancel_right]) x
  rw [map_sub, hm, lp.coeFn_sub, Pi.sub_apply] at h2
  exact sub_eq_iff_eq_add.1 h2

end Torus

end YangMills

end LGT

end
