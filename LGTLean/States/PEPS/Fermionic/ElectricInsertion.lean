/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import LGTLean.Realization.CompactIsotypic
import LGTLean.Realization.VectorIntegral
import LGTLean.States.PEPS.Fermionic.GaugedCompact
import LGTLean.States.PEPS.Fermionic.TransferGauge

/-!
# Electric operators as insertions on the virtual level

The electric operator `(X_c Ψ)(𝒢) = ∫ c(h) Ψ(𝒢[e ↦ h⁻¹ 𝒢(e)]) dμ(h)` of a link `e`
(`LGT.CompactGroup.electricOp`) translates the gauge field at the source end of the link. In the
gauged state the field of `e` enters only through the operator `𝒰_{𝒢(e)}(e) = V_{𝒢(e)⁻¹}(e)`, with
`V_h(e)` the action of the group on the virtual modes at the source of `e`
(`LGT.FermionicPEPS.sourceAct`), and `𝒰_{h⁻¹ g}(e) = 𝒰_g(e) V_h(e)`. Hence the electric operator is
an insertion on the virtual level,

`(X_c Ψ)(𝒢) = ∏_e ω(e) ∏_e 𝒰_{𝒢(e)}(e) V_c(e) ∏_x A(x) |Ω⟩`, `V_c(e) = ∫ c(h) V_h(e) dμ(h)`

(`LGT.FermionicPEPS.electricOp_gaugedStateL2`), for every `c ∈ L¹(G)` and every continuous
representation on the virtual modes. The operator `V_c(e)` is to the right of `𝒰`, it acts on the
state of the vertices. The statement is proved for an arbitrary vector in place of
`∏_x A(x) |Ω⟩`, so that it applies repeatedly, to products of electric operators of several links.

For `c = d_J conj χ_J` and unitary representations `V_c(e)` is the projection onto the part of the
Fock space on which `V(e)` is a multiple of `D^J` (`LGT.FermionicPEPS.sourceAverage_isotypicCoeff`).
All but finitely many of these projections vanish, since the Fock space has finite dimension.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, appendix `appe`, lines 552–564, for the
operators; the insertion is not in the source.

## Main definitions

* `LGT.FermionicPEPS.linkedStateL2` — the gauged state built on an arbitrary state of the vertices.
* `LGT.FermionicPEPS.sourceAverage` — the operator `V_c(e)`.
-/

open Matrix MeasureTheory ManyBody ManyBody.FibreL2
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LGT

namespace FermionicPEPS

open FermionFock GroupElement
open scoped FermionFock

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {n : V → Type*} {r s : E → Type*}
  [∀ x, Fintype (n x)] [∀ x, DecidableEq (n x)] [∀ e, Fintype (r e)] [∀ e, DecidableEq (r e)]
  [∀ e, Fintype (s e)] [∀ e, DecidableEq (s e)] {G : Type*} [Group G]
  {Λ : Lattice V E} {Dm : ∀ x, G →* Matrix (n x) (n x) ℂ}
  {Dout : ∀ e, G →* Matrix (r e) (r e) ℂ} {Din : ∀ e, G →* Matrix (s e) (s e) ℂ}

variable (n s) in
/-- **A translation of the field at the source of a link**: replacing `𝒢(e)` by `h⁻¹ 𝒢(e)` inserts
`V_h(e)` to the right of the gauging operators. -/
theorem gaugingOps_update_inv_mul (g : E → G) (e : E) (h : G) :
    gaugingOps (n := n) (s := s) Dout (Function.update g e (h⁻¹ * g e)) =
      gaugingOps Dout g * sourceAct n s Dout e h := by
  change modeAct _ = modeAct _ * modeAct _
  rw [← map_mul modeAct]
  congr 1
  refine Prod.ext (mul_one _).symm (Prod.ext (funext fun e' ↦ ?_) (mul_one _).symm)
  change Dout e' (Function.update g e (h⁻¹ * g e) e')⁻¹ =
    Dout e' (g e')⁻¹ * (Pi.mulSingle e (Dout e h) : ∀ e, Matrix (r e) (r e) ℂ) e'
  rcases eq_or_ne e' e with rfl | he
  · rw [Function.update_self, Pi.mulSingle_eq_same, _root_.mul_inv_rev, inv_inv, map_mul]
  · rw [Function.update_of_ne he, Pi.mulSingle_eq_of_ne he, mul_one]

variable [TopologicalSpace G] [IsTopologicalGroup G] (T : FermionicPEPS Λ Dm Dout Din)

omit [IsTopologicalGroup G] in
variable (n s) in
theorem continuous_sourceAct_apply (hDout : ∀ e, Continuous (Dout e)) (e : E)
    (v : Fock (Mode n r s)) : Continuous fun h ↦ sourceAct n s Dout e h v :=
  (continuous_modeAct_out v).comp ((continuous_mulSingle e).comp (hDout e))

variable [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] (hDout : ∀ e, Continuous (Dout e))

include hDout in
theorem memLp_linkProduct_gaugingOps (v : Fock (Mode n r s)) :
    MemLp (fun g ↦ T.linkProduct (gaugingOps Dout g v)) 2 (Measure.pi fun _ : E ↦ μ) :=
  (LinearMap.toContinuousLinearMap T.linkProduct).comp_memLp' (memLp_gaugingOps_apply μ hDout v 2)

/-- **The gauged state built on a state `v` of the vertices**: the class of
`𝒢 ↦ ∏_e ω(e) ∏_e 𝒰_{𝒢(e)}(e) v`, linear in `v`. For `v = ∏_x A(x) |Ω⟩` it is the gauged state. -/
def linkedStateL2 :
    Fock (Mode n r s) →ₗ[ℂ] Lp (Fock (Mode n r s)) 2 (Measure.pi fun _ : E ↦ μ) where
  toFun v := MemLp.toLp (fun g ↦ T.linkProduct (gaugingOps Dout g v))
    (T.memLp_linkProduct_gaugingOps μ hDout v)
  map_add' v w := (MemLp.toLp_congr (T.memLp_linkProduct_gaugingOps μ hDout (v + w))
    ((T.memLp_linkProduct_gaugingOps μ hDout v).add (T.memLp_linkProduct_gaugingOps μ hDout w))
      (.of_forall fun g ↦ by simp)).trans (MemLp.toLp_add _ _)
  map_smul' z v := (MemLp.toLp_congr (T.memLp_linkProduct_gaugingOps μ hDout (z • v))
    ((T.memLp_linkProduct_gaugingOps μ hDout v).const_smul z)
      (.of_forall fun g ↦ by simp)).trans (MemLp.toLp_const_smul z _)

theorem coeFn_linkedStateL2 (v : Fock (Mode n r s)) :
    T.linkedStateL2 μ hDout v =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun g ↦ T.linkProduct (gaugingOps Dout g v) :=
  MemLp.coeFn_toLp (T.memLp_linkProduct_gaugingOps μ hDout v)

theorem linkedStateL2_vertexProduct :
    T.linkedStateL2 μ hDout (T.vertexProduct 1) = T.gaugedStateL2 μ hDout :=
  rfl

variable (n s Dout) in
/-- **The average `V_c(e) = ∫ c(h) V_h(e) dμ(h)`** of the action of the group on the virtual modes
at the source of `e`. -/
def sourceAverage (e : E) (c : G → ℂ) : Module.End ℂ (Fock (Mode n r s)) :=
  vectorIntegral μ fun h ↦ c h • sourceAct n s Dout e h

omit [IsTopologicalGroup G] [IsProbabilityMeasure μ] in
include hDout in
theorem coordIntegrable_sourceAct (e : E) {c : G → ℂ} (hc : Integrable c μ) :
    CoordIntegrable μ fun h ↦ c h • sourceAct n s Dout e h := by
  have hF : Continuous fun h ↦ LinearMap.toContinuousLinearMap (sourceAct n s Dout e h) :=
    continuous_clm_apply.mpr fun v ↦ continuous_sourceAct_apply n s hDout e v
  refine Integrable.of_eval fun i ↦ ?_
  let φ : Module.Dual ℂ (Fock (Mode n r s) →L[ℂ] Fock (Mode n r s)) :=
    (Module.finBasis ℂ (Module.End ℂ (Fock (Mode n r s)))).coord i ∘ₗ
      ContinuousLinearMap.coeLM ℂ
  obtain ⟨h1, C, hC⟩ := CoordBounded.of_continuous hF φ
  refine (hc.mul_bdd h1.aestronglyMeasurable (.of_forall hC)).congr (.of_forall fun h ↦ ?_)
  change _ = (Module.finBasis ℂ (Module.End ℂ (Fock (Mode n r s)))).coord i _
  rw [map_smul, smul_eq_mul]
  rfl

omit [IsTopologicalGroup G] [IsProbabilityMeasure μ] in
include hDout in
theorem sourceAverage_apply (e : E) {c : G → ℂ} (hc : Integrable c μ) (v : Fock (Mode n r s)) :
    sourceAverage n s Dout μ e c v = ∫ h, c h • sourceAct n s Dout e h v ∂μ :=
  apply_vectorIntegral (coordIntegrable_sourceAct μ hDout e hc) (LinearMap.applyₗ v)

variable [μ.IsMulLeftInvariant]

/-- A translation at the source end of a link acts on the state of the vertices. -/
theorem linkShiftOp_linkedStateL2 (e : E) (h : G) (v : Fock (Mode n r s)) :
    CompactGroup.linkShiftOp μ (Fock (Mode n r s)) e (h, 1) (T.linkedStateL2 μ hDout v) =
      T.linkedStateL2 μ hDout (sourceAct n s Dout e h v) := by
  refine Lp.ext ?_
  filter_upwards [translateOp_toLp _
      (CompactGroup.measurePreserving_linkShift μ e h⁻¹ (1 : G))
      ((LinearMap.toContinuousLinearMap T.linkProduct).comp_memLp'
        (memLp_gaugingOps_apply μ hDout v 2)),
    T.coeFn_linkedStateL2 μ hDout (sourceAct n s Dout e h v)] with g h1 h2
  rw [h2]
  refine h1.trans ?_
  change T.linkProduct (gaugingOps Dout (Function.update g e (h⁻¹ * g e * 1)) v) = _
  rw [mul_one, gaugingOps_update_inv_mul, mul_apply_eq_comp]

variable [SecondCountableTopology G]

/-- **An electric operator acts on the state of the vertices** by the average of the action on the
virtual modes at the source of the link. -/
theorem electricOp_linkedStateL2 (e : E) {c : G → ℂ} (hc : Integrable c μ)
    (v : Fock (Mode n r s)) :
    (CompactGroup.electricOp μ (Fock (Mode n r s)) e c hc).val (T.linkedStateL2 μ hDout v) =
      T.linkedStateL2 μ hDout (sourceAverage n s Dout μ e c v) := by
  have h1 : Integrable (fun h ↦ c h • sourceAct n s Dout e h v) μ :=
    (coordIntegrable_sourceAct μ hDout e hc).apply (LinearMap.applyₗ v)
  rw [CompactGroup.electricOp_apply, sourceAverage_apply μ hDout e hc]
  refine Eq.trans ?_ ((LinearMap.toContinuousLinearMap
    (T.linkedStateL2 μ hDout)).integral_comp_comm h1)
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  dsimp only
  rw [linkShiftOp_linkedStateL2]
  exact (map_smul (T.linkedStateL2 μ hDout) _ _).symm

/-- **The electric operator `∫ c(h) Θᴸ_h dμ(h)` of a link in the gauged state** is the insertion of
`V_c(e) = ∫ c(h) V_h(e) dμ(h)` between the gauging operators and the operators of the vertices. -/
theorem electricOp_gaugedStateL2 (e : E) {c : G → ℂ} (hc : Integrable c μ) :
    (CompactGroup.electricOp μ (Fock (Mode n r s)) e c hc).val (T.gaugedStateL2 μ hDout) =
      T.linkedStateL2 μ hDout (sourceAverage n s Dout μ e c (T.vertexProduct 1)) :=
  T.electricOp_linkedStateL2 μ hDout e hc _

/-- The electric operator in the gauged state, for almost every background field. -/
theorem coeFn_electricOp_gaugedStateL2 (e : E) {c : G → ℂ} (hc : Integrable c μ) :
    (CompactGroup.electricOp μ (Fock (Mode n r s)) e c hc).val (T.gaugedStateL2 μ hDout)
      =ᵐ[Measure.pi fun _ : E ↦ μ] fun g ↦ T.linkProduct (gaugingOps Dout g
        (sourceAverage n s Dout μ e c (T.vertexProduct 1))) := by
  rw [electricOp_gaugedStateL2]
  exact T.coeFn_linkedStateL2 μ hDout _

/-- The matrix element of an electric operator in the gauged state as an average over the gauge
field of matrix elements between Fock states, without an integral over the translations. -/
theorem inner_electricOp_gaugedStateL2 (e : E) {c : G → ℂ} (hc : Integrable c μ) :
    ⟪T.gaugedStateL2 μ hDout, (CompactGroup.electricOp μ (Fock (Mode n r s)) e c hc).val
        (T.gaugedStateL2 μ hDout)⟫_ℂ =
      ∫ g, fockInner _ (T.backgroundState g) (T.linkProduct (gaugingOps Dout g
        (sourceAverage n s Dout μ e c (T.vertexProduct 1)))) ∂Measure.pi fun _ : E ↦ μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [T.coeFn_electricOp_gaugedStateL2 μ hDout e hc,
    (T.memLp_backgroundState μ hDout 2).coeFn_toLp] with g h1 h2
  rw [h1, gaugedStateL2, h2, inner_eq_fockInner]

/-! ### Irreducible representations -/

variable (n s Dout) in
/-- The action on the virtual modes at the source of a link, by bounded operators. -/
def sourceRep (e : E) : G →* (Fock (Mode n r s) →L[ℂ] Fock (Mode n r s)) :=
  (Module.End.toContinuousLinearMap (𝕜 := ℂ) (Fock (Mode n r s)) :
    Module.End ℂ (Fock (Mode n r s)) →* _).comp (sourceAct n s Dout e)

omit [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] in
variable (n s) in
/-- For unitary matrices the action on the virtual modes at the source of a link is a unitary
representation on the Fock space. -/
theorem isUnitaryRep_sourceRep (hDout : ∀ e, Continuous (Dout e))
    (hU : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ) (e : E) :
    CompactGroup.IsUnitaryRep (sourceRep n s Dout e) where
  continuous_apply v := continuous_sourceAct_apply n s hDout e v
  norm_apply_le h v := (norm_apply_eq_of_fockInner (K := sourceAct n s Dout e h) (fun u v ↦ by
    rw [← fockInner_star_left, star_sourceAct hU, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,
      map_one, one_apply_eq_self]) v).le

omit [IsTopologicalGroup G] [SecondCountableTopology G] [μ.IsMulLeftInvariant] in
/-- For a continuous coefficient function the insertion is the average of the unitary
representation on the Fock space. -/
theorem sourceAverage_eq_averageOp (hU : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ) (e : E)
    (c : C(G, ℂ)) (v : Fock (Mode n r s)) :
    sourceAverage n s Dout μ e c v =
      CompactGroup.averageOp μ (isUnitaryRep_sourceRep n s hDout hU e) c v :=
  sourceAverage_apply μ hDout e
    (c.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) v

omit [IsTopologicalGroup G] [SecondCountableTopology G] [μ.IsMulLeftInvariant] in
/-- **For `c = d_J conj χ_J` the insertion is the projection** onto the part of the Fock space on
which the group acts at the source of `e` by a multiple of `D^J`. -/
theorem sourceAverage_isotypicCoeff {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)]
    [∀ J, DecidableEq (d J)] (R : CompactGroup.IrrepFamily G d)
    (hU : ∀ e g, Dout e g ∈ unitaryGroup (r e) ℂ) (e : E) (J : ι) (v : Fock (Mode n r s)) :
    sourceAverage n s Dout μ e (CompactGroup.isotypicCoeff R J) v =
      CompactGroup.isotypicProj μ (isUnitaryRep_sourceRep n s hDout hU e) R J v :=
  sourceAverage_eq_averageOp μ hDout hU e _ v

end FermionicPEPS

end LGT

end
