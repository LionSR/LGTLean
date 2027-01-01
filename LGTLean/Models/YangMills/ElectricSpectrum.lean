/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PhysicalSpace
import LGTLean.Realization.ElectricEnergy
import LGTLean.Realization.RepresentativeFunctionsFourier
import LGTLean.Realization.SU2ElectricValues
import LGTLean.Realization.U1Irreps

/-!
# The spectral decomposition of the electric energy of the Yang–Mills Hamiltonian

The electric term `Σ_e a_e E_e²` of `LGT.YangMills.couplingHamiltonian` is defined on the algebraic
states, the polynomials in the link variables with values in the matter, through the quadratic
Casimir operator of the Lie algebra. `LGT.CompactGroup.electricEnergy` is defined by the projections
`Π_J(e)` onto the irreducible representations of the translations of the links, without a Lie
algebra. For a faithful representation the two agree: the closure of the electric term in
`L²(G^E; ℂ^m)` is

`Σ_e a_e Σ_J C₂(J) Π_J(e)`,

where `C₂(J)` is the value of the Casimir operator on the representation `J`
(`LGT.YangMills.closure_electric_eq_electricEnergy`). In particular the electric term is essentially
self-adjoint on the algebraic states for all real `a_e`, and the spectral projections of the
electric energy of a link are sums of the projections `Π_J(e)`, the electric operators of the
functions `d_J conj χ_J`. For `U(1)` and `SU(2)` the values `C₂(J)` are `m² / 2` and `j (j + 1)`
(`LGT.YangMills.closure_electric_circle`, `LGT.YangMills.closure_electric_specialUnitary_two`).

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, appendix `appe`, lines 552–564, take the
values `f_j` of the Casimir operator in `H_E = Σ_{x,k} f_j Π_j(x,k)`, as the square of the electric
field. The identity of the closures is not stated there.
-/

open Matrix ManyBody MeasureTheory Module
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactGroup

section General

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*}
  [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
  (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (hD : Continuous D)
  {Λ : Lattice V E} (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

omit [Fintype V] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] in
/-- The translation at the source end of a link translates the argument of the state. -/
theorem value_linkEmb_leftHom (e : E) (h : G) (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D))
    (u : E → G) :
    value u ((system Λ matter).linkEmb e (leftHom D h) x) =
      value (Function.update u e (h⁻¹ * u e)) x := by
  change (value u ∘ₗ LinearMap.lTensor _ (siteEnd e (leftHom D h))) x = _
  congr 1
  refine TensorProduct.ext' fun m l ↦ ?_
  have h1 : linkEval u ∘ₗ siteEnd e (leftHom D h) =
      linkEval (D := D) (Function.update u e (h⁻¹ * u e)) := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, siteEnd_tprod,
      linkEval_tprod]
    refine Finset.prod_congr rfl fun e' _ ↦ ?_
    rcases eq_or_ne e' e with rfl | he
    · simp only [Function.update_self]
      rfl
    · simp only [Function.update_of_ne he]
  rw [LinearMap.comp_apply, LinearMap.lTensor_tmul, value_tmul, value_tmul]
  exact congrArg (· • m) (LinearMap.congr_fun h1 l)

/-- **The translations of a link on the algebraic states and on `L²(G^E; ℂ^m)` agree.** -/
theorem linkShiftOp_stateL2 (e : E) (h : G) (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    linkShiftOp μ _ e (h, 1) (stateL2 bM μ hD x) =
      stateL2 bM μ hD ((system Λ matter).linkEmb e (leftHom D h) x) := by
  refine Lp.ext ((coeFn_linkShiftOp μ _ e _ _).trans ?_)
  have h1 := (measurePreserving_linkShift μ e h⁻¹ 1).quasiMeasurePreserving.ae_eq_comp
    (stateL2_ae bM μ hD x)
  filter_upwards [h1, stateL2_ae bM μ hD ((system Λ matter).linkEmb e (leftHom D h) x)]
    with u h1 h2
  rw [h2, components_eq_matterEquiv, value_linkEmb_leftHom]
  have h3 : linkShift e h⁻¹ 1 u = Function.update u e (h⁻¹ * u e) := by simp [linkShift]
  rw [Function.comp_apply, Function.comp_apply, h3] at h1
  simp only [mul_one]
  exact h1

variable [SecondCountableTopology G]

/-- **The averages of the translations of a link on the algebraic states and on `L²(G^E; ℂ^m)`
agree.** -/
theorem averageOp_stateL2 (e : E) (c : C(G, ℂ))
    (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    averageOp μ (isUnitaryRep_linkRep μ _ e) c (stateL2 bM μ hD x) =
      stateL2 bM μ hD ((system Λ matter).linkEmb e (leftAverage μ hD c) x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul m l =>
    induction l using PiTensorProduct.induction_on with
    | add l l' hl hl' => simp only [TensorProduct.tmul_add, map_add, hl, hl']
    | smul_tprod r f =>
      simp only [TensorProduct.tmul_smul, map_smul]
      congr 1
      let L : Space D →ₗ[ℂ] L2State E κM μ := (stateL2 bM μ hD) ∘ₗ
        (TensorProduct.mk ℂ (⨂[ℂ] v, MM v) (⨂[ℂ] _ : E, Space D) m) ∘ₗ
          (PiTensorProduct.tprod ℂ).toLinearMap f e
      have hK : ∀ K : Module.End ℂ (Space D), stateL2 bM μ hD ((system Λ matter).linkEmb e K
          (m ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ f)) = L (K (f e)) := fun K ↦ by
        change stateL2 bM μ hD (LinearMap.lTensor _ (siteEnd e K) _) = _
        rw [LinearMap.lTensor_tmul, siteEnd_tprod]
        rfl
      obtain ⟨κ, _, u, v, h⟩ := exists_apply_mul_eq (f e)
      have hi : ∀ k, Integrable (fun h ↦ c h * (u k).val h⁻¹) μ := fun k ↦
        (c.continuous.mul
          ((continuous hD (u k)).comp continuous_inv)).integrable_of_hasCompactSupport
            (.of_compactSpace _)
      rw [averageOp_apply, hK, leftAverage_eq_sum μ hD c h, map_sum]
      have h1 : ∀ h', c h' • linkRep μ _ e h' (stateL2 bM μ hD
          (m ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ f)) = ∑ k, (c h' * (u k).val h'⁻¹) • L (v k) :=
        fun h' ↦ by
          refine (congrArg (c h' • ·) ((linkShiftOp_stateL2 bM μ hD (Λ := Λ) matter e h' _).trans
            (hK _))).trans ?_
          rw [leftHom_eq_sum h, map_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, smul_smul]
      simp only [h1]
      rw [integral_finsetSum _ fun k _ ↦ (hi k).smul_const _]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [integral_smul_const, map_smul]

/-! ### The electric term -/

variable {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  (R : IrrepFamily G d)

/-- The projection `Π_J(e)` on the algebraic states. -/
theorem linkRepProj_stateL2 (e : E) (J : ι)
    (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (linkRepProj μ _ R e J).val (stateL2 bM μ hD x) = stateL2 bM μ hD
      ((system Λ matter).linkEmb e (leftAverage μ hD (isotypicCoeff R J)) x) :=
  averageOp_stateL2 bM μ hD matter e _ x

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {T : κ → lieAlgebra D} (hT : IsColourBasis T)
  (a : E → ℝ) {C₂ : ι → ℝ}
  (hC : ∀ J, casimir T * leftAverage μ hD (isotypicCoeff R J) =
    (C₂ J : ℂ) • leftAverage μ hD (isotypicCoeff R J))

include hT hC

/-- **The electric term acts on the algebraic states as `Σ_e a_e Σ_J C₂(J) Π_J(e)`.** The
representation `D` need not be faithful. -/
theorem stateL2_electric_mem_graph (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    (stateL2 bM μ hD x, stateL2 bM μ hD
      ((system Λ matter).electric (fun e ↦ (a e : ℂ) • casimir T) x)) ∈
        (electricEnergy μ _ R fun e J ↦ a e * C₂ J).graph := by
  rw [GaugeSystem.electric, LinearMap.sum_apply, map_sum]
  refine sum_mem_graph_electricEnergy_of_forall μ _ R fun e ↦ ?_
  rw [IsProjectionFamily.mem_graph_diagonal]
  intro J
  rw [linkRepProj_stateL2 bM μ hD (Λ := Λ) matter, linkRepProj_stateL2 bM μ hD (Λ := Λ) matter,
    ← mul_apply_eq_comp, ← map_mul, mul_smul_comm,
    ← (commute_leftAverage μ hD _ (commute_casimir_leftHom hT)).eq, hC, smul_smul, map_smul,
    LinearMap.smul_apply, map_smul]
  push_cast
  rfl

/-- **The electric term of the Yang–Mills Hamiltonian is the electric energy of the
representations**: for a faithful representation and all real `a_e` its closure is the self-adjoint
operator `Σ_e a_e Σ_J C₂(J) Π_J(e)`. The numbers `C₂(J)` exist and are unique and nonnegative by
`LGT.RepFunctions.existsUnique_casimir_mul_leftAverage` and
`LGT.RepFunctions.nonneg_of_casimir_mul_leftAverage`; that `G` is second countable follows from the
faithful representation (`LGT.RepFunctions.secondCountableTopology`). -/
theorem closure_electric_eq_electricEnergy (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hinj : Function.Injective D) :
    (operatorOn (stateL2 (E := E) bM μ hD)
      ((system Λ matter).electric fun e ↦ (a e : ℂ) • casimir T)).closure =
        electricEnergy μ _ R fun e J ↦ a e * C₂ J := by
  refine (isProjectionFamily_jointProj μ (EuclideanSpace ℂ (∀ v, κM v)) R
    (E := E)).closure_operatorOn_eq_diagonal
      (stateL2_electric_mem_graph bM μ hD matter R hT a hC) (denseRange_stateL2 bM μ hD hU hinj)
      fun j x ↦ IsProjectionFamily.jointProj_mem _ (fun e J y hy ↦ ?_) j _ ⟨x, rfl⟩
  obtain ⟨y, rfl⟩ := hy
  exact ⟨_, (linkRepProj_stateL2 bM μ hD (Λ := Λ) matter R e J y).symm⟩

omit hC in
/-- **The electric term is `Σ_e a_e Σ_J C₂(J) Π_J(e)` with numbers `C₂(J) ≥ 0`** that depend on the
group and its representation only, for all real `a_e`; in particular it is essentially self-adjoint
on the algebraic states. -/
theorem exists_closure_electric_eq_electricEnergy (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hinj : Function.Injective D) :
    ∃ C₂ : ι → ℝ, (∀ J, 0 ≤ C₂ J) ∧ ∀ a : E → ℝ,
      (operatorOn (stateL2 (E := E) bM μ hD)
        ((system Λ matter).electric fun e ↦ (a e : ℂ) • casimir T)).closure =
          electricEnergy μ _ R fun e J ↦ a e * C₂ J := by
  choose C₂ hC using fun J ↦ (existsUnique_casimir_mul_leftAverage μ hD R hU hinj hT J).exists
  exact ⟨C₂, fun J ↦ nonneg_of_casimir_mul_leftAverage μ hD R hU hinj hT (hC J),
    fun a ↦ closure_electric_eq_electricEnergy bM μ hD matter R hT a hC hU hinj⟩

omit hC [SecondCountableTopology G] in
/-- **The electric term is essentially self-adjoint on the algebraic states** of a faithful
representation, for all real `a_e`. For `a_e > 0` this is also
`LGT.YangMills.isSelfAdjoint_closure_stateL2` without a magnetic term. -/
theorem isSelfAdjoint_closure_electric (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hinj : Function.Injective D) :
    IsSelfAdjoint (operatorOn (stateL2 (E := E) bM μ hD)
      ((system Λ matter).electric fun e ↦ (a e : ℂ) • casimir T)).closure := by
  have := secondCountableTopology hD hinj
  obtain ⟨C₂, -, h⟩ := exists_closure_electric_eq_electricEnergy bM μ hD (Λ := Λ) matter
    (dualFamily (G := G)) hT hU hinj
  rw [h a]
  exact isSelfAdjoint_electricEnergy μ _ _ _

end General

/-! ### `U(1)` and `SU(2)` -/

section Examples

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*}
  [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) {Λ : Lattice V E}
  {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The electric term of `U(1)` Yang–Mills theory is `Σ_e (a_e / 2) Σ_m m² Π_m(e)`**, with the
projections `Π_m(e)` onto the electric flux `m` of the link, for all real `a_e`. The factor `1/2` is
the normalization `Tr T² = 1/2` of the generator of `U(1)`. -/
theorem closure_electric_circle
    {matter : ∀ v, Matter (CircleIrreps.zpowHom 1) (Module.End ℂ (MM v))}
    {T : κ → lieAlgebra (CircleIrreps.zpowHom 1)} (hT : IsColourBasis T) (a : E → ℝ) :
    (operatorOn (stateL2 (E := E) bM CircleIrreps.haarCircle (CircleIrreps.continuous_chargeRep _))
      ((system Λ matter).electric fun e ↦ (a e : ℂ) • casimir T)).closure =
        electricEnergy CircleIrreps.haarCircle _ CircleIrreps.chargeFamily
          fun e m ↦ a e * (m ^ 2 / 2) :=
  closure_electric_eq_electricEnergy bM CircleIrreps.haarCircle _ matter
    CircleIrreps.chargeFamily hT a
      (CircleIrreps.casimir_mul_leftAverage_chargeFamily CircleIrreps.haarCircle hT)
      (CircleIrreps.chargeRep_mem_unitaryGroup _) CircleIrreps.injective_zpowHom_one

attribute [local instance high] Subtype.instMeasurableSpace

/-- **The electric term of `SU(2)` Yang–Mills theory is `Σ_e a_e Σ_j j (j + 1) Π_j(e)`**, with the
projections `Π_j(e)` onto the representations `D^j`, `j = J / 2`, of the links, for all real `a_e`.
Source: arXiv:1710.11013, appendix `appe`, lines 552–564, where the operator is defined by the
right-hand side. -/
theorem closure_electric_specialUnitary_two
    {matter : ∀ v, Matter (specialUnitaryHom (Fin 2)) (Module.End ℂ (MM v))}
    {T : κ → lieAlgebra (specialUnitaryHom (Fin 2))} (hT : IsColourBasis T) (a : E → ℝ) :
    (operatorOn (stateL2 (E := E) bM SU2Irreps.haarSU2 continuous_specialUnitaryHom)
      ((system Λ matter).electric fun e ↦ (a e : ℂ) • casimir T)).closure =
        electricEnergy SU2Irreps.haarSU2 _ SU2Irreps.wignerFamily
          fun e J ↦ a e * (J * (J + 2) / 4) :=
  closure_electric_eq_electricEnergy bM SU2Irreps.haarSU2 continuous_specialUnitaryHom matter
    SU2Irreps.wignerFamily hT a (casimir_mul_leftAverage_wignerFamily hT) (fun g ↦ g.property.1)
      Subtype.val_injective

end Examples

end YangMills

end LGT

end
