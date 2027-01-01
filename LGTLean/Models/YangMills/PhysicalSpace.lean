/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.HilbertSpace
import LGTLean.Realization.CompactLatticeL2
import LGTLean.Realization.RepresentativeFunctionsDense
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# The physical Hilbert space of a lattice gauge theory with a compact gauge group

The Hilbert space of the lattice gauge theory of a compact group `G` with matter is `L²(G^E; ℂ^m)`.
A gauge transformation `h : V → G` acts on it by

`(Θ_h ψ)(u) = (⨂_v ρ_v(h_v)) ψ(h_{src e}⁻¹ u_e h_{dst e})`  (`LGT.YangMills.gaugeStateL2`),

and the **physical Hilbert space** is the closed subspace of the `ψ` with `Θ_h ψ = ψ` for all `h`
(`LGT.YangMills.physicalStateL2`). This file compares it with the algebraic states, which are the
polynomials in the entries of `D(u_e)` and their conjugates, for a continuous unitary matrix
representation `D` of `G`.

* **Density**: if `D` is injective, the algebraic states are dense in `L²(G^E; ℂ^m)`
  (`LGT.YangMills.denseRange_stateL2`). If `G` is Hausdorff and there is at least one link and one
  state of the matter, this is an equivalence (`LGT.YangMills.denseRange_stateL2_iff`).
* **Density of the gauge-invariant states**: for injective `D` the closure of the gauge-invariant
  algebraic states is the physical Hilbert space
  (`LGT.YangMills.topologicalClosure_map_physical_eq_physicalStateL2`). For arbitrary `D` it is the
  intersection of the physical Hilbert space with the closure of the algebraic states
  (`LGT.YangMills.topologicalClosure_map_physical_eq_inf`).

The second statement is not formal, since a dense subspace need not have a dense intersection with a
closed one. Every algebraic state lies in a finite-dimensional space of algebraic states that is
invariant under the gauge transformations and their adjoints
(`LGT.YangMills.cutoffStates`). The orthogonal projection onto such a space commutes with the gauge
transformations, so it maps gauge-invariant vectors to gauge-invariant algebraic states. No average
over the gauge group is taken; for this reason the representations `ρ_v` of the matter need be
neither continuous nor unitary.

For the pure gauge theory in the basis of all irreducible representations, instead of the
polynomials of one representation, the same is proved in
`LGTLean/Realization/CompactLatticeL2.lean`.

Source: the link space `L²(G)` and the physical states are those of E. Zohar, M. Burrello,
arXiv:1409.3085v2, lines 76–110 and 356–370, which does not discuss density.
-/

open Matrix ManyBody MeasureTheory
open scoped TensorProduct InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions

/-! ### Two lemmas without gauge theory -/

/-- **The orthogonal projection onto a subspace that is invariant under an operator and its adjoint
maps fixed vectors of the operator to fixed vectors.** -/
theorem apply_starProjection_eq_of_adjoint {𝓗 : Type*} [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] (K : Submodule ℂ 𝓗) [K.HasOrthogonalProjection] (A : 𝓗 →L[ℂ] 𝓗)
    (hA : ∀ x ∈ K, A x ∈ K) (hA' : ∀ x ∈ K, ∃ y ∈ K, ∀ ψ, ⟪A ψ, x⟫_ℂ = ⟪ψ, y⟫_ℂ) {ψ : 𝓗}
    (hψ : A ψ = ψ) : A (K.starProjection ψ) = K.starProjection ψ := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hA _ (K.starProjection_apply_mem ψ)) fun x hx ↦ ?_).symm
  obtain ⟨y, hy, h⟩ := hA' x hx
  have h' : ψ - A (K.starProjection ψ) = A (ψ - K.starProjection ψ) := by rw [map_sub, hψ]
  rw [h', h, K.starProjection_inner_eq_zero _ _ hy]

/-- A finite left-invariant measure that is positive on open sets of a compact group is right
invariant. -/
theorem isMulRightInvariant_of_isFiniteMeasure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] : μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have : μ.IsHaarMeasure := {}
    have h := Measure.isMulInvariant_eq_smul_of_compactSpace (μ.map (· * g)) μ
    have hu := congrArg (fun m : Measure G ↦ m Set.univ) h
    simp only [Measure.map_apply (measurable_mul_const g) MeasurableSet.univ, Set.preimage_univ,
      _root_.smul_apply, ENNReal.smul_def, smul_eq_mul] at hu
    have h0 : μ Set.univ ≠ 0 := isOpen_univ.measure_ne_zero μ Set.univ_nonempty
    have h1 : ((Measure.haarScalarFactor (μ.map (· * g)) μ : NNReal) : ENNReal) = 1 := by
      refine (ENNReal.mul_left_inj h0 (measure_ne_top μ _)).1 ?_
      rw [one_mul]
      exact hu.symm
    rw [h, ENNReal.coe_eq_one.1 h1, one_smul]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)] {κM : V → Type*}
  [∀ v, Fintype (κM v)] (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

/-! ### The matter in the orthonormal basis -/

/-- The states of the matter in the coordinates of the product basis. -/
def matterEquiv : (⨂[ℂ] v, MM v) ≃ₗ[ℂ] EuclideanSpace ℂ (∀ v, κM v) :=
  (Basis.piTensorProduct bM).equivFun ≪≫ₗ (WithLp.linearEquiv 2 ℂ _).symm

/-- An operator of the matter in the coordinates of the product basis. -/
def matterOp (A : Module.End ℂ (⨂[ℂ] v, MM v)) :
    EuclideanSpace ℂ (∀ v, κM v) →L[ℂ] EuclideanSpace ℂ (∀ v, κM v) :=
  LinearMap.toContinuousLinearMap ((matterEquiv bM).conj A)

@[simp]
theorem matterOp_matterEquiv (A : Module.End ℂ (⨂[ℂ] v, MM v)) (m : ⨂[ℂ] v, MM v) :
    matterOp bM A (matterEquiv bM m) = matterEquiv bM (A m) := by
  simp [matterOp, LinearEquiv.conj_apply]

omit [DecidableEq V] in
theorem components_eq_matterEquiv (ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) (u : E → G) :
    components bM ψ u = matterEquiv bM (value u ψ) := rfl

/-! ### Finite-dimensional spaces of algebraic states -/

section Cutoff

variable [DecidableEq E] {Λ : Lattice V E} (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

variable (MM E) in
/-- **The algebraic states with the functions of every link in `F`.** -/
def cutoffStates (F : Submodule ℂ (Space D)) :
    Submodule ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :=
  LinearMap.range (LinearMap.lTensor (⨂[ℂ] v, MM v) (PiTensorProduct.map fun _ : E ↦ F.subtype))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem tmul_tprod_mem_cutoffStates {F : Submodule ℂ (Space D)} (m : ⨂[ℂ] v, MM v)
    {f : E → Space D} (hf : ∀ e, f e ∈ F) :
    m ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ f ∈ cutoffStates E MM F :=
  ⟨m ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ fun e ↦ ⟨f e, hf e⟩, by
    rw [LinearMap.lTensor_tmul, PiTensorProduct.map_tprod]; rfl⟩

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- A property of the states of a cutoff that is additive may be tested on products. -/
theorem cutoffStates_induction {F : Submodule ℂ (Space D)}
    {p : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) → Prop}
    (add : ∀ x y, p x → p y → p (x + y))
    (tmul : ∀ m (f : E → Space D), (∀ e, f e ∈ F) → p (m ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ f))
    {x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hx : x ∈ cutoffStates E MM F) : p x := by
  obtain ⟨y, rfl⟩ := hx
  induction y with
  | add y z hy hz => rw [map_add]; exact add _ _ hy hz
  | tmul m l =>
    induction l using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [LinearMap.lTensor_tmul, map_smul, PiTensorProduct.map_tprod, ← TensorProduct.smul_tmul]
      exact tmul _ _ fun e ↦ (f e).property
    | add l l' hl hl' => rw [TensorProduct.tmul_add, map_add]; exact add _ _ hl hl'

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem cutoffStates_mono {F F' : Submodule ℂ (Space D)} (h : F ≤ F') :
    cutoffStates E MM F ≤ cutoffStates E MM F' := fun _ hx ↦
  cutoffStates_induction (fun _ _ ↦ add_mem)
    (fun m _ hf ↦ tmul_tprod_mem_cutoffStates m fun e ↦ h (hf e)) hx

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- Every algebraic state lies in a cutoff. -/
theorem exists_mem_cutoffStates [Finite E] (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    ∃ F : Submodule ℂ (Space D), IsCutoff F ∧ x ∈ cutoffStates E MM F := by
  have := Fintype.ofFinite E
  have hadd : ∀ x y : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D),
      (∃ F : Submodule ℂ (Space D), IsCutoff F ∧ x ∈ cutoffStates E MM F) →
      (∃ F : Submodule ℂ (Space D), IsCutoff F ∧ y ∈ cutoffStates E MM F) →
      ∃ F : Submodule ℂ (Space D), IsCutoff F ∧ x + y ∈ cutoffStates E MM F := by
    rintro x y ⟨F, hF, hx⟩ ⟨F', hF', hy⟩
    exact ⟨F ⊔ F', hF.sup hF', add_mem (cutoffStates_mono le_sup_left hx)
      (cutoffStates_mono le_sup_right hy)⟩
  induction x with
  | add x y hx hy => exact hadd _ _ hx hy
  | tmul m l =>
    induction l using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      obtain ⟨F, hF, -, h⟩ := exists_isCutoff Finset.univ f
      rw [← TensorProduct.smul_tmul]
      exact ⟨F, hF, tmul_tprod_mem_cutoffStates _ fun e ↦ h e (Finset.mem_univ e)⟩
    | add l l' hl hl' => rw [TensorProduct.tmul_add]; exact hadd _ _ hl hl'

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem finiteDimensional_cutoffStates [Finite V] [Finite E] [∀ v, Module.Finite ℂ (MM v)]
    {F : Submodule ℂ (Space D)} (hF : IsCutoff F) :
    FiniteDimensional ℂ (cutoffStates E MM F) := by
  have := hF.finite
  exact LinearMap.finiteDimensional_range _

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- The operators of the matter preserve a cutoff. -/
theorem rTensor_mem_cutoffStates {F : Submodule ℂ (Space D)} (A : Module.End ℂ (⨂[ℂ] v, MM v))
    {x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hx : x ∈ cutoffStates E MM F) :
    A.rTensor _ x ∈ cutoffStates E MM F :=
  cutoffStates_induction (p := fun x ↦ A.rTensor _ x ∈ cutoffStates E MM F)
    (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun m f hf ↦ tmul_tprod_mem_cutoffStates (A m) hf) hx

/-- The gauge transformations preserve a cutoff. -/
theorem gauge_mem_cutoffStates {F : Submodule ℂ (Space D)} (hF : IsCutoff F) (h : V → G)
    {x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hx : x ∈ cutoffStates E MM F) :
    ((system Λ matter).gauge h : Module.End ℂ _) x ∈ cutoffStates E MM F := by
  refine cutoffStates_induction
    (p := fun x ↦ ((system Λ matter).gauge h : Module.End ℂ _) x ∈ cutoffStates E MM F)
    (fun x y hx hy ↦ by rw [map_add]; exact add_mem hx hy)
    (fun m f hf ↦ ?_) hx
  have h1 : ((system Λ matter).gauge h : Module.End ℂ _) (m ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ f) =
      ((matterSystem matter).gauge h : Module.End ℂ _) m ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ
        fun e ↦ leftHom D (h (Λ.src e)) (rightHom D (h (Λ.dst e)) (f e)) :=
    value_ext fun u ↦ by
      rw [value_gauge, value_tmul_tprod, value_tmul_tprod, map_smul]
      rfl
  rw [h1]
  exact tmul_tprod_mem_cutoffStates _ fun e ↦ hF.leftHom_mem _ _ (hF.rightHom_mem _ _ (hf e))

end Cutoff

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [CompactSpace G] (μ : Measure G) [IsFiniteMeasure μ]

/-! ### Density of the algebraic states -/

/-- **The algebraic states are dense in `L²(G^E; ℂ^m)`**, for a faithful continuous unitary matrix
representation of a compact group and every finite measure on it. -/
theorem denseRange_stateL2 (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hinj : Function.Injective D) : DenseRange (stateL2 (E := E) bM μ hD) := by
  classical
  have := metrizableSpace hD hinj
  have := secondCountableTopology hD hinj
  -- a continuous scalar function times a vector of the basis
  let c : (∀ v, κM v) → C(E → G, ℂ) →L[ℂ] L2State E κM μ := fun m ↦
    (ContinuousMap.toLp 2 (Measure.pi fun _ : E ↦ μ) ℂ).comp
      (ContinuousLinearMap.compLeftContinuous ℂ (E → G)
        (ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single m (1 : ℂ))))
  have hc : ∀ m F, c m F ∈ (LinearMap.range (stateL2 (E := E) bM μ hD)).topologicalClosure :=
    fun m F ↦ by
      refine (denseRange_linkContinuousMap (E := E) hD hU hinj).induction_on (p := fun F ↦
        c m F ∈ (LinearMap.range (stateL2 (E := E) bM μ hD)).topologicalClosure) F
        ((Submodule.isClosed_topologicalClosure _).preimage (c m).continuous) fun l ↦
          Submodule.le_topologicalClosure _
            ⟨(Basis.piTensorProduct bM m) ⊗ₜ[ℂ] l, Lp.ext ?_⟩
      refine (stateL2_ae bM μ hD _).trans (.trans (.of_forall fun u ↦ ?_)
        (ContinuousMap.coeFn_toLp _ _).symm)
      have h1 : components bM ((Basis.piTensorProduct bM m) ⊗ₜ[ℂ] l) u =
          linkEval u l • EuclideanSpace.single m (1 : ℂ) := by
        ext m'
        simp only [components, value_tmul, map_smul, Module.Basis.coord_apply,
          Module.Basis.repr_self, PiLp.smul_apply, PiLp.single_apply, Finsupp.single_apply, eq_comm]
      exact h1
  have hrange : (LinearMap.range (stateL2 (E := E) bM μ hD)).topologicalClosure = ⊤ := by
    refine (Submodule.eq_top_iff').2 fun ψ ↦ ?_
    refine (ContinuousMap.toLp_denseRange (EuclideanSpace ℂ (∀ v, κM v))
      (Measure.pi fun _ : E ↦ μ) ℂ (p := 2) ENNReal.ofNat_ne_top).induction_on (p := fun ψ ↦
        ψ ∈ (LinearMap.range (stateL2 (E := E) bM μ hD)).topologicalClosure) ψ
      (Submodule.isClosed_topologicalClosure _) fun F ↦ ?_
    let Fm : (∀ v, κM v) → C(E → G, ℂ) := fun m ↦
      ⟨fun u ↦ F u m, by fun_prop⟩
    have hF : ContinuousMap.toLp 2 (Measure.pi fun _ : E ↦ μ) ℂ F = ∑ m, c m (Fm m) := by
      simp only [c, ContinuousLinearMap.comp_apply]
      rw [← map_sum]
      congr 1
      ext u m
      simp [Fm, Finset.sum_apply, Pi.single_apply]
    rw [hF]
    exact Submodule.sum_mem _ fun m _ ↦ hc m _
  rw [DenseRange, ← LinearMap.coe_range, Submodule.dense_iff_topologicalClosure_eq_top]
  exact hrange

/-- **The density of the algebraic states characterizes the faithful representations** of a compact
Hausdorff group, on a lattice with at least one link, for matter with at least one state. -/
theorem denseRange_stateL2_iff [T2Space G] [Nonempty E] [∀ v, Nonempty (κM v)]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] (hD : Continuous D)
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ) :
    DenseRange (stateL2 (E := E) bM μ hD) ↔ Function.Injective D := by
  classical
  refine ⟨fun hd ↦ (injective_iff_map_eq_one D).2 fun g hg ↦ ?_, denseRange_stateL2 bM μ hD hU⟩
  by_contra hne
  -- the left translation of all links by `g` fixes the algebraic states
  let φ : (E → G) → E → G := fun u e ↦ g * u e
  have hφ : MeasurePreserving φ (Measure.pi fun _ : E ↦ μ) (Measure.pi fun _ : E ↦ μ) :=
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_mul_left μ g
  have hinv : D g⁻¹ = 1 := by
    have h2 := map_mul D g g⁻¹
    rwa [mul_inv_cancel, map_one, hg, Matrix.one_mul, eq_comm] at h2
  have hf : ∀ (f : Space D) h, f.val (g * h) = f.val h := fun f h ↦ by
    have h1 : leftTranslate g⁻¹ = AlgHom.id ℂ (Space D) :=
      algHom_ext (fun a b ↦ ext fun h ↦ by simp [hg]) fun a b ↦ ext fun h ↦ by simp [hinv]
    simpa using congrArg (fun A : Space D →ₐ[ℂ] Space D ↦ (A f).val h) h1
  have hval : ∀ (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) u,
      value (φ u) x = value u x := fun x u ↦ by
    have h1 : value (D := D) (N := ⨂[ℂ] v, MM v) (φ u) = value u := by
      refine TensorProduct.ext' fun m l ↦ ?_
      have h2 : linkEval (D := D) (φ u) = linkEval u :=
        PiTensorProduct.ext (MultilinearMap.ext fun f ↦ by simp [φ, hf])
      rw [value_tmul, value_tmul, h2]
    rw [h1]
  have hfix : ∀ ψ : L2State E κM μ, Lp.compMeasurePreserving φ hφ ψ = ψ := fun ψ ↦ by
    refine hd.induction_on (p := fun ψ ↦ Lp.compMeasurePreserving φ hφ ψ = ψ) ψ
      (isClosed_eq (Lp.isometry_compMeasurePreserving hφ).continuous continuous_id) fun x ↦ ?_
    refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ hφ).trans ?_)
    refine (hφ.quasiMeasurePreserving.ae_eq_comp (stateL2_ae bM μ hD x)).trans
      (.trans (.of_forall fun u ↦ ?_) (stateL2_ae bM μ hD x).symm)
    simp only [Function.comp_apply, components, hval]
  -- a function of one link that distinguishes `g` from `1`
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := g))
    (isClosed_singleton (x := (1 : G))) (Set.disjoint_singleton.2 hne)
  obtain ⟨e⟩ := ‹Nonempty E›
  let m : ∀ v, κM v := fun v ↦ Classical.arbitrary _
  let F : (E → G) → EuclideanSpace ℂ (∀ v, κM v) := fun u ↦
    EuclideanSpace.single m (f (u e) : ℂ)
  have hFm : MemLp F 2 (Measure.pi fun _ : E ↦ μ) := by
    refine MemLp.of_eval_piLp fun m' ↦ ?_
    have hmeas : Measurable fun u : E → G ↦ (f (u e) : ℂ) :=
      (Complex.continuous_ofReal.comp f.continuous).measurable.comp (measurable_pi_apply e)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (Complex.continuous_ofReal.comp f.continuous).continuousOn
    have h1 : MemLp (fun u : E → G ↦ (f (u e) : ℂ)) 2 (Measure.pi fun _ : E ↦ μ) :=
      MemLp.of_bound hmeas.aestronglyMeasurable C (.of_forall fun u ↦ hC _ (Set.mem_univ _))
    by_cases h : m' = m
    · subst h
      simpa [F] using h1
    · simp [F, h]
  have h1 := hfix (hFm.toLp F)
  rw [Lp.toLp_compMeasurePreserving hFm hφ, MemLp.toLp_eq_toLp_iff] at h1
  have h2 : ∀ᵐ u ∂Measure.pi fun _ : E ↦ μ, u e ∉ {x | f (g * x) ≠ f x} := by
    filter_upwards [h1] with u hu
    have h3 := congrArg (fun w : EuclideanSpace ℂ (∀ v, κM v) ↦ w m) hu
    simpa [F, φ] using h3
  have hopen : IsOpen {x | f (g * x) ≠ f x} :=
    isOpen_ne_fun (f.continuous.comp (continuous_const_mul g)) f.continuous
  have h4 : μ {x | f (g * x) ≠ f x} = 0 := by
    have h5 := congrArg (fun ν : Measure G ↦ ν {x | f (g * x) ≠ f x})
      (Measure.pi_map_eval (fun _ : E ↦ μ) e)
    have h7 : (Measure.pi fun _ : E ↦ μ).map (Function.eval e) {x | f (g * x) ≠ f x} =
        (Measure.pi fun _ : E ↦ μ) (Function.eval e ⁻¹' {x | f (g * x) ≠ f x}) :=
      Measure.map_apply (measurable_pi_apply e) hopen.measurableSet
    simp only [h7, _root_.smul_apply, smul_eq_mul] at h5
    have h6 : (Measure.pi fun _ : E ↦ μ) (Function.eval e ⁻¹' {x | f (g * x) ≠ f x}) = 0 := by
      simpa [ae_iff] using h2
    rw [h6, eq_comm, mul_eq_zero] at h5
    exact h5.resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ ↦
      isOpen_univ.measure_ne_zero μ Set.univ_nonempty)
  have h5 : f (g * 1) = f 1 := by
    by_contra h6
    exact hopen.measure_ne_zero μ ⟨1, h6⟩ h4
  rw [mul_one, hf0 (Set.mem_singleton g), hf1 (Set.mem_singleton (1 : G))] at h5
  norm_num at h5

/-! ### The gauge group on `L²(G^E; ℂ^m)` -/

variable [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [DecidableEq E] {Λ : Lattice V E}
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
variable (Λ) in
/-- The gauge transformations of the configurations preserve the measure. -/
theorem measurePreserving_gaugeAct (h : V → G) :
    MeasurePreserving (GroupElement.gaugeAct (Λ := Λ) h) (Measure.pi fun _ : E ↦ μ)
      (Measure.pi fun _ : E ↦ μ) :=
  have := isMulRightInvariant_of_isFiniteMeasure μ
  CompactGroup.measurePreserving_gaugeAct μ Λ h

omit [DecidableEq V] [DecidableEq E] in
variable (κM Λ) in
/-- The translation `ψ(u) ↦ ψ(h⁻¹ · u)` of the configurations by a gauge transformation. -/
def translateL2 (h : V → G) : L2State E κM μ →ₗᵢ[ℂ] L2State E κM μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (GroupElement.gaugeAct (Λ := Λ) h⁻¹)
    (measurePreserving_gaugeAct μ Λ h⁻¹)

variable (Λ) in
/-- **A gauge transformation on `L²(G^E; ℂ^m)`**:
`(Θ_h ψ)(u) = (⨂_v ρ_v(h_v)) ψ(h_{src e}⁻¹ u_e h_{dst e})`. It is unitary if the matter is. -/
def gaugeStateL2 (h : V → G) : L2State E κM μ →L[ℂ] L2State E κM μ :=
  ((matterOp bM ((matterSystem matter).gauge h)).compLpL 2 (Measure.pi fun _ : E ↦ μ)).comp
    (translateL2 κM μ Λ h).toContinuousLinearMap

omit [DecidableEq E] in
theorem gaugeStateL2_ae (h : V → G) (ψ : L2State E κM μ) :
    gaugeStateL2 bM μ Λ matter h ψ =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun u ↦ matterOp bM ((matterSystem matter).gauge h)
        (ψ fun e ↦ (h (Λ.src e))⁻¹ * u e * h (Λ.dst e)) := by
  filter_upwards [(matterOp bM ((matterSystem matter).gauge h)).coeFn_compLpL
    (translateL2 κM μ Λ h ψ), Lp.coeFn_compMeasurePreserving ψ
      (measurePreserving_gaugeAct μ Λ h⁻¹)] with u h1 h2
  refine h1.trans (congrArg _ (h2.trans ?_))
  rw [Function.comp_apply]
  congr 1
  funext e
  simp [GroupElement.gaugeAct]

variable {hD : Continuous D}

/-- **The gauge transformations of the algebraic states and of `L²` agree.** -/
theorem gaugeStateL2_stateL2 (h : V → G)
    (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    gaugeStateL2 bM μ Λ matter h (stateL2 bM μ hD x) =
      stateL2 bM μ hD (((system Λ matter).gauge h : Module.End ℂ _) x) := by
  refine Lp.ext ((gaugeStateL2_ae bM μ matter h _).trans ?_)
  have h1 := (measurePreserving_gaugeAct μ Λ h⁻¹).quasiMeasurePreserving.ae_eq_comp
    (stateL2_ae bM μ hD x)
  filter_upwards [h1, stateL2_ae bM μ hD (((system Λ matter).gauge h : Module.End ℂ _) x)]
    with u h1 h2
  have h3 : GroupElement.gaugeAct (Λ := Λ) h⁻¹ u =
      fun e ↦ (h (Λ.src e))⁻¹ * u e * h (Λ.dst e) := by
    funext e
    simp [GroupElement.gaugeAct]
  rw [Function.comp_apply, Function.comp_apply, h3] at h1
  rw [h1, h2, components_eq_matterEquiv, components_eq_matterEquiv, matterOp_matterEquiv,
    value_gauge]

omit [DecidableEq E] in
/-- **The adjoint of a gauge transformation preserves the algebraic states with the functions of
the links in a cutoff.** -/
theorem exists_adjoint_gaugeStateL2 {F : Submodule ℂ (Space D)} (hF : IsCutoff F) (h : V → G)
    {x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} (hx : x ∈ cutoffStates E MM F) :
    ∃ y ∈ cutoffStates E MM F, ∀ ψ : L2State E κM μ,
      ⟪gaugeStateL2 bM μ Λ matter h ψ, stateL2 bM μ hD x⟫_ℂ = ⟪ψ, stateL2 bM μ hD y⟫_ℂ := by
  classical
  let A := matterOp bM ((matterSystem matter).gauge h : Module.End ℂ (⨂[ℂ] v, MM v))
  -- the adjoint of the operator of the matter
  let B : Module.End ℂ (⨂[ℂ] v, MM v) := (matterEquiv bM).symm.conj (A.adjoint : _ →ₗ[ℂ] _)
  have hB : ∀ m, matterEquiv bM (B m) = A.adjoint (matterEquiv bM m) := fun m ↦ by
    simp [B, LinearEquiv.conj_apply]
  let y := ((system Λ matter).gauge h⁻¹ : Module.End ℂ _)
    (((((matterSystem matter).gauge h : Module.End ℂ (⨂[ℂ] v, MM v)) * B)).rTensor _ x)
  have hy : ∀ u, value (GroupElement.gaugeAct (Λ := Λ) h⁻¹ u) y = B (value u x) := fun u ↦ by
    rw [value_gauge, value_rTensor]
    have h1 : (fun e ↦ (h⁻¹ (Λ.src e))⁻¹ * GroupElement.gaugeAct (Λ := Λ) h⁻¹ u e *
        h⁻¹ (Λ.dst e)) = u := by
      funext e
      simp [GroupElement.gaugeAct, mul_assoc]
    rw [h1, ← mul_apply_eq_comp, ← mul_assoc, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one,
      Units.val_one, one_mul]
  refine ⟨y, gauge_mem_cutoffStates matter hF _ (rTensor_mem_cutoffStates _ hx), fun ψ ↦ ?_⟩
  rw [← (translateL2 κM μ Λ h).inner_map_map ψ, L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [A.coeFn_compLpL (translateL2 κM μ Λ h ψ), stateL2_ae bM μ hD x,
    Lp.coeFn_compMeasurePreserving (stateL2 bM μ hD y) (measurePreserving_gaugeAct μ Λ h⁻¹),
    (measurePreserving_gaugeAct μ Λ h⁻¹).quasiMeasurePreserving.ae_eq_comp
      (stateL2_ae bM μ hD y)] with u h1 h2 h3 h4
  have h5 : (translateL2 κM μ Λ h (stateL2 bM μ hD y)) u = A.adjoint (components bM x u) := by
    refine (h3.trans h4).trans ?_
    rw [Function.comp_apply, components_eq_matterEquiv, hy, hB, components_eq_matterEquiv]
  rw [h5, ContinuousLinearMap.adjoint_inner_right, h2]
  exact congrArg (fun w ↦ ⟪w, components bM x u⟫_ℂ) h1

/-! ### The physical Hilbert space -/

variable (Λ) in
/-- **The physical Hilbert space**: the square integrable functions of the configuration, with
values in the states of the matter, that are fixed by every gauge transformation. -/
def physicalStateL2 : Submodule ℂ (L2State E κM μ) :=
  ⨅ h : V → G, LinearMap.eqLocus (gaugeStateL2 bM μ Λ matter h : _ →ₗ[ℂ] _) LinearMap.id

omit [DecidableEq E] in
theorem mem_physicalStateL2_iff {ψ : L2State E κM μ} :
    ψ ∈ physicalStateL2 bM μ Λ matter ↔ ∀ h, gaugeStateL2 bM μ Λ matter h ψ = ψ := by
  simp [physicalStateL2, Submodule.mem_iInf]

omit [DecidableEq E] in
/-- **A square integrable function is physical exactly when**
`(⨂_v ρ_v(h_v)) ψ(h_{src e}⁻¹ u_e h_{dst e}) = ψ(u)` for every gauge transformation `h` and almost
every configuration `u`. -/
theorem mem_physicalStateL2_iff_ae {ψ : L2State E κM μ} :
    ψ ∈ physicalStateL2 bM μ Λ matter ↔ ∀ h : V → G, ∀ᵐ u ∂Measure.pi fun _ : E ↦ μ,
      matterOp bM ((matterSystem matter).gauge h)
        (ψ fun e ↦ (h (Λ.src e))⁻¹ * u e * h (Λ.dst e)) = ψ u := by
  rw [mem_physicalStateL2_iff]
  refine forall_congr' fun h ↦ ⟨fun h1 ↦ ?_, fun h1 ↦ ?_⟩
  · have h2 := gaugeStateL2_ae bM μ (Λ := Λ) matter h ψ
    rw [h1] at h2
    exact h2.symm
  · exact Lp.ext ((gaugeStateL2_ae bM μ matter h ψ).trans h1)

omit [DecidableEq E] in
theorem isClosed_physicalStateL2 :
    IsClosed (physicalStateL2 bM μ Λ matter : Set (L2State E κM μ)) := by
  have h : (physicalStateL2 bM μ Λ matter : Set (L2State E κM μ)) =
      ⋂ h, {ψ | gaugeStateL2 bM μ Λ matter h ψ = ψ} := by
    ext ψ
    simp only [SetLike.mem_coe, mem_physicalStateL2_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [h]
  exact isClosed_iInter fun h ↦ isClosed_eq (gaugeStateL2 bM μ Λ matter h).continuous continuous_id

instance : CompleteSpace (physicalStateL2 bM μ Λ matter) :=
  (isClosed_physicalStateL2 bM μ matter).completeSpace_coe

omit [DecidableEq E] in
/-- Every algebraic state is determined by its square integrable function. -/
theorem stateL2_injective (hU : ∀ g, D g ∈ unitaryGroup n ℂ) :
    Function.Injective (stateL2 (E := E) bM μ hD) :=
  (injective_iff_map_eq_zero _).2 fun x hx ↦ by
    refine (latticeInner_self_eq_zero bM μ hD hU).1 ?_
    rw [← inner_stateL2 bM μ hD, hx, inner_zero_left]

/-- The square integrable function of a gauge-invariant algebraic state is physical. -/
theorem stateL2_mem_physicalStateL2 {x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)}
    (hx : x ∈ (system Λ matter).physical) :
    stateL2 bM μ hD x ∈ physicalStateL2 bM μ Λ matter :=
  (mem_physicalStateL2_iff bM μ matter).2 fun h ↦ by
    rw [gaugeStateL2_stateL2, ((system Λ matter).mem_physical_iff x).1 hx h]

/-- An algebraic state is gauge invariant exactly when its square integrable function is
physical. -/
theorem stateL2_mem_physicalStateL2_iff (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    {x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)} :
    stateL2 bM μ hD x ∈ physicalStateL2 bM μ Λ matter ↔ x ∈ (system Λ matter).physical := by
  rw [mem_physicalStateL2_iff, GaugeSystem.mem_physical_iff]
  refine forall_congr' fun h ↦ ?_
  rw [gaugeStateL2_stateL2, (stateL2_injective bM μ hU).eq_iff]

/-- **The closure of the gauge-invariant algebraic states** consists of the physical vectors in the
closure of the algebraic states, for every continuous unitary matrix representation of a compact
group and matter in arbitrary representations. -/
theorem topologicalClosure_map_physical_eq_inf (hU : ∀ g, D g ∈ unitaryGroup n ℂ) :
    ((system Λ matter).physical.map (stateL2 bM μ hD)).topologicalClosure =
      physicalStateL2 bM μ Λ matter ⊓
        (LinearMap.range (stateL2 (E := E) bM μ hD)).topologicalClosure := by
  refine le_antisymm (le_inf (Submodule.topologicalClosure_minimal _ ?_
    (isClosed_physicalStateL2 bM μ matter))
      (Submodule.topologicalClosure_mono LinearMap.map_le_range)) ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact stateL2_mem_physicalStateL2 bM μ matter hx
  rintro ψ ⟨hψ, hψ'⟩
  rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hψ'
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨x, rfl⟩, hxε⟩ := hψ' ε hε
  -- project onto a finite-dimensional space of algebraic states that contains `x`
  obtain ⟨F, hF, hxF⟩ := exists_mem_cutoffStates x
  have : ∀ v, Module.Finite ℂ (MM v) := fun v ↦ .of_basis (bM v)
  have := finiteDimensional_cutoffStates (E := E) (MM := MM) hF
  let K : Submodule ℂ (L2State E κM μ) := (cutoffStates E MM F).map (stateL2 bM μ hD)
  have hfix : ∀ h, gaugeStateL2 bM μ Λ matter h (K.starProjection ψ) = K.starProjection ψ :=
    fun h ↦ by
      refine apply_starProjection_eq_of_adjoint K _ ?_ ?_
        ((mem_physicalStateL2_iff bM μ matter).1 hψ h)
      · rintro _ ⟨y, hy, rfl⟩
        rw [gaugeStateL2_stateL2]
        exact ⟨_, gauge_mem_cutoffStates matter hF h hy, rfl⟩
      · rintro _ ⟨y, hy, rfl⟩
        obtain ⟨z, hz, h1⟩ := exists_adjoint_gaugeStateL2 bM μ (hD := hD) matter hF h hy
        exact ⟨_, ⟨z, hz, rfl⟩, h1⟩
  obtain ⟨y, -, hy⟩ := K.starProjection_apply_mem ψ
  refine ⟨_, ⟨y, ?_, rfl⟩, ?_⟩
  · refine (stateL2_mem_physicalStateL2_iff bM μ (hD := hD) matter hU).1 ?_
    rw [hy]
    exact (mem_physicalStateL2_iff bM μ matter).2 hfix
  · rw [hy, dist_eq_norm, K.starProjection_minimal ψ]
    refine lt_of_le_of_lt (ciInf_le ⟨0, ?_⟩ (⟨_, x, hxF, rfl⟩ : K)) (dist_eq_norm ψ _ ▸ hxε)
    rintro _ ⟨z, rfl⟩
    exact norm_nonneg _

/-- **The gauge-invariant algebraic states are dense in the physical Hilbert space**, for a faithful
continuous unitary matrix representation of a compact group and matter in arbitrary
representations. -/
theorem topologicalClosure_map_physical_eq_physicalStateL2 (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
    (hinj : Function.Injective D) :
    ((system Λ matter).physical.map (stateL2 bM μ hD)).topologicalClosure =
      physicalStateL2 bM μ Λ matter := by
  rw [topologicalClosure_map_physical_eq_inf bM μ matter hU,
    Submodule.dense_iff_topologicalClosure_eq_top.1 (by
      rw [LinearMap.coe_range]
      exact denseRange_stateL2 bM μ hD hU hinj), inf_top_eq]

end YangMills

end LGT

end
