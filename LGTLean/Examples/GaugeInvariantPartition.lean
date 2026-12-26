/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LoopLawReflection
import LGTLean.Models.YangMills.CenterGroundState
import LGTLean.Models.YangMills.StaticQuarks
import LGTLean.Reduction.FiniteSectors
import LGTLean.Reduction.InvariantTrace

/-!
# The partition functions of the gauge-invariant states, without and with static charges

Let `G` be a compact group of unitary matrices and
`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)` on a finite lattice, without a cutoff of the links, and
`Z(g) = Tr (e^{-β₀ H} Γ(g))`, the trace over all states of the links
(`LGT.YangMills.loopPartition`). The definitions

`Z = ∫ Z(g) dg`, `Z_{xy} = ∫ tr D(g_x) (tr D(g_y))* Z(g) dg`

of `LGTLean/Models/YangMills/LoopLaw.lean` are here identified with traces over the states with the
Gauss law:

* `Σ_j e^{-β₀ ω_j} = Z` for the eigenvalues of `H` in an orthonormal basis of the gauge-invariant
  states (`LGT.YangMills.IsPureThermal.hasSum_exp_gaugeInvariant`);
* `Σ_j e^{-β₀ ω_j} = Z_{xy}`, `x ≠ y`, for the gauge-invariant states with a static charge `D` (a
  quark) at `x` and `g ↦ D(g⁻¹)ᵀ` (an antiquark) at `y`
  (`LGT.YangMills.IsPureThermal.hasSum_exp_quarkPair`);
* for static charges in arbitrary continuous unitary representations `ρ_v`, the integral of
  `Π_v tr ρ_v(g_v) Z(g)` (`LGT.YangMills.IsPureThermal.hasSum_exp_invariant`).

For `x = y` the matter `LGT.YangMills.quarkPair` is a single quark, so that case is not covered.
Bases as in the hypotheses exist (`LGTLean/Examples/GaugeInvariantEigenbasis.lean`).

*Proof.* A gauge transformation of the links with charges is `ρ(g) ⊗ Γ(g)`, its twisted trace is
`tr ρ(g) Z(g)`, and the average of the twisted traces over a compact group is the trace over the
fixed vectors (`LGT.IsThermalFamily.hasSum_exp_fixed`).
-/

open ManyBody Matrix MeasureTheory LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E P : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} [∀ v, Fintype (κM v)]

/-! ### Static matter -/

section Def

variable (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (b : Module.Basis κ ℂ (Space D)) (Λ : Lattice V E)
  (matter : ∀ v, Matter D (Module.End ℂ (MM v)))

/-- **A gauge transformation of the links and of the charges** on the square-summable functions. -/
def chargedGaugeL2 (g : V → G) :
    ℓ²((∀ v, κM v) × (E → κ), ℂ) →L[ℂ] ℓ²((∀ v, κM v) × (E → κ), ℂ) :=
  extendL2 (productBasis bM fun _ : E ↦ b) ((system Λ matter).gauge g : Module.End ℂ _)

/-- **The magnetic energy** in the presence of static charges. -/
def chargedMagnetic (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) :
    ℓ²((∀ v, κM v) × (E → κ), ℂ) →L[ℂ] ℓ²((∀ v, κM v) × (E → κ), ℂ) :=
  extendL2 (productBasis bM fun _ : E ↦ b) (∑ p, loopTerm matter β plaq p)

/-- **An orthonormal basis of the gauge-invariant states with the static charges `matter`, of
eigenvectors of `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)`** with the eigenvalues `ω_j`. -/
structure IsInvariantEigenbasis (ev : κ → ℝ) (plaq : P → Σ x : V, Λ.Path x x) (a : E → ℝ)
    (β : P → ℂ) {J : Type*} (φ : J → ℓ²((∀ v, κM v) × (E → κ), ℂ)) (ω : J → ℝ) : Prop where
  orthonormal : Orthonormal ℂ φ
  eigen : ∀ j q, ((∑ e, a e * ev (q.2 e) : ℝ) : ℂ) * φ j q +
    chargedMagnetic bM b Λ matter plaq β (φ j) q = ω j * φ j q
  invariant : ∀ j g, chargedGaugeL2 bM b Λ matter g (φ j) = φ j
  complete : ∀ f, (∀ g, chargedGaugeL2 bM b Λ matter g f = f) →
    HasSum (fun j ↦ ‖⟪φ j, f⟫_ℂ‖ ^ 2) (‖f‖ ^ 2)

/-- The matrix of a gauge transformation of the charges. -/
def chargeMatrix (g : V → G) : Matrix (∀ v, κM v) (∀ v, κM v) ℂ :=
  .of fun m' m ↦ ∏ v, (bM v).repr (((matter v).charge (g v) : Module.End ℂ (MM v)) (bM v (m v)))
    (m' v)

end Def

section Matrix

variable {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {b : Module.Basis κ ℂ (Space D)} {Λ : Lattice V E}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}

omit [(v : V) → Fintype (κM v)] in
/-- The matrix elements of a gauge transformation. -/
theorem repr_gauge_productBasis (g : V → G) (q q' : (∀ v, κM v) × (E → κ)) :
    (productBasis bM fun _ : E ↦ b).repr (((system Λ matter).gauge g : Module.End ℂ _)
      (productBasis bM (fun _ : E ↦ b) q)) q' =
        chargeMatrix bM matter g q'.1 q.1 * ∏ e, b.repr
          ((leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) (b (q.2 e))) (q'.2 e) := by
  obtain ⟨m, x⟩ := q
  obtain ⟨m', x'⟩ := q'
  rw [productBasis_apply, system]
  erw [GaugeSystem.tensor_gauge_tprod Λ (fun _ ↦ gaugeLink D) matter g]
  rw [productBasis, Module.Basis.tensorProduct_repr_tmul_apply,
    Basis.piTensorProduct_repr_tprod_apply, Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul,
    mul_comm]
  rfl

omit [DecidableEq V] [DecidableEq E] [(v : V) → Fintype (κM v)] in
/-- The basis states with charges are the inserted ones. -/
theorem insertMatter_configBasis (m : ∀ v, κM v) (x : E → κ) :
    insertMatter D E (PiTensorProduct.tprod ℂ fun v ↦ bM v (m v)) (configBasis b V E x) =
      productBasis bM (fun _ : E ↦ b) (m, x) := by
  rw [configBasis_apply, pureBasis, productBasis_apply, insertMatter_tmul_tprod,
    productBasis_apply]
  simp [noMatterBasis]

omit [DecidableEq V] [DecidableEq E] [(v : V) → Fintype (κM v)] in
/-- An inserted basis state of the charges. -/
theorem toL2_insertMatter (m : ∀ v, κM v) (f : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    toL2 (productBasis bM fun _ : E ↦ b)
      (insertMatter D E (PiTensorProduct.tprod ℂ fun v ↦ bM v (m v)) f) =
        spectator m (toL2 (configBasis b V E) f) := by
  refine LinearMap.congr_fun (f := toL2 (productBasis bM fun _ : E ↦ b) ∘ₗ
    insertMatter D E (PiTensorProduct.tprod ℂ fun v ↦ bM v (m v)))
      (g := (spectator m).toLinearMap ∘ₗ toL2 (configBasis b V E))
        ((configBasis b V E).ext fun x ↦ ?_) f
  change toL2 _ (insertMatter D E _ (configBasis b V E x)) =
    spectator m (toL2 (configBasis b V E) (configBasis b V E x))
  rw [insertMatter_configBasis, toL2_basis_eq_ketL2, toL2_basis_eq_ketL2, spectator_ketL2]

/-- The trace of the charges is the product of the traces. -/
theorem trace_chargeMatrix (g : V → G) : (chargeMatrix bM matter g).trace =
    ∏ v, ∑ k, (bM v).repr (((matter v).charge (g v) : Module.End ℂ (MM v)) (bM v k)) k := by
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  rfl

/-- The matrix of the charges is unitary if the charges are. -/
theorem chargeMatrix_unitary [∀ v, DecidableEq (κM v)]
    (hM : ∀ v g x y, basisInner (bM v) (((matter v).charge g : Module.End ℂ (MM v)) x)
      (((matter v).charge g : Module.End ℂ (MM v)) y) = basisInner (bM v) x y) (g : V → G) :
    (chargeMatrix bM matter g)ᴴ * chargeMatrix bM matter g = 1 := by
  have h1 : ∀ v (i j : κM v), ∑ k, star ((bM v).repr (((matter v).charge (g v) :
      Module.End ℂ (MM v)) (bM v i)) k) * (bM v).repr (((matter v).charge (g v) :
        Module.End ℂ (MM v)) (bM v j)) k = if i = j then 1 else 0 := fun v i j ↦ by
    rw [← basisInner_eq_sum (bM v) (Finset.subset_univ _), hM, basisInner_basis]
  ext m m'
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply, chargeMatrix, Matrix.of_apply, star_prod,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ ↦ Finset.univ) fun v k ↦
    star ((bM v).repr (((matter v).charge (g v) : Module.End ℂ (MM v)) (bM v (m v))) k) *
      (bM v).repr (((matter v).charge (g v) : Module.End ℂ (MM v)) (bM v (m' v))) k]
  simp only [h1, Matrix.one_apply]
  by_cases hm : m = m'
  · simp [hm]
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 hm
    rw [ite_eq_right hm]
    exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right hv)

end Matrix

/-! ### The operators on the square-summable functions -/

section Operators

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι : Type*} [Fintype ι] {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
  {o : κ} {c₀ : ℝ} (hb : IsLinkBasis μ hD hU T b ev o c₀)
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)} {Λ : Lattice V E}
  {matter : ∀ v, Matter D (Module.End ℂ (MM v))}

omit [μ.IsOpenPosMeasure] in
include hb in
/-- The gauge transformations of the links are isometric. -/
theorem norm_linksGaugeL2 (g : V → G) (f : ConfigL2 E κ) : ‖linksGaugeL2 b Λ g f‖ = ‖f‖ := by
  have hr := isMulRightInvariant_of_compactSpace μ
  refine (denseRange_toL2 (configBasis b V E)).induction_on
    (p := fun f ↦ ‖linksGaugeL2 b Λ g f‖ = ‖f‖) f
    (isClosed_eq (linksGaugeL2 b Λ g).continuous.norm continuous_norm) fun x ↦ ?_
  have h1 : ∀ x, ‖toL2 (configBasis b V E) x‖ = ‖toL2 (pureBasis b V E) x‖ := fun x ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_toL2, norm_sq_toL2,
      basisInner_configBasis]
  rw [linksGaugeL2, extendL2_toL2 (isL2Bounded_linksGauge (Λ := Λ) hb g), h1, h1,
    hb.norm_toL2_gauge]

variable (b bM Λ matter) in
/-- The gauge transformation as a finite sum over the states of the charges. -/
private def sectorGauge (g : V → G) :
    ℓ²((∀ v, κM v) × (E → κ), ℂ) →L[ℂ] ℓ²((∀ v, κM v) × (E → κ), ℂ) :=
  ∑ m', ∑ m, chargeMatrix bM matter g m' m • ((spectator m').toContinuousLinearMap ∘L
    linksGaugeL2 b Λ g ∘L ContinuousLinearMap.adjoint (spectator m).toContinuousLinearMap)

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [(v : V) → Fintype (κM v)] in
private theorem adjoint_spectator (m : ∀ v, κM v) (F : ℓ²((∀ v, κM v) × (E → κ), ℂ)) :
    ContinuousLinearMap.adjoint (spectator m).toContinuousLinearMap F =
      sliceL2 (Equiv.refl _) m F :=
  ext_inner_left ℂ fun f ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_spectator m f F

omit [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] in
private theorem slice_sectorGauge (g : V → G) (m' : ∀ v, κM v)
    (F : ℓ²((∀ v, κM v) × (E → κ), ℂ)) :
    sliceL2 (Equiv.refl _) m' (sectorGauge b bM Λ matter g F) =
      ∑ m, chargeMatrix bM matter g m' m • linksGaugeL2 b Λ g (sliceL2 (Equiv.refl _) m F) := by
  classical
  simp only [sectorGauge, _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    adjoint_spectator, map_sum, map_smul, LinearIsometry.coe_toContinuousLinearMap]
  rw [Finset.sum_eq_single m']
  · simp only [sliceL2_spectator_self]
  · exact fun m'' _ h ↦ Finset.sum_eq_zero fun m _ ↦ by
      rw [sliceL2_spectator_of_ne h.symm, smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

omit [μ.IsOpenPosMeasure] in
include hb in
private theorem toL2_gauge_basis (g : V → G) (q : (∀ v, κM v) × (E → κ)) :
    toL2 (productBasis bM fun _ : E ↦ b) (((system Λ matter).gauge g : Module.End ℂ _)
      (productBasis bM (fun _ : E ↦ b) q)) = sectorGauge b bM Λ matter g (ketL2 q) := by
  classical
  refine ext_sliceL2 (Equiv.refl _) fun m' ↦ lp.ext (funext fun x' ↦ ?_)
  obtain ⟨m, x⟩ := q
  rw [slice_sectorGauge, sliceL2_apply]
  change (productBasis bM fun _ : E ↦ b).repr _ (m', x') = _
  rw [repr_gauge_productBasis, ← spectator_ketL2, Finset.sum_eq_single m]
  · rw [sliceL2_spectator_self, lp.coeFn_smul, Pi.smul_apply, linksGaugeL2_ketL2 hb, smul_eq_mul]
  · exact fun m'' _ h ↦ by rw [sliceL2_spectator_of_ne h, map_zero, smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

omit [μ.IsOpenPosMeasure] in
include hb in
private theorem toL2_gauge_eq (g : V → G) (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    toL2 (productBasis bM fun _ : E ↦ b) (((system Λ matter).gauge g : Module.End ℂ _) x) =
      sectorGauge b bM Λ matter g (toL2 (productBasis bM fun _ : E ↦ b) x) := by
  have h : (toL2 (productBasis bM fun _ : E ↦ b)).comp
      ((system Λ matter).gauge g : Module.End ℂ _) =
        (sectorGauge b bM Λ matter g).toLinearMap.comp (toL2 (productBasis bM fun _ : E ↦ b)) := by
    refine (productBasis bM fun _ : E ↦ b).ext fun q ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, toL2_basis_eq_ketL2]
    exact toL2_gauge_basis hb g q
  exact LinearMap.congr_fun h x

omit [μ.IsOpenPosMeasure] in
include hb in
theorem chargedGaugeL2_toL2 (g : V → G) (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, Space D)) :
    chargedGaugeL2 bM b Λ matter g (toL2 (productBasis bM fun _ : E ↦ b) x) =
      toL2 (productBasis bM fun _ : E ↦ b) (((system Λ matter).gauge g : Module.End ℂ _) x) :=
  extendL2_toL2 (C := ‖sectorGauge b bM Λ matter g‖) (fun x ↦ by
    rw [toL2_gauge_eq hb]
    exact ContinuousLinearMap.le_opNorm _ _) x

omit [μ.IsOpenPosMeasure] in
include hb in
/-- **The components of a gauge transformation** in the states of the charges. -/
theorem slice_chargedGaugeL2 (g : V → G) (m' : ∀ v, κM v) (F : ℓ²((∀ v, κM v) × (E → κ), ℂ)) :
    sliceL2 (Equiv.refl _) m' (chargedGaugeL2 bM b Λ matter g F) =
      ∑ m, chargeMatrix bM matter g m' m • linksGaugeL2 b Λ g (sliceL2 (Equiv.refl _) m F) := by
  have h : chargedGaugeL2 bM b Λ matter g = sectorGauge b bM Λ matter g :=
    clm_ext_basis (productBasis bM fun _ : E ↦ b) fun q ↦ by
      rw [chargedGaugeL2_toL2 hb, toL2_gauge_eq hb]
  rw [h, slice_sectorGauge]

omit [μ.IsOpenPosMeasure] in
include hb in
/-- The gauge transformations with unitary charges are isometric. -/
theorem norm_chargedGaugeL2 (hM : ∀ v g x y, basisInner (bM v)
      (((matter v).charge g : Module.End ℂ (MM v)) x)
      (((matter v).charge g : Module.End ℂ (MM v)) y) = basisInner (bM v) x y) (g : V → G)
    (F : ℓ²((∀ v, κM v) × (E → κ), ℂ)) : ‖chargedGaugeL2 bM b Λ matter g F‖ = ‖F‖ := by
  classical
  have h1 := chargeMatrix_unitary hM g
  set R := chargeMatrix bM matter g with hR
  set f := fun m ↦ linksGaugeL2 b Λ g (sliceL2 (Equiv.refl _) m F) with hf
  have h2 := (hasSum_inner_sliceL2 (Equiv.refl _) (chargedGaugeL2 bM b Λ matter g F)
    (chargedGaugeL2 bM b Λ matter g F)).unique (hasSum_fintype _)
  have h3 := (hasSum_inner_sliceL2 (Equiv.refl _) F F).unique (hasSum_fintype _)
  have h4 : ∀ m, ⟪f m, f m⟫_ℂ =
      ⟪sliceL2 (Equiv.refl _) m F, sliceL2 (Equiv.refl _) m F⟫_ℂ := fun m ↦ by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hf, norm_linksGaugeL2 hb]
  have h5 : ⟪chargedGaugeL2 bM b Λ matter g F, chargedGaugeL2 bM b Λ matter g F⟫_ℂ = ⟪F, F⟫_ℂ := by
    rw [h2, h3]
    simp only [slice_chargedGaugeL2 hb, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h7 : ∀ l, ∑ k, R k m * ((starRingEnd ℂ) (R k l) * ⟪f l, f m⟫_ℂ) =
        (if l = m then 1 else 0) * ⟪f l, f m⟫_ℂ := fun l ↦ by
      have h6 := congrFun (congrFun h1 l) m
      rw [Matrix.mul_apply, Matrix.one_apply] at h6
      simp only [conjTranspose_apply] at h6
      rw [← h6, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← Complex.star_def]
        ring
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun l _ ↦ h7 l).trans ?_
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact h4 m
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h5
  have h6 : ‖chargedGaugeL2 bM b Λ matter g F‖ ^ 2 = ‖F‖ ^ 2 := by exact_mod_cast h5
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h6

omit [μ.IsOpenPosMeasure] in
include hb in
theorem chargedGaugeL2_mul (g h : V → G) (F : ℓ²((∀ v, κM v) × (E → κ), ℂ)) :
    chargedGaugeL2 bM b Λ matter (g * h) F =
      chargedGaugeL2 bM b Λ matter g (chargedGaugeL2 bM b Λ matter h F) :=
  (denseRange_toL2 (productBasis bM fun _ : E ↦ b)).induction_on
    (p := fun F ↦ chargedGaugeL2 bM b Λ matter (g * h) F =
      chargedGaugeL2 bM b Λ matter g (chargedGaugeL2 bM b Λ matter h F)) F
    (isClosed_eq (by fun_prop) (by fun_prop)) fun x ↦ by
      rw [chargedGaugeL2_toL2 hb, chargedGaugeL2_toL2 hb, chargedGaugeL2_toL2 hb, map_mul,
        Units.val_mul, mul_apply_eq_comp]

omit [μ.IsOpenPosMeasure] in
include hb in
/-- The diagonal elements of a gauge transformation. -/
theorem inner_spectator_chargedGaugeL2 (g : V → G) (m : ∀ v, κM v) (f : ConfigL2 E κ) :
    ⟪spectator m f, chargedGaugeL2 bM b Λ matter g (spectator m f)⟫_ℂ =
      chargeMatrix bM matter g m m * ⟪f, linksGaugeL2 b Λ g f⟫_ℂ := by
  classical
  rw [inner_spectator, slice_chargedGaugeL2 hb, Finset.sum_eq_single m, sliceL2_spectator_self,
    inner_smul_right]
  · exact fun m' _ h ↦ by rw [sliceL2_spectator_of_ne h, map_zero, smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

omit [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] in
/-- **The magnetic energy does not act on the charges.** -/
theorem chargedMagnetic_eq [DecidableEq ι] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) :
    chargedMagnetic bM b Λ matter plaq β =
      ampliation (Equiv.refl _) (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) := by
  have h0 := isDiagonalAddTerms_couplingHamiltonian (Λ := Λ) bM μ hD hU matter β plaq
    hb.haarInner_eq hb.casimir_eq fun _ ↦ 0
  refine clm_ext_basis (productBasis bM fun _ : E ↦ b) fun q ↦ ?_
  obtain ⟨m, x⟩ := q
  rw [chargedMagnetic, extendL2_toL2 (h0.isL2Bounded_sum Finset.univ),
    ← insertMatter_configBasis, toL2_insertMatter, ampliation_spectator]
  have h2 : (∑ p, loopTerm matter β plaq p) (insertMatter D E
      (PiTensorProduct.tprod ℂ fun v ↦ bM v (m v)) (configBasis b V E x)) =
      insertMatter D E (PiTensorProduct.tprod ℂ fun v ↦ bM v (m v))
        ((∑ p, loopTerm (noMatter V D) β plaq p) (configBasis b V E x)) := by
    simp only [LinearMap.sum_apply, loopTerm, LinearMap.add_apply, LinearMap.smul_apply,
      wilsonLoop_insertMatter, map_sum, map_add, map_smul]
  rw [h2, toL2_insertMatter]
  congr 1
  rw [LinearMap.sum_apply, map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have h3 : reverseSteps (plaq p).2.steps = (plaq p).2.reverse.steps := by
    rw [reverseSteps, Lattice.Path.steps_reverse]
  rw [IsLinkBasis.magneticOperator, h3, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
    hb.loopOperator_toL2, hb.loopOperator_toL2, loopTerm, LinearMap.add_apply, map_add,
    LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, wilsonLoop_eq_lineTrace,
    wilsonLoop_eq_lineTrace]

/-! ### The traces -/

variable {plaq : P → Σ x : V, Λ.Path x x} {a : E → ℝ} {β : P → ℂ} {β₀ : ℝ} {η J : Type*}
  {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ} {φ : J → ℓ²((∀ v, κM v) × (E → κ), ℂ)} {ω : J → ℝ}

omit [μ.IsOpenPosMeasure] in
include hb in
/-- The gauge transformations with continuous charges are weakly continuous. -/
theorem continuous_inner_chargedGaugeL2 (hM : ∀ v g x y, basisInner (bM v)
      (((matter v).charge g : Module.End ℂ (MM v)) x)
      (((matter v).charge g : Module.End ℂ (MM v)) y) = basisInner (bM v) x y)
    (hMc : ∀ v i j, Continuous fun g ↦
      (bM v).repr (((matter v).charge g : Module.End ℂ (MM v)) (bM v i)) j)
    (F F' : ℓ²((∀ v, κM v) × (E → κ), ℂ)) :
    Continuous fun g : V → G ↦ ⟪F, chargedGaugeL2 bM b Λ matter g F'⟫_ℂ := by
  classical
  refine continuous_inner_of_matrix (fun g f ↦ (norm_chargedGaugeL2 hb hM g f).le) (fun q' q ↦ ?_)
    F F'
  obtain ⟨m, x⟩ := q
  obtain ⟨m', x'⟩ := q'
  have h1 : ∀ g : V → G, chargedGaugeL2 bM b Λ matter g (ketL2 (m, x)) (m', x') =
      chargeMatrix bM matter g m' m * ∏ e, b.repr ((leftHom D (g (Λ.src e)) *
        rightHom D (g (Λ.dst e))) (b (x e))) (x' e) := fun g ↦ by
    rw [← toL2_basis_eq_ketL2 (b := productBasis bM fun _ : E ↦ b), chargedGaugeL2_toL2 hb,
      toL2_apply, repr_gauge_productBasis]
  simp only [h1]
  refine Continuous.mul (continuous_finsetProd _ fun v _ ↦
    (hMc v (m v) (m' v)).comp (continuous_apply v)) ?_
  exact continuous_finsetProd _ fun e _ ↦ continuous_repr_leftHom_mul_rightHom (hD := hD) _ _ _ _

variable {hb}

omit [μ.IsOpenPosMeasure] in
/-- **The partition function of the gauge-invariant states with static charges is an average over
the Polyakov loops.** Let `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)` on a finite lattice, without
a cutoff of the links, for a compact group `G` of unitary matrices, and let `ω_j` be the
eigenvalues of `H` in an orthonormal basis of the gauge-invariant states with static charges in
continuous unitary representations `ρ_v` at the vertices. Then

`Σ_j e^{-β₀ ω_j} = ∫ Π_v tr ρ_v(g_v) · Z(g) dg`, `Z(g) = Tr (e^{-β₀ H} Γ(g))`,

with `Z(g)` for the links alone. -/
theorem IsPureThermal.hasSum_exp_invariant [SecondCountableTopology G]
    [∀ v, Nonempty (κM v)] (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    (hM : ∀ v g x y, basisInner (bM v) (((matter v).charge g : Module.End ℂ (MM v)) x)
      (((matter v).charge g : Module.End ℂ (MM v)) y) = basisInner (bM v) x y)
    (hMc : ∀ v i j, Continuous fun g ↦
      (bM v).repr (((matter v).charge g : Module.End ℂ (MM v)) (bM v i)) j)
    (hφ : IsInvariantEigenbasis bM b Λ matter ev plaq a β φ ω) :
    HasSum (fun j ↦ (Real.exp (-(β₀ * ω j)) : ℂ))
      (∫ g, (∏ v, ∑ k, (bM v).repr (((matter v).charge (g v) : Module.End ℂ (MM v)) (bM v k)) k) *
        loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ) := by
  classical
  have hsa : IsSelfAdjoint (∑ p, hb.magneticOperator (β p) (plaq p).2.steps) :=
    isSelfAdjoint_sum _ fun _ _ ↦ hb.isSelfAdjoint_magneticOperator _ _
  have h1 := (h.thermal.spectator (Y := ∀ v, κM v)).hasSum_exp_fixed
    (ν := Measure.pi fun _ : V ↦ μ) (A := chargedGaugeL2 bM b Λ matter) (φ := φ) (ω := ω)
    (hsa.map (ampliation _)) (hasSum_inner_spectator h.complete) (norm_chargedGaugeL2 hb hM)
    (chargedGaugeL2_mul hb) (continuous_inner_chargedGaugeL2 hb hM hMc) hφ.orthonormal.1
    (fun j q ↦ by
      rw [← chargedMagnetic_eq hb (bM := bM) (matter := matter)]
      exact hφ.eigen j q) hφ.invariant hφ.complete
  have h2 : ∀ g, twistedPartition β₀ (fun q : (∀ v, κM v) × η ↦ spectator q.1 (ψ q.2))
      (fun q ↦ lam q.2) (chargedGaugeL2 bM b Λ matter g) =
        (∏ v, ∑ k, (bM v).repr (((matter v).charge (g v) : Module.End ℂ (MM v)) (bM v k)) k) *
          loopPartition b Λ β₀ ψ lam g := fun g ↦ by
    rw [h.thermal.twistedPartition_spectator (inner_spectator_chargedGaugeL2 hb g),
      ← trace_chargeMatrix]
    rfl
  simpa only [h2] using h1

end Operators

/-! ### A static quark and a static antiquark -/

section Pair

open StaticColour

variable [TopologicalSpace G] [IsTopologicalGroup G] {x y : V}

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem transpose_inv_mem_unitaryGroup (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (g : G) :
    (D g⁻¹)ᵀ ∈ Matrix.unitaryGroup n ℂ := by
  have h := Matrix.mem_unitaryGroup_iff'.1 (hU g⁻¹)
  refine Matrix.mem_unitaryGroup_iff.2 ?_
  rw [star_eq_conjTranspose] at h ⊢
  rw [← transpose_one, ← h, transpose_mul]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem staticColour_hom_mem_unitaryGroup (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (g : G) :
    ∀ c : StaticColour, c.hom D g ∈ Matrix.unitaryGroup (c.Index n) ℂ
  | .none => one_mem _
  | quark => hU g
  | antiquark => transpose_inv_mem_unitaryGroup hU g

theorem continuous_staticColour_hom (hD : Continuous D) : ∀ (c : StaticColour) (i j : c.Index n),
    Continuous fun g ↦ c.hom D g i j
  | .none, _, _ => continuous_const
  | quark, i, j => hD.matrix_elem i j
  | antiquark, i, j => (hD.comp continuous_inv).matrix_elem j i

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem repr_static_charge {k : Type*} [Fintype k] [DecidableEq k] (Q : G →* Matrix k k ℂ) (g : G)
    (i j : k) : (Pi.basisFun ℂ k).repr (((Matter.static D Q).charge g : Module.End ℂ (k → ℂ))
      (Pi.basisFun ℂ k i)) j = Q g j i := by
  change (Matrix.toLin' (Q g) (Pi.basisFun ℂ k i)) j = _
  rw [Pi.basisFun_apply]
  change (Q g *ᵥ Pi.single i 1) j = _
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem basisInner_static_charge {k : Type*} [Fintype k] [DecidableEq k] {Q : G →* Matrix k k ℂ}
    (hQ : ∀ g, Q g ∈ Matrix.unitaryGroup k ℂ) (g : G) (u w : k → ℂ) :
    basisInner (Pi.basisFun ℂ k) (((Matter.static D Q).charge g : Module.End ℂ (k → ℂ)) u)
      (((Matter.static D Q).charge g : Module.End ℂ (k → ℂ)) w) =
        basisInner (Pi.basisFun ℂ k) u w := by
  have h1 : ∀ u w : k → ℂ, basisInner (Pi.basisFun ℂ k) u w = star u ⬝ᵥ w := fun u w ↦ by
    rw [basisInner_eq_sum _ (Finset.subset_univ _)]
    rfl
  have h2 := Matrix.mem_unitaryGroup_iff'.1 (hQ g)
  rw [star_eq_conjTranspose] at h2
  rw [h1, h1]
  change star (Q g *ᵥ u) ⬝ᵥ (Q g *ᵥ w) = _
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h2, one_mulVec]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- **The character of a static quark at `x` and a static antiquark at `y`.** -/
theorem prod_trace_quarkPair (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) (hxy : x ≠ y) (g : V → G) :
    ∏ v, ∑ k, (Pi.basisFun ℂ ((pairColour x y v).Index n)).repr
      (((quarkPair D x y v).charge (g v) : Module.End ℂ _)
        (Pi.basisFun ℂ ((pairColour x y v).Index n) k)) k =
          (D (g x)).trace * star (D (g y)).trace := by
  classical
  have h1 : ∀ v, ∑ k, (Pi.basisFun ℂ ((pairColour x y v).Index n)).repr
      (((quarkPair D x y v).charge (g v) : Module.End ℂ _)
        (Pi.basisFun ℂ ((pairColour x y v).Index n) k)) k =
          ((pairColour x y v).hom D (g v)).trace := fun v ↦
    Finset.sum_congr rfl fun k _ ↦ repr_static_charge _ _ _ _
  simp only [h1]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩),
    Finset.prod_eq_one fun v hv ↦ ?_, mul_one, pairColour_left, pairColour_right hxy]
  · congr 1
    change ((D (g y)⁻¹)ᵀ).trace = _
    rw [trace_transpose, D.map_inv_eq_star (hU _), star_eq_conjTranspose, trace_conjTranspose]
  · obtain ⟨hy, hv⟩ := Finset.mem_erase.1 hv
    rw [pairColour_of_ne (Finset.ne_of_mem_erase hv) hy]
    change (1 : Matrix PUnit PUnit ℂ).trace = 1
    simp

end Pair

section Partition

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [SecondCountableTopology G] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {ι : Type*} [Fintype ι]
  {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c₀ : ℝ}
  {hb : IsLinkBasis μ hD hU T b ev o c₀} {Λ : Lattice V E} {plaq : P → Σ x : V, Λ.Path x x}
  {a : E → ℝ} {β : P → ℂ} {β₀ : ℝ} {η J : Type*} {ψ : η → ConfigL2 E κ} {lam p : η → ℝ} {z : ℝ}
  {ω : J → ℝ}

omit [μ.IsOpenPosMeasure] in
/-- **The partition function of the gauge-invariant states** is the integral of the weight of the
Polyakov loops: `Σ_j e^{-β₀ ω_j} = ∫ Z(g) dg` for the eigenvalues `ω_j` of
`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + h.c.)` in an orthonormal basis of the gauge-invariant states
of the pure theory. -/
theorem IsPureThermal.hasSum_exp_gaugeInvariant (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z)
    {φ : J → ℓ²((V → Unit) × (E → κ), ℂ)}
    (hφ : IsInvariantEigenbasis (noMatterBasis V) b Λ (noMatter V D) ev plaq a β φ ω) :
    HasSum (fun j ↦ (Real.exp (-(β₀ * ω j)) : ℂ))
      (∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi fun _ : V ↦ μ) := by
  have h1 : ∀ (v : V) (g : G) (i j : Unit), (noMatterBasis V v).repr
      (((noMatter V D v).charge g : Module.End ℂ ℂ) (noMatterBasis V v i)) j = 1 :=
    fun v g i j ↦ by
      change (noMatterBasis V v).repr (noMatterBasis V v i) j = 1
      rw [Module.Basis.repr_self, Subsingleton.elim i j, Finsupp.single_eq_same]
  have h2 := h.hasSum_exp_invariant (bM := noMatterBasis V) (matter := noMatter V D)
    (fun _ _ _ _ ↦ rfl) (fun v i j ↦ (continuous_const (y := (1 : ℂ))).congr fun g ↦
      (h1 v g i j).symm) hφ
  have h3 : ∫ g, loopPartition b Λ β₀ ψ lam g ∂Measure.pi (fun _ : V ↦ μ) =
      ∫ g, (∏ v, ∑ k, (noMatterBasis V v).repr (((noMatter V D v).charge (g v) :
        Module.End ℂ ℂ) (noMatterBasis V v k)) k) * loopPartition b Λ β₀ ψ lam g
          ∂Measure.pi fun _ : V ↦ μ := by
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    simp only [h1, Finset.univ_unique, Finset.sum_const, Finset.card_singleton, one_smul,
      Finset.prod_const_one, one_mul]
  rw [h3]
  exact h2

omit [μ.IsOpenPosMeasure] in
/-- **The partition function with a static quark at `x` and a static antiquark at `y`**, `x ≠ y`:
the sum of `e^{-β₀ ω_j}` over the eigenvalues `ω_j` of `H` in an orthonormal basis of the
gauge-invariant states with these charges (`LGT.YangMills.quarkPair`) is
`Z_{xy} = ∫ tr D(g_x) (tr D(g_y))* Z(g) dg` (`LGT.YangMills.staticPartition`). The quark at `x`
transforms with `D`, the antiquark at `y` with `g ↦ D(g⁻¹)ᵀ`. -/
theorem IsPureThermal.hasSum_exp_quarkPair [Nonempty n]
    (h : IsPureThermal hb Λ plaq a β β₀ ψ lam p z) {x y : V} (hxy : x ≠ y)
    {φ : J → ℓ²((∀ v, (pairColour x y v).Index n) × (E → κ), ℂ)}
    (hφ : IsInvariantEigenbasis (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index n)) b Λ
      (quarkPair D x y) ev plaq a β φ ω) :
    HasSum (fun j ↦ (Real.exp (-(β₀ * ω j)) : ℂ)) (staticPartition μ b Λ β₀ ψ lam x y) := by
  have hne : ∀ c : StaticColour, Nonempty (c.Index n) := fun c ↦ by
    cases c
    exacts [⟨PUnit.unit⟩, ‹Nonempty n›, ‹Nonempty n›]
  have := fun v ↦ hne (pairColour x y v)
  have h2 := h.hasSum_exp_invariant
    (fun v g ↦ basisInner_static_charge (fun g ↦ staticColour_hom_mem_unitaryGroup hU g _) g)
    (fun v i j ↦ (continuous_staticColour_hom hD (pairColour x y v) j i).congr fun g ↦
      (repr_static_charge _ _ _ _).symm) hφ
  have h3 : staticPartition μ b Λ β₀ ψ lam x y =
      ∫ g, (∏ v, ∑ k, (Pi.basisFun ℂ ((pairColour x y v).Index n)).repr
        (((quarkPair D x y v).charge (g v) : Module.End ℂ _)
          (Pi.basisFun ℂ ((pairColour x y v).Index n) k)) k) * loopPartition b Λ β₀ ψ lam g
            ∂Measure.pi fun _ : V ↦ μ :=
    integral_congr_ae (.of_forall fun g ↦
      congrArg (· * loopPartition b Λ β₀ ψ lam g) (prod_trace_quarkPair hU hxy g).symm)
  rw [h3]
  exact h2

end Partition

end YangMills

end LGT

end
