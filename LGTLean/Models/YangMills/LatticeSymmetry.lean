/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PositiveWaves
import LGTLean.Models.YangMills.PureGaugeLevels
import LGTLean.Realization.CompactLatticeSymmetry
import LGTLean.Realization.MirrorLink

/-!
# The symmetries of the lattice that reverse links

An isomorphism `φ` of a lattice onto itself may reverse links, as a reflection does for the links
that are perpendicular to the plane. On the wave functions of the group elements it acts by
`(S_φ ψ)(U) = ψ(φ* U)`, where `(φ* U)_e` is the group element of the image of the link `e`, or its
inverse if `φ` reverses `e` (`LGT.YangMills.pullConfig`). For a faithful representation of a compact
group this gives an operator `S_φ` on the square-summable functions of the labels of a link basis
(`LGT.YangMills.latticeSymmetry`). It

* is an isometry (`LGT.YangMills.inner_latticeSymmetry`), and fixes the state without flux
  (`LGT.YangMills.IsLinkBasis.latticeSymmetry_vacuum`);
* preserves the gauge-invariant states
  (`LGT.YangMills.IsLinkBasis.latticeSymmetry_mem_invariantLinks`);
* commutes with the electric energy, if all links have the same coefficient
  (`LGT.YangMills.IsLinkBasis.latticeSymmetry_electric`);
* maps the magnetic term of a family of closed paths to that of another family, if the traces of the
  holonomies are carried to each other (`LGT.YangMills.IsLinkBasis.latticeSymmetry_magnetic`).

If no link is reversed the operator permutes the labels
(`LGTLean/Models/YangMills/LinkPermutation.lean`); a reversed link needs the inversion of the
group, which is not a permutation of the basis.
-/

open Matrix ManyBody MeasureTheory LGT.FluxTail LGT.RepFunctions
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c : ℝ} {Λ : Lattice V E}

/-! ### Product states -/

section Product

variable (V) in
/-- The state with the wave function `∏_e f_e(U_e)`. -/
def productState (f : E → Space D) : (⨂[ℂ] _ : V, ℂ) ⊗[ℂ] (⨂[ℂ] _ : E, Space D) :=
  (PiTensorProduct.tprod ℂ fun _ ↦ 1) ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ f

omit [DecidableEq V] [DecidableEq E] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
theorem wave_productState (f : E → Space D) (u : E → G) :
    wave (productState V f) u = ∏ e, (f e).val (u e) := by
  rw [productState, wave_eq, value_tmul_tprod, map_smul, scalar_tprod_one, smul_eq_mul, mul_one]

omit [DecidableEq V] [DecidableEq E] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
theorem repr_productState (f : E → Space D) (x : E → κ) :
    (configBasis b V E).repr (productState V f) x = ∏ e, b.repr (f e) (x e) := by
  have h1 : (fun _ : V ↦ (1 : ℂ)) = fun v ↦ noMatterBasis V v () :=
    funext fun v ↦ by simp [noMatterBasis]
  rw [configBasis, Module.Basis.repr_reindex, Finsupp.equivMapDomain_apply, productState,
    pureBasis, productBasis, Module.Basis.tensorProduct_repr_tmul_apply, h1,
    Basis.piTensorProduct_repr_tprod_apply, Basis.piTensorProduct_repr_tprod_apply]
  simp

omit [DecidableEq V] [DecidableEq E] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] in
theorem configBasis_eq_productState (y : E → κ) :
    configBasis b V E y = productState V fun e ↦ b (y e) := by
  refine (configBasis b V E).repr.injective (Finsupp.ext fun x ↦ ?_)
  classical
  rw [repr_productState, Module.Basis.repr_self, Finsupp.single_apply]
  simp_rw [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with h
  · subst h
    simp
  · obtain ⟨e, he⟩ := Function.ne_iff.1 h
    rw [Finset.prod_eq_zero (Finset.mem_univ e)]
    rw [ite_eq_right he]

end Product

/-! ### The operator of a symmetry -/

/-- The configuration `φ* U`: the group element of the image of a link, or its inverse if the link
is reversed. -/
def pullConfig (φ : Λ.Iso Λ) (u : E → G) : E → G :=
  fun e ↦ if φ.rev e then (u (φ.link e))⁻¹ else u (φ.link e)

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem measurePreserving_pullConfig (φ : Λ.Iso Λ) :
    MeasurePreserving (pullConfig (G := G) φ) (Measure.pi fun _ : E ↦ μ)
      (Measure.pi fun _ : E ↦ μ) :=
  CompactGroup.measurePreserving_configEquiv_symm μ φ (ContinuousMulEquiv.refl G)

variable (J : ConfigL2 E κ ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ))

/-- **The operator `(S_φ ψ)(U) = ψ(φ* U)`** of a symmetry `φ` of the lattice, on the coefficients.
-/
def latticeSymmetry (φ : Λ.Iso Λ) : ConfigL2 E κ →L[ℂ] ConfigL2 E κ :=
  (J.symm.toLinearIsometry.comp ((Lp.compMeasurePreservingₗᵢ ℂ (pullConfig φ)
    (measurePreserving_pullConfig (μ := μ) φ)).comp J.toLinearIsometry)).toContinuousLinearMap

variable {J}

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
theorem coeFn_latticeSymmetry (φ : Λ.Iso Λ) (ψ : ConfigL2 E κ) :
    J (latticeSymmetry J φ ψ) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦ J ψ (pullConfig φ u) := by
  change J (J.symm (Lp.compMeasurePreserving _ _ (J ψ))) =ᵐ[_] _
  rw [J.apply_symm_apply]
  exact Lp.coeFn_compMeasurePreserving _ _

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- **The operator of a symmetry is an isometry.** -/
theorem inner_latticeSymmetry (φ : Λ.Iso Λ) (ψ ψ' : ConfigL2 E κ) :
    ⟪latticeSymmetry J φ ψ, latticeSymmetry J φ ψ'⟫_ℂ = ⟪ψ, ψ'⟫_ℂ :=
  (J.symm.inner_map_map _ _).trans (((Lp.compMeasurePreservingₗᵢ ℂ (pullConfig φ)
    (measurePreserving_pullConfig (μ := μ) φ)).inner_map_map _ _).trans (J.inner_map_map _ _))

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
/-- An operator that is an involution on the configurations is one on the states. -/
theorem latticeSymmetry_latticeSymmetry (φ : Λ.Iso Λ)
    (hφ : ∀ u : E → G, pullConfig φ (pullConfig φ u) = u) (ψ : ConfigL2 E κ) :
    latticeSymmetry J φ (latticeSymmetry J φ ψ) = ψ := by
  refine J.injective (Lp.ext ?_)
  filter_upwards [coeFn_latticeSymmetry (J := J) φ (latticeSymmetry J φ ψ),
    (measurePreserving_pullConfig (μ := μ) φ).quasiMeasurePreserving.ae
      (coeFn_latticeSymmetry (J := J) φ ψ)] with u h1 h2
  rw [h1, h2, hφ]

variable (hb : IsLinkBasis μ hD hU T b ev o c)
  (hJ : ∀ ψ, J (toL2 (configBasis b V E) ψ) = waveLp V E μ hD ψ)

include hb hJ

omit [DecidableEq V] [DecidableEq E] in
/-- The symmetries of the lattice fix the state without flux, which has a constant wave function. -/
theorem IsLinkBasis.latticeSymmetry_vacuum (φ : Λ.Iso Λ) :
    latticeSymmetry J φ (ketL2 fun _ ↦ o) = ketL2 fun _ ↦ o := by
  classical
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
  filter_upwards [coeFn_latticeSymmetry (J := J) φ (ketL2 fun _ ↦ o), h3,
    (measurePreserving_pullConfig (μ := μ) φ).quasiMeasurePreserving.ae h3] with u k1 k2 k3
  rw [k1, k2, k3]

/-- **The symmetries of the lattice preserve the gauge-invariant states.** -/
theorem IsLinkBasis.latticeSymmetry_mem_invariantLinks (φ : Λ.Iso Λ) {ψ : ConfigL2 E κ}
    (hψ : ψ ∈ invariantLinks b Λ) : latticeSymmetry J φ ψ ∈ invariantLinks b Λ := by
  have : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  refine mem_invariantLinks.2 fun g ↦ J.injective (Lp.ext ?_)
  have h1 : J (linksGaugeL2 b Λ g (latticeSymmetry J φ ψ)) =
      CompactGroup.gaugeL2 μ Λ g (J (latticeSymmetry J φ ψ)) := hb.waveIso_gauge hJ g _
  have h2 : CompactGroup.gaugeL2 μ Λ (g ∘ φ.vertex) (J ψ) = J ψ := by
    rw [← hb.waveIso_gauge hJ (g ∘ φ.vertex) ψ]
    exact congrArg J (mem_invariantLinks.1 hψ _)
  rw [h1]
  have h3 := CompactGroup.coeFn_gaugeL2 μ Λ (g ∘ φ.vertex) (J ψ)
  rw [h2] at h3
  filter_upwards [CompactGroup.coeFn_gaugeL2 μ Λ g (J (latticeSymmetry J φ ψ)),
    (CompactGroup.measurePreserving_gaugeAct μ Λ g⁻¹).quasiMeasurePreserving.ae
      (coeFn_latticeSymmetry (J := J) φ ψ),
    (measurePreserving_pullConfig (μ := μ) φ).quasiMeasurePreserving.ae h3,
    coeFn_latticeSymmetry (J := J) φ ψ] with u k1 k2 k3 k4
  have k5 : GroupElement.gaugeAct (Λ := Λ) g⁻¹ u =
      fun e ↦ (g (Λ.src e))⁻¹ * u e * g (Λ.dst e) := funext fun e ↦ by
    rw [GroupElement.gaugeAct, Pi.inv_apply, Pi.inv_apply, inv_inv]
  rw [k5] at k2
  rw [k1, k2, k4, k3]
  congr 1
  funext e
  simp only [pullConfig, φ.src_link, φ.dst_link, Function.comp_apply]
  cases φ.rev e <;> simp [mul_assoc]

omit hJ in
omit [μ.IsMulLeftInvariant] [DecidableEq V] [DecidableEq E] in
/-- **An operator that maps the basis states to product states with the same energies** commutes
with the electric energy. The functions `f y e` of the links of the image of the basis state `y` are
eigenvectors of the electric energy of a link, up to a permutation `φ` of the links. -/
theorem IsLinkBasis.electric_of_productState {S : ConfigL2 E κ →L[ℂ] ConfigL2 E κ}
    (φ : E ≃ E) (f : (E → κ) → E → Space D)
    (hS : ∀ y, S (ketL2 y) = toL2 (configBasis b V E) (productState V (f y)))
    (hf : ∀ y e, casimir T (f y (φ e)) = (ev (y e) : ℂ) • f y (φ e)) (a : ℝ)
    {ψ w : ConfigL2 E κ} (hw : ∀ x, w x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * ψ x) (x : E → κ) :
    S w x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * S ψ x := by
  classical
  have h1 : ∀ y x : E → κ, S (ketL2 y) x ≠ 0 →
      ∑ e, a * ev (x e) = ∑ e, a * ev (y e) := fun y x hx ↦ by
    rw [hS, toL2_apply, repr_productState] at hx
    rw [← Equiv.sum_comp φ]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    have h5 := Finset.prod_ne_zero_iff.1 hx (φ e) (Finset.mem_univ _)
    have h7 : ∀ h : Space D, b.repr (casimir T h) (x (φ e)) =
        ev (x (φ e)) * b.repr h (x (φ e)) := fun h ↦ by
      have h8 : (Finsupp.lapply (x (φ e))) ∘ₗ b.repr.toLinearMap ∘ₗ casimir T =
          (ev (x (φ e)) : ℂ) • ((Finsupp.lapply (x (φ e))) ∘ₗ b.repr.toLinearMap) :=
        b.ext fun k ↦ by
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_toLinearMap,
            hb.casimir_eq, map_smul, Module.Basis.repr_self, Finsupp.lapply_apply,
            Finsupp.single_apply, smul_eq_mul]
          split_ifs with hk
          · rw [hk]
          · rw [mul_zero, mul_zero]
      exact LinearMap.congr_fun h8 h
    have h8 := h7 (f y (φ e))
    rw [hf, map_smul, Finsupp.smul_apply, smul_eq_mul] at h8
    have h9 : ev (y e) = ev (x (φ e)) :=
      Complex.ofReal_injective (mul_right_cancel₀ h5 h8)
    rw [h9]
  -- expand in the basis states
  have h2 : ∀ ψ : ConfigL2 E κ, HasSum (fun y ↦ ψ y * S (ketL2 y) x) (S ψ x) := fun ψ ↦ by
    have h3 := ((hasSum_smul_ketL2 ψ).mapL S).mapL (lp.evalCLM ℂ (fun _ : E → κ ↦ ℂ) 2 x)
    simp only [map_smul] at h3
    exact h3
  refine (h2 w).unique ?_
  refine ((h2 ψ).mul_left ((∑ e, a * ev (x e) : ℝ) : ℂ)).congr_fun ?_
  intro y
  rw [hw]
  by_cases h : S (ketL2 y) x = 0
  · rw [h, mul_zero, mul_zero, mul_zero]
  · rw [h1 y x h]
    ring

omit [DecidableEq V] [DecidableEq E] in
/-- **The symmetries of the lattice commute with the electric energy.** -/
theorem IsLinkBasis.latticeSymmetry_electric [DecidableEq ι] (hT : IsColourBasis T) (φ : Λ.Iso Λ)
    (a : ℝ) {ψ w : ConfigL2 E κ} (hw : ∀ x, w x = ((∑ e, a * ev (x e) : ℝ) : ℂ) * ψ x)
    (x : E → κ) : latticeSymmetry J φ w x =
      ((∑ e, a * ev (x e) : ℝ) : ℂ) * latticeSymmetry J φ ψ x := by
  let f : (E → κ) → E → Space D := fun y e' ↦ if φ.rev (φ.link.symm e') then
    inversion D (b (y (φ.link.symm e'))) else b (y (φ.link.symm e'))
  have hf : ∀ y e, f y (φ.link e) = if φ.rev e then inversion D (b (y e)) else b (y e) :=
    fun y e ↦ by simp only [f, Equiv.symm_apply_apply]
  refine hb.electric_of_productState (V := V) φ.link f (fun y ↦ ?_) (fun y e ↦ ?_) a hw x
  · refine J.injective (Lp.ext ?_)
    rw [hJ]
    have h3 : J (ketL2 y) = waveLp V E μ hD (configBasis b V E y) := by
      classical
      rw [← hJ, toL2_basis_eq_ketL2]
    have h4 := (measurePreserving_pullConfig (μ := μ) φ).quasiMeasurePreserving.ae
      (coeFn_waveLp (μ := μ) hD (configBasis b V E y))
    filter_upwards [coeFn_latticeSymmetry (J := J) φ (ketL2 y), h4,
      coeFn_waveLp (μ := μ) hD (productState V (f y))] with u k1 k2 k3
    rw [k1, h3, k2, k3, configBasis_eq_productState, wave_productState, wave_productState,
      ← Equiv.prod_comp φ.link fun e ↦ (f y e).val (u e)]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [hf, pullConfig]
    cases φ.rev e <;> simp
  · rw [hf]
    cases φ.rev e
    · simpa using hb.casimir_eq (y e)
    · simp only [ite_true]
      rw [casimir_inversion hT, hb.casimir_eq, map_smul]

omit [DecidableEq V] [DecidableEq E] in
/-- **The symmetries of the lattice on the magnetic term.** If the values of the magnetic term of
the paths `plaq` at the configuration `φ* U` are those of the paths `plaq'` at `U`, then `S_φ`
carries the first magnetic term to the second. -/
theorem IsLinkBasis.latticeSymmetry_magnetic {P P' : Type*} [Fintype P] [Fintype P']
    (φ : Λ.Iso Λ) {β : P → ℂ} {plaq : P → Σ x : V, Λ.Path x x} {β' : P' → ℂ}
    {plaq' : P' → Σ x : V, Λ.Path x x}
    (h : ∀ u : E → G, magneticValue D β plaq (pullConfig φ u) = magneticValue D β' plaq' u)
    (ψ : ConfigL2 E κ) :
    latticeSymmetry J φ ((∑ p, hb.magneticOperator (β p) (plaq p).2.steps) ψ) =
      (∑ p, hb.magneticOperator (β' p) (plaq' p).2.steps) (latticeSymmetry J φ ψ) := by
  refine J.injective (Lp.ext ?_)
  filter_upwards [coeFn_latticeSymmetry (J := J) φ
      ((∑ p, hb.magneticOperator (β p) (plaq p).2.steps) ψ),
    (measurePreserving_pullConfig (μ := μ) φ).quasiMeasurePreserving.ae
      (hb.coeFn_magneticOperator hJ β plaq ψ),
    hb.coeFn_magneticOperator hJ β' plaq' (latticeSymmetry J φ ψ),
    coeFn_latticeSymmetry (J := J) φ ψ] with u k1 k2 k3 k4
  rw [k1, k2, k3, k4, h]

end YangMills

end LGT

end
