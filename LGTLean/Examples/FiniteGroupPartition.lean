/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GaugeInvariantPartition
import LGTLean.Models.PureGauge.StrongCouplingGap
import LGTLean.Net.ClassHeatKernel
import LGTLean.Net.FiniteInvariantTrace

/-!
# Partition functions of a gauge theory with a finite gauge group

Let `G` be a finite group, with the links in the group-element basis
(`LGTLean/Realization/GroupElement.lean`), and `H = a Σ_e h_e` with the electric operator
`h = Σ_g c(g) Θ_g` of a real class function `c` (`LGT.GroupElement.electric`), on a finite lattice
and with static charges in unitary representations `ρ_v` at the vertices. For an orthonormal basis
of the gauge-invariant states, of eigenvectors of `H` with the eigenvalues `ω_j`,

`Σ_j e^{-β₀ ω_j} = |G|^{-|V|} Σ_g Π_v tr ρ_v(g_v) · Π_e K_{β₀ a}(g_{s(e)}, g_{t(e)})`,

`K_s(x, y) = Σ_u p_s(x u y⁻¹ u⁻¹)`, `e^{-s h} = Σ_g p_s(g) Θ_g`
(`LGT.GroupElement.sum_exp_eq_sum_loop`). Such a basis exists
(`LGT.GroupElement.exists_isFixedEigenbasis_electric`).
-/

open ManyBody Matrix Finset LGT.YangMills
open scoped TensorProduct Kronecker

noncomputable section

namespace LGT

/-! ### Matrix elements in a product basis -/

section Generic

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*} [Fintype V]
  [DecidableEq V] [Fintype E] [DecidableEq E] {MM : V → Type*} [∀ v, AddCommGroup (MM v)]
  [∀ v, Module ℂ (MM v)] {ML : E → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]
  {κM : V → Type*} {κL : E → Type*} {D : G →* Matrix n n ℂ} (Λ : Lattice V E)
  (link : ∀ e, GaugeLink D (Module.End ℂ (ML e))) (matter : ∀ v, Matter D (Module.End ℂ (MM v)))
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) (bL : ∀ e, Module.Basis (κL e) ℂ (ML e))

/-- The matrix elements of a gauge transformation in a product basis. -/
theorem repr_tensor_gauge (g : V → G) (m m' : ∀ v, κM v) (x x' : ∀ e, κL e) :
    (productBasis bM bL).repr (((GaugeSystem.tensor Λ link matter).gauge g : Module.End ℂ _)
      (productBasis bM bL (m, x))) (m', x') =
        (∏ v, (bM v).repr (((matter v).charge (g v) : Module.End ℂ (MM v)) (bM v (m v))) (m' v)) *
          ∏ e, (bL e).repr (((link e).leftRight (g (Λ.src e), g (Λ.dst e)) :
            Module.End ℂ (ML e)) (bL e (x e))) (x' e) := by
  rw [productBasis_apply, GaugeSystem.tensor_gauge_tprod, productBasis,
    Module.Basis.tensorProduct_repr_tmul_apply, Basis.piTensorProduct_repr_tprod_apply,
    Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul, mul_comm]

/-- The matrix elements of an operator of a link in a product basis. -/
theorem repr_tensor_linkEmb (e : E) (K : Module.End ℂ (ML e)) (m m' : ∀ v, κM v)
    (x x' : ∀ e, κL e) :
    (productBasis bM bL).repr ((GaugeSystem.tensor Λ link matter).linkEmb e K
      (productBasis bM bL (m, x))) (m', x') =
        (∏ v, (bM v).repr (bM v (m v)) (m' v)) *
          ∏ e', (bL e').repr (Function.update (fun e ↦ bL e (x e)) e (K (bL e (x e))) e')
            (x' e') := by
  have h1 : (GaugeSystem.tensor Λ link matter).linkEmb e K
      (PiTensorProduct.tprod ℂ (fun v ↦ bM v (m v)) ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ fun e ↦ bL e (x e)) =
          PiTensorProduct.tprod ℂ (fun v ↦ bM v (m v)) ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ
            (Function.update (fun e ↦ bL e (x e)) e (K (bL e (x e)))) := by
    change LinearMap.lTensor _ (siteEnd e K) _ = _
    rw [LinearMap.lTensor_tmul, siteEnd_tprod]
  rw [productBasis_apply, h1, productBasis, Module.Basis.tensorProduct_repr_tmul_apply,
    Basis.piTensorProduct_repr_tprod_apply, Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul,
    mul_comm]

end Generic

namespace GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : V → Type*} [∀ v, Fintype (κM v)] [∀ v, DecidableEq (κM v)]

/-- **The gauge theory of a group with links in the group-element basis**, with the matter `matter`
at the vertices. -/
abbrev groupSystem (Λ : Lattice V E) {D : G →* Matrix n n ℂ}
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) :=
  GaugeSystem.tensor Λ (fun _ ↦ gaugeLink (𝕜 := ℂ) D) matter

/-- **The electric Hamiltonian** `a Σ_e h_e`, `h = Σ_g c(g) Θ_g`. -/
def electricHamiltonian (Λ : Lattice V E) {D : G →* Matrix n n ℂ}
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) (c : G → ℝ) (a : ℝ) :
    Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) :=
  ∑ e, (a : ℂ) • (groupSystem Λ matter).linkEmb e (electric ℂ fun g ↦ (c g : ℂ))

/-- The gauge transformations as operators on the states. -/
def gaugeHom (Λ : Lattice V E) {D : G →* Matrix n n ℂ}
    (matter : ∀ v, Matter D (Module.End ℂ (MM v))) :
    (V → G) →* Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) :=
  (Units.coeHom _).comp (groupSystem Λ matter).gauge

/-- The basis of the states: a basis of the charges and the group elements on the links. -/
abbrev groupBasis (bM : ∀ v, Module.Basis (κM v) ℂ (MM v)) :
    Module.Basis ((∀ v, κM v) × (E → G)) ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) :=
  productBasis bM fun _ : E ↦ Finsupp.basisSingleOne

variable {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}

/-- The matrix of an operator of a link. -/
theorem toMatrix_linkEmb (e : E) (K : Module.End ℂ (G →₀ ℂ)) :
    LinearMap.toMatrix (groupBasis bM) (groupBasis bM) ((groupSystem Λ matter).linkEmb e K) =
      1 ⊗ₖ oneSite e (LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne K) := by
  ext ⟨m', x'⟩ ⟨m, x⟩
  rw [LinearMap.toMatrix_apply, kroneckerMap_apply]
  have h0 := repr_tensor_linkEmb Λ (fun _ : E ↦ gaugeLink (𝕜 := ℂ) D) matter bM
    (fun _ : E ↦ (Finsupp.basisSingleOne : Module.Basis G ℂ (G →₀ ℂ))) e K m m' x x'
  refine h0.trans (congrArg₂ _ ?_ ?_)
  · simp only [Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, Fintype.prod_boole,
      funext_iff, eq_comm]
  · rw [oneSite, piKronecker_apply]
    refine prod_congr rfl fun e' _ ↦ ?_
    by_cases he : e' = e
    · subst he
      rw [Function.update_self, ite_eq_left rfl, LinearMap.toMatrix_apply]
    · rw [Function.update_of_ne he, ite_eq_right he, Module.Basis.repr_self, Finsupp.single_apply,
        Matrix.one_apply]
      exact if_congr eq_comm rfl rfl

omit [DecidableEq G] in
/-- The matrix of the electric operator of a link. -/
theorem toMatrix_electric [DecidableEq G] (c : G → ℂ) :
    LinearMap.toMatrix Finsupp.basisSingleOne Finsupp.basisSingleOne (electric ℂ c) =
      convolutionMatrix c := by
  ext x y
  rw [LinearMap.toMatrix_apply, electric, LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply]
  simp only [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, Finsupp.coe_basisSingleOne,
    leftHom_single, smul_eq_mul, Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply]
  rw [sum_eq_single (x * y⁻¹)]
  · simp [convolutionMatrix]
  · intro g _ hg
    have h1 : g * y ≠ x := fun h ↦ hg (eq_mul_inv_of_mul_eq h)
    simp [Finsupp.single_apply, h1]
  · exact fun h ↦ (h (mem_univ _)).elim

/-- The matrix of a gauge transformation of a link. -/
def linkShift (g h : G) : Matrix G G ℂ := .of fun x y ↦ if x = g * y * h⁻¹ then 1 else 0

/-- **The matrix of a gauge transformation.** -/
theorem toMatrix_gauge (g : V → G) :
    LinearMap.toMatrix (groupBasis bM) (groupBasis bM) (gaugeHom Λ matter g) =
      chargeMatrix bM matter g ⊗ₖ piKronecker fun e ↦ linkShift (g (Λ.src e)) (g (Λ.dst e)) := by
  ext ⟨m', x'⟩ ⟨m, x⟩
  rw [LinearMap.toMatrix_apply, kroneckerMap_apply]
  have h0 := repr_tensor_gauge Λ (fun _ : E ↦ gaugeLink (𝕜 := ℂ) D) matter bM
    (fun _ : E ↦ (Finsupp.basisSingleOne : Module.Basis G ℂ (G →₀ ℂ))) g m m' x x'
  refine h0.trans (congrArg _ ?_)
  rw [piKronecker_apply]
  refine prod_congr rfl fun e _ ↦ ?_
  change (leftHom ℂ G (g (Λ.src e)) (rightHom ℂ G (g (Λ.dst e))
    (Finsupp.basisSingleOne (R := ℂ) (x e)))) (x' e) = _
  rw [Finsupp.coe_basisSingleOne, rightHom_single, leftHom_single, Finsupp.single_apply,
    linkShift, of_apply, mul_assoc]
  exact if_congr eq_comm rfl rfl

section Exp

open scoped Matrix.Norms.Operator

/-- The exponential of an operator of the second factor. -/
theorem exp_one_kronecker {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (A : Matrix Y Y ℂ) : NormedSpace.exp ((1 : Matrix X X ℂ) ⊗ₖ A) = 1 ⊗ₖ NormedSpace.exp A := by
  let f : Matrix Y Y ℂ →ₐ[ℂ] Matrix (X × Y) (X × Y) ℂ := AlgHom.ofLinearMap
    { toFun := fun A ↦ 1 ⊗ₖ A
      map_add' := fun A B ↦ kronecker_add _ _ _
      map_smul' := fun z A ↦ kronecker_smul _ _ _ }
    one_kronecker_one fun A B ↦ by
      change (1 : Matrix X X ℂ) ⊗ₖ (A * B) = 1 ⊗ₖ A * 1 ⊗ₖ B
      rw [← mul_kronecker_mul, Matrix.one_mul]
  exact (NormedSpace.map_exp f f.toLinearMap.continuous_of_finiteDimensional A).symm

end Exp

/-- **The Gibbs operator** `e^{-β₀ H}` of the electric Hamiltonian. -/
theorem exp_electricHamiltonian (c : G → ℝ) (a β₀ : ℝ) :
    NormedSpace.exp (-((β₀ : ℂ) • LinearMap.toMatrix (groupBasis bM) (groupBasis bM)
      (electricHamiltonian Λ matter c a))) =
        1 ⊗ₖ piKronecker fun _ : E ↦
          .of fun x y ↦ (ClassHeat.weight c (β₀ * a) (x * y⁻¹) : ℂ) := by
  have h1 : -((β₀ : ℂ) • LinearMap.toMatrix (groupBasis bM) (groupBasis bM)
      (electricHamiltonian Λ matter c a)) = 1 ⊗ₖ ∑ e : E, oneSite e
        (-(((β₀ * a : ℝ) : ℂ) • convolutionMatrix fun g ↦ (c g : ℂ))) := by
    have h2 : ∀ e : E, oneSite e (-(((β₀ * a : ℝ) : ℂ) • convolutionMatrix fun g ↦ (c g : ℂ))) =
        -(((β₀ * a : ℝ) : ℂ) • oneSite e (convolutionMatrix fun g ↦ (c g : ℂ))) := fun e ↦ by
      change oneSiteHom e _ = -(_ • oneSiteHom e _)
      rw [map_neg, map_smul]
    simp only [h2, sum_neg_distrib, ← smul_sum]
    rw [electricHamiltonian, map_sum]
    simp only [map_smul, toMatrix_linkEmb, toMatrix_electric]
    rw [← smul_sum, smul_smul, ← neg_smul, ← neg_smul, kronecker_smul]
    congr 1
    · push_cast
      rfl
    · ext p q
      simp only [Matrix.sum_apply, kroneckerMap_apply, mul_sum]
  rw [h1, exp_one_kronecker, exp_sum_oneSite]
  simp only [ClassHeat.exp_convolutionMatrix]

/-- **The trace of the Gibbs operator with a gauge transformation** is a product over the links. -/
theorem trace_exp_mul_gauge {c : G → ℝ} (hc : ClassHeat.IsReal c) (a β₀ : ℝ) (g : V → G) :
    (NormedSpace.exp (-((β₀ : ℂ) • LinearMap.toMatrix (groupBasis bM) (groupBasis bM)
      (electricHamiltonian Λ matter c a))) *
        LinearMap.toMatrix (groupBasis bM) (groupBasis bM) (gaugeHom Λ matter g)).trace =
      (chargeMatrix bM matter g).trace *
        ((∏ e, ClassHeat.loop c (β₀ * a) (g (Λ.src e)) (g (Λ.dst e)) : ℝ) : ℂ) := by
  rw [exp_electricHamiltonian, toMatrix_gauge, ← mul_kronecker_mul, trace_kronecker,
    Matrix.one_mul, piKronecker_mul, trace_piKronecker, Complex.ofReal_prod]
  congr 1
  refine prod_congr rfl fun e _ ↦ ?_
  rw [ClassHeat.loop, Complex.ofReal_sum, trace]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, sum_eq_single (g (Λ.src e) * x * (g (Λ.dst e))⁻¹)]
  · rw [linkShift, of_apply, of_apply, ite_eq_left rfl, mul_one, ← ClassHeat.weight_inv hc]
    congr 2
    group
  · intro y _ hy
    rw [linkShift, of_apply, of_apply, ite_eq_right hy, mul_zero]
  · exact fun h ↦ (h (mem_univ _)).elim

/-! ### Gauge invariance and symmetry -/

theorem conjTranspose_linkShift_mul (g h : G) : (linkShift g h)ᴴ * linkShift g h = 1 := by
  ext x y
  rw [Matrix.mul_apply, Matrix.one_apply, sum_eq_single (g * y * h⁻¹)]
  · simp only [conjTranspose_apply, linkShift, of_apply, ite_true, mul_one, mul_left_inj,
      mul_right_inj, eq_comm (a := y) (b := x)]
    split_ifs <;> simp
  · intro z _ hz
    simp only [linkShift, of_apply, ite_eq_right hz, mul_zero]
  · exact fun h ↦ (h (mem_univ _)).elim

/-- **Gauge transformations with unitary charges are isometric.** -/
theorem basisInner_gaugeHom (hM : ∀ v g x y, basisInner (bM v)
      (((matter v).charge g : Module.End ℂ (MM v)) x)
      (((matter v).charge g : Module.End ℂ (MM v)) y) = basisInner (bM v) x y) (g : V → G)
    (x y : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) :
    basisInner (groupBasis bM) (gaugeHom Λ matter g x) (gaugeHom Λ matter g y) =
      basisInner (groupBasis bM) x y := by
  set U := LinearMap.toMatrix (groupBasis bM) (groupBasis bM) (gaugeHom Λ matter g) with hU
  have h1 : Uᴴ * U = 1 := by
    rw [hU, toMatrix_gauge, conjTranspose_kronecker, conjTranspose_piKronecker, ← mul_kronecker_mul,
      piKronecker_mul, chargeMatrix_unitary hM]
    simp only [conjTranspose_linkShift_mul, piKronecker_one, one_kronecker_one]
  have h2 : ∀ x y : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ)), basisInner (groupBasis bM) x y =
      star ⇑((groupBasis bM).repr x) ⬝ᵥ ⇑((groupBasis bM).repr y) := fun x y ↦ by
    rw [basisInner_eq_sum _ (Finset.subset_univ _)]
    rfl
  rw [h2, h2, ← LinearMap.toMatrix_mulVec_repr (groupBasis bM) (groupBasis bM),
    ← LinearMap.toMatrix_mulVec_repr (groupBasis bM) (groupBasis bM), ← hU, star_mulVec,
    ← dotProduct_mulVec, mulVec_mulVec, h1, one_mulVec]

omit [DecidableEq G] in
/-- The electric Hamiltonian commutes with the gauge transformations. -/
theorem commute_gaugeHom_electricHamiltonian {c : G → ℝ} (hc : ClassHeat.IsReal c) (a : ℝ)
    (g : V → G) : Commute (gaugeHom Λ matter g) (electricHamiltonian Λ matter c a) := by
  refine Commute.sum_right _ _ _ fun e _ ↦ Commute.smul_right ?_ _
  exact commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
    ((groupSystem Λ matter).conj_gauge_linkEmb_of_mem_invariants g e
      (electric_mem_invariants D _ fun g k ↦ by rw [hc.conj]))

/-- The electric Hamiltonian is symmetric. -/
theorem basisInner_electricHamiltonian {c : G → ℝ} (hc : ClassHeat.IsReal c) (a : ℝ)
    (x y : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) :
    basisInner (groupBasis bM) (electricHamiltonian Λ matter c a x) y =
      basisInner (groupBasis bM) x (electricHamiltonian Λ matter c a y) := by
  set X := LinearMap.toMatrix (groupBasis bM) (groupBasis bM) (electricHamiltonian Λ matter c a)
    with hX
  have h0 : (convolutionMatrix fun g ↦ (c g : ℂ))ᴴ = convolutionMatrix fun g ↦ (c g : ℂ) := by
    ext x y
    rw [conjTranspose_apply, convolutionMatrix, of_apply, of_apply, Complex.star_def,
      Complex.conj_ofReal, ← hc.inv]
    congr 2
    group
  have h1 : Xᴴ = X := by
    rw [hX, electricHamiltonian, map_sum, conjTranspose_sum]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [map_smul, toMatrix_linkEmb, toMatrix_electric, conjTranspose_smul, conjTranspose_kronecker,
      conjTranspose_one, oneSite, conjTranspose_piKronecker, Complex.star_def, Complex.conj_ofReal]
    refine congrArg (fun A ↦ (a : ℂ) • (1 ⊗ₖ piKronecker A)) (funext fun e' ↦ ?_)
    split_ifs
    exacts [h0, conjTranspose_one]
  have h2 : ∀ x y : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ)), basisInner (groupBasis bM) x y =
      star ⇑((groupBasis bM).repr x) ⬝ᵥ ⇑((groupBasis bM).repr y) := fun x y ↦ by
    rw [basisInner_eq_sum _ (Finset.subset_univ _)]
    rfl
  rw [h2, h2, ← LinearMap.toMatrix_mulVec_repr (groupBasis bM) (groupBasis bM),
    ← LinearMap.toMatrix_mulVec_repr (groupBasis bM) (groupBasis bM), ← hX, star_mulVec,
    ← dotProduct_mulVec, h1]

/-- **The gauge-invariant states with static charges have an orthonormal basis of eigenvectors of
the electric Hamiltonian.** -/
theorem exists_isFixedEigenbasis_electric {c : G → ℝ} (hc : ClassHeat.IsReal c) (a : ℝ)
    (hM : ∀ v g x y, basisInner (bM v) (((matter v).charge g : Module.End ℂ (MM v)) x)
      (((matter v).charge g : Module.End ℂ (MM v)) y) = basisInner (bM v) x y) :
    ∃ (J : Finset ((∀ v, κM v) × (E → G)))
      (φ : J → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) (ω : J → ℝ),
      IsFixedEigenbasis (groupBasis bM) (gaugeHom Λ matter) (electricHamiltonian Λ matter c a)
        φ ω :=
  exists_isFixedEigenbasis (basisInner_gaugeHom hM) (basisInner_electricHamiltonian hc a)
    (commute_gaugeHom_electricHamiltonian hc a)

/-- **The partition function of the gauge-invariant states with static charges.** -/
theorem sum_exp_eq_sum_loop {c : G → ℝ} (hc : ClassHeat.IsReal c) (a β₀ : ℝ)
    (hM : ∀ v g x y, basisInner (bM v) (((matter v).charge g : Module.End ℂ (MM v)) x)
      (((matter v).charge g : Module.End ℂ (MM v)) y) = basisInner (bM v) x y)
    {J : Type*} [Fintype J] {φ : J → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))} {ω : J → ℝ}
    (hφ : IsFixedEigenbasis (groupBasis bM) (gaugeHom Λ matter) (electricHamiltonian Λ matter c a)
      φ ω) :
    ∑ j, (Real.exp (-(β₀ * ω j)) : ℂ) = (Fintype.card (V → G) : ℂ)⁻¹ * ∑ g : V → G,
      (∏ v, ∑ k, (bM v).repr (((matter v).charge (g v) : Module.End ℂ (MM v)) (bM v k)) k) *
        ((∏ e, ClassHeat.loop c (β₀ * a) (g (Λ.src e)) (g (Λ.dst e)) : ℝ) : ℂ) := by
  rw [hφ.sum_exp (basisInner_gaugeHom hM) β₀]
  simp only [trace_exp_mul_gauge hc, YangMills.trace_chargeMatrix]

end GroupElement

end LGT

end
