/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MasslessVacuaSquare
import LGTLean.Examples.Z2Square.CriticalPoint
import LGTLean.Examples.Z2Square.HiggsPhases
import LGTLean.Examples.Z2Square.PlanePotential

/-!
# Static charges in the toric code with one field

`H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v` on the space of all states of the links of the
`L × L` torus, `b = 2 |β|`. The operators `A_v` commute with `H`. A *static charge* at `v` means
`A_v = -1`. The states with the charges `s`, `A_v = s_v` for all `v`, are
`LGT.Z2.chargeSpace L s`, and `LGT.Z2.IsLowestChargeEnergy L κ b J s E` says that `E` is the lowest
energy among them.

In `LGTLean/Examples/IsingGaugeBounded.lean` and `LGTLean/Examples/IsingGaugeLinear.lean` two static
charges are described by one-dimensional representations of the gauge group at two vertices, and the
states satisfy the Gauss law with these charges. This file identifies the two descriptions:

* `LGT.Z2.isLowestChargeEnergy_iff_pure`, `LGT.Z2.isLowestChargeEnergy_iff_pair`: the lowest
  energies are the same.
* `LGT.Z2.exists_isolatedCharge_energy`: with the critical value `l` of
  `LGT.Z2.exists_topologicalOrder_iff`, **the energy of two charges is bounded, uniformly in the
  size of the torus and the positions, if `κ < l |β|`, and grows at least linearly with their
  distance if `κ > l |β|`**.
-/

open Finset Matrix ManyBody
open scoped TensorProduct Kronecker

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

/-- **The eigenvalues of a basis of fixed eigenvectors** are those of the operator on the fixed
vectors. -/
theorem IsFixedEigenbasis.mem_range_iff {M I K J : Type*} [AddCommGroup M] [Module ℂ M]
    [Fintype J] {b : Module.Basis I ℂ M} {A : K → Module.End ℂ M} {H : Module.End ℂ M} {φ : J → M}
    {ω : J → ℝ} (h : IsFixedEigenbasis b A H φ ω) (E : ℝ) :
    E ∈ Set.range ω ↔ ∃ x, x ≠ 0 ∧ (∀ g, A g x = x) ∧ H x = (E : ℂ) • x := by
  classical
  have hφ0 : ∀ j, φ j ≠ 0 := fun j h0 ↦ by
    have h1 := h.orthonormal j j
    rw [ite_eq_left rfl, h0, map_zero] at h1
    exact zero_ne_one h1
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨φ j, hφ0 j, h.fixed j, h.eigen j⟩
  · rintro ⟨x, hx0, hxA, hxH⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (h.complete x hxA)
    have hin : ∀ (d : J → ℂ) (j : J), basisInner b (φ j) (∑ i, d i • φ i) = d j := fun d j ↦ by
      rw [map_sum, sum_eq_single j]
      · rw [map_smul, h.orthonormal, smul_eq_mul]
        simp
      · intro i _ hij
        rw [map_smul, h.orthonormal, ite_eq_right hij.symm, smul_zero]
      · exact fun h ↦ (h (mem_univ _)).elim
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
      by_contra! hc
      exact hx0 (by simp [hc])
    refine ⟨j, ?_⟩
    have h1 : H (∑ i, c i • φ i) = ∑ i, (c i * ω i) • φ i := by
      rw [map_sum]
      exact sum_congr rfl fun i _ ↦ by rw [map_smul, h.eigen, smul_smul]
    have h2 := congrArg (basisInner b (φ j)) hxH
    rw [h1, hin, map_smul, hin, smul_eq_mul, mul_comm] at h2
    exact_mod_cast mul_right_cancel₀ hj h2

namespace Z2

open GroupElement YangMills YangMills.MatterSites

local notation "ℤ₂" => Multiplicative (ZMod 2)

/-! ### The matrix elements on the group elements -/

theorem laplace_cyclicWeight_two (g : ℤ₂) :
    ClassHeat.laplace (cyclicWeight 2) g = if g = 1 then 1 else -1 := by
  have huniv : (univ : Finset ℤ₂) = {1, Multiplicative.ofAdd 1} := by decide
  have hne : (1 : ℤ₂) ≠ Multiplicative.ofAdd 1 := by decide
  have w0 : cyclicWeight 2 1 = 0 := by
    unfold cyclicWeight
    exact ite_eq_right (by decide)
  have w1 : cyclicWeight 2 (Multiplicative.ofAdd 1) = 1 := by
    unfold cyclicWeight
    exact ite_eq_left (by decide)
  have hg : g = 1 ∨ g = Multiplicative.ofAdd 1 := by revert g; decide
  rw [ClassHeat.laplace, huniv, sum_pair hne, w0, w1]
  rcases hg with rfl | rfl
  · simp [w0]
  · rw [ite_eq_right hne.symm, ite_eq_right hne.symm, w1]
    norm_num

/-- The electric energy of a link: `1 - X_e`. -/
theorem oneSite_laplace_apply {E : Type*} [Fintype E] [DecidableEq E] (e : E) (U U' : E → ℤ₂) :
    oneSite e (convolutionMatrix fun g ↦ (ClassHeat.laplace (cyclicWeight 2) g : ℂ)) U U' =
      (if U' = U then 1 else 0) -
        if U' = U * Pi.mulSingle e (Multiplicative.ofAdd 1) then 1 else 0 := by
  have hne : (1 : ℤ₂) ≠ Multiplicative.ofAdd 1 := by decide
  have key : ∀ x y : ℤ₂, ((ClassHeat.laplace (cyclicWeight 2) (x * y⁻¹) : ℝ) : ℂ) =
      (if y = x then 1 else 0) - if y = x * Multiplicative.ofAdd 1 then 1 else 0 := fun x y ↦ by
    rw [laplace_cyclicWeight_two]
    have h1 : ∀ x y : ℤ₂, (x * y⁻¹ = 1 ↔ y = x) ∧
        (y = x * Multiplicative.ofAdd 1 ↔ ¬ y = x) := by decide
    obtain ⟨h2, h3⟩ := h1 x y
    by_cases h : y = x
    · rw [ite_eq_left (h2.2 h), ite_eq_left h, ite_eq_right fun h' ↦ h3.1 h' h]
      simp
    · rw [ite_eq_right fun h' ↦ h (h2.1 h'), ite_eq_right h, ite_eq_left (h3.2 h)]
      simp
  rw [oneSite, piKronecker_apply, ← mul_prod_erase _ _ (mem_univ e), ite_eq_left rfl,
    convolutionMatrix, of_apply, key]
  have h4 : ∏ e' ∈ univ.erase e, (if e' = e then (of fun x y : ℤ₂ ↦
      ((ClassHeat.laplace (cyclicWeight 2) (x * y⁻¹) : ℝ) : ℂ)) else 1) (U e') (U' e') =
        if ∀ e' ≠ e, U' e' = U e' then 1 else 0 := by
    have h5 : ∀ e' ∈ univ.erase e, (if e' = e then (of fun x y : ℤ₂ ↦
        ((ClassHeat.laplace (cyclicWeight 2) (x * y⁻¹) : ℝ) : ℂ)) else 1) (U e') (U' e') =
          if U' e' = U e' then 1 else 0 := fun e' he' ↦ by
      rw [ite_eq_right (ne_of_mem_erase he'), Matrix.one_apply]
      exact if_congr eq_comm rfl rfl
    rw [prod_congr rfl h5]
    by_cases h : ∀ e' ≠ e, U' e' = U e'
    · rw [ite_eq_left h]
      exact prod_eq_one fun e' he' ↦ ite_eq_left (h e' (ne_of_mem_erase he'))
    · rw [ite_eq_right h]
      push Not at h
      obtain ⟨e', he', h⟩ := h
      exact prod_eq_zero (mem_erase.2 ⟨he', mem_univ _⟩) (ite_eq_right h)
  rw [h4]
  have h6 : ∀ V : E → ℤ₂, U' = V ↔ U' e = V e ∧ ∀ e' ≠ e, U' e' = V e' := fun V ↦ by
    refine ⟨fun h ↦ by rw [h]; exact ⟨rfl, fun _ _ ↦ rfl⟩, fun h ↦ funext fun e' ↦ ?_⟩
    by_cases he : e' = e
    · rw [he, h.1]
    · exact h.2 e' he
  set V : E → ℤ₂ := U * Pi.mulSingle e (Multiplicative.ofAdd 1) with hV
  have hVe : V e = U e * Multiplicative.ofAdd 1 := by rw [hV, Pi.mul_apply, Pi.mulSingle_eq_same]
  have h7 : (∀ e' ≠ e, U' e' = V e') ↔ ∀ e' ≠ e, U' e' = U e' := forall₂_congr fun e' he' ↦ by
    rw [hV, Pi.mul_apply, Pi.mulSingle_eq_of_ne he', mul_one]
  by_cases h : ∀ e' ≠ e, U' e' = U e'
  · rw [ite_eq_left h, mul_one, ← hVe, if_congr ((h6 U).trans (and_iff_left h)) rfl rfl,
      if_congr ((h6 V).trans (and_iff_left (h7.2 h))) rfl rfl]
  · rw [ite_eq_right h, mul_zero, ite_eq_right fun h' ↦ h ((h6 U).1 h').2,
      ite_eq_right fun h' ↦ h (h7.1 ((h6 V).1 h').2), sub_zero]

/-! ### The states with static charges as functions of the signs of the links -/

section Transport

variable {L : ℕ} [NeZero L]
  {MM : (Fin 2 → ZMod L) → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  {κM : (Fin 2 → ZMod L) → Type*} [∀ v, Fintype (κM v)] [∀ v, DecidableEq (κM v)]
  [∀ v, Unique (κM v)] {n : Type*} [Fintype n] [DecidableEq n]
  {matter : ∀ v, Matter (cyclicCharge 2) (Module.End ℂ (MM v))}
  (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))

local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

/-- The signs of the links as elements of `ℤ₂`. -/
def linkElements : 𝒞 ≃ ((Fin 2 → ZMod L) × Fin 2 → ℤ₂) :=
  ((squareLink L).symm.arrowCongr signEquiv.symm)

theorem linkElements_apply (g : 𝒞) (e : (Fin 2 → ZMod L) × Fin 2) :
    linkElements g e = signEquiv.symm (g (squareLink L e)) := rfl

/-- **The states with one-dimensional charges at the vertices as states of the links.** -/
def chargeEquiv : ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))) ≃ₗ[ℂ] 𝓗 :=
  ((groupBasis bM).equivFun.trans (LinearEquiv.funCongrLeft ℂ ℂ
    (linkElements.trans (Equiv.uniqueProd _ _).symm))).trans (linkEquiv L).symm

theorem linkFun_chargeEquiv
    (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))) (g : 𝒞) :
    linkFun (chargeEquiv bM x) g = (groupBasis bM).repr x (default, linkElements g) :=
  congrFun ((linkEquiv L).apply_symm_apply _) g

/-- The components of the image of a vector under an operator that acts on the links only. -/
theorem repr_apply_of_toMatrix_eq
    {K : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ)))}
    {C : Matrix (∀ v, κM v) (∀ v, κM v) ℂ}
    {M : Matrix ((Fin 2 → ZMod L) × Fin 2 → ℤ₂) ((Fin 2 → ZMod L) × Fin 2 → ℤ₂) ℂ}
    (hK : LinearMap.toMatrix (groupBasis bM) (groupBasis bM) K = C ⊗ₖ M)
    (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ)))
    (U : (Fin 2 → ZMod L) × Fin 2 → ℤ₂) :
    (groupBasis bM).repr (K x) (default, U) =
      C default default * ∑ U', M U U' * (groupBasis bM).repr x (default, U') := by
  rw [← LinearMap.toMatrix_mulVec_repr (groupBasis bM) (groupBasis bM), hK, mulVec, dotProduct,
    Fintype.sum_prod_type, Fintype.sum_unique, mul_sum]
  exact sum_congr rfl fun U' _ ↦ by rw [kroneckerMap_apply, mul_assoc]

/-- The action of the electric energy of a link. -/
theorem sum_oneSite_laplace_mul (e : (Fin 2 → ZMod L) × Fin 2)
    (f : ((Fin 2 → ZMod L) × Fin 2 → ℤ₂) → ℂ) (g : 𝒞) :
    ∑ U', oneSite e (convolutionMatrix fun g ↦ (ClassHeat.laplace (cyclicWeight 2) g : ℂ))
      (linkElements g) U' * f U' =
        f (linkElements g) - f (linkElements (g * Pi.mulSingle (squareLink L e) (-1))) := by
  have h1 : linkElements g * Pi.mulSingle e (Multiplicative.ofAdd 1) =
      linkElements (g * Pi.mulSingle (squareLink L e) (-1)) := funext fun e' ↦ by
    have hs : ∀ u : ℤˣ, signEquiv.symm u * Multiplicative.ofAdd 1 = signEquiv.symm (u * -1) := by
      decide
    rw [Pi.mul_apply, linkElements_apply, linkElements_apply, Pi.mul_apply]
    by_cases he : e' = e
    · rw [he, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, hs]
    · rw [Pi.mulSingle_eq_of_ne he, Pi.mulSingle_eq_of_ne fun h ↦ he ((squareLink L).injective h),
        mul_one, mul_one]
  simp only [oneSite_laplace_apply, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib,
    sum_ite_eq', mem_univ, ite_true, h1]

/-- The magnetic energy in the signs of the links. -/
theorem plaquetteSum_linkElements (g : 𝒞) :
    plaquetteSum (cyclicCharge 2) (QuantumDouble.hypercubicPlaquettes L 2) (linkElements g) =
      2 * ∑ v, ((plaquetteSign g v : ℤ) : ℝ) := by
  have huniq : ∀ μν : {μν : Fin 2 × Fin 2 // μν.1 < μν.2}, μν = ⟨(0, 1), by decide⟩ := by decide
  have hinv : ∀ u : ℤˣ, (signEquiv.symm u)⁻¹ = signEquiv.symm u := by decide
  have hmul : ∀ u v : ℤˣ, signEquiv.symm u * signEquiv.symm v = signEquiv.symm (u * v) := by
    decide
  rw [plaquetteSum, Fintype.sum_prod_type, mul_sum, ← Equiv.sum_comp (squareVertex L)]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [Fintype.sum_eq_single ⟨(0, 1), by decide⟩ fun μν h ↦ (h (huniq μν)).elim]
  congr 1
  have h1 : (QuantumDouble.hypercubicPlaquettes L 2 (x, ⟨(0, 1), by decide⟩)).2.holonomy
      (linkElements g) = signEquiv.symm (plaquetteSign g (squareVertex L x)) := by
    refine (holonomy_hypercubicPlaquette (linkElements g) x 0 1).trans ?_
    simp only [linkElements_apply, hinv, hmul]
    congr 1
    rw [plaquetteSign]
    have e0 : squareLink L (x, 0) = (squareVertex L x, false) := rfl
    have e1 : squareLink L (x, 1) = (squareVertex L x, true) := rfl
    have e2 : squareLink L (x + Pi.single 0 1, 1) =
        (((squareVertex L x).1 + 1, (squareVertex L x).2), true) := by
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [squareLink, squareVertex, finTwoArrowEquiv]
    have e3 : squareLink L (x + Pi.single 1 1, 0) =
        (((squareVertex L x).1, (squareVertex L x).2 + 1), false) := by
      refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp [squareLink, squareVertex, finTwoArrowEquiv]
    rw [e0, e1, e2, e3]
  rw [h1, trace_cyclicCharge, Equiv.apply_symm_apply]
  simp

/-- **The Hamiltonians agree.** -/
theorem chargeEquiv_ksHamiltonian (a β : ℝ)
    (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))) :
    chargeEquiv bM (ksHamiltonian (hypercubicTorus L 2) matter (ClassHeat.laplace (cyclicWeight 2))
      a β (QuantumDouble.hypercubicPlaquettes L 2) x) =
        twoFieldHamiltonian L a (-(2 * β) : ℝ) (0 : ℝ) (0 : ℝ) (chargeEquiv bM x) := by
  refine linkFun_injective (funext fun g ↦ ?_)
  have h1 := toMatrix_ksHamiltonian (Λ := hypercubicTorus L 2) (matter := matter) (bM := bM)
    (cyclicCharge_mem_unitaryGroup 2) (ClassHeat.laplace (cyclicWeight 2)) a β (-1)
    (QuantumDouble.hypercubicPlaquettes L 2)
  rw [show (((-1 : ℝ) : ℂ)) = -1 by push_cast; rfl, neg_one_smul, neg_neg] at h1
  rw [linkFun_chargeEquiv, repr_apply_of_toMatrix_eq bM h1, linkFun_twoFieldHamiltonian_apply,
    Matrix.one_apply_eq, one_mul]
  have h2 : ∀ e : (ZMod L × ZMod L) × Bool, ManyBody.flipAt {e} = Pi.mulSingle e (-1) := fun e ↦ by
    have h2 := prod_mulSingle_eq_flipOn ({e} : Finset ((ZMod L × ZMod L) × Bool))
    rw [prod_singleton] at h2
    exact h2.symm
  have h3 : ∀ v, signAt (plaquetteSet L v) g = ((plaquetteSign g v : ℤ) : ℂ) := fun v ↦ by
    rw [← prod_plaquetteSet, signAt]
    push_cast
    rfl
  simp only [GroupFold.energy, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
    Matrix.sum_apply, smul_eq_mul, add_mul, sum_add_distrib, diagonal_apply, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, ite_true]
  have h4 : ∑ U', -(((-1 * a : ℝ) : ℂ) * ∑ e, oneSite e (convolutionMatrix fun g ↦
      (ClassHeat.laplace (cyclicWeight 2) g : ℂ)) (linkElements g) U') *
        (groupBasis bM).repr x (default, U') =
      (a : ℂ) * ∑ e, (linkFun (chargeEquiv bM x) g -
        linkFun (chargeEquiv bM x) (g * Pi.mulSingle e (-1))) := by
    rw [← Equiv.sum_comp (squareLink L)]
    simp only [linkFun_chargeEquiv, ← sum_oneSite_laplace_mul _
      (fun U' ↦ (groupBasis bM).repr x (default, U'))]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun U' _ ↦ ?_
    rw [← sum_mul]
    push_cast
    ring
  rw [h4, plaquetteSum_linkElements, ← linkFun_chargeEquiv]
  simp only [h2, h3, mul_sum]
  push_cast
  simp only [neg_zero, zero_mul, sum_const_zero, sub_zero, add_zero, sum_mul]
  congr 1
  exact sum_congr rfl fun v _ ↦ by ring

/-- **The gauge transformations agree**, up to the sign of the charges. -/
theorem linkFun_chargeEquiv_gaugeHom (k : (Fin 2 → ZMod L) → ℤ₂)
    (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))) (g : 𝒞) :
    linkFun (chargeEquiv bM (gaugeHom (hypercubicTorus L 2) matter k x)) g =
      (∏ v, (bM v).repr (((matter v).charge (k v) : Module.End ℂ (MM v)) (bM v default)) default) *
        linkFun (chargeEquiv bM x)
          (gaugeAct (Λ := squareTorus L) (fun v ↦ signEquiv (k ((squareVertex L).symm v))) g) := by
  rw [linkFun_chargeEquiv, linkFun_chargeEquiv,
    repr_apply_of_toMatrix_eq bM (toMatrix_gauge (bM := bM) k)]
  congr 1
  have h1 : ∀ U', piKronecker (fun e ↦ GroupElement.linkShift (k ((hypercubicTorus L 2).src e))
      (k ((hypercubicTorus L 2).dst e))) (linkElements g) U' =
        if U' = linkElements (gaugeAct (Λ := squareTorus L)
          (fun v ↦ signEquiv (k ((squareVertex L).symm v))) g) then 1 else 0 := fun U' ↦ by
    rw [piKronecker_apply]
    simp only [GroupElement.linkShift, of_apply, Fintype.prod_boole]
    refine if_congr ?_ rfl rfl
    rw [funext_iff]
    refine forall_congr' fun e ↦ ?_
    have h2 : ∀ (a c : ℤ₂) (w : ℤˣ) (y : ℤ₂), signEquiv.symm w = a * y * c⁻¹ ↔
        y = signEquiv.symm (signEquiv a * w * (signEquiv c)⁻¹) := by decide
    rw [linkElements_apply, linkElements_apply, gaugeAct, squareTorus_src_squareLink,
      squareTorus_dst_squareLink, Equiv.symm_apply_apply, Equiv.symm_apply_apply, h2]
  simp only [h1, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]

variable (L) in
/-- **The states with the static charges `s`**: `A_v = s_v` at every vertex `v`. -/
def chargeSpace (s : ZMod L × ZMod L → ℤˣ) : Submodule ℂ 𝓗 :=
  ⨅ v, LinearMap.ker (starOperator L v - ((s v : ℤ) : ℂ) • 1)

theorem mem_chargeSpace {s : ZMod L × ZMod L → ℤˣ} {φ : 𝓗} :
    φ ∈ chargeSpace L s ↔ ∀ v, starOperator L v φ = ((s v : ℤ) : ℂ) • φ := by
  simp only [chargeSpace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply_eq_self, sub_eq_zero]

/-- **The Gauss laws agree**: a state is invariant under all gauge transformations with the charges
`s` in the matter if and only if `A_v = s_v` at every vertex for its image. -/
theorem chargeEquiv_mem_chargeSpace_iff {s : ZMod L × ZMod L → ℤˣ}
    (hs : ∀ v, (bM v).repr (((matter v).charge (Multiplicative.ofAdd 1) : Module.End ℂ (MM v))
      (bM v default)) default = ((s (squareVertex L v) : ℤ) : ℂ))
    (x : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))) :
    chargeEquiv bM x ∈ chargeSpace L s ↔
      ∀ k, gaugeHom (hypercubicTorus L 2) matter k x = x := by
  have hss : ∀ u : ℤˣ, ((u : ℤ) : ℂ) * ((u : ℤ) : ℂ) = 1 := fun u ↦ by
    rcases Int.units_eq_one_or u with h | h <;> rw [h] <;> norm_num
  -- one vertex
  have key : ∀ v, gaugeHom (hypercubicTorus L 2) matter (Pi.mulSingle v (Multiplicative.ofAdd 1)) x
      = x ↔ starOperator L (squareVertex L v) (chargeEquiv bM x) =
        ((s (squareVertex L v) : ℤ) : ℂ) • chargeEquiv bM x := fun v ↦ by
    set k : (Fin 2 → ZMod L) → ℤ₂ := Pi.mulSingle v (Multiplicative.ofAdd 1) with hk
    have h1 : (∏ w, (bM w).repr (((matter w).charge (k w) : Module.End ℂ (MM w))
        (bM w default)) default) = ((s (squareVertex L v) : ℤ) : ℂ) := by
      rw [prod_eq_single v (fun w _ hw ↦ ?_) fun h ↦ (h (mem_univ _)).elim, hk,
        Pi.mulSingle_eq_same, hs]
      rw [hk, Pi.mulSingle_eq_of_ne hw, map_one, Units.val_one, one_apply_eq_self,
        Module.Basis.repr_self, Finsupp.single_eq_same]
    have h2 : (fun w ↦ signEquiv (k ((squareVertex L).symm w))) =
        (Pi.mulSingle (squareVertex L v) (-1) : ZMod L × ZMod L → ℤˣ) := funext fun w ↦ by
      by_cases hw : w = squareVertex L v
      · subst hw
        rw [Equiv.symm_apply_apply, Pi.mulSingle_eq_same, hk, Pi.mulSingle_eq_same]
        decide
      · rw [Pi.mulSingle_eq_of_ne hw, hk, Pi.mulSingle_eq_of_ne fun h ↦ hw (by rw [← h]; simp)]
        decide
    rw [← (chargeEquiv bM).injective.eq_iff, ← linkFun_injective.eq_iff,
      ← linkFun_injective.eq_iff (a := starOperator L _ _), funext_iff, funext_iff]
    refine forall_congr' fun g ↦ ?_
    rw [linkFun_chargeEquiv_gaugeHom, h1, h2, linkFun_starOperator]
    have h3 : linkFun (((s (squareVertex L v) : ℤ) : ℂ) • chargeEquiv bM x) g =
        ((s (squareVertex L v) : ℤ) : ℂ) * linkFun (chargeEquiv bM x) g := by
      rw [linkFun, map_smul]; rfl
    rw [h3]
    constructor <;> intro h
    · rw [← h, ← mul_assoc, hss, one_mul]
    · rw [h, ← mul_assoc, hss, one_mul]
  rw [mem_chargeSpace]
  constructor
  · intro h k
    let N : Submonoid ((Fin 2 → ZMod L) → ℤ₂) :=
      { carrier := {k | gaugeHom (hypercubicTorus L 2) matter k x = x}
        one_mem' := by
          change gaugeHom (hypercubicTorus L 2) matter 1 x = x
          rw [map_one, one_apply_eq_self]
        mul_mem' := fun {k k'} hk hk' ↦ by
          change gaugeHom (hypercubicTorus L 2) matter (k * k') x = x
          rw [map_mul, mul_apply_eq_comp, hk', hk] }
    change k ∈ N
    rw [← Finset.univ_prod_mulSingle k]
    refine Submonoid.prod_mem _ fun v _ ↦ ?_
    have hu : k v = 1 ∨ k v = Multiplicative.ofAdd 1 := by generalize k v = u; revert u; decide
    rcases hu with hu | hu
    · rw [hu, Pi.mulSingle_one]
      exact one_mem _
    · rw [hu]
      exact (key v).2 (h _)
  · intro h v
    obtain ⟨w, rfl⟩ := (squareVertex L).surjective v
    exact (key w).1 (h _)

variable (L) in
/-- **The lowest energy of the states with the static charges `s`.** -/
def IsLowestChargeEnergy (κ b J : ℝ) (s : ZMod L × ZMod L → ℤˣ) (E : ℝ) : Prop :=
  IsLeast {E : ℝ | ∃ φ ∈ chargeSpace L s, φ ≠ 0 ∧
    twoFieldHamiltonian L κ b J (0 : ℝ) φ = (E : ℂ) • φ} E

/-- The term with the `A_v` is a number on the states with given charges. -/
theorem isLowestChargeEnergy_iff_zero {κ b J : ℝ} {s : ZMod L × ZMod L → ℤˣ} {E : ℝ} :
    IsLowestChargeEnergy L κ b J s E ↔
      IsLowestChargeEnergy L κ b 0 s (E + J * ∑ v, ((s v : ℤ) : ℝ)) := by
  set c : ℝ := J * ∑ v, ((s v : ℤ) : ℝ) with hc
  have h1 : ∀ φ ∈ chargeSpace L s, twoFieldHamiltonian L κ b J (0 : ℝ) φ =
      twoFieldHamiltonian L κ b (0 : ℝ) (0 : ℝ) φ - (c : ℂ) • φ := fun φ hφ ↦ by
    have h2 : ∑ v, starOperator L v φ = (∑ v, ((s v : ℤ) : ℂ)) • φ := by
      rw [sum_smul]
      exact sum_congr rfl fun v _ ↦ mem_chargeSpace.1 hφ v
    simp only [twoFieldHamiltonian, toricCodeFieldHamiltonian, LinearMap.sub_apply,
      LinearMap.smul_apply, LinearMap.sum_apply, h2, hc, smul_smul]
    push_cast
    simp only [zero_smul, zero_mul, sub_zero]
  have h2 : ∀ e : ℝ, (∃ φ ∈ chargeSpace L s, φ ≠ 0 ∧
      twoFieldHamiltonian L κ b J (0 : ℝ) φ = (e : ℂ) • φ) ↔ ∃ φ ∈ chargeSpace L s, φ ≠ 0 ∧
        twoFieldHamiltonian L κ b (0 : ℝ) (0 : ℝ) φ = ((e + c : ℝ) : ℂ) • φ := fun e ↦ by
    refine exists_congr fun φ ↦ and_congr_right fun hφ ↦ and_congr_right fun _ ↦ ?_
    rw [h1 φ hφ, sub_eq_iff_eq_add, Complex.ofReal_add, add_smul]
  constructor
  · rintro ⟨h3, h4⟩
    refine ⟨(h2 E).1 h3, fun e he ↦ ?_⟩
    have h5 := h4 ((h2 (e - c)).2 (by rwa [sub_add_cancel]))
    linarith
  · rintro ⟨h3, h4⟩
    refine ⟨(h2 E).2 h3, fun e he ↦ ?_⟩
    have h5 := h4 ((h2 e).1 he)
    linarith

/-- **The lowest energies in the two descriptions agree.** -/
theorem isLowestChargeEnergy_iff_isLeast {s : ZMod L × ZMod L → ℤˣ}
    (hs : ∀ v, (bM v).repr (((matter v).charge (Multiplicative.ofAdd 1) : Module.End ℂ (MM v))
      (bM v default)) default = ((s (squareVertex L v) : ℤ) : ℂ)) {a β : ℝ} {J : Type*} [Fintype J]
    {φ : J → (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))} {ω : J → ℝ}
    (h : IsFixedEigenbasis (groupBasis bM) (gaugeHom (hypercubicTorus L 2) matter)
      (ksHamiltonian (hypercubicTorus L 2) matter (ClassHeat.laplace (cyclicWeight 2)) a β
        (QuantumDouble.hypercubicPlaquettes L 2)) φ ω) (E : ℝ) :
    IsLowestChargeEnergy L a (-(2 * β)) 0 s E ↔ IsLeast (Set.range ω) E := by
  have h1 : {E : ℝ | ∃ φ ∈ chargeSpace L s, φ ≠ 0 ∧
      twoFieldHamiltonian L a (-(2 * β) : ℝ) (0 : ℝ) (0 : ℝ) φ = (E : ℂ) • φ} = Set.range ω := by
    ext e
    rw [h.mem_range_iff]
    constructor
    · rintro ⟨ψ, h2, h3, h4⟩
      obtain ⟨x, rfl⟩ := (chargeEquiv bM).surjective ψ
      refine ⟨x, fun h0 ↦ h3 (by rw [h0, map_zero]),
        (chargeEquiv_mem_chargeSpace_iff bM hs x).1 h2, (chargeEquiv bM).injective ?_⟩
      rw [chargeEquiv_ksHamiltonian, h4, map_smul]
    · rintro ⟨x, h2, h3, h4⟩
      refine ⟨chargeEquiv bM x, (chargeEquiv_mem_chargeSpace_iff bM hs x).2 h3,
        (chargeEquiv bM).map_ne_zero_iff.2 h2, ?_⟩
      rw [← chargeEquiv_ksHamiltonian, h4, map_smul]
  rw [IsLowestChargeEnergy, h1]

end Transport

/-! ### Two static charges -/

section Pair

variable {L : ℕ} [NeZero L]

/-- **Two charges** at the vertices `v` and `w`. -/
def pairCharge (v w u : ZMod L × ZMod L) : ℤˣ := if u = v ∨ u = w then -1 else 1

instance (c : StaticColour) : Unique (c.Index Unit) :=
  match c with
  | .none => inferInstanceAs (Unique PUnit)
  | .quark => inferInstanceAs (Unique Unit)
  | .antiquark => inferInstanceAs (Unique Unit)

theorem cyclicCharge_two_ofAdd_one : cyclicCharge 2 (Multiplicative.ofAdd 1) () () = -1 := by
  have h1 := trace_cyclicCharge (Multiplicative.ofAdd 1)
  rw [Matrix.trace, Fintype.sum_unique, diag_apply] at h1
  refine h1.trans ?_
  rw [show signEquiv (Multiplicative.ofAdd 1) = -1 by decide]
  norm_num

/-- The charges of the static quark and antiquark. -/
theorem quarkPair_charge {x y : Fin 2 → ZMod L} (u : Fin 2 → ZMod L) :
    (Pi.basisFun ℂ ((pairColour x y u).Index Unit)).repr
      (((quarkPair (cyclicCharge 2) x y u).charge (Multiplicative.ofAdd 1) :
        Module.End ℂ ((pairColour x y u).Index Unit → ℂ))
          (Pi.basisFun ℂ ((pairColour x y u).Index Unit) default)) default =
      ((pairCharge (squareVertex L x) (squareVertex L y) (squareVertex L u) : ℤ) : ℂ) := by
  have h1 : ∀ c : StaticColour, (Pi.basisFun ℂ (c.Index Unit)).repr
      (((Matter.static (cyclicCharge 2) (c.hom (cyclicCharge 2))).charge (Multiplicative.ofAdd 1) :
        Module.End ℂ (c.Index Unit → ℂ)) (Pi.basisFun ℂ (c.Index Unit) default)) default =
      c.hom (cyclicCharge 2) (Multiplicative.ofAdd 1) default default := fun c ↦ by
    change (c.hom (cyclicCharge 2) (Multiplicative.ofAdd 1) *ᵥ
      Pi.basisFun ℂ (c.Index Unit) default) default = _
    rw [Pi.basisFun_apply, Matrix.mulVec_single_one]
    rfl
  refine (h1 _).trans ?_
  have h2 : ∀ c : StaticColour, c.hom (cyclicCharge 2) (Multiplicative.ofAdd 1) default default =
      if c = .none then 1 else -1 := fun c ↦ by
    cases c with
    | none => rfl
    | quark => exact cyclicCharge_two_ofAdd_one
    | antiquark =>
      have h3 : (Multiplicative.ofAdd 1 : ℤ₂)⁻¹ = Multiplicative.ofAdd 1 := by decide
      change cyclicCharge 2 (Multiplicative.ofAdd 1 : ℤ₂)⁻¹ () () = _
      rw [h3, cyclicCharge_two_ofAdd_one]
      rfl
  rw [h2, pairCharge]
  simp only [(squareVertex L).injective.eq_iff, pairColour]
  by_cases hx : u = x
  · simp [hx]
  · by_cases hy : u = y
    · subst hy
      simp [hx]
    · simp [hx, hy]

/-- **The lowest energy without charges.** -/
theorem isLowestChargeEnergy_iff_pure {a β : ℝ} {J₀ : Type*} [Fintype J₀]
    {φ₀ : J₀ → (⨂[ℂ] _ : Fin 2 → ZMod L, ℂ) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))} {ω₀ : J₀ → ℝ}
    (h : IsTorusEnergies L 2 (cyclicCharge 2) (cyclicWeight 2) a β φ₀ ω₀) (E : ℝ) :
    IsLowestChargeEnergy L a (-(2 * β)) 0 (fun _ ↦ 1) E ↔ IsLeast (Set.range ω₀) E :=
  isLowestChargeEnergy_iff_isLeast (noMatterBasis _) (fun v ↦ by
    change (Module.Basis.singleton Unit ℂ).repr (Module.Basis.singleton Unit ℂ default) default = _
    rw [Module.Basis.repr_self, Finsupp.single_eq_same]
    norm_num) h E

/-- **The lowest energy with two charges.** -/
theorem isLowestChargeEnergy_iff_pair {a β : ℝ} {x y : Fin 2 → ZMod L} {J : Type*} [Fintype J]
    {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
      (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))} {ω : J → ℝ}
    (h : IsTorusPairEnergies L 2 (cyclicCharge 2) (cyclicWeight 2) a β x y φ ω) (E : ℝ) :
    IsLowestChargeEnergy L a (-(2 * β)) 0 (pairCharge (squareVertex L x) (squareVertex L y)) E ↔
      IsLeast (Set.range ω) E :=
  isLowestChargeEnergy_iff_isLeast (fun v ↦ Pi.basisFun ℂ ((pairColour x y v).Index Unit))
    quarkPair_charge h E

theorem exists_isLowestChargeEnergy_zero (κ b : ℝ) {v w : ZMod L × ZMod L} (hvw : v ≠ w) :
    (∃ E, IsLowestChargeEnergy L κ b 0 (fun _ ↦ 1) E) ∧
      ∃ E, IsLowestChargeEnergy L κ b 0 (pairCharge v w) E := by
  obtain ⟨x, rfl⟩ := (squareVertex L).surjective v
  obtain ⟨y, rfl⟩ := (squareVertex L).surjective w
  obtain ⟨J₀, J₁, _, _, φ₀, φ, ω₀, ω, e₀, e₁⟩ := exists_torusEnergies_two 2 L κ (-(b / 2)) x y
  have := nonempty_of_isTorusEnergies e₀
  have := nonempty_of_isTorusPairEnergies (fun h ↦ hvw (by rw [h])) e₁
  obtain ⟨E₀, hE₀⟩ := exists_isLeast_range ω₀
  obtain ⟨E₁, hE₁⟩ := exists_isLeast_range ω
  have hb : -(2 * -(b / 2)) = b := by ring
  have h1 := (isLowestChargeEnergy_iff_pure e₀ _).2 hE₀
  have h2 := (isLowestChargeEnergy_iff_pair e₁ _).2 hE₁
  rw [hb] at h1 h2
  exact ⟨⟨_, h1⟩, _, h2⟩

/-- **There are lowest energies without charges and with two charges.** -/
theorem exists_isLowestChargeEnergy (κ b J : ℝ) {v w : ZMod L × ZMod L} (hvw : v ≠ w) :
    (∃ E, IsLowestChargeEnergy L κ b J (fun _ ↦ 1) E) ∧
      ∃ E, IsLowestChargeEnergy L κ b J (pairCharge v w) E := by
  obtain ⟨⟨E₀, h₀⟩, E₁, h₁⟩ := exists_isLowestChargeEnergy_zero κ b hvw
  exact ⟨⟨_, isLowestChargeEnergy_iff_zero.2 (by rwa [sub_add_cancel])⟩, _,
    isLowestChargeEnergy_iff_zero.2 (by rwa [sub_add_cancel])⟩

/-- The energy of the charges themselves: `2 J` for each. -/
theorem sum_pairCharge {v w : ZMod L × ZMod L} (hvw : v ≠ w) :
    ∑ u, ((pairCharge v w u : ℤ) : ℝ) = ∑ _u : ZMod L × ZMod L, (((1 : ℤˣ) : ℤ) : ℝ) - 4 := by
  have h1 : ∀ u, ((pairCharge v w u : ℤ) : ℝ) = (((1 : ℤˣ) : ℤ) : ℝ) -
      ((if u = v then 2 else 0) + if u = w then 2 else 0) := fun u ↦ by
    rw [pairCharge]
    by_cases h1 : u = v
    · have h2 : u ≠ w := fun h ↦ hvw (h1.symm.trans h)
      rw [ite_eq_left (.inl h1), ite_eq_left h1, ite_eq_right h2]
      norm_num
    · by_cases h2 : u = w
      · rw [ite_eq_left (.inr h2), ite_eq_right h1, ite_eq_left h2]
        norm_num
      · rw [ite_eq_right (by tauto), ite_eq_right h1, ite_eq_right h2]
        norm_num
  simp only [h1, sum_sub_distrib, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  ring

variable (L) in
/-- The distance of two vertices of the torus, in steps along links. -/
def vertexDist (v w : ZMod L × ZMod L) : ℕ :=
  latticeDist ((squareVertex L).symm w) ((squareVertex L).symm v)

end Pair

/-- **The energy of two static charges is bounded below the critical point and grows linearly above
it.** `l` is the critical value of the `ℤ₂` gauge theory, `E₀` the lowest energy without charges and
`E₁` that with the charges at `v` and `w`.

* For `κ < l |β|` there is `C` with `E₁ - E₀ ≤ C` for all tori and all `v ≠ w`.
* For `κ > l |β|` there is `σ > 0` such that `E₁ - E₀ ≥ σ |v - w| + 4 J` for `|v - w| ≤ r` and
  `L ≥ L₀(r)`. -/
theorem exists_isolatedCharge_energy : ∃ l : ℝ, 0 < l ∧ ∀ {a β : ℝ}, 0 < a → β < 0 →
    (HasTopologicalOrder a (2 * |β|) ↔ a < l * |β|) ∧
    (a < l * |β| → ∀ J : ℝ, ∃ C : ℝ, ∀ (L : ℕ) [NeZero L] (v w : ZMod L × ZMod L), v ≠ w →
      ∀ E₀ E₁ : ℝ, IsLowestChargeEnergy L a (2 * |β|) J (fun _ ↦ 1) E₀ →
        IsLowestChargeEnergy L a (2 * |β|) J (pairCharge v w) E₁ → E₁ - E₀ ≤ C) ∧
    (l * |β| < a → ∃ σ : ℝ, 0 < σ ∧ ∀ r : ℕ, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ v w : ZMod L × ZMod L, v ≠ w → vertexDist L v w ≤ r → ∀ J E₀ E₁ : ℝ,
        IsLowestChargeEnergy L a (2 * |β|) J (fun _ ↦ 1) E₀ →
        IsLowestChargeEnergy L a (2 * |β|) J (pairCharge v w) E₁ →
          σ * vertexDist L v w + 4 * J ≤ E₁ - E₀) := by
  obtain ⟨l, hl, H⟩ := exists_topologicalOrder_iff
  refine ⟨l, hl, fun {a β} ha hβ ↦ ⟨(H ha hβ).1, fun h1 J ↦ ?_, fun h1 ↦ ?_⟩⟩
  · obtain ⟨C, hC⟩ := ((H ha hβ).2.1 h1).2
    refine ⟨C + 4 * J, fun L _ v w hvw E₀ E₁ h₀ h₂ ↦ ?_⟩
    rw [abs_of_neg hβ, mul_neg, isLowestChargeEnergy_iff_zero] at h₀ h₂
    obtain ⟨x, rfl⟩ := (squareVertex L).surjective v
    obtain ⟨y, rfl⟩ := (squareVertex L).surjective w
    obtain ⟨J₀, J₁, _, _, φ₀, φ, ω₀, ω, e₀, e₁⟩ := exists_torusEnergies_two 2 L a β x y
    have h3 := hC L (fun h ↦ hvw (by rw [h])) e₀ e₁ _ _
      ((isLowestChargeEnergy_iff_pure e₀ _).1 h₀) ((isLowestChargeEnergy_iff_pair e₁ _).1 h₂)
    rw [sum_pairCharge hvw] at h3
    linarith
  · obtain ⟨σ, hσ, hC⟩ := ((H ha hβ).2.2 h1).2
    refine ⟨σ, hσ, fun r ↦ ?_⟩
    obtain ⟨L₀, hC⟩ := hC r
    refine ⟨L₀, fun L _ hL v w hvw hr J E₀ E₁ h₀ h₂ ↦ ?_⟩
    rw [abs_of_neg hβ, mul_neg, isLowestChargeEnergy_iff_zero] at h₀ h₂
    obtain ⟨x, rfl⟩ := (squareVertex L).surjective v
    obtain ⟨y, rfl⟩ := (squareVertex L).surjective w
    rw [vertexDist, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at hr ⊢
    obtain ⟨J₀, J₁, _, _, φ₀, φ, ω₀, ω, e₀, e₁⟩ := exists_torusEnergies_two 2 L a β x y
    have h3 := hC L hL (fun h ↦ hvw (by rw [h])) hr e₀ e₁ _ _
      ((isLowestChargeEnergy_iff_pure e₀ _).1 h₀) ((isLowestChargeEnergy_iff_pair e₁ _).1 h₂)
    rw [sum_pairCharge hvw] at h3
    linarith

end Z2

end LGT

end
