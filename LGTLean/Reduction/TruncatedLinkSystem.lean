/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FermionModes
import LGTLean.Realization.CompressedLink
import LGTLean.Realization.FermionFockMinors
import LGTLean.Realization.GroupElementUnitary
import LGTLean.Reduction.CompactGroupProtection

/-!
# Lattice gauge theory with truncated links on the matrices of the configurations

A gauge system on the matrices of the configurations (`LGT.configurationSystem`) whose links have
unitary translations and contractive link variables (`LGT.GaugeLink.IsUnitaryLink`), as every
truncation of a unitary link, and whose vertices carry canonical fermions with a unitary action of
the gauge group, satisfies the hypotheses `LGT.GaugeSystem.IsUnitaryFermionSystem` of the
protection of the Gauss law. If the matrix elements of the translations and of the action on the
matter are continuous functions of the group element, the gauge group acts continuously. So the
penalty and the linear protection apply on any finite lattice, for any compact gauge group and any
truncation.

## Main definitions

* `LGT.FermionFock.IsFermionSite` — a site of canonical fermions in an orthonormal basis.

## Main results

* `LGT.isUnitaryFermionSystem_configurationSystem`, `LGT.isContinuousAction_configurationSystem`.
* `LGT.FermionFock.isFermionSite_basisMatter` — fermions with several colours.
-/

open ManyBody Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-- **A site of canonical fermions in an orthonormal basis**: the gauge group acts unitarily, `τ` is
a string element with a Hermitian matrix, `ψ†` is the adjoint of `ψ`, and the canonical
anticommutation relations hold. -/
structure FermionFock.IsFermionSite {X : Type*} (m : Matter D (Module.End ℂ (X →₀ ℂ)))
    (τ : Module.End ℂ (X →₀ ℂ)) : Prop where
  hasUnitaryCharge : GroupElement.HasUnitaryCharge m
  isJWString : m.IsJWString τ
  isCAR : m.IsCAR
  string : ∀ o o', τ (Finsupp.single o' 1) o = star (τ (Finsupp.single o 1) o')
  ψdag : ∀ a o o', m.ψdag a (Finsupp.single o' 1) o = star (m.ψ a (Finsupp.single o 1) o')

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {XL : E → Type*} [∀ e, Fintype (XL e)] [∀ e, DecidableEq (XL e)] {XM : V → Type*}
  [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)] {Λ : Lattice V E}
  {link : ∀ e, GaugeLink D (Module.End ℂ (XL e →₀ ℂ))}
  {matter : ∀ v, Matter D (Module.End ℂ (XM v →₀ ℂ))}

private theorem mem_unitary_of_star {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] {A : Type*}
    [Ring A] [Algebra ℂ A] (φ : A →ₐ[ℂ] 𝒜) (x : G →* Aˣ) (g : G) (h : star (φ (x g)) = φ (x g⁻¹)) :
    φ (x g) ∈ unitary 𝒜 := by
  rw [Unitary.mem_iff, h, ← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul, ← map_mul,
    ← map_mul, inv_mul_cancel, mul_inv_cancel, map_one, Units.val_one, map_one]
  exact ⟨rfl, rfl⟩

private theorem toLin_single_apply {X : Type*} [Fintype X] [DecidableEq X] (M : Matrix X X ℂ)
    (x y : X) : Matrix.toLinAlgEquiv (Finsupp.basisSingleOne (R := ℂ) (ι := X)) M
      (Finsupp.single y 1) x = M x y := by
  have h : (Finsupp.single y 1 : X →₀ ℂ) = Finsupp.basisSingleOne (R := ℂ) y := by simp
  rw [h, Matrix.toLinAlgEquiv_self]
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- In a C⋆-algebra an operator with `T² = 0` and `T T† + T† T = 1` has norm at most one. -/
private theorem norm_le_one_of_car {𝒜 : Type*} [CStarAlgebra 𝒜] {T : 𝒜} (h0 : T * T = 0)
    (h1 : T * star T + star T * T = 1) : ‖T‖ ≤ 1 := by
  refine norm_le_one_of_star_mul_self rfl ?_
  calc star T * T * (star T * T) = star T * (T * star T) * T := by simp only [mul_assoc]
    _ = _ := by
      rw [eq_sub_of_add_eq h1, mul_sub, sub_mul, mul_one, mul_assoc _ _ T, mul_assoc _ _ T, h0,
        mul_zero, mul_zero, sub_zero]

/-- The operators of a link given by their matrices, as a `*`-homomorphism. -/
private def linkMatrixHom (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End ℂ (XL e →₀ ℂ)))
    (matter : ∀ v, Matter D (Module.End ℂ (XM v →₀ ℂ))) (e : E) :
    Matrix (XL e) (XL e) ℂ →⋆ₙₐ[ℂ]
      Matrix ((∀ e, XL e) × (∀ v, XM v)) ((∀ e, XL e) × (∀ v, XM v)) ℂ :=
  { ((configurationSystem Λ link matter).linkEmb e).toNonUnitalAlgHom.comp
      (Matrix.toLinAlgEquiv
        (Finsupp.basisSingleOne (R := ℂ) (ι := XL e))).toAlgHom.toNonUnitalAlgHom with
    map_star' M := by
      refine (conjTranspose_configurationSystem_linkEmb Λ link matter e fun x y ↦ ?_).symm
      exact (toLin_single_apply (star M) x y).trans
        (congrArg star (toLin_single_apply M y x)).symm }

private theorem linkMatrixHom_apply (e : E) (K : Module.End ℂ (XL e →₀ ℂ)) :
    linkMatrixHom Λ link matter e (Matrix.of fun x y ↦ K (Finsupp.single y 1) x) =
      (configurationSystem Λ link matter).linkEmb e K := by
  change (configurationSystem Λ link matter).linkEmb e (Matrix.toLinAlgEquiv _ _) = _
  congr 1
  refine Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring (Finsupp.ext fun x ↦ ?_)
  exact toLin_single_apply _ x y

private theorem isUnitaryAction_aux (hl : ∀ e, (link e).IsUnitaryLink)
    (hm : ∀ v, GroupElement.HasUnitaryCharge (matter v)) :
    (configurationSystem Λ link matter).IsUnitaryAction where
  left e g := mem_unitary_of_star ((configurationSystem Λ link matter).linkEmb e) (link e).left g
    (conjTranspose_configurationSystem_linkEmb Λ link matter e ((hl e).left g))
  right e g := mem_unitary_of_star ((configurationSystem Λ link matter).linkEmb e) (link e).right g
    (conjTranspose_configurationSystem_linkEmb Λ link matter e ((hl e).right g))
  charge v g := mem_unitary_of_star ((configurationSystem Λ link matter).matterEmb v)
    (matter v).charge g (conjTranspose_configurationSystem_matterEmb Λ link matter v (hm v g))

private theorem isContraction_aux (hl : ∀ e, (link e).IsUnitaryLink) (e : E) :
    ((configurationSystem Λ link matter).U e).IsContraction := by
  have h : (configurationSystem Λ link matter).U e = Matrix.of fun a b ↦
      linkMatrixHom Λ link matter e
        ((Matrix.of fun p q ↦ (link e).U p.1 q.1 (Finsupp.single q.2 1) p.2 :
          Matrix (n × XL e) (n × XL e) ℂ).submatrix (a, ·) (b, ·)) := by
    ext a b : 1
    exact (linkMatrixHom_apply e _).symm
  rw [h]
  exact isContraction_of_blocks _ (hl e).norm_U_le_one

private theorem norm_ψ_aux {τ : ∀ v, Module.End ℂ (XM v →₀ ℂ)} (v : V)
    (hm : FermionFock.IsFermionSite (matter v) (τ v)) (a : n) :
    ‖(configurationSystem Λ link matter).matterEmb v ((matter v).ψ a)‖ ≤ 1 := by
  have h1 : star ((configurationSystem Λ link matter).matterEmb v ((matter v).ψ a)) =
      (configurationSystem Λ link matter).matterEmb v ((matter v).ψdag a) :=
    conjTranspose_configurationSystem_matterEmb Λ link matter v (hm.ψdag a)
  have h2 : (matter v).ψ a * (matter v).ψ a = 0 := by
    have h := hm.isCAR.ψ_ψ a a
    rwa [← two_smul ℂ, smul_eq_zero_iff_right two_ne_zero] at h
  refine norm_le_one_of_car ?_ ?_
  · rw [← map_mul, h2, map_zero]
  · rw [h1, ← map_mul, ← map_mul, ← map_add, hm.isCAR.ψ_ψdag, ite_eq_left rfl, map_one]

/-- **A gauge system with truncated unitary links and canonical fermions satisfies the hypotheses of
the protection of the Gauss law**, on any finite lattice. -/
theorem isUnitaryFermionSystem_configurationSystem (hl : ∀ e, (link e).IsUnitaryLink)
    {τ : ∀ v, Module.End ℂ (XM v →₀ ℂ)}
    (hm : ∀ v, FermionFock.IsFermionSite (matter v) (τ v)) :
    (configurationSystem Λ link matter).IsUnitaryFermionSystem τ where
  isUnitaryAction := isUnitaryAction_aux hl fun v ↦ (hm v).hasUnitaryCharge
  isAdjointLink e a b :=
    conjTranspose_configurationSystem_linkEmb Λ link matter e ((hl e).Urev a b)
  isContraction_U := isContraction_aux hl
  isJWString v := (hm v).isJWString
  isSelfAdjointString v :=
    conjTranspose_configurationSystem_matterEmb Λ link matter v (hm v).string
  isAdjointMatter v a :=
    conjTranspose_configurationSystem_matterEmb Λ link matter v ((hm v).ψdag a)
  norm_ψ_le_one v := norm_ψ_aux v (hm v)

/-- **The gauge group acts continuously** if the matrix elements of the translations of the links
and of the action on the matter are continuous functions of the group element. -/
theorem isContinuousAction_configurationSystem [TopologicalSpace G]
    (hL : ∀ e x y, Continuous fun g ↦
      ((link e).left g : Module.End ℂ (XL e →₀ ℂ)) (Finsupp.single y 1) x)
    (hR : ∀ e x y, Continuous fun g ↦
      ((link e).right g : Module.End ℂ (XL e →₀ ℂ)) (Finsupp.single y 1) x)
    (hM : ∀ v o o', Continuous fun g ↦
      ((matter v).charge g : Module.End ℂ (XM v →₀ ℂ)) (Finsupp.single o' 1) o) :
    (configurationSystem Λ link matter).IsContinuousAction where
  left e := continuous_matrix fun q q' ↦ by
    simp only [configurationSystem_linkEmb_apply]
    split_ifs
    exacts [hL e _ _, continuous_const]
  right e := continuous_matrix fun q q' ↦ by
    simp only [configurationSystem_linkEmb_apply]
    split_ifs
    exacts [hR e _ _, continuous_const]
  charge v := continuous_matrix fun q q' ↦ by
    simp only [configurationSystem_matterEmb_apply]
    split_ifs
    exacts [hM v _ _, continuous_const]

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ} {χ : G →* ℂˣ}

/-- **Fermions with several colours in a unitary representation**, with a static charge given by a
character with values of modulus one. -/
theorem isFermionSite_basisMatter (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
    (hχ : ∀ g, (χ g⁻¹ : ℂ) = star (χ g : ℂ)) :
    IsFermionSite (basisMatter D χ) (diagEnd fun s : Finset n ↦ (-1 : ℂ) ^ s.card) where
  hasUnitaryCharge := hasUnitaryCharge_of_star hD hχ
  isJWString := isJWString_basisMatter D χ
  isCAR := isCAR_basisMatter D χ
  string o o' := by
    rw [diagEnd_single, diagEnd_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : o = o'
    · subst h
      simp
    · simp [h, Ne.symm h]
  ψdag := basisMatter_ψdag_single_apply D χ

/-- The action of the gauge group on the fermions is continuous: its matrix elements are minors of
`D(g)` times `χ(g)`. -/
theorem continuous_charge_basisMatter [TopologicalSpace G] (hD : Continuous D)
    (hχ : Continuous fun g ↦ (χ g : ℂ)) (s t : Finset n) :
    Continuous fun g ↦ ((basisMatter D χ).charge g : Module.End ℂ (Finset n →₀ ℂ))
      (Finsupp.single t 1) s := by
  simp only [basisMatter_charge, LinearMap.smul_apply, Finsupp.smul_apply]
  refine hχ.smul ?_
  simp only [basisConj_single_eq_fockInner, secondQ_basis, map_sum, map_smul]
  exact continuous_finsetSum _ fun T _ ↦
    ((hD.matrix_submatrix _ _).matrix_det).smul (continuous_const (y := fockInner n _ _))

end FermionFock

end LGT
