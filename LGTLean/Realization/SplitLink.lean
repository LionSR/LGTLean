/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TrialTransfer
import LGTLean.Realization.RepresentativeFunctionsCasimir
import LGTLean.Realization.RepresentativeFunctionsHaar
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# A link with a midpoint

Put a vertex on a link and write the group element of the link as `U = U₁ U₂`. A state `f` of the
link becomes the state `f(U₁ U₂)` of the two halves. On representative functions this is an algebra
homomorphism into the tensor product (`LGT.RepFunctions.splitLink`).

* It is injective, and its range consists of the states that are invariant under the gauge
  transformations at the midpoint, `U₁ ↦ U₁ h`, `U₂ ↦ h⁻¹ U₂`
  (`LGT.RepFunctions.mem_range_splitLink`).
* The link variable becomes the matrix product of the two halves
  (`LGT.RepFunctions.splitLink_coeff`), the left translations act on the first half and the right
  translations on the second one.
* **An operator that commutes with the right translations acts on the first half only, and one that
  commutes with the left translations on the second half only**
  (`LGT.RepFunctions.splitLink_apply_of_commute_right`,
  `LGT.RepFunctions.splitLink_apply_of_commute_left`). So the electric energy `E²` of the link is
  that of the first half and that of the second half (`LGT.RepFunctions.splitLink_casimir`).
* It is an isometry for the inner product of `L²(G)` (`LGT.RepFunctions.basisInner_splitLink`).

This is the splitting of the links that are cut by a plane in reflection positivity, see
`docs/conjectures/chiral_order_temperature.md`.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

namespace RepFunctions

section Algebra

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜}

variable (D) in
/-- The value of a state of the two halves at the group elements `x`, `y`. -/
def evalTwo (x y : G) : Space D ⊗[𝕜] Space D →ₐ[𝕜] 𝕜 :=
  Algebra.TensorProduct.productMap (eval x) (eval y)

@[simp]
theorem evalTwo_tmul (x y : G) (f f' : Space D) : evalTwo D x y (f ⊗ₜ f') = f.val x * f'.val y :=
  Algebra.TensorProduct.productMap_apply_tmul _ _ _ _

/-- **A state of the two halves is determined by its values.** -/
theorem tensor_ext {s t : Space D ⊗[𝕜] Space D} (h : ∀ x y, evalTwo D x y s = evalTwo D x y t) :
    s = t := by
  classical
  rw [← sub_eq_zero]
  set r := s - t with hr
  have hr0 : ∀ x y, evalTwo D x y r = 0 := fun x y ↦ by rw [hr, map_sub, h, sub_self]
  let b := Module.Basis.ofVectorSpace 𝕜 (Space D)
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective ?_
  rw [map_zero]
  set c := TensorProduct.equivFinsuppOfBasisLeft b r with hc
  have h1 : r = c.sum fun i w ↦ b i ⊗ₜ w := by
    rw [← TensorProduct.equivFinsuppOfBasisLeft_symm_apply, hc, LinearEquiv.symm_apply_apply]
  -- the coefficients vanish at every group element
  have h2 : ∀ y, ∑ i ∈ c.support, (c i).val y • b i = 0 := fun y ↦ ext fun x ↦ by
    have h3 := hr0 x y
    rw [h1, Finsupp.sum, map_sum] at h3
    rw [sum_smul_apply]
    simp only [evalTwo_tmul] at h3
    rw [show (0 : Space D).val x = 0 from rfl, ← h3]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  refine Finsupp.ext fun i ↦ ext fun y ↦ ?_
  by_cases hi : i ∈ c.support
  · exact linearIndependent_iff'.1 b.linearIndependent _ _ (h2 y) i hi
  · rw [Finsupp.notMem_support_iff.1 hi]
    rfl

theorem exists_splitLink (f : Space D) :
    ∃ t : Space D ⊗[𝕜] Space D, ∀ x y, evalTwo D x y t = f.val (x * y) := by
  obtain ⟨κ, _, u, v, h⟩ := exists_apply_mul_eq f
  exact ⟨∑ k, u k ⊗ₜ v k, fun x y ↦ by simp [h]⟩

variable (D) in
/-- **The splitting of a link**, `f ↦ f(U₁ U₂)`. -/
def splitLink : Space D →ₐ[𝕜] Space D ⊗[𝕜] Space D where
  toFun f := (exists_splitLink f).choose
  map_one' := tensor_ext fun x y ↦ by rw [(exists_splitLink _).choose_spec, map_one]; rfl
  map_mul' f f' := tensor_ext fun x y ↦ by
    rw [map_mul, (exists_splitLink _).choose_spec, (exists_splitLink _).choose_spec,
      (exists_splitLink _).choose_spec, mul_apply]
  map_zero' := tensor_ext fun x y ↦ by rw [(exists_splitLink _).choose_spec, map_zero]; rfl
  map_add' f f' := tensor_ext fun x y ↦ by
    rw [map_add, (exists_splitLink _).choose_spec, (exists_splitLink _).choose_spec,
      (exists_splitLink _).choose_spec, add_apply]
  commutes' r := tensor_ext fun x y ↦ by
    rw [(exists_splitLink _).choose_spec, AlgHom.commutes]; rfl

@[simp]
theorem evalTwo_splitLink (x y : G) (f : Space D) :
    evalTwo D x y (splitLink D f) = f.val (x * y) :=
  (exists_splitLink f).choose_spec x y

theorem splitLink_injective : Function.Injective (splitLink D) := fun f f' h ↦ ext fun x ↦ by
  have h1 := evalTwo_splitLink x 1 f
  rwa [h, evalTwo_splitLink, mul_one, eq_comm] at h1

/-- **The link variable is the product of those of the halves.** -/
theorem splitLink_coeff (a b : n) :
    splitLink D (coeff D a b) = ∑ c, coeff D a c ⊗ₜ coeff D c b :=
  tensor_ext fun x y ↦ by simp [Matrix.mul_apply]

theorem splitLink_coeffInv (a b : n) :
    splitLink D (coeffInv D a b) = ∑ c, coeffInv D c b ⊗ₜ coeffInv D a c :=
  tensor_ext fun x y ↦ by simp [Matrix.mul_apply, mul_comm]

/-- **An operator that commutes with the right translations acts on the first half.** -/
theorem splitLink_apply_of_commute_right {A : Module.End 𝕜 (Space D)}
    (h : ∀ g, Commute A (rightHom D g)) (f : Space D) :
    splitLink D (A f) = A.rTensor (Space D) (splitLink D f) := by
  obtain ⟨κ, _, u, v, huv⟩ := exists_apply_mul_eq f
  have h1 : splitLink D f = ∑ k, u k ⊗ₜ v k := tensor_ext fun x y ↦ by simp [huv]
  refine tensor_ext fun x y ↦ ?_
  have h2 : rightHom D y f = ∑ k, (v k).val y • u k := ext fun x ↦ by
    rw [sum_smul_apply, rightHom_apply, rightTranslate_apply, huv]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have h3 : (A f).val (x * y) = (A (rightHom D y f)).val x := by
    have h4 := congrArg (fun f ↦ f.val x) (LinearMap.congr_fun (h y).eq f)
    exact h4.symm
  rw [evalTwo_splitLink, h3, h2, h1, map_sum, map_sum, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_apply, LinearMap.rTensor_tmul, evalTwo_tmul, mul_comm]

/-- **An operator that commutes with the left translations acts on the second half.** -/
theorem splitLink_apply_of_commute_left {A : Module.End 𝕜 (Space D)}
    (h : ∀ g, Commute A (leftHom D g)) (f : Space D) :
    splitLink D (A f) = A.lTensor (Space D) (splitLink D f) := by
  obtain ⟨κ, _, u, v, huv⟩ := exists_apply_mul_eq f
  have h1 : splitLink D f = ∑ k, u k ⊗ₜ v k := tensor_ext fun x y ↦ by simp [huv]
  refine tensor_ext fun x y ↦ ?_
  have h2 : leftHom D x⁻¹ f = ∑ k, (u k).val x • v k := ext fun y ↦ by
    rw [sum_smul_apply, leftHom_apply, leftTranslate_apply, inv_inv, huv]
  have h3 : (A f).val (x * y) = (A (leftHom D x⁻¹ f)).val y := by
    have h4 := congrArg (fun f ↦ f.val y) (LinearMap.congr_fun (h x⁻¹).eq f)
    simp only [mul_apply_eq_comp, leftHom_apply, leftTranslate_apply, inv_inv] at h4
    exact h4.symm
  rw [evalTwo_splitLink, h3, h2, h1, map_sum, map_sum, map_sum, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_apply, LinearMap.lTensor_tmul, evalTwo_tmul]

/-- The left translations act on the first half. -/
theorem splitLink_leftHom (g : G) (f : Space D) :
    splitLink D (leftHom D g f) = (leftHom D g).rTensor (Space D) (splitLink D f) :=
  splitLink_apply_of_commute_right (fun h ↦ commute_leftHom_rightHom g h) f

/-- The right translations act on the second half. -/
theorem splitLink_rightHom (g : G) (f : Space D) :
    splitLink D (rightHom D g f) = (rightHom D g).lTensor (Space D) (splitLink D f) :=
  splitLink_apply_of_commute_left (fun h ↦ (commute_leftHom_rightHom h g).symm) f

variable (D) in
/-- **The gauge transformation at the midpoint**, `U₁ ↦ U₁ h`, `U₂ ↦ h⁻¹ U₂`. -/
def midpointHom (h : G) : Module.End 𝕜 (Space D ⊗[𝕜] Space D) :=
  TensorProduct.map (rightHom D h) (leftHom D h)

theorem evalTwo_midpointHom (h x y : G) (t : Space D ⊗[𝕜] Space D) :
    evalTwo D x y (midpointHom D h t) = evalTwo D (x * h) (h⁻¹ * y) t := by
  induction t with
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]
  | tmul f f' => simp [midpointHom]

/-- **The states of the link are the states of the two halves that are gauge invariant at the
midpoint.** -/
theorem mem_range_splitLink {t : Space D ⊗[𝕜] Space D} :
    (∃ f, splitLink D f = t) ↔ ∀ h, midpointHom D h t = t := by
  constructor
  · rintro ⟨f, rfl⟩ h
    refine tensor_ext fun x y ↦ ?_
    rw [evalTwo_midpointHom, evalTwo_splitLink, evalTwo_splitLink, mul_assoc,
      mul_inv_cancel_left]
  · intro h
    -- the value of the second half at the unit
    let ev : Space D ⊗[𝕜] Space D →ₗ[𝕜] Space D :=
      (TensorProduct.rid 𝕜 (Space D)).toLinearMap ∘ₗ
        LinearMap.lTensor (Space D) (eval (D := D) (1 : G)).toLinearMap
    have hev : ∀ t x, (ev t).val x = evalTwo D x 1 t := fun t x ↦ by
      induction t with
      | add s t hs ht => rw [map_add, add_apply, hs, ht, map_add]
      | tmul f f' =>
        change ((TensorProduct.rid 𝕜 (Space D)) (f ⊗ₜ eval (1 : G) f')).val x = _
        rw [TensorProduct.rid_tmul, smul_apply, evalTwo_tmul, eval_apply, mul_comm]
    refine ⟨ev t, tensor_ext fun x y ↦ ?_⟩
    rw [evalTwo_splitLink, hev]
    conv_rhs => rw [← h y, evalTwo_midpointHom, inv_mul_cancel]

end Algebra

section Casimir

variable {𝕜 : Type*} [Field 𝕜] [CharZero 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n 𝕜} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D}

/-- **The electric energy of a link is that of each of its halves.** -/
theorem splitLink_casimir (hT : IsColourBasis T) (f : Space D) :
    splitLink D (casimir T f) = (casimir T).rTensor (Space D) (splitLink D f) ∧
      splitLink D (casimir T f) = (casimir T).lTensor (Space D) (splitLink D f) :=
  ⟨splitLink_apply_of_commute_right (commute_casimir_rightHom T) f,
    splitLink_apply_of_commute_left (commute_casimir_leftHom hT) f⟩

end Casimir

section Isometry

open MeasureTheory ManyBody

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)}

/-- **The splitting of a link is an isometry** for the inner product of `L²(G)` on the link and on
its halves, in terms of an orthonormal basis `b`. -/
theorem basisInner_splitLink (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
    (f f' : Space D) :
    basisInner (b.tensorProduct b) (splitLink D f) (splitLink D f') = basisInner b f f' := by
  obtain ⟨κ₁, _, u, v, huv⟩ := exists_apply_mul_eq f
  obtain ⟨κ₂, _, u', v', huv'⟩ := exists_apply_mul_eq f'
  have h1 : splitLink D f = ∑ k, u k ⊗ₜ v k := tensor_ext fun x y ↦ by simp [huv]
  have h1' : splitLink D f' = ∑ k, u' k ⊗ₜ v' k := tensor_ext fun x y ↦ by simp [huv']
  have hr : ∀ y, rightHom D y f = ∑ k, (v k).val y • u k := fun y ↦ ext fun x ↦ by
    rw [sum_smul_apply, rightHom_apply, rightTranslate_apply, huv]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hr' : ∀ y, rightHom D y f' = ∑ k, (v' k).val y • u' k := fun y ↦ ext fun x ↦ by
    rw [sum_smul_apply, rightHom_apply, rightTranslate_apply, huv']
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  -- the inner product over the first half does not depend on the second one
  have h2 : ∑ k, ∑ l, basisInner b (u k) (u' l) • (conj hU (v k) * v' l) =
      algebraMap ℂ (Space D) (basisInner b f f') := ext fun y ↦ by
    have h3 := haarInner_rightHom μ hD hU y f f'
    rw [hb, hb, hr, hr', map_sum (basisInner b), LinearMap.sum_apply] at h3
    change _ = basisInner b f f'
    rw [← h3, sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sum_apply, map_smulₛₗ, LinearMap.smul_apply, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [smul_apply, mul_apply, map_smul, smul_eq_mul, smul_eq_mul]
    change _ * (star ((v k).val y) * _) = star ((v k).val y) * _
    ring
  have h4 := congrArg (integral μ hD) h2
  have h5 : integral μ hD (algebraMap ℂ (Space D) (basisInner b f f')) = basisInner b f f' := by
    rw [integral_apply]
    change ∫ _, basisInner b f f' ∂μ = _
    simp
  rw [h5] at h4
  rw [← h4, h1, h1', map_sum (basisInner (b.tensorProduct b)), map_sum (integral μ hD),
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [basisInner_tensorProduct_tmul, map_smul, smul_eq_mul, ← hb (v k)]
  rfl

end Isometry

end RepFunctions

end LGT

end
