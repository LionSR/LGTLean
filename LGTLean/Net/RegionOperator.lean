/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SignFlip

/-!
# Operators on finitely many sites with values in a finite group

The sites of a set `𝔼` carry the values of a finite group `G`. For a finite set `S` of sites and
matrix elements `A h h'`, `h, h' : S → G`, let `ManyBody.regionOperator S A` be the operator

`(O ψ)(x) = Σ_{h'} A(x|_S, h') ψ(x with the values h' on S)`

on `ℓ²(𝔼 → G)`.

* `ManyBody.regionOperator_mem_region`, `ManyBody.star_regionOperator`,
  `ManyBody.norm_regionOperator_le`: it acts on the sites of `S`, the adjoint has the matrix
  elements of the adjoint matrix, and the norm is at most the sum of the moduli of the elements.
* `ManyBody.diagShift d u`: the operator `(O f)(x) = d(x) f(x u)`.
* `ManyBody.eq_regionOperator`: **every operator on the sites of `S` has this form.**
* `ManyBody.regionOperator_finiteL2`: its action on the states of finitely many sites placed on `𝔼`.

For `G = ℤ₂` compare `LGTLean/Net/SignFlip.lean`. This file mentions no gauge theory; it belongs in
QICLean.
-/

open Finset
open scoped InnerProductSpace lp

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace ManyBody

variable {𝔼 G : Type*} [DecidableEq 𝔼] [Group G] [Fintype G] [DecidableEq G]

/-- The configuration `x` with the values `h` on `S`. -/
def withValues (S : Finset 𝔼) (h : {e // e ∈ S} → G) (x : 𝔼 → G) : 𝔼 → G :=
  fun e ↦ if he : e ∈ S then h ⟨e, he⟩ else x e

/-- The values on `S`. -/
def valuesOn (S : Finset 𝔼) (x : 𝔼 → G) : {e // e ∈ S} → G := fun e ↦ x e

variable {S : Finset 𝔼}

theorem valuesOn_withValues (h : {e // e ∈ S} → G) (x : 𝔼 → G) :
    valuesOn S (withValues S h x) = h := funext fun e ↦ dite_eq_left e.property

theorem withValues_valuesOn (x : 𝔼 → G) : withValues S (valuesOn S x) x = x := funext fun e ↦ by
  unfold withValues valuesOn
  split_ifs <;> rfl

theorem withValues_of_notMem (h : {e // e ∈ S} → G) (x : 𝔼 → G) {e : 𝔼} (he : e ∉ S) :
    withValues S h x e = x e := dite_eq_right he

theorem withValues_withValues (h h' : {e // e ∈ S} → G) (x : 𝔼 → G) :
    withValues S h (withValues S h' x) = withValues S h x := funext fun e ↦ by
  unfold withValues
  split_ifs <;> rfl

theorem withValues_eq_iff {h : {e // e ∈ S} → G} {x y : 𝔼 → G} :
    withValues S h x = y ↔ h = valuesOn S y ∧ ∀ e ∉ S, x e = y e := by
  constructor
  · rintro rfl
    exact ⟨(valuesOn_withValues h x).symm, fun e he ↦ (withValues_of_notMem h x he).symm⟩
  · rintro ⟨rfl, h⟩
    funext e
    by_cases he : e ∈ S
    · exact dite_eq_left he
    · rw [withValues_of_notMem _ _ he, h e he]

/-! ### Multiplication with a function and translation -/

/-- The multiplication of a configuration with `t`. -/
def mulRightEmb (t : 𝔼 → G) : (𝔼 → G) ↪ (𝔼 → G) := ⟨fun x ↦ x * t, mul_left_injective t⟩

/-- **The operator** `(O f)(x) = d(x) f(x u)`, for a function `|d| ≤ 1` and a configuration `u`. -/
def diagShift (d : (𝔼 → G) → ℂ) (u : 𝔼 → G) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  diagonalL2 d ∘L (embedL2 (mulRightEmb u⁻¹)).toContinuousLinearMap

section DiagShift

variable {d : (𝔼 → G) → ℂ} (hd : ∀ x, ‖d x‖ ≤ 1) (u : 𝔼 → G)

include hd

theorem diagShift_apply (f : ConfigL2 𝔼 G) (x : 𝔼 → G) :
    diagShift d u f x = d x * f (x * u) := by
  rw [diagShift, ContinuousLinearMap.comp_apply, diagonalL2_apply hd]
  congr 1
  have h1 : x = mulRightEmb u⁻¹ (x * u) := (mul_inv_cancel_right x u).symm
  conv_lhs => rw [h1]
  exact embedL2_apply_map _ _ _

theorem norm_diagShift_le : ‖diagShift d u‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := norm_diagonalL2_le zero_le_one hd
  have h2 := (embedL2 (mulRightEmb (u⁻¹ : 𝔼 → G))).norm_toContinuousLinearMap_le
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

omit hd in
open scoped Classical in
theorem diagShift_ketL2 (hd : ∀ x, ‖d x‖ ≤ 1) (x y : 𝔼 → G) :
    diagShift d u (ketL2 y) x = d x * if x * u = y then 1 else 0 := by
  rw [diagShift_apply hd, ketL2_apply]

/-- It acts on the sites of `S` if `d` depends only on them and `u` is trivial elsewhere. -/
theorem diagShift_mem_region (hdS : ∀ x y, (∀ e ∈ S, x e = y e) → d x = d y)
    (hu : ∀ e ∉ S, u e = 1) : diagShift d u ∈ (configNet 𝔼 G).region S := by
  classical
  rw [mem_configNet_region_iff]
  refine ⟨fun x y ⟨e, he, hxy⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [diagShift_ketL2 u hd, ite_eq_right fun h ↦ hxy ?_, mul_zero]
    rw [← h, Pi.mul_apply, hu e he, mul_one]
  · rw [diagShift_ketL2 u hd, diagShift_ketL2 u hd, hdS x x' hx]
    have h2 : x * u = y ↔ x' * u = y' := by
      simp only [funext_iff, Pi.mul_apply]
      refine forall_congr' fun e ↦ ?_
      by_cases he : e ∈ S
      · rw [hx e he, hy e he]
      · rw [hu e he, mul_one, mul_one]
        exact iff_of_true (hxy e he) (hxy' e he)
    rw [if_congr h2 rfl rfl]

end DiagShift

/-- The matrix elements of the adjoint. -/
theorem star_ketL2_apply (O : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G) (x y : 𝔼 → G) :
    star O (ketL2 y) x = (starRingEnd ℂ) (O (ketL2 x) y) := by
  classical
  rw [ContinuousLinearMap.star_eq_adjoint, ← inner_ketL2, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm, inner_ketL2]

theorem star_diagShift_one_right {d : (𝔼 → G) → ℂ} (hd : ∀ x, ‖d x‖ ≤ 1)
    (hd' : ∀ x, (starRingEnd ℂ) (d x) = d x) : star (diagShift d 1) = diagShift d 1 := by
  classical
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  rw [star_ketL2_apply, diagShift_ketL2 1 hd, diagShift_ketL2 1 hd, map_mul, hd', mul_one, mul_one]
  by_cases h : x = y
  · rw [h, ite_eq_left rfl, map_one]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.symm, map_zero, mul_zero, mul_zero]

theorem star_diagShift_one_left (u : 𝔼 → G) :
    star (diagShift (fun _ ↦ 1) u) = diagShift (fun _ ↦ 1) u⁻¹ := by
  classical
  have h1 : ∀ x : 𝔼 → G, ‖(fun _ ↦ 1 : (𝔼 → G) → ℂ) x‖ ≤ 1 := fun _ ↦ norm_one.le
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  have h2 : y * u = x ↔ x * u⁻¹ = y := by
    rw [mul_inv_eq_iff_eq_mul, eq_comm]
  rw [star_ketL2_apply, diagShift_ketL2 _ h1, diagShift_ketL2 _ h1, one_mul, one_mul, if_congr h2
    rfl rfl]
  split_ifs <;> simp

/-! ### The operator with one matrix element -/

/-- The operator with the matrix element one from `h'` to `h`. -/
def unitRegion (S : Finset 𝔼) (h h' : {e // e ∈ S} → G) : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G :=
  diagShift (fun x ↦ if valuesOn S x = h then 1 else 0) (withValues S (h⁻¹ * h') 1)

theorem unitRegion_apply (h h' : {e // e ∈ S} → G) (f : ConfigL2 𝔼 G) (x : 𝔼 → G) :
    unitRegion S h h' f x = if valuesOn S x = h then f (withValues S h' x) else 0 := by
  rw [unitRegion, diagShift_apply fun k ↦ by split_ifs <;> simp]
  split_ifs with hx
  · rw [one_mul]
    refine congrArg f (funext fun e ↦ ?_)
    rw [Pi.mul_apply]
    unfold withValues
    split_ifs with he
    · rw [Pi.mul_apply, Pi.inv_apply, ← hx]
      exact mul_inv_cancel_left _ _
    · rw [Pi.one_apply, mul_one]
  · rw [zero_mul]

theorem norm_unitRegion_le (h h' : {e // e ∈ S} → G) : ‖unitRegion S h h'‖ ≤ 1 :=
  norm_diagShift_le (fun k ↦ by split_ifs <;> simp) _

/-! ### The operator with given matrix elements -/

/-- **The operator on the sites of `S`** with the matrix elements `A`. -/
def regionOperator (S : Finset 𝔼) (A : ({e // e ∈ S} → G) → ({e // e ∈ S} → G) → ℂ) :
    ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G := ∑ h, ∑ h', A h h' • unitRegion S h h'

variable (A : ({e // e ∈ S} → G) → ({e // e ∈ S} → G) → ℂ)

theorem regionOperator_apply (f : ConfigL2 𝔼 G) (x : 𝔼 → G) :
    regionOperator S A f x = ∑ h', A (valuesOn S x) h' * f (withValues S h' x) := by
  simp only [regionOperator, _root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, _root_.smul_apply,
    lp.coeFn_smul, Pi.smul_apply, unitRegion_apply, smul_eq_mul]
  rw [sum_eq_single (valuesOn S x) (fun h _ hh ↦ sum_eq_zero fun h' _ ↦ by
    rw [ite_eq_right hh.symm, mul_zero]) fun h ↦ (h (mem_univ _)).elim]
  exact sum_congr rfl fun h' _ ↦ by rw [ite_eq_left rfl]

theorem norm_regionOperator_le : ‖regionOperator S A‖ ≤ ∑ h, ∑ h', ‖A h h'‖ := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ ↦ (norm_sum_le _ _).trans
    (sum_le_sum fun h' _ ↦ ?_))
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_unitRegion_le h h')

open scoped Classical in
/-- The matrix elements between configurations of all sites. -/
theorem regionOperator_ketL2 (x y : 𝔼 → G) : regionOperator S A (ketL2 y) x =
    if ∀ e ∉ S, x e = y e then A (valuesOn S x) (valuesOn S y) else 0 := by
  rw [regionOperator_apply]
  simp only [ketL2_apply, withValues_eq_iff]
  split_ifs with h
  · rw [sum_eq_single (valuesOn S y) (fun h' _ hh ↦ by
      rw [ite_eq_right fun h1 ↦ hh h1.1, mul_zero]) fun h ↦ (h (mem_univ _)).elim,
      ite_eq_left ⟨rfl, h⟩, mul_one]
  · exact sum_eq_zero fun h' _ ↦ by rw [ite_eq_right fun h1 ↦ h h1.2, mul_zero]

theorem regionOperator_mem_region : regionOperator S A ∈ (configNet 𝔼 G).region S := by
  classical
  rw [mem_configNet_region_iff]
  refine ⟨fun x y ⟨e, he, hxy⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [regionOperator_ketL2, ite_eq_right fun h ↦ hxy (h e he)]
  · rw [regionOperator_ketL2, regionOperator_ketL2, ite_eq_left hxy, ite_eq_left hxy']
    congr 1
    · exact funext fun e ↦ hx e e.property
    · exact funext fun e ↦ hy e e.property

theorem star_regionOperator : star (regionOperator S A) =
    regionOperator S fun h h' ↦ (starRingEnd ℂ) (A h' h) := by
  classical
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  rw [star_ketL2_apply, regionOperator_ketL2, regionOperator_ketL2]
  by_cases h : ∀ e ∉ S, x e = y e
  · rw [ite_eq_left h, ite_eq_left fun e he ↦ (h e he).symm]
  · rw [ite_eq_right h, ite_eq_right fun h' ↦ h fun e he ↦ (h' e he).symm, map_zero]

/-- **Every operator on the sites of `S`** is given by its matrix elements. -/
theorem eq_regionOperator {O : ConfigL2 𝔼 G →L[ℂ] ConfigL2 𝔼 G}
    (hO : O ∈ (configNet 𝔼 G).region S) : O = regionOperator S fun h h' ↦
      O (ketL2 (withValues S h' 1)) (withValues S h 1) := by
  classical
  rw [mem_configNet_region_iff] at hO
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  rw [regionOperator_ketL2]
  split_ifs with h
  · refine hO.2 _ _ _ _ (fun e he ↦ ?_) (fun e he ↦ ?_) h fun e he ↦ ?_
    · exact (congrFun (valuesOn_withValues (valuesOn S x) 1) ⟨e, he⟩).symm
    · exact (congrFun (valuesOn_withValues (valuesOn S y) 1) ⟨e, he⟩).symm
    · rw [withValues_of_notMem _ _ he, withValues_of_notMem _ _ he]
  · push Not at h
    exact hO.1 x y h

/-! ### Finitely many sites placed on `𝔼` -/

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The configuration of the sites `E` placed on `𝔼`, with `1` on the other sites. -/
def placeValues (w : E ↪ 𝔼) : (E → G) ↪ (𝔼 → G) :=
  ⟨fun g ↦ Function.extend w g 1, Function.extend_injective w.injective _⟩

theorem placeValues_apply (w : E ↪ 𝔼) (g : E → G) (e : E) : placeValues w g (w e) = g e :=
  w.injective.extend_apply _ _ _

theorem placeValues_of_notMem (w : E ↪ 𝔼) (g : E → G) {x : 𝔼} (hx : ∀ e, w e ≠ x) :
    placeValues w g x = 1 := Function.extend_apply' _ _ _ fun ⟨e, he⟩ ↦ hx e he

theorem placeValues_mul (w : E ↪ 𝔼) (g u : E → G) :
    placeValues w (g * u) = placeValues w g * placeValues w u := funext fun x ↦ by
  rw [Pi.mul_apply]
  by_cases hx : ∃ e, w e = x
  · obtain ⟨e, rfl⟩ := hx
    simp only [placeValues_apply, Pi.mul_apply]
  · push Not at hx
    simp only [placeValues_of_notMem w _ hx, mul_one]

theorem mem_range_placeValues {w : E ↪ 𝔼} {x : 𝔼 → G} :
    x ∈ Set.range (placeValues (G := G) w) ↔ ∀ y, (∀ e, w e ≠ y) → x y = 1 := by
  constructor
  · rintro ⟨g, rfl⟩ y hy
    exact placeValues_of_notMem w g hy
  · intro h
    refine ⟨fun e ↦ x (w e), funext fun y ↦ ?_⟩
    by_cases hy : ∃ e, w e = y
    · obtain ⟨e, rfl⟩ := hy
      exact placeValues_apply w _ e
    · push Not at hy
      rw [placeValues_of_notMem w _ hy, h y hy]

/-- **The action of `d(x) f(x u)` on the states of finitely many sites.** -/
theorem diagShift_finiteL2 (w : E ↪ 𝔼) {d : (𝔼 → G) → ℂ} (hd : ∀ x, ‖d x‖ ≤ 1) (u : E → G)
    (φ : (E → G) → ℂ) : diagShift d (placeValues w u) (finiteL2 (placeValues w) φ) =
      finiteL2 (placeValues w) fun g ↦ d (placeValues w g) * φ (g * u) := by
  refine lp.ext (funext fun x ↦ ?_)
  rw [diagShift_apply hd]
  by_cases hx : ∃ g, placeValues w g = x
  · obtain ⟨g, rfl⟩ := hx
    rw [finiteL2_apply, ← placeValues_mul, finiteL2_apply]
  · push Not at hx
    rw [finiteL2_apply_of_notMem _ _ hx, finiteL2_apply_of_notMem, mul_zero]
    intro g hg
    refine hx (g * u⁻¹) ?_
    have h1 : placeValues w u⁻¹ * placeValues w u = 1 := by
      rw [← placeValues_mul, inv_mul_cancel]
      exact funext fun y ↦ by
        by_cases hy : ∃ e, w e = y
        · obtain ⟨e, rfl⟩ := hy
          exact placeValues_apply w _ e
        · push Not at hy
          exact placeValues_of_notMem w _ hy
    refine mul_right_cancel (b := placeValues w u) ?_
    rw [placeValues_mul, mul_assoc, h1, mul_one, hg]

/-- The operator on finitely many sites, on functions. -/
def finiteOperator (R : Finset E) (A : ({e // e ∈ R} → G) → ({e // e ∈ R} → G) → ℂ)
    (φ : (E → G) → ℂ) (g : E → G) : ℂ :=
  ∑ h', A (fun e ↦ g e) h' * φ fun e ↦ if he : e ∈ R then h' ⟨e, he⟩ else g e

/-- The values on the image of a set of sites. -/
def imageValues (w : E ↪ 𝔼) (R : Finset E) (h : {e // e ∈ R.map w} → G) : {e // e ∈ R} → G :=
  fun e ↦ h ⟨w e, mem_map_of_mem w e.property⟩

theorem imageValues_bijective (w : E ↪ 𝔼) (R : Finset E) :
    Function.Bijective (imageValues (G := G) w R) := by
  constructor
  · intro h h' hh
    funext ⟨x, hx⟩
    obtain ⟨e, he, rfl⟩ := mem_map.1 hx
    exact congrFun hh ⟨e, he⟩
  · intro h
    refine ⟨fun x ↦ h ⟨(mem_map.1 x.property).choose, (mem_map.1 x.property).choose_spec.1⟩,
      funext fun e ↦ ?_⟩
    have h1 := (mem_map.1 (mem_map_of_mem w e.property)).choose_spec.2
    exact congrArg h (Subtype.ext (w.injective h1))

/-- **The action on the states of finitely many sites.** -/
theorem regionOperator_finiteL2 (w : E ↪ 𝔼) (R : Finset E)
    (A : ({e // e ∈ R} → G) → ({e // e ∈ R} → G) → ℂ) (φ : (E → G) → ℂ) :
    regionOperator (R.map w) (fun h h' ↦ A (imageValues w R h) (imageValues w R h'))
        (finiteL2 (placeValues w) φ) = finiteL2 (placeValues w) (finiteOperator R A φ) := by
  refine lp.ext (funext fun x ↦ ?_)
  have hglue : ∀ (h : {e // e ∈ R.map w} → G) (g : E → G),
      withValues (R.map w) h (placeValues w g) = placeValues w fun e ↦
        if he : e ∈ R then imageValues w R h ⟨e, he⟩ else g e := fun h g ↦ by
    funext x
    by_cases hx : ∃ e, w e = x
    · obtain ⟨e, rfl⟩ := hx
      rw [placeValues_apply]
      by_cases he : e ∈ R
      · rw [dite_eq_left he]
        exact dite_eq_left (mem_map_of_mem w he)
      · rw [dite_eq_right he, withValues_of_notMem _ _ (by rwa [mem_map']), placeValues_apply]
    · push Not at hx
      rw [placeValues_of_notMem w _ hx, withValues_of_notMem _ _ fun h ↦ ?_,
        placeValues_of_notMem w _ hx]
      obtain ⟨e, -, he⟩ := mem_map.1 h
      exact hx e he
  rw [regionOperator_apply]
  by_cases hx : ∃ g, placeValues w g = x
  · obtain ⟨g, rfl⟩ := hx
    rw [finiteL2_apply, finiteOperator,
      ← (Equiv.ofBijective _ (imageValues_bijective (G := G) w R)).sum_comp]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [hglue, finiteL2_apply]
    congr 2
    funext e
    exact placeValues_apply w g e
  · push Not at hx
    rw [finiteL2_apply_of_notMem _ _ hx]
    refine sum_eq_zero fun h _ ↦ ?_
    rw [finiteL2_apply_of_notMem, mul_zero]
    intro g hg
    refine hx (fun e ↦ x (w e)) (funext fun y ↦ ?_)
    by_cases hy : ∃ e, w e = y
    · obtain ⟨e, rfl⟩ := hy
      exact placeValues_apply w _ e
    · push Not at hy
      have h1 := congrFun hg y
      rw [placeValues_of_notMem w _ hy, withValues_of_notMem _ _ fun h ↦ ?_] at h1
      · rw [placeValues_of_notMem w _ hy, h1]
      · obtain ⟨e, -, he⟩ := mem_map.1 h
        exact hy e he

end ManyBody

end
