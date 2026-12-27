/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OnSiteDynamics
import LGTLean.Net.StatesProjection

/-!
# Products of `Z` and `X` on infinitely many qubits

On the square-summable functions of the configurations `x : 𝔼 → {1, -1}` of a set `𝔼` of any size
the operator `ManyBody.signFlip G F` is `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e`, for finite sets `G` and `F`:

  `(Π_{e ∈ G} Z_e Π_{e ∈ F} X_e f)(x) = (Π_{e ∈ G} x_e) f(x with the signs in F changed)`.

* `ManyBody.signFlip_mem_region`: it is an operator on the sites of `G ∪ F`.
* `ManyBody.region_le_span_signFlip`: **every operator on the sites of `Y` is a linear combination
  of the products with `G, F ⊆ Y`**.
* `ManyBody.placeState w`: the states of the qubits `E`, placed on `𝔼` by an injective map `w`, with
  the configuration `1` on all other sites; `ManyBody.signFlip_placeState`: the products of `Z` and
  `X` on the image act on them as on the states of `E`.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset LGT
open scoped InnerProductSpace lp

noncomputable section

namespace ManyBody

variable {𝔼 : Type*} [DecidableEq 𝔼]

/-- The configuration that is `-1` on `F` and `1` elsewhere. -/
def flipAt (F : Finset 𝔼) : 𝔼 → ℤˣ := fun e ↦ if e ∈ F then -1 else 1

theorem flipAt_mul_self (F : Finset 𝔼) : flipAt F * flipAt F = 1 :=
  funext fun _ ↦ Int.units_mul_self _

theorem flipAt_empty : flipAt (∅ : Finset 𝔼) = 1 := rfl

/-- The product of the signs in `G`, as a complex number. -/
def signAt (G : Finset 𝔼) (x : 𝔼 → ℤˣ) : ℂ := ∏ e ∈ G, ((x e : ℤ) : ℂ)

omit [DecidableEq 𝔼] in
theorem signAt_eq_one_or (G : Finset 𝔼) (x : 𝔼 → ℤˣ) : signAt G x = 1 ∨ signAt G x = -1 := by
  have h1 : signAt G x = (((∏ e ∈ G, x e : ℤˣ) : ℤ) : ℂ) := by
    rw [signAt]
    push_cast
    rfl
  rw [h1]
  rcases Int.units_eq_one_or (∏ e ∈ G, x e) with h | h <;> simp [h]

omit [DecidableEq 𝔼] in
theorem norm_signAt (G : Finset 𝔼) (x : 𝔼 → ℤˣ) : ‖signAt G x‖ = 1 := by
  rcases signAt_eq_one_or G x with h | h <;> simp [h]

omit [DecidableEq 𝔼] in
theorem star_signAt (G : Finset 𝔼) (x : 𝔼 → ℤˣ) : (starRingEnd ℂ) (signAt G x) = signAt G x := by
  rcases signAt_eq_one_or G x with h | h <;> simp [h]

omit [DecidableEq 𝔼] in
@[simp]
theorem signAt_empty (x : 𝔼 → ℤˣ) : signAt ∅ x = 1 := prod_empty

/-- The change of the signs in `F`. -/
def flipEmb (F : Finset 𝔼) : (𝔼 → ℤˣ) ↪ (𝔼 → ℤˣ) :=
  ⟨fun x ↦ x * flipAt F, mul_left_injective _⟩

/-- **The product** `Π_{e ∈ G} Z_e Π_{e ∈ F} X_e`. -/
def signFlip (G F : Finset 𝔼) : ConfigL2 𝔼 ℤˣ →L[ℂ] ConfigL2 𝔼 ℤˣ :=
  diagonalL2 (signAt G) ∘L (embedL2 (flipEmb F)).toContinuousLinearMap

theorem signFlip_apply (G F : Finset 𝔼) (f : ConfigL2 𝔼 ℤˣ) (x : 𝔼 → ℤˣ) :
    signFlip G F f x = signAt G x * f (x * flipAt F) := by
  have h1 : x = flipEmb F (x * flipAt F) := by
    change x = x * flipAt F * flipAt F
    rw [mul_assoc, flipAt_mul_self, mul_one]
  rw [signFlip, ContinuousLinearMap.comp_apply, diagonalL2_apply fun k ↦ (norm_signAt G k).le]
  congr 1
  conv_lhs => rw [h1]
  exact embedL2_apply_map _ _ _

theorem norm_signFlip_le (G F : Finset 𝔼) : ‖signFlip G F‖ ≤ 1 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 := norm_diagonalL2_le zero_le_one fun k ↦ (norm_signAt G k).le
  have h2 := (embedL2 (flipEmb F)).norm_toContinuousLinearMap_le
  exact (mul_le_mul h1 h2 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

theorem signFlip_empty : signFlip (∅ : Finset 𝔼) ∅ = 1 :=
  ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun x ↦ by
    rw [signFlip_apply, signAt_empty, one_mul, flipAt_empty, mul_one]
    rfl)

open Classical in
theorem signFlip_ketL2 (G F : Finset 𝔼) (x y : 𝔼 → ℤˣ) :
    signFlip G F (ketL2 y) x = signAt G x * if x * flipAt F = y then 1 else 0 := by
  rw [signFlip_apply, ketL2_apply]

/-- **The product of two products on disjoint sets of sites.** -/
theorem signFlip_mul {G F G' F' : Finset 𝔼} (hG : Disjoint G G') (hF : Disjoint F F')
    (h : Disjoint F G') : signFlip G F * signFlip G' F' = signFlip (G ∪ G') (F ∪ F') := by
  refine ContinuousLinearMap.ext fun f ↦ lp.ext (funext fun x ↦ ?_)
  have h1 : signAt G' (x * flipAt F) = signAt G' x := prod_congr rfl fun e he ↦ by
    rw [Pi.mul_apply, flipAt, ite_eq_right fun h' ↦ disjoint_left.1 h h' he, mul_one]
  have h2 : flipAt F * flipAt F' = flipAt (F ∪ F') := funext fun e ↦ by
    simp only [Pi.mul_apply, flipAt, mem_union]
    by_cases h3 : e ∈ F
    · simp [h3, disjoint_left.1 hF h3]
    · simp [h3]
  rw [mul_apply_eq_comp, signFlip_apply, signFlip_apply, signFlip_apply, h1, mul_assoc x, h2,
    ← mul_assoc]
  congr 1
  exact (prod_union hG).symm

/-- The operator acts on the sites of `G ∪ F`. -/
theorem signFlip_mem_region (G F : Finset 𝔼) :
    signFlip G F ∈ (configNet 𝔼 ℤˣ).region (G ∪ F) := by
  classical
  rw [mem_configNet_region_iff]
  refine ⟨fun x y ⟨e, he, hxy⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [signFlip_ketL2, ite_eq_right fun h ↦ hxy ?_, mul_zero]
    rw [← h, Pi.mul_apply, flipAt, ite_eq_right fun h' ↦ he (mem_union_right _ h'), mul_one]
  · rw [signFlip_ketL2, signFlip_ketL2]
    have h1 : signAt G x = signAt G x' :=
      prod_congr rfl fun e he ↦ by rw [hx e (mem_union_left _ he)]
    have h2 : x * flipAt F = y ↔ x' * flipAt F = y' := by
      simp only [funext_iff, Pi.mul_apply]
      refine forall_congr' fun e ↦ ?_
      by_cases he : e ∈ G ∪ F
      · rw [hx e he, hy e he]
      · rw [flipAt, ite_eq_right fun h' ↦ he (mem_union_right _ h'), mul_one, mul_one]
        exact iff_of_true (hxy e he) (hxy' e he)
    rw [h1, if_congr h2 rfl rfl]

/-- The products of `Z` and the products of `X` are self-adjoint. -/
theorem star_signFlip {G F : Finset 𝔼} (h : G = ∅ ∨ F = ∅) :
    star (signFlip G F) = signFlip G F := by
  classical
  refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
  have h1 : star (signFlip G F) (ketL2 y) x = (starRingEnd ℂ) (signFlip G F (ketL2 x) y) := by
    rw [ContinuousLinearMap.star_eq_adjoint, ← inner_ketL2,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_ketL2]
  have h2 : y * flipAt F = x ↔ x * flipAt F = y := by
    constructor <;> rintro rfl <;> rw [mul_assoc, flipAt_mul_self, mul_one]
  rw [h1, signFlip_ketL2, signFlip_ketL2, map_mul, star_signAt]
  simp only [h2]
  rcases h with rfl | rfl
  · split_ifs <;> simp
  · rw [flipAt_empty, mul_one]
    split_ifs with h3
    · rw [h3]; simp
    · simp

/-- The average of the products of signs is the indicator of one configuration on `Y`. -/
private theorem sum_signAt_mul (Y S : Finset 𝔼) (x : 𝔼 → ℤˣ) :
    ((2 : ℂ) ^ Y.card)⁻¹ * ∑ G ∈ Y.powerset, signAt G (flipAt S) * signAt G x =
      if ∀ e ∈ Y, x e = flipAt S e then 1 else 0 := by
  have h1 : ∑ G ∈ Y.powerset, signAt G (flipAt S) * signAt G x =
      ∏ e ∈ Y, (1 + ((flipAt S e : ℤ) : ℂ) * ((x e : ℤ) : ℂ)) := by
    rw [prod_one_add]
    exact sum_congr rfl fun G _ ↦ by rw [signAt, signAt, prod_mul_distrib]
  have h2 : ∀ e, (1 + ((flipAt S e : ℤ) : ℂ) * ((x e : ℤ) : ℂ)) =
      2 * if x e = flipAt S e then 1 else 0 := fun e ↦ by
    rcases Int.units_eq_one_or (x e) with h | h <;>
      rcases Int.units_eq_one_or (flipAt S e) with h' | h' <;> rw [h, h'] <;> norm_num
  rw [h1, prod_congr rfl fun e _ ↦ h2 e, prod_mul_distrib, prod_const, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul]
  by_cases h : ∀ e ∈ Y, x e = flipAt S e
  · rw [ite_eq_left h]
    exact prod_eq_one fun e he ↦ ite_eq_left (h e he)
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨e, he, hne⟩ := h
    exact prod_eq_zero he (ite_eq_right hne)

private theorem flipAt_filter (Y : Finset 𝔼) (x : 𝔼 → ℤˣ) {e : 𝔼} (he : e ∈ Y) :
    flipAt (Y.filter fun e ↦ x e = -1) e = x e := by
  rw [flipAt]
  rcases Int.units_eq_one_or (x e) with h | h
  · rw [ite_eq_right (by simp [h]), h]
  · rw [ite_eq_left (mem_filter.2 ⟨he, h⟩), h]

/-- **The operators on the sites of `Y` are the linear combinations of the products** of `Z_e` and
`X_e` with `e ∈ Y`. -/
theorem region_le_span_signFlip (Y : Finset 𝔼) {O : ConfigL2 𝔼 ℤˣ →L[ℂ] ConfigL2 𝔼 ℤˣ}
    (hO : O ∈ (configNet 𝔼 ℤˣ).region Y) :
    O ∈ Submodule.span ℂ {T | ∃ G F, G ⊆ Y ∧ F ⊆ Y ∧ T = signFlip G F} := by
  classical
  rw [mem_configNet_region_iff] at hO
  have key : O = ∑ F ∈ Y.powerset, ∑ S ∈ Y.powerset,
      O (ketL2 (flipAt S * flipAt F)) (flipAt S) • (((2 : ℂ) ^ Y.card)⁻¹ •
        ∑ G ∈ Y.powerset, signAt G (flipAt S) • signFlip G F) := by
    refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
    have h1 : ∀ F S : Finset 𝔼, (O (ketL2 (flipAt S * flipAt F)) (flipAt S) •
        (((2 : ℂ) ^ Y.card)⁻¹ • ∑ G ∈ Y.powerset, signAt G (flipAt S) • signFlip G F))
          (ketL2 y) x = O (ketL2 (flipAt S * flipAt F)) (flipAt S) *
            ((if ∀ e ∈ Y, x e = flipAt S e then 1 else 0) *
              if x * flipAt F = y then 1 else 0) := fun F S ↦ by
      rw [← sum_signAt_mul, _root_.smul_apply, _root_.smul_apply, _root_.sum_apply, lp.coeFn_smul,
        lp.coeFn_smul, lp.coeFn_sum, Pi.smul_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
        smul_eq_mul, mul_assoc, sum_mul]
      congr 2
      refine sum_congr rfl fun G _ ↦ ?_
      rw [_root_.smul_apply, lp.coeFn_smul, Pi.smul_apply, signFlip_ketL2, smul_eq_mul, mul_assoc]
    simp only [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply, h1]
    set S₀ := Y.filter fun e ↦ x e = -1 with hS₀
    have hS₀x : ∀ e ∈ Y, x e = flipAt S₀ e := fun e he ↦ (flipAt_filter Y x he).symm
    have hS : ∀ F, ∑ S ∈ Y.powerset, O (ketL2 (flipAt S * flipAt F)) (flipAt S) *
        ((if ∀ e ∈ Y, x e = flipAt S e then (1 : ℂ) else 0) * if x * flipAt F = y then 1 else 0) =
        O (ketL2 (flipAt S₀ * flipAt F)) (flipAt S₀) * if x * flipAt F = y then 1 else 0 :=
      fun F ↦ by
        rw [sum_eq_single S₀ (fun S hS hne ↦ ?_) fun h ↦ absurd (mem_powerset.2
          (filter_subset _ _)) h, ite_eq_left hS₀x, one_mul]
        rw [ite_eq_right fun h ↦ hne ?_, zero_mul, mul_zero]
        ext e
        rw [hS₀, mem_filter]
        constructor
        · intro he
          have he' := mem_powerset.1 hS he
          exact ⟨he', by rw [h e he', flipAt, ite_eq_left he]⟩
        · rintro ⟨he, hx⟩
          by_contra h'
          rw [h e he, flipAt, ite_eq_right h'] at hx
          exact absurd hx (by decide)
    simp only [hS]
    by_cases hxy : ∀ e ∉ Y, x e = y e
    · set F₀ := Y.filter fun e ↦ (x * y) e = -1 with hF₀
      have hF₀x : x * flipAt F₀ = y := funext fun e ↦ by
        rw [Pi.mul_apply]
        by_cases he : e ∈ Y
        · rw [hF₀, flipAt_filter Y (x * y) he, Pi.mul_apply, ← mul_assoc, Int.units_mul_self,
            one_mul]
        · rw [flipAt, ite_eq_right fun h ↦ he (mem_filter.1 h).1, mul_one, hxy e he]
      rw [sum_eq_single F₀ (fun F hF hne ↦ ?_) fun h ↦ absurd (mem_powerset.2
        (filter_subset _ _)) h, ite_eq_left hF₀x, mul_one]
      · refine hO.2 _ _ _ _ hS₀x (fun e he ↦ ?_) hxy fun e he ↦ ?_
        · rw [Pi.mul_apply, ← hS₀x e he, ← hF₀x, Pi.mul_apply]
        · rw [Pi.mul_apply, flipAt, flipAt, ite_eq_right fun h ↦ he (mem_filter.1 h).1,
            ite_eq_right fun h ↦ he (mem_filter.1 h).1, mul_one]
      · rw [ite_eq_right fun h ↦ hne ?_, mul_zero]
        have h2 : flipAt F = flipAt F₀ := mul_left_cancel (h.trans hF₀x.symm)
        ext e
        have h3 := congrFun h2 e
        rw [flipAt, flipAt] at h3
        by_cases h4 : e ∈ F <;> by_cases h5 : e ∈ F₀
        · exact iff_of_true h4 h5
        · rw [ite_eq_left h4, ite_eq_right h5] at h3
          exact absurd h3 (by decide)
        · rw [ite_eq_right h4, ite_eq_left h5] at h3
          exact absurd h3 (by decide)
        · exact iff_of_false h4 h5
    · push Not at hxy
      obtain ⟨e, he, hne⟩ := hxy
      rw [hO.1 x y ⟨e, he, hne⟩]
      refine (sum_eq_zero fun F hF ↦ ?_).symm
      rw [ite_eq_right fun h ↦ hne ?_, mul_zero]
      rw [← h, Pi.mul_apply, flipAt, ite_eq_right fun h' ↦ he (mem_powerset.1 hF h'), mul_one]
  rw [key]
  exact sum_mem fun F hF ↦ sum_mem fun S _ ↦ Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (sum_mem fun G hG ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨G, F, mem_powerset.1 hG, mem_powerset.1 hF, rfl⟩)))

/-! ### Finitely many qubits placed on the set of sites -/

section Place

variable {E : Type*} (w : E ↪ 𝔼)

omit [DecidableEq 𝔼] in
/-- The configuration of the sites `E` placed on `𝔼`, with `1` on the other sites. -/
def extendConfig : (E → ℤˣ) ↪ (𝔼 → ℤˣ) :=
  ⟨fun g ↦ Function.extend w g 1, Function.extend_injective w.injective _⟩

omit [DecidableEq 𝔼] in
theorem extendConfig_apply (g : E → ℤˣ) (e : E) : extendConfig w g (w e) = g e :=
  w.injective.extend_apply _ _ _

omit [DecidableEq 𝔼] in
theorem extendConfig_of_notMem (g : E → ℤˣ) {x : 𝔼} (hx : ∀ e, w e ≠ x) :
    extendConfig w g x = 1 :=
  Function.extend_apply' _ _ _ fun ⟨e, he⟩ ↦ hx e he

theorem extendConfig_mul_flipAt [DecidableEq E] (g : E → ℤˣ) (F : Finset E) :
    extendConfig w g * flipAt (F.map w) = extendConfig w (g * flipAt F) := funext fun x ↦ by
  rw [Pi.mul_apply]
  by_cases hx : ∃ e, w e = x
  · obtain ⟨e, rfl⟩ := hx
    rw [extendConfig_apply, extendConfig_apply, Pi.mul_apply, flipAt, flipAt]
    simp only [mem_map']
  · push Not at hx
    rw [extendConfig_of_notMem w _ hx, extendConfig_of_notMem w _ hx, flipAt, ite_eq_right, one_mul]
    intro h
    obtain ⟨e, -, he⟩ := mem_map.1 h
    exact hx e he

variable [Fintype E]

omit [DecidableEq 𝔼] in
/-- **The states of the qubits `E` placed on `𝔼`**: the function `φ` of the configurations of `E`,
with the configuration `1` on all other sites. -/
def placeState [DecidableEq E] : ((E → ℤˣ) → ℂ) →ₗ[ℂ] ConfigL2 𝔼 ℤˣ where
  toFun φ := finiteL2 (extendConfig w) φ
  map_add' φ φ' := by simp only [finiteL2, Pi.add_apply, add_smul, sum_add_distrib]
  map_smul' c φ := by
    simp only [finiteL2, Pi.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

variable [DecidableEq E]

omit [DecidableEq 𝔼] in
theorem placeState_apply (φ : (E → ℤˣ) → ℂ) (g : E → ℤˣ) :
    placeState w φ (extendConfig w g) = φ g :=
  finiteL2_apply (extendConfig w) φ g

omit [DecidableEq 𝔼] in
theorem placeState_of_notMem (φ : (E → ℤˣ) → ℂ) {x : 𝔼 → ℤˣ} (hx : ∀ g, extendConfig w g ≠ x) :
    placeState w φ x = 0 :=
  finiteL2_apply_of_notMem (extendConfig w) φ hx

omit [DecidableEq 𝔼] in
theorem inner_placeState (φ φ' : (E → ℤˣ) → ℂ) :
    ⟪placeState w φ, placeState w φ'⟫_ℂ = ∑ g, star (φ g) * φ' g := by
  refine (inner_finiteL2_left (extendConfig w) φ _).trans (sum_congr rfl fun g _ ↦ ?_)
  exact congrArg _ (placeState_apply w φ' g)

/-- **The products of `Z` and `X` on the placed sites** act as on the states of `E`. -/
theorem signFlip_placeState (G F : Finset E) (φ : (E → ℤˣ) → ℂ) :
    signFlip (G.map w) (F.map w) (placeState w φ) =
      placeState w fun g ↦ signAt G g * φ (g * flipAt F) := by
  refine lp.ext (funext fun x ↦ ?_)
  rw [signFlip_apply]
  by_cases hx : ∃ g, extendConfig w g = x
  · obtain ⟨g, rfl⟩ := hx
    rw [extendConfig_mul_flipAt, placeState_apply, placeState_apply, signAt, prod_map]
    simp only [extendConfig_apply]
    rfl
  · push Not at hx
    rw [placeState_of_notMem w _ hx, placeState_of_notMem w, mul_zero]
    intro g hg
    refine hx (g * flipAt F) ?_
    rw [← extendConfig_mul_flipAt, hg, mul_assoc, flipAt_mul_self, mul_one]

end Place

end ManyBody

end
