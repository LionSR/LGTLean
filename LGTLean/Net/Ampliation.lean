/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ConfigurationSpace
import Mathlib.Algebra.Star.StarAlgHom

/-!
# Operators on one of two factors

Let the set `Z` be identified with `X × Y`. A function `f` of `ℓ²(Z)` has the slices
`f_y(x) = f(x, y)` in `ℓ²(X)`, with `∑_y ‖f_y‖² = ‖f‖²`. An operator `O` on `ℓ²(X)` acts on the
slices; this is the operator `O ⊗ 1` on `ℓ²(X) ⊗ ℓ²(Y) = ℓ²(Z)`.

## Main definitions

* `ManyBody.sliceL2` — the slices of a function.
* `ManyBody.ampliation` — the homomorphism `O ↦ O ⊗ 1` of star algebras.
* `ManyBody.configSplit` — a configuration as a pair of configurations of a set `B` of sites and of
  the other sites.

## Main results

* `ManyBody.ampliation_injective` — the homomorphism is injective if `Y` is not empty.
* `ManyBody.ampliation_mem_region`, `ManyBody.exists_ampliation_eq` — **the operators on the sites
  of `B` are the operators `O ⊗ 1`**.

The statements mention no gauge theory and belong in QICLean.
-/

open scoped InnerProductSpace lp ComplexConjugate

noncomputable section

namespace ManyBody

variable {X Y Z : Type*}

/-- The norm of a square-summable function. -/
theorem hasSum_sq_norm (f : ℓ²(X, ℂ)) : HasSum (fun x ↦ ‖f x‖ ^ 2) (‖f‖ ^ 2) := by
  simpa using lp.hasSum_norm (p := 2) (by norm_num) f

section Slice

variable (e : X × Y ≃ Z)

/-- **The slice** `x ↦ f(x, y)` of a function of the pairs. -/
def sliceL2 (f : ℓ²(Z, ℂ)) (y : Y) : ℓ²(X, ℂ) :=
  ⟨fun x ↦ f (e (x, y)), memℓp_gen (by
    simpa [Function.comp_def] using (hasSum_sq_norm f).summable.comp_injective
      (e.injective.comp (Prod.mk_left_injective y)))⟩

@[simp]
theorem sliceL2_apply (f : ℓ²(Z, ℂ)) (y : Y) (x : X) : sliceL2 e f y x = f (e (x, y)) := rfl

theorem sliceL2_add (f g : ℓ²(Z, ℂ)) (y : Y) :
    sliceL2 e (f + g) y = sliceL2 e f y + sliceL2 e g y := rfl

theorem sliceL2_smul (c : ℂ) (f : ℓ²(Z, ℂ)) (y : Y) :
    sliceL2 e (c • f) y = c • sliceL2 e f y := rfl

variable {e} in
/-- A function is determined by its slices. -/
theorem ext_sliceL2 {f g : ℓ²(Z, ℂ)} (h : ∀ y, sliceL2 e f y = sliceL2 e g y) : f = g := by
  ext z
  obtain ⟨⟨x, y⟩, rfl⟩ := e.surjective z
  exact congrArg (fun k : ℓ²(X, ℂ) ↦ k x) (h y)

/-- The inner product by slices. -/
theorem hasSum_inner_sliceL2 (f g : ℓ²(Z, ℂ)) :
    HasSum (fun y ↦ ⟪sliceL2 e f y, sliceL2 e g y⟫_ℂ) ⟪f, g⟫_ℂ := by
  have h1 := (((Equiv.prodComm Y X).trans e).hasSum_iff).2 (lp.hasSum_inner (𝕜 := ℂ) f g)
  exact h1.prod_fiberwise fun y ↦ lp.hasSum_inner (𝕜 := ℂ) (sliceL2 e f y) (sliceL2 e g y)

/-- The norm by slices. -/
theorem hasSum_sq_norm_sliceL2 (f : ℓ²(Z, ℂ)) :
    HasSum (fun y ↦ ‖sliceL2 e f y‖ ^ 2) (‖f‖ ^ 2) := by
  have h1 := (((Equiv.prodComm Y X).trans e).hasSum_iff).2 (hasSum_sq_norm f)
  exact h1.prod_fiberwise fun y ↦ hasSum_sq_norm (sliceL2 e f y)

theorem sum_sq_norm_ampliation (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (f : ℓ²(Z, ℂ)) :
    ∃ t ≤ (‖O‖ * ‖f‖) ^ 2,
      HasSum (fun z ↦ ‖O (sliceL2 e f (e.symm z).2) (e.symm z).1‖ ^ 2) t := by
  have h1 := (hasSum_sq_norm_sliceL2 e f).mul_left (‖O‖ ^ 2)
  have h2 : ∀ y, ‖O (sliceL2 e f y)‖ ^ 2 ≤ ‖O‖ ^ 2 * ‖sliceL2 e f y‖ ^ 2 := fun y ↦ by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (O.le_opNorm _) 2
  have h3 : Summable fun y ↦ ‖O (sliceL2 e f y)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) h2 h1.summable
  have h4 : ∀ y, HasSum (fun x ↦ ‖O (sliceL2 e f y) x‖ ^ 2) (‖O (sliceL2 e f y)‖ ^ 2) :=
    fun y ↦ hasSum_sq_norm _
  have h5 : Summable fun q : Y × X ↦ ‖O (sliceL2 e f q.1) q.2‖ ^ 2 :=
    (summable_prod_of_nonneg fun _ ↦ sq_nonneg _).2 ⟨fun y ↦ (h4 y).summable,
      h3.congr fun y ↦ (h4 y).tsum_eq.symm⟩
  refine ⟨_, ?_, (((Equiv.prodComm Y X).trans e).hasSum_iff).1 (h5.hasSum.congr_fun fun q ↦ ?_)⟩
  · rw [(h5.hasSum.prod_fiberwise h4).tsum_eq.symm, mul_pow]
    exact h3.tsum_le_of_sum_le fun s ↦ (Finset.sum_le_sum fun y _ ↦ h2 y).trans
      (sum_le_hasSum s (fun _ _ ↦ by positivity) h1)
  · simp

/-- The operator `O ⊗ 1` as a bounded operator. -/
def ampliationCLM (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun z ↦ O (sliceL2 e f (e.symm z).2) (e.symm z).1, memℓp_gen (by
        simpa using (sum_sq_norm_ampliation e O f).choose_spec.2.summable)⟩
      map_add' := fun f g ↦ by
        ext z
        change O (sliceL2 e (f + g) _) _ = O (sliceL2 e f _) _ + O (sliceL2 e g _) _
        rw [sliceL2_add, map_add]
        rfl
      map_smul' := fun c f ↦ by
        ext z
        change O (sliceL2 e (c • f) _) _ = c • O (sliceL2 e f _) _
        rw [sliceL2_smul, map_smul]
        rfl } ‖O‖ fun f ↦ by
      obtain ⟨t, ht, h⟩ := sum_sq_norm_ampliation e O f
      refine le_of_sq_le_sq ?_ (by positivity)
      refine le_trans (le_of_eq ?_) ht
      exact (hasSum_sq_norm _).unique h

@[simp]
theorem sliceL2_ampliationCLM (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (f : ℓ²(Z, ℂ)) (y : Y) :
    sliceL2 e (ampliationCLM e O f) y = O (sliceL2 e f y) := by
  ext x
  change O (sliceL2 e f (e.symm (e (x, y))).2) (e.symm (e (x, y))).1 = _
  rw [e.symm_apply_apply]

/-- **The homomorphism `O ↦ O ⊗ 1`** from the operators on `ℓ²(X)` to those on `ℓ²(X × Y)`. -/
def ampliation : (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) →⋆ₐ[ℂ] (ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) where
  toFun := ampliationCLM e
  map_one' := by
    ext1 f
    exact ext_sliceL2 (e := e) fun y ↦ by rw [sliceL2_ampliationCLM]; rfl
  map_mul' O O' := by
    ext1 f
    refine ext_sliceL2 (e := e) fun y ↦ ?_
    change _ = sliceL2 e (ampliationCLM e O (ampliationCLM e O' f)) y
    rw [sliceL2_ampliationCLM, sliceL2_ampliationCLM, sliceL2_ampliationCLM]
    rfl
  map_zero' := by
    ext1 f
    exact ext_sliceL2 (e := e) fun y ↦ by rw [sliceL2_ampliationCLM]; rfl
  map_add' O O' := by
    ext1 f
    refine ext_sliceL2 (e := e) fun y ↦ ?_
    change _ = sliceL2 e (ampliationCLM e O f + ampliationCLM e O' f) y
    rw [sliceL2_add, sliceL2_ampliationCLM, sliceL2_ampliationCLM, sliceL2_ampliationCLM]
    rfl
  commutes' c := by
    ext1 f
    refine ext_sliceL2 (e := e) fun y ↦ ?_
    rw [sliceL2_ampliationCLM]
    rfl
  map_star' O := by
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_
    refine (hasSum_inner_sliceL2 e _ _).unique ((hasSum_inner_sliceL2 e _ _).congr_fun fun y ↦ ?_)
    rw [sliceL2_ampliationCLM, sliceL2_ampliationCLM]
    exact ContinuousLinearMap.adjoint_inner_left O _ _

@[simp]
theorem sliceL2_ampliation (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (f : ℓ²(Z, ℂ)) (y : Y) :
    sliceL2 e (ampliation e O f) y = O (sliceL2 e f y) := sliceL2_ampliationCLM e O f y

theorem ampliation_apply (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (f : ℓ²(Z, ℂ)) (x : X) (y : Y) :
    ampliation e O f (e (x, y)) = O (sliceL2 e f y) x := by
  rw [← sliceL2_ampliation, sliceL2_apply]

/-- The norm of `(O ⊗ 1) f` by slices. -/
theorem hasSum_sq_norm_ampliation (O : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (f : ℓ²(Z, ℂ)) :
    HasSum (fun y ↦ ‖O (sliceL2 e f y)‖ ^ 2) (‖ampliation e O f‖ ^ 2) := by
  simpa using hasSum_sq_norm_sliceL2 e (ampliation e O f)

theorem sliceL2_ketL2_self (x : X) (y : Y) : sliceL2 e (ketL2 (e (x, y))) y = ketL2 x := by
  classical
  ext x'
  rw [sliceL2_apply, ketL2_apply, ketL2_apply]
  simp

theorem sliceL2_ketL2_of_ne (x : X) {y y' : Y} (h : y' ≠ y) :
    sliceL2 e (ketL2 (e (x, y))) y' = 0 := by
  classical
  ext x'
  rw [sliceL2_apply, ketL2_apply, ite_eq_right fun h' ↦ h (congrArg Prod.snd (e.injective h'))]
  rfl

/-- **The homomorphism is injective.** -/
theorem ampliation_injective [Nonempty Y] : Function.Injective (ampliation e) := fun O O' h ↦ by
  obtain ⟨y⟩ := ‹Nonempty Y›
  refine ext_ketL2 fun x ↦ ?_
  rw [← sliceL2_ketL2_self e x y, ← sliceL2_ampliation, h, sliceL2_ampliation]

end Slice

/-! ### The operators on a set of sites -/

section Region

variable {E κ : Type*} [DecidableEq E]

variable (κ) in
/-- **A configuration as a pair**: the states of the sites of `B` and those of the other sites. -/
def configSplit (B : Finset E) : ({e // e ∈ B} → κ) × ({e // e ∉ B} → κ) ≃ (E → κ) :=
  (Equiv.piEquivPiSubtypeProd (· ∈ B) fun _ ↦ κ).symm

theorem configSplit_apply (B : Finset E) (a : {e // e ∈ B} → κ) (b : {e // e ∉ B} → κ) (e : E) :
    configSplit κ B (a, b) e = if h : e ∈ B then a ⟨e, h⟩ else b ⟨e, h⟩ := rfl

theorem configSplit_eqOn {B : Finset E} {a : {e // e ∈ B} → κ} {b b' : {e // e ∉ B} → κ} {e : E}
    (h : e ∈ B) : configSplit κ B (a, b) e = configSplit κ B (a, b') e := by
  simp [configSplit_apply, h]

/-- The operator `O ⊗ 1` is an operator on the sites of `B`. -/
theorem ampliation_mem_region (B : Finset E)
    (O : ℓ²({e // e ∈ B} → κ, ℂ) →L[ℂ] ℓ²({e // e ∈ B} → κ, ℂ)) :
    ampliation (configSplit κ B) O ∈ (configNet E κ).region B := by
  have key : ∀ a b a' b', ampliation (configSplit κ B) O (ketL2 (configSplit κ B (a, b)))
      (configSplit κ B (a', b')) = O (sliceL2 (configSplit κ B)
        (ketL2 (configSplit κ B (a, b))) b') a' := fun a b a' b' ↦ ampliation_apply _ _ _ _ _
  rw [mem_configNet_region_iff]
  constructor
  · intro x y ⟨i, hi, hxy⟩
    obtain ⟨⟨a, b⟩, rfl⟩ := (configSplit κ B).surjective x
    obtain ⟨⟨a', b'⟩, rfl⟩ := (configSplit κ B).surjective y
    rw [key, sliceL2_ketL2_of_ne, map_zero]
    · rfl
    · rintro rfl
      exact hxy (by simp [configSplit_apply, hi])
  · intro x y x' y' hx hy hxy hxy'
    obtain ⟨⟨a, b⟩, rfl⟩ := (configSplit κ B).surjective x
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := (configSplit κ B).surjective y
    obtain ⟨⟨a', b'⟩, rfl⟩ := (configSplit κ B).surjective x'
    obtain ⟨⟨a₁', b₁'⟩, rfl⟩ := (configSplit κ B).surjective y'
    obtain rfl : a = a' := funext fun i ↦ by
      simpa [configSplit_apply, i.property] using hx i i.property
    obtain rfl : a₁ = a₁' := funext fun i ↦ by
      simpa [configSplit_apply, i.property] using hy i i.property
    obtain rfl : b = b₁ := funext fun i ↦ by
      simpa [configSplit_apply, i.property] using hxy i i.property
    obtain rfl : b' = b₁' := funext fun i ↦ by
      simpa [configSplit_apply, i.property] using hxy' i i.property
    rw [key, key, sliceL2_ketL2_self, sliceL2_ketL2_self]

/-- **Every operator on the sites of `B` is of the form `O ⊗ 1`.** -/
theorem exists_ampliation_eq [Nonempty (E → κ)] {B : Finset E}
    {T : ConfigL2 E κ →L[ℂ] ConfigL2 E κ} (hT : T ∈ (configNet E κ).region B) :
    ∃ O, ampliation (configSplit κ B) O = T := by
  obtain ⟨z⟩ := ‹Nonempty (E → κ)›
  obtain ⟨⟨-, b₀⟩, -⟩ := (configSplit κ B).surjective z
  set j : ({e // e ∈ B} → κ) ↪ (E → κ) :=
    ⟨fun a ↦ configSplit κ B (a, b₀), (configSplit κ B).injective.comp (Prod.mk_left_injective b₀)⟩
  rw [mem_configNet_region_iff] at hT
  refine ⟨ContinuousLinearMap.adjoint (embedL2 j).toContinuousLinearMap ∘L T ∘L
    (embedL2 j).toContinuousLinearMap, ext_ketL2 fun y ↦ ?_⟩
  obtain ⟨⟨a, b⟩, rfl⟩ := (configSplit κ B).surjective y
  ext x
  obtain ⟨⟨a', b'⟩, rfl⟩ := (configSplit κ B).surjective x
  rw [ampliation_apply]
  by_cases h : b' = b
  · subst h
    rw [sliceL2_ketL2_self, ContinuousLinearMap.comp_apply, inner_embedL2_ketL2,
      ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, embedL2_ketL2]
    refine hT.2 _ _ _ _ (fun i hi ↦ configSplit_eqOn hi) (fun i hi ↦ configSplit_eqOn hi) ?_ ?_ <;>
    · intro i hi
      simp [j, configSplit_apply, hi]
  · rw [sliceL2_ketL2_of_ne _ _ h, map_zero, hT.1]
    · rfl
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨i, i.property, by simpa [configSplit_apply, i.property] using hi⟩

end Region

end ManyBody

end
