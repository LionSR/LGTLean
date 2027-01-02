/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Twist

/-!
# The components of a joint vector along an environment basis

Let `T` and `R` be finite types, the basis labels of a system and of its environment, and let
`e : T × R ≃ Z` identify the pairs of labels with the labels of a joint system. A vector `v` of
`ℂᶻ` has for each `r` the component `slice e v r ∈ ℂᵀ`, with coordinates `v (e (i, r))`.
Conversely `collect e f` assembles a joint vector from components `f r`. Inner products and norms
are sums over the components:

    ⟪v, w⟫ = ∑ r, ⟪slice e v r, slice e w r⟫.

The matrix of the inner products `⟪slice e v r, slice e v s⟫` is the reduced density matrix of `v`
on the environment, up to transposition. Two joint vectors are called partners for a subspace `W`
of `ℂᵀ` (`Partners e W v w`) if all their components lie in `W` and these matrices agree. An
observer of the environment alone cannot tell partners apart. Partners have the same norm.

## Main definitions

* `ManyBody.Visibility.Dilation.slice`, `ManyBody.Visibility.Dilation.collect`: components and
  assembly.
* `ManyBody.Visibility.Dilation.Partners`: equal reduced states on the environment, with
  components in `W`.

## Main results

* `ManyBody.Visibility.Dilation.split_inner`, `ManyBody.Visibility.Dilation.split_sq`: inner
  products and norms by components.
* `ManyBody.Visibility.Dilation.Partners.norm_eq`: partners have equal norms.
-/

open Finset Matrix QuantumCircuit ManyBody.SpectralFlow
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Visibility.Dilation

variable {T R Z : Type} [Fintype T] [Fintype R] [Fintype Z]
  {W : Submodule ℂ (EuclideanSpace ℂ T)}
  {e : T × R ≃ Z} {v w : EuclideanSpace ℂ Z}

local notation "ℍ" => EuclideanSpace ℂ T
local notation "ℙ" => EuclideanSpace ℂ Z

/-- The component of the joint vector `v` at the environment label `r`: the vector of `ℂᵀ` with
coordinates `v (e (i, r))`. -/
def slice (e : T × R ≃ Z) (v : ℙ) (r : R) : ℍ :=
  WithLp.toLp 2 fun i ↦ v (e (i, r))

/-- The joint vector whose component at each environment label `r` is `f r`. -/
def collect (e : T × R ≃ Z) (f : R → ℍ) : ℙ :=
  WithLp.toLp 2 fun a ↦ f (e.symm a).2 (e.symm a).1

omit [Fintype T] [Fintype R] [Fintype Z] in
@[simp] theorem slice_collect (f : R → ℍ) (r : R) :
    slice e (collect e f) r = f r := by
  ext i
  simp [slice, collect]

omit [Fintype T] [Fintype R] [Fintype Z] in
@[simp] theorem slice_sub (r : R) : slice e (v - w) r = slice e v r - slice e w r := rfl
omit [Fintype T] [Fintype R] [Fintype Z] in
@[simp] theorem slice_smul (a : ℂ) (r : R) : slice e (a • v) r = a • slice e v r := rfl

/-- A sum over the joint labels is the iterated sum over environment and system labels. -/
theorem split_sum {B : Type*} [AddCommMonoid B] (e : T × R ≃ Z) (f : Z → B) :
    ∑ i, f i = ∑ r, ∑ i, f (e (i, r)) := by
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type_right]

/-- The inner product of two joint vectors is the sum of the inner products of their components. -/
theorem split_inner (e : T × R ≃ Z) (v w : ℙ) :
    ⟪v, w⟫_ℂ = ∑ r, ⟪slice e v r, slice e w r⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  exact split_sum e _

/-- The squared norm of a joint vector is the sum of the squared norms of its components. -/
theorem split_sq (e : T × R ≃ Z) (v : ℙ) :
    ‖v‖ ^ 2 = ∑ r, ‖slice e v r‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  exact split_sum e _

/-- The squared norm of an assembled vector is the sum of the squared norms of the given
components. -/
theorem collect_sq (e : T × R ≃ Z) (f : R → ℍ) :
    ‖collect e f‖ ^ 2 = ∑ r, ‖f r‖ ^ 2 := by
  rw [split_sq e]
  simp only [slice_collect]

/-- All components of `v` and `w` lie in `W`, and the two vectors have the same matrix of inner
products of components, hence the same reduced density matrix on the environment. -/
structure Partners (e : T × R ≃ Z) (W : Submodule ℂ ℍ) (v w : ℙ) : Prop where
  /-- The components of `v` lie in `W`. -/
  left : ∀ r, slice e v r ∈ W
  /-- The components of `w` lie in `W`. -/
  right : ∀ r, slice e w r ∈ W
  /-- The inner products of the components of `v` equal those of `w`. -/
  gram : ∀ i j, ⟪slice e v i, slice e v j⟫_ℂ = ⟪slice e w i, slice e w j⟫_ℂ

omit [Fintype R] in
/-- Partners have the same norm. -/
theorem Partners.norm_eq [Finite R] (h : Partners e W v w) : ‖v‖ = ‖w‖ := by
  let _ := Fintype.ofFinite R
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), split_inner e, norm_eq_sqrt_re_inner (𝕜 := ℂ) w,
    split_inner e w]
  simp only [h.gram]

end ManyBody.Visibility.Dilation

end
