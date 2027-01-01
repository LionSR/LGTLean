/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Visibility.Dilation.Twist

/-!
# Physical slices of a joint state

Keep the tensor factorization as an equivalence of configurations.
The Hilbert space identities then work unchanged for a different
environment space on every site.

These finite-register lemmas belong with site placement and channels in QICLean.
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

/-- Coefficients for a specified environment configuration. -/
def slice (e : T × R ≃ Z) (v : ℙ) (r : R) : ℍ :=
  WithLp.toLp 2 fun i ↦ v (e (i, r))

/-- Assemble the joint state from the slices. -/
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

theorem split_sum {B : Type*} [AddCommMonoid B] (e : T × R ≃ Z) (f : Z → B) :
    ∑ i, f i = ∑ r, ∑ i, f (e (i, r)) := by
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type_right]

theorem split_inner (e : T × R ≃ Z) (v w : ℙ) :
    ⟪v, w⟫_ℂ = ∑ r, ⟪slice e v r, slice e w r⟫_ℂ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply]
  exact split_sum e _

theorem split_sq (e : T × R ≃ Z) (v : ℙ) :
    ‖v‖ ^ 2 = ∑ r, ‖slice e v r‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  exact split_sum e _

theorem collect_sq (e : T × R ≃ Z) (f : R → ℍ) :
    ‖collect e f‖ ^ 2 = ∑ r, ‖f r‖ ^ 2 := by
  rw [split_sq e]
  simp only [slice_collect]

/-- Having the same environment marginal, with the vector on
each physical slice in the specified band. -/
structure Partners (e : T × R ≃ Z) (W : Submodule ℂ ℍ) (v w : ℙ) : Prop where
  left : ∀ r, slice e v r ∈ W
  right : ∀ r, slice e w r ∈ W
  gram : ∀ i j, ⟪slice e v i, slice e v j⟫_ℂ = ⟪slice e w i, slice e w j⟫_ℂ

omit [Fintype R] in
theorem Partners.norm_eq [Finite R] (h : Partners e W v w) : ‖v‖ = ‖w‖ := by
  let _ := Fintype.ofFinite R
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), split_inner e, norm_eq_sqrt_re_inner (𝕜 := ℂ) w,
    split_inner e w]
  simp only [h.gram]

end ManyBody.Visibility.Dilation

end
