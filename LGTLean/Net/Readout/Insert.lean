/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.UniformMarginal.BellChannel
import QICLean.ManyBody.Sites.RegionState

/-!
# Adjoining a fixed vector of a second subsystem

Let the basis labels of a system be identified with pairs by `e : T ≃ A × B`, and let `z` be a
vector of `ℂᴮ`. The matrix `insertKet e z` maps a vector `f` of `ℂᴬ` to `f ⊗ z`, with coordinates
`f a * z b` at the label `e.symm (a, b)`. If `z` is a unit vector, it is an isometry. It maps a
matrix `X` on `A` to `X ⊗ |z⟩⟨z|` by conjugation. The subsystem `B` may itself consist of many
sites, and `z` is an arbitrary, possibly entangled, vector.

## Main definitions

* `ManyBody.Registers.insertKet`.

## Main results

* `ManyBody.Registers.insertKet_mulVec`, `ManyBody.Registers.insertKet_density`: the action on
  vectors and on matrices.
* `ManyBody.Registers.insertKet_isometry`: the isometry property.
-/

open Finset Matrix
open scoped InnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.Registers

variable {T A B : Type} (e : T ≃ A × B) [Fintype T] [DecidableEq T]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {z : EuclideanSpace ℂ B}

local notation "𝑴 " X:max => Matrix X X ℂ

/-- The matrix of the map `f ↦ f ⊗ z` that adjoins the fixed vector `z` of the second subsystem,
in the basis labels `T ≃ A × B`. -/
def insertKet (z : EuclideanSpace ℂ B) : Matrix T A ℂ :=
  Matrix.of fun x i ↦ if (e x).1 = i then z (e x).2 else 0

omit [Fintype T] [DecidableEq T] [Fintype A] [Fintype B] [DecidableEq B] in
/-- The entry of `insertKet e z` at the row `(a, b)` and the column `i` is `z b` if `a = i`, and
zero otherwise. -/
theorem insertKet_apply (a i : A) (b : B) :
    insertKet e z (e.symm (a, b)) i = if a = i then z b else 0 := by
  simp [insertKet]

omit [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B] in
/-- The vector `f ⊗ z` has the coordinate `f a * z b` at the label with components `a` and `b`. -/
theorem insertKet_mulVec (f : A → ℂ) (x : T) :
    (insertKet e z *ᵥ f) x = f (e x).1 * z (e x).2 := by
  simp [insertKet, mulVec, dotProduct, mul_comm]

omit [DecidableEq T] [Fintype A] [DecidableEq B] in
/-- If `‖z‖ = 1`, then `f ↦ f ⊗ z` is an isometry: `(insertKet e z)ᴴ * insertKet e z = 1`. -/
theorem insertKet_isometry [Finite A] (hz : ‖z‖ = 1) :
    (insertKet e z)ᴴ * insertKet e z = 1 := by
  let _ := Fintype.ofFinite A
  ext i j
  rw [Matrix.mul_apply, ← e.symm.sum_comp, Fintype.sum_prod_type]
  have he : ∑ b, star (z b) * z b = 1 := by
    have eq := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) z
    rw [EuclideanSpace.inner_eq_star_dotProduct, hz] at eq
    simpa [dotProduct, mul_comm] using eq
  by_cases h : i = j
  · subst j
    simpa [conjTranspose_apply, insertKet_apply, apply_ite star, ite_mul, mul_ite] using he
  rw [Matrix.one_apply_ne h]
  refine sum_eq_zero fun a _ ↦ sum_eq_zero fun b _ ↦ ?_
  rw [conjTranspose_apply, insertKet_apply, insertKet_apply]
  split_ifs <;> simp_all

omit [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B] in
/-- Conjugation with `insertKet e z` maps a matrix `X` on the first subsystem to `X ⊗ |z⟩⟨z|`. -/
theorem insertKet_density (X : 𝑴 A) (a c : A) (b d : B) :
    (insertKet e z * X * (insertKet e z)ᴴ) (e.symm (a, b)) (e.symm (c, d)) =
      X a c * (star (z d) * z b) := by
  simp [Matrix.mul_apply, insertKet_apply, apply_ite star, ite_mul, mul_ite]
  ring

end ManyBody.Registers

end
