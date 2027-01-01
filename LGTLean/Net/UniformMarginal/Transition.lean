/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Maximally mixed marginals including transition matrices

We keep the scale factor, so that all statements make sense on a
linear space of unnormalized states. For a unit vector the diagonal
case is precisely the maximally mixed state.

The finite tensor product arguments belong in QICLean.
-/

open Matrix Finset
open scoped InnerProductSpace

noncomputable section

namespace ManyBody

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {D : Finset V} {u v : Config X → ℂ}

local notation "𝓚" => EuclideanSpace ℂ (Config X)

variable (X D) in
/-- Partial trace of the transition operator, including its normalization. -/
def UniformTransition (u v : Config X → ℂ) : Prop :=
  regionMatrix (vecMulVec u (star v)) D =
    ((star v ⬝ᵥ u) / Fintype.card (RegionConfig X D)) • (1 : Matrix _ _ ℂ)

variable (X D) in
/-- Uniform marginal of an unnormalized vector. -/
abbrev UniformMarginal (u : Config X → ℂ) : Prop := UniformTransition X D u u

theorem UniformTransition.eq_zero (h : UniformTransition X D u v)
    {a b : RegionConfig X D} (hne : a ≠ b) :
    regionMatrix (vecMulVec u (star v)) D a b = 0 := by
  rw [h, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]

theorem UniformTransition.diagonal (h : UniformTransition X D u v) (a b : RegionConfig X D) :
    regionMatrix (vecMulVec u (star v)) D a a =
      regionMatrix (vecMulVec u (star v)) D b b := by
  rw [h]
  simp

/-- Check the diagonal and off-diagonal requirements separately. -/
theorem uniformTransition_of_entries
    (hd : ∀ a b : RegionConfig X D,
      regionMatrix (vecMulVec u (star v)) D a a = regionMatrix (vecMulVec u (star v)) D b b)
    (ho : ∀ a b : RegionConfig X D, a ≠ b →
      regionMatrix (vecMulVec u (star v)) D a b = 0) :
    UniformTransition X D u v := by
  unfold UniformTransition
  ext a b
  by_cases h : a = b
  · subst b
    have he : (Fintype.card (RegionConfig X D) : ℂ) *
        regionMatrix (vecMulVec u (star v)) D a a = star v ⬝ᵥ u := by
      rw [dotProduct_comm, ← trace_vecMulVec, ← trace_regionMatrix (β := X) _ D, trace]
      simp only [Matrix.diag_apply, (hd · a), sum_const, card_univ, nsmul_eq_mul]
    have : 0 < Fintype.card (RegionConfig X D) := Fintype.card_pos_iff.2 ⟨a⟩
    rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      eq_div_iff (by exact_mod_cast this.ne' : (Fintype.card (RegionConfig X D) : ℂ) ≠ 0),
      mul_comm]
    exact he
  rw [ho a b h, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero]

theorem UniformMarginal.state {x : 𝓚} (h : UniformMarginal X D x.ofLp) (hx : ‖x‖ = 1) :
    regionState x D =
      ((Fintype.card (RegionConfig X D) : ℂ)⁻¹) • (1 : Matrix _ _ ℂ) := by
  rw [regionState, h, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, hx]
  simp

end ManyBody

end
