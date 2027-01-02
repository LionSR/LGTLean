/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.ManyBody.Sites.CutMatrix

/-!
# Vectors with maximally mixed marginal on a region

Let `V` be a finite set of sites with product basis `Config X`, and let `D` be a set of sites
whose configurations are `m` in number. For vectors `u` and `v`, not necessarily normalized,
`regionMatrix (|u⟩⟨v|) D` is the partial trace of `|u⟩⟨v|` over the sites outside `D`. The pair
`u`, `v` has a uniform transition matrix on `D` if

    tr_{V \ D} |u⟩⟨v| = (⟪v, u⟫ / m) • 1.

This is the proposition `UniformTransition X D u v`. The condition is sesquilinear in `u` and `v`
and contains no normalization. For `u = v` it is called `UniformMarginal X D u`; if `u` is a unit
vector, it says that the reduced state on `D` is the maximally mixed state `m⁻¹ • 1`.

The condition holds exactly when the off-diagonal entries of the partial trace vanish and its
diagonal entries are equal; the value of the latter then follows from the trace.

## Main definitions

* `ManyBody.UniformTransition`, `ManyBody.UniformMarginal`.

## Main results

* `ManyBody.uniformTransition_of_entries`: the criterion by entries.
* `ManyBody.UniformMarginal.state`: the reduced state of a unit vector.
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
/-- The partial trace of `|u⟩⟨v|` onto the region `D` is the multiple `⟪v, u⟫ / m` of the
identity, where `m` is the number of configurations of `D`. -/
def UniformTransition (u v : Config X → ℂ) : Prop :=
  regionMatrix (vecMulVec u (star v)) D =
    ((star v ⬝ᵥ u) / Fintype.card (RegionConfig X D)) • (1 : Matrix _ _ ℂ)

variable (X D) in
/-- The partial trace of `|u⟩⟨u|` onto the region `D` is a multiple of the identity, with the
factor `‖u‖ ^ 2 / m`, where `m` is the number of configurations of `D`. The vector `u` need not be
normalized. -/
abbrev UniformMarginal (u : Config X → ℂ) : Prop := UniformTransition X D u u

/-- The off-diagonal entries of a uniform transition matrix vanish. -/
theorem UniformTransition.eq_zero (h : UniformTransition X D u v)
    {a b : RegionConfig X D} (hne : a ≠ b) :
    regionMatrix (vecMulVec u (star v)) D a b = 0 := by
  rw [h, Matrix.smul_apply, Matrix.one_apply_ne hne, smul_zero]

/-- The diagonal entries of a uniform transition matrix are equal. -/
theorem UniformTransition.diagonal (h : UniformTransition X D u v) (a b : RegionConfig X D) :
    regionMatrix (vecMulVec u (star v)) D a a =
      regionMatrix (vecMulVec u (star v)) D b b := by
  rw [h]
  simp

/-- If the partial trace of `|u⟩⟨v|` onto `D` has equal diagonal entries and vanishing
off-diagonal entries, then it is `(⟪v, u⟫ / m) • 1`, where `m` is the number of configurations of
`D`. -/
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

/-- If a unit vector `x` has a uniform marginal on `D`, then its reduced state on `D` is the
identity divided by the number of configurations of `D`. -/
theorem UniformMarginal.state {x : 𝓚} (h : UniformMarginal X D x.ofLp) (hx : ‖x‖ = 1) :
    regionState x D =
      ((Fintype.card (RegionConfig X D) : ℂ)⁻¹) • (1 : Matrix _ _ ℂ) := by
  rw [regionState, h, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
    inner_self_eq_norm_sq_to_K, hx]
  simp

end ManyBody

end
