/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Representation.Permutation.PermutationRepresentation
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Projection

/-!
# Central idempotents in permutation representations

The images of central idempotents are orthogonal projections. This gives
Parseval's identity for a resolution of the identity, and a reality criterion
for coefficients via the regular representation.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator

namespace PermutationRepresentation

variable {G X ι : Type*} [Group G] [Fintype X] [Fintype ι]

variable [DecidableEq X] [Finite G]

/-- A central idempotent acts as an orthogonal projection. -/
theorem central_selfAdjoint (φ : G →* Equiv.Perm X)
    (p : MonoidAlgebra ℂ G) (hc : ∀ a, Commute p a) (hi : p * p = p) :
    (groupAlgebraRep φ p)ᴴ = groupAlgebraRep φ p := by
  let := Fintype.ofFinite G
  have hid : IsIdempotentElem (groupAlgebraRep φ p) := by
    change groupAlgebraRep φ p * _ = _
    rw [← map_mul, hi]
  apply hid.isSelfAdjoint_iff_isStarNormal.mpr
  have h := (hc (MonoidAlgebra.invStar p)).symm.map (groupAlgebraRep φ)
  rw [groupAlgebraRep_invStar] at h
  exact ⟨h⟩

omit [Finite G] in
/-- Central coefficients are class functions. -/
theorem central_coeff_eq (p : MonoidAlgebra ℂ G)
    (hc : ∀ a, Commute p a) {g h : G} (hg : IsConj g h) :
    p.coeff g = p.coeff h := by
  obtain ⟨a, ha⟩ := isConj_iff.mp hg
  have h' := congrArg (fun t : MonoidAlgebra ℂ G ↦ t.coeff (a * g))
    (hc (MonoidAlgebra.single a 1)).eq
  simp only [MonoidAlgebra.coeff_mul_single_apply, MonoidAlgebra.coeff_single_mul_apply, ha,
    inv_mul_cancel_left, mul_one, one_mul] at h'
  exact h'.symm

/-- Coefficients are real on any conjugacy class closed under inversion.
Apply self-adjointness to the left regular representation. -/
theorem central_coeff_conj (p : MonoidAlgebra ℂ G)
    (hc : ∀ a, Commute p a) (hi : p * p = p) {g : G} (hg : IsConj g g⁻¹) :
    (starRingEnd ℂ) (p.coeff g) = p.coeff g := by
  classical
  let := Fintype.ofFinite G
  let φ := MulAction.toPermHom G G
  have he (x y : G) : groupAlgebraRep φ p x y = p.coeff (x * y⁻¹) := by
    rw [groupAlgebraRep_eq_sum, Matrix.sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, permOp_apply_apply]
    change (∑ a : G, p.coeff a * (if a * y = x then (1 : ℂ) else 0)) = _
    simp [← eq_mul_inv_iff_mul_eq]
  have h := congrArg (fun M ↦ M 1 g) (central_selfAdjoint φ p hc hi)
  change (groupAlgebraRep φ p)ᴴ 1 g = groupAlgebraRep φ p 1 g at h
  simp only [conjTranspose_apply, he, inv_one, mul_one, one_mul] at h
  exact h.trans (central_coeff_eq p hc hg).symm

/-- Parseval's identity for a central resolution. -/
theorem sum_norm_sq_central (φ : G →* Equiv.Perm X)
    (p : ι → MonoidAlgebra ℂ G) (hc : ∀ i a, Commute (p i) a)
    (hi : ∀ i, p i * p i = p i) (hs : ∑ i, p i = 1)
    (v : X → ℂ) :
    ∑ i, ∑ x, ‖(groupAlgebraRep φ (p i) *ᵥ v) x‖ ^ 2 = (star v ⬝ᵥ v).re := by
  let P i := groupAlgebraRep φ (p i)
  have hn (u : X → ℂ) : ∑ x, ‖u x‖ ^ 2 = (star u ⬝ᵥ u).re := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.re_sum, Complex.ofReal_re]
  have he (i) : star (P i *ᵥ v) ⬝ᵥ (P i *ᵥ v) = star v ⬝ᵥ P i *ᵥ v := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec]
    unfold P
    rw [central_selfAdjoint φ _ (hc i) (hi i), ← map_mul, hi]
  have hp : ∑ i, P i = 1 := by simp only [P, ← map_sum, hs, map_one]
  change ∑ i, ∑ x, ‖(P i *ᵥ v) x‖ ^ 2 = _
  simp only [hn, he, ← Complex.re_sum, ← dotProduct_sum, ← sum_mulVec, hp, one_mulVec]

end PermutationRepresentation
