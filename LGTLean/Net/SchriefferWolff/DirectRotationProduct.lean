/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.DirectRotation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import QICLean.Algebra.Matrix.KroneckerEmbed

/-!
# The direct rotation of a product of commuting projections

Let `p, p₀` be projections of a unital C*-algebra that commute with projections `q, q₀`, such as
projections of the two factors of a tensor product. This file proves:

* `(1 - ‖p - p₀‖²) (1 - ‖q - q₀‖²) ≤ 1 - ‖p q - p₀ q₀‖²`: the largest angle `θ` between the products
  satisfies `cos θ ≥ cos θ_p cos θ_q`. In particular `‖p - p₀‖ < 1` and `‖q - q₀‖ < 1` give
  `‖p q - p₀ q₀‖ < 1` (`ManyBody.DirectRotation.norm_mul_sub_mul_lt_one`);
* the direct rotation of the products, which is in general not the product of the direct rotations,
  agrees with it on `p q`, `u(p₀ q₀, p q) p q = u(p₀, p) u(q₀, q) p q`
  (`ManyBody.DirectRotation.rotation_mul_mul`), and the same for the images of two algebras under
  homomorphisms with commuting ranges (`ManyBody.DirectRotation.rotation_map_mul_map`), in
  particular for Kronecker products (`ManyBody.DirectRotation.rotation_kronecker`).

The second statement is proved without the simultaneous reduction of two projections to blocks,
used in the source: for `‖p - p₀‖ < 1` the element `v = u(p₀, p) p` is the only one with `v* v = p`,
`v v* = p₀` and `p v ≥ 0` (`ManyBody.DirectRotation.eq_rotation_mul`), because these give
`v (p v) = p₀ p` and `(p v)² = p p₀ p`, so that `p v` is the positive square root of `p p₀ p`, which
is invertible in `p A p`. The product of the elements for `p` and `q` has these properties for
`p q`.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, section `subs:mult`: `prop:ABclose` (line 709) and `lemma:mult` (line 743),
for tensor products of finite-dimensional spaces and without the quantitative bound.
**Local fix (the lower bound in `prop:ABclose`):** the printed inequality `ABABAB` has the
unperturbed projections on its right side, for which it fails; see
`docs/paper-gaps/bdl11_product_projections.tex`.
-/

open scoped CStarAlgebra Kronecker

namespace ManyBody.DirectRotation

variable {A : Type*} [CStarAlgebra A] {p p₀ q q₀ : A}

/-! ### The angle between products -/

section Order

variable [PartialOrder A] [StarOrderedRing A]

theorem nonneg_of_isStarProjection (hp : IsStarProjection p) : 0 ≤ p := by
  have h := star_mul_self_nonneg p
  rwa [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq] at h

private theorem sub_sq_le (hp : IsStarProjection p) (hq : IsStarProjection q) :
    (p - q) * (p - q) ≤ (‖p - q‖ ^ 2) • (1 : A) := by
  have h := CStarAlgebra.star_mul_le_algebraMap_norm_sq (p - q)
  rwa [(hp.isSelfAdjoint.sub hq.isSelfAdjoint).star_eq, Algebra.algebraMap_eq_smul_one] at h

/-- `p q p ≥ (1 - ‖p - q‖²) p`. -/
theorem one_sub_sq_smul_le (hp : IsStarProjection p) (hq : IsStarProjection q) :
    (1 - ‖p - q‖ ^ 2) • p ≤ p * q * p := by
  have hpp := hp.isIdempotentElem.eq
  have h := hp.isSelfAdjoint.conjugate_le_conjugate (sub_sq_le hp hq)
  have h1 : p * ((p - q) * (p - q)) * p = p - p * q * p := by
    have h2 : p * ((p - q) * (p - q)) * p =
        p * p * p * p - p * p * q * p - p * q * (p * p) + p * (q * q) * p := by noncomm_ring
    rw [h2, hpp, hpp, hpp, hq.isIdempotentElem.eq, sub_add_cancel]
  rw [h1, mul_smul_comm, mul_one, smul_mul_assoc, hpp] at h
  rw [sub_smul, one_smul]
  exact sub_le_comm.mp h

/-- **The angle between two projections from lower bounds**: `p q p ≥ α p` and `q p q ≥ α q` give
`‖p - q‖² ≤ 1 - α`. Both conditions are needed, since the first alone holds for `p ≤ q`. -/
theorem norm_sub_sq_le (hp : IsStarProjection p) (hq : IsStarProjection q) {α : ℝ} (hα : α ≤ 1)
    (h₁ : α • p ≤ p * q * p) (h₂ : α • q ≤ q * p * q) : ‖p - q‖ ^ 2 ≤ 1 - α := by
  have hpp := hp.isIdempotentElem.eq
  have hqq := hq.isIdempotentElem.eq
  have hp' := hp.one_sub
  have hα' : 0 ≤ 1 - α := sub_nonneg.mpr hα
  -- the block of `1 - p`
  have h3 : ‖(1 - p) * q * (1 - p)‖ ≤ 1 - α := by
    have h4 : (1 - p) * q * (1 - p) = star (q * (1 - p)) * (q * (1 - p)) := by
      rw [star_mul, hp'.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, ← mul_assoc,
        mul_assoc _ q q, hqq]
    have h5 : q * (1 - p) * star (q * (1 - p)) = q - q * p * q := by
      rw [star_mul, hp'.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq, ← mul_assoc,
        mul_assoc q, hp'.isIdempotentElem.eq, mul_sub, mul_one, sub_mul, hqq]
    rw [h4, CStarRing.norm_star_mul_self, ← CStarRing.norm_self_mul_star, h5]
    have h6 : 0 ≤ q - q * p * q := by
      rw [← h5]
      exact mul_star_self_nonneg _
    refine (CStarAlgebra.norm_le_iff_le_algebraMap _ hα' h6).mpr ?_
    have h7 : q ≤ 1 := sub_nonneg.mp (nonneg_of_isStarProjection hq.one_sub)
    calc q - q * p * q ≤ q - α • q := sub_le_sub_left h₂ q
      _ = (1 - α) • q := by rw [sub_smul, one_smul]
      _ ≤ (1 - α) • (1 : A) := smul_le_smul_of_nonneg_left h7 hα'
      _ = algebraMap ℝ A (1 - α) := (Algebra.algebraMap_eq_smul_one _).symm
  have h8 : (1 - p) * q * (1 - p) ≤ (1 - α) • (1 - p) := by
    have h9 : (1 - p) * q * (1 - p) ≤ (1 - α) • (1 : A) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      refine (CStarAlgebra.norm_le_iff_le_algebraMap _ hα' ?_).mp h3
      exact hp'.isSelfAdjoint.conjugate_nonneg (nonneg_of_isStarProjection hq)
    have h10 := hp'.isSelfAdjoint.conjugate_le_conjugate h9
    have h11 : (1 - p) * ((1 - p) * q * (1 - p)) * (1 - p) =
        (1 - p) * (1 - p) * q * ((1 - p) * (1 - p)) := by simp only [mul_assoc]
    rwa [h11, hp'.isIdempotentElem.eq, mul_smul_comm, mul_one, smul_mul_assoc,
      hp'.isIdempotentElem.eq] at h10
  have h12 : (p - q) * (p - q) = (p - p * q * p) + (1 - p) * q * (1 - p) := by
    have h13 : (p - q) * (p - q) - ((p - p * q * p) + (1 - p) * q * (1 - p)) =
        (p * p - p) + (q * q - q) := by noncomm_ring
    rw [hpp, hqq, sub_self, sub_self, add_zero] at h13
    exact sub_eq_zero.mp h13
  have hs := (hp.isSelfAdjoint.sub hq.isSelfAdjoint).star_eq
  have h14 : ‖p - q‖ ^ 2 = ‖(p - q) * (p - q)‖ := by
    have h15 := CStarRing.norm_star_mul_self (x := p - q)
    rw [hs] at h15
    rw [h15, sq]
  have h16 : 0 ≤ (p - q) * (p - q) := by
    have := star_mul_self_nonneg (p - q)
    rwa [hs] at this
  rw [h14]
  refine (CStarAlgebra.norm_le_iff_le_algebraMap _ hα' h16).mpr ?_
  rw [h12, Algebra.algebraMap_eq_smul_one]
  calc (p - p * q * p) + (1 - p) * q * (1 - p) ≤ (p - α • p) + (1 - α) • (1 - p) :=
        add_le_add (sub_le_sub_left h₁ p) h8
    _ = (1 - α) • (1 : A) := by
        rw [smul_sub, sub_smul 1 α p, one_smul]
        abel

end Order

/-- The distance of two projections is at most one. -/
theorem norm_sub_le_one (hp : IsStarProjection p) (hq : IsStarProjection q) : ‖p - q‖ ≤ 1 := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have h := norm_sub_sq_le hp hq zero_le_one
    (by rw [zero_smul]; exact hp.isSelfAdjoint.conjugate_nonneg (nonneg_of_isStarProjection hq))
    (by rw [zero_smul]; exact hq.isSelfAdjoint.conjugate_nonneg (nonneg_of_isStarProjection hp))
  rw [sub_zero] at h
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h

section Products

variable (hp : IsStarProjection p) (hp₀ : IsStarProjection p₀) (hq : IsStarProjection q)
  (hq₀ : IsStarProjection q₀) (h : Commute p q) (h₀ : Commute p₀ q₀) (h₁ : Commute p q₀)
  (h₂ : Commute p₀ q)
include hp hp₀ hq hq₀ h h₀ h₁ h₂

/-- **The angle between products of commuting projections**: the cosines multiply at worst,
`1 - ‖p q - p₀ q₀‖² ≥ (1 - ‖p - p₀‖²) (1 - ‖q - q₀‖²)`. -/
theorem one_sub_sq_mul_le :
    (1 - ‖p - p₀‖ ^ 2) * (1 - ‖q - q₀‖ ^ 2) ≤ 1 - ‖p * q - p₀ * q₀‖ ^ 2 := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have key : ∀ {a a₀ b b₀ : A}, IsStarProjection a → IsStarProjection a₀ → IsStarProjection b →
      IsStarProjection b₀ → Commute a b → Commute a₀ b₀ → Commute a b₀ → Commute a₀ b →
      ((1 - ‖a - a₀‖ ^ 2) * (1 - ‖b - b₀‖ ^ 2)) • (a * b) ≤ a * b * (a₀ * b₀) * (a * b) := by
    intro a a₀ b b₀ ha ha₀ hb hb₀ hab hab₀ hab₁ hab₂
    have h3 : a * b * (a₀ * b₀) * (a * b) = (a * a₀ * a) * (b * b₀ * b) := by
      calc a * b * (a₀ * b₀) * (a * b) = a * (b * a₀) * b₀ * a * b := by simp only [mul_assoc]
        _ = a * a₀ * (b * (b₀ * a)) * b := by rw [← hab₂.eq]; simp only [mul_assoc]
        _ = a * a₀ * (b * a) * b₀ * b := by rw [← hab₁.eq]; simp only [mul_assoc]
        _ = _ := by rw [← hab.eq]; simp only [mul_assoc]
    have hα : 0 ≤ 1 - ‖a - a₀‖ ^ 2 := sub_nonneg.mpr
      ((sq_le_one_iff₀ (norm_nonneg _)).mpr (norm_sub_le_one ha ha₀))
    have hβ : 0 ≤ 1 - ‖b - b₀‖ ^ 2 := sub_nonneg.mpr
      ((sq_le_one_iff₀ (norm_nonneg _)).mpr (norm_sub_le_one hb hb₀))
    have hx := one_sub_sq_smul_le ha ha₀
    have hy := one_sub_sq_smul_le hb hb₀
    set x := a * a₀ * a
    set y := b * b₀ * b
    set α := 1 - ‖a - a₀‖ ^ 2
    set β := 1 - ‖b - b₀‖ ^ 2
    have hax : Commute b x := (hab.symm.mul_right hab₂.symm).mul_right hab.symm
    have hay : Commute a y := (hab.mul_right hab₁).mul_right hab
    have hxy : Commute x y :=
      (hay.mul_left ((hab₂.mul_right hab₀).mul_right hab₂)).mul_left hay
    have h4 : 0 ≤ (x - α • a) * y := Commute.mul_nonneg (sub_nonneg.mpr hx)
      (hb.isSelfAdjoint.conjugate_nonneg (nonneg_of_isStarProjection hb₀))
      (hxy.sub_left (hay.smul_left α))
    have h5 : 0 ≤ (α • a) * (y - β • b) := Commute.mul_nonneg
      (smul_nonneg hα (nonneg_of_isStarProjection ha)) (sub_nonneg.mpr hy)
      ((hay.sub_right (hab.smul_right β)).smul_left α)
    rw [h3, ← sub_nonneg]
    refine (add_nonneg h4 h5).trans_eq ?_
    rw [sub_mul, mul_sub, sub_add_sub_cancel, smul_mul_smul_comm]
  have h3 := norm_sub_sq_le (hp.mul hq h) (hp₀.mul hq₀ h₀)
    (α := (1 - ‖p - p₀‖ ^ 2) * (1 - ‖q - q₀‖ ^ 2)) ?_
    (key hp hp₀ hq hq₀ h h₀ h₁ h₂) ?_
  · linarith
  · have h3 : (0 : ℝ) ≤ 1 - ‖q - q₀‖ ^ 2 := sub_nonneg.mpr
      ((sq_le_one_iff₀ (norm_nonneg _)).mpr (norm_sub_le_one hq hq₀))
    nlinarith [sq_nonneg ‖p - p₀‖, sq_nonneg ‖q - q₀‖]
  · rw [norm_sub_rev p, norm_sub_rev q]
    exact key hp₀ hp hq₀ hq h₀ h h₂ h₁

/-- **Products of close commuting projections are close**: `‖p - p₀‖ < 1` and `‖q - q₀‖ < 1` give
`‖p q - p₀ q₀‖ < 1`, so that the direct rotation from `p q` to `p₀ q₀` is defined. Source:
arXiv:1105.0675, `prop:ABclose`, line 709. -/
theorem norm_mul_sub_mul_lt_one (hpn : ‖p - p₀‖ < 1) (hqn : ‖q - q₀‖ < 1) :
    ‖p * q - p₀ * q₀‖ < 1 := by
  have h3 := one_sub_sq_mul_le hp hp₀ hq hq₀ h h₀ h₁ h₂
  have h4 : 0 < (1 - ‖p - p₀‖ ^ 2) * (1 - ‖q - q₀‖ ^ 2) :=
    mul_pos (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hpn))
      (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hqn))
  exact (sq_lt_one_iff₀ (norm_nonneg _)).mp (by linarith)

end Products

/-! ### The direct rotation on the range of the projection -/

section Polar

variable [PartialOrder A] [StarOrderedRing A]

/-- `p u p ≥ 0` for the direct rotation `u` from `p` to `p₀`. Source: arXiv:1105.0675, `pos`, line
642. -/
theorem nonneg_mul_rotation_mul (hp₀ : IsStarProjection p₀) (hp : IsStarProjection p)
    (h : ‖p - p₀‖ < 1) : 0 ≤ p * rotation p₀ p * p := by
  set S := generator p₀ p
  have hS : star S = -S := star_generator p₀ p
  have hn := norm_generator_lt hp₀ hp h
  -- `u + u* ≥ 0`, since `(u - 1)* (u - 1) = 2 - u - u*` has norm less than two
  have h1 : 0 ≤ rotation p₀ p + star (rotation p₀ p) := by
    have h2 := CStarAlgebra.star_mul_le_algebraMap_norm_sq (rotation p₀ p - 1)
    have h3 : star (rotation p₀ p - 1) * (rotation p₀ p - 1) =
        (2 : ℝ) • (1 : A) - (rotation p₀ p + star (rotation p₀ p)) := by
      rw [star_sub, star_one, sub_mul, mul_sub, one_mul, mul_one,
        (Unitary.mem_iff.mp (rotation_mem_unitary p₀ p)).1, two_smul]
      abel
    have h4 : ‖rotation p₀ p - 1‖ ^ 2 ≤ 2 := by
      rw [rotation, norm_exp_sub_one_sq hS (by linarith [Real.pi_pos])]
      have := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith [norm_nonneg S, Real.pi_pos]) hn.le
      linarith
    have h5 : (0 : A) ≤ 1 := by
      have := star_mul_self_nonneg (1 : A)
      rwa [star_one, one_mul] at this
    rw [h3, Algebra.algebraMap_eq_smul_one] at h2
    have h6 := h2.trans (smul_le_smul_of_nonneg_right h4 h5)
    exact (sub_le_self_iff _).mp h6
  -- the compressions of `u` and `u*` agree
  have h7 : p * star (rotation p₀ p) * p = p * rotation p₀ p * p := by
    have h8 := exp_mul_reflection hp (isOffDiag_generator_right hp₀ hp h)
    rw [star_rotation]
    have h9 : p * (NormedSpace.exp S * (2 * p - 1)) * p = p * NormedSpace.exp S * p := by
      have : p * (NormedSpace.exp S * (2 * p - 1)) * p =
          2 * (p * NormedSpace.exp S * (p * p)) - p * NormedSpace.exp S * p := by noncomm_ring
      rw [this, hp.isIdempotentElem.eq]
      noncomm_ring
    have h10 : p * ((2 * p - 1) * NormedSpace.exp (-S)) * p = p * NormedSpace.exp (-S) * p := by
      have : p * ((2 * p - 1) * NormedSpace.exp (-S)) * p =
          2 * ((p * p) * NormedSpace.exp (-S) * p) - p * NormedSpace.exp (-S) * p := by
        noncomm_ring
      rw [this, hp.isIdempotentElem.eq]
      noncomm_ring
    rw [← h10, ← h8, h9]
    rfl
  have h11 := hp.isSelfAdjoint.conjugate_nonneg h1
  rw [mul_add, add_mul, h7, ← two_smul ℝ] at h11
  have h12 := smul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num) h11
  rwa [smul_smul, one_div_mul_cancel two_ne_zero, one_smul] at h12

/-- **The direct rotation on the range of `p`** is the only `v` with `v* v = p`, `v v* = p₀` and
`p v ≥ 0`. This is the polar decomposition of `p₀ p`. -/
theorem eq_rotation_mul (hp₀ : IsStarProjection p₀) (hp : IsStarProjection p) (h : ‖p - p₀‖ < 1)
    {v : A} (hv : star v * v = p) (hv₀ : v * star v = p₀) (hpos : 0 ≤ p * v) :
    v = rotation p₀ p * p := by
  have hpp := hp.isIdempotentElem.eq
  have hps := hp.isSelfAdjoint.star_eq
  have key : ∀ {w : A}, star w * w = p → w * star w = p₀ → 0 ≤ p * w →
      w * p = w ∧ w * (p * w) = p₀ * p ∧ (p * w) * (p * w) = p * p₀ * p := by
    intro w h1 h2 h3
    have h4 : w * p = w := by
      refine sub_eq_zero.mp (star_mul_self_eq_zero.mp ?_)
      have h5 : star (w * p - w) * (w * p - w) =
          p * (star w * w) * p - p * (star w * w) - (star w * w) * p + star w * w := by
        rw [star_sub, star_mul, hps]
        noncomm_ring
      rw [h5, h1, hpp, hpp, sub_self, zero_sub, neg_add_cancel]
    have h5 : star w * p = p * w := by
      have h6 := (IsSelfAdjoint.of_nonneg h3).star_eq
      rwa [star_mul, hps] at h6
    have h6 : w * (p * w) = p₀ * p := by rw [← h5, ← mul_assoc, h2]
    exact ⟨h4, h6, by rw [mul_assoc, h6, mul_assoc]⟩
  obtain ⟨h1, h2, h3⟩ := key hv hv₀ hpos
  have hu := Unitary.mem_iff.mp (rotation_mem_unitary p₀ p)
  obtain ⟨h4, h5, h6⟩ := key (w := rotation p₀ p * p)
    (by rw [star_mul, hps, mul_assoc, ← mul_assoc _ _ p, hu.1, one_mul, hpp])
    (by rw [star_mul, hps, mul_assoc, ← mul_assoc p p, hpp, ← mul_assoc,
      rotation_mul_mul_star hp₀ hp h])
    (by rw [← mul_assoc]; exact nonneg_mul_rotation_mul hp₀ hp h)
  have h7 : p * v = p * (rotation p₀ p * p) := by
    rw [← CFC.sqrt_mul_self (p * v) hpos, h3, ← h6, CFC.sqrt_mul_self _
      (by rw [← mul_assoc]; exact nonneg_mul_rotation_mul hp₀ hp h)]
  -- `x = v - u p` satisfies `x (p v) = 0`, and `(p v)²` is at least a positive multiple of `p`
  set x := v - rotation p₀ p * p
  have hx : x * p = x := by rw [sub_mul, h1, h4]
  have hxc : x * (p * v) = 0 := by rw [sub_mul, h2, h7, h5, sub_self]
  have h8 := one_sub_sq_smul_le hp hp₀
  have h9 := star_right_conjugate_le_conjugate h8 x
  have h10 : x * (p * p₀ * p) * star x = 0 := by
    rw [← h3, ← mul_assoc, hxc, zero_mul, zero_mul]
  rw [h10, mul_smul_comm, smul_mul_assoc, hx] at h9
  have hα : 0 < 1 - ‖p - p₀‖ ^ 2 := sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr h)
  have h11 : x * star x = 0 := by
    refine le_antisymm ?_ (mul_star_self_nonneg x)
    have h12 := smul_le_smul_of_nonneg_left h9 (inv_pos.mpr hα).le
    rwa [smul_smul, inv_mul_cancel₀ hα.ne', one_smul, smul_zero] at h12
  exact sub_eq_zero.mp (mul_star_self_eq_zero.mp h11)

end Polar

/-- An element that commutes with both projections commutes with the direct rotation. -/
theorem _root_.Commute.rotation_left {b : A} (hp₀ : IsStarProjection p₀) (hp : IsStarProjection p)
    (h : Commute p b) (h₀ : Commute p₀ b) : Commute (rotation p₀ p) b := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have hr : Commute (2 * p - 1) b := ((Commute.ofNat_left 2 b).mul_left h).sub_left (.one_left b)
  have hr₀ : Commute (2 * p₀ - 1) b :=
    ((Commute.ofNat_left 2 b).mul_left h₀).sub_left (.one_left b)
  have h1 : Commute (doubleReflection p₀ p) b := hr₀.mul_left hr
  have h2 : Commute (star (doubleReflection p₀ p)) b := by
    rw [star_doubleReflection hp₀ hp]
    exact hr.mul_left hr₀
  exact ((h1.cfc h2 _).smul_left _).exp_left

/-- **Weak multiplicativity of the direct rotation.** For projections `p, p₀` that commute with
`q, q₀`, with `‖p - p₀‖ < 1` and `‖q - q₀‖ < 1`, the direct rotation from `p q` to `p₀ q₀` agrees on
`p q` with the product of the direct rotations from `p` to `p₀` and from `q` to `q₀`. The rotations
themselves differ in general. Source: arXiv:1105.0675, `lemma:mult`, line 743. -/
theorem rotation_mul_mul (hp : IsStarProjection p) (hp₀ : IsStarProjection p₀)
    (hq : IsStarProjection q) (hq₀ : IsStarProjection q₀) (h : Commute p q) (h₀ : Commute p₀ q₀)
    (h₁ : Commute p q₀) (h₂ : Commute p₀ q) (hpn : ‖p - p₀‖ < 1) (hqn : ‖q - q₀‖ < 1) :
    rotation (p₀ * q₀) (p * q) * (p * q) = rotation p₀ p * rotation q₀ q * (p * q) := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  have hup : Commute (rotation p₀ p) q := .rotation_left hp₀ hp h h₂
  have hup₀ : Commute (rotation p₀ p) q₀ := .rotation_left hp₀ hp h₁ h₀
  have huq : Commute (rotation q₀ q) p := .rotation_left hq₀ hq h.symm h₁.symm
  have huq₀ : Commute (rotation q₀ q) p₀ := .rotation_left hq₀ hq h₂.symm h₀.symm
  have huu : Commute (rotation p₀ p) (rotation q₀ q) :=
    (Commute.rotation_left hq₀ hq hup.symm hup₀.symm).symm
  have hu := Unitary.mem_iff.mp (rotation_mem_unitary p₀ p)
  have hu' := Unitary.mem_iff.mp (rotation_mem_unitary q₀ q)
  have hU := Unitary.mem_iff.mp (mul_mem (rotation_mem_unitary p₀ p) (rotation_mem_unitary q₀ q))
  have hpq := hp.mul hq h
  have hpqs := hpq.isSelfAdjoint.star_eq
  refine (eq_rotation_mul (hp₀.mul hq₀ h₀) hpq
    (norm_mul_sub_mul_lt_one hp hp₀ hq hq₀ h h₀ h₁ h₂ hpn hqn) ?_ ?_ ?_).symm
  · rw [star_mul, hpqs, mul_assoc, ← mul_assoc _ _ (p * q), hU.1, one_mul,
      hpq.isIdempotentElem.eq]
  · have h3 : rotation p₀ p * rotation q₀ q * (p * q) *
          star (rotation p₀ p * rotation q₀ q * (p * q)) =
        rotation p₀ p * rotation q₀ q * ((p * q) * (p * q)) *
          (star (rotation q₀ q) * star (rotation p₀ p)) := by
      rw [star_mul (rotation p₀ p * rotation q₀ q), hpqs, star_mul (rotation p₀ p)]
      simp only [mul_assoc]
    have h4 : rotation p₀ p * rotation q₀ q * (p * q) *
        (star (rotation q₀ q) * star (rotation p₀ p)) =
        rotation p₀ p * p * (rotation q₀ q * q * star (rotation q₀ q)) * star (rotation p₀ p) := by
      calc _ = rotation p₀ p * (rotation q₀ q * p) * q * star (rotation q₀ q) *
            star (rotation p₀ p) := by simp only [mul_assoc]
        _ = _ := by rw [huq.eq]; simp only [mul_assoc]
    rw [h3, hpq.isIdempotentElem.eq, h4, rotation_mul_mul_star hq₀ hq hqn, mul_assoc _ p, h₁.eq,
      ← mul_assoc, hup₀.eq, mul_assoc q₀, mul_assoc q₀, rotation_mul_mul_star hp₀ hp hpn, h₀.eq]
  · have h3 : p * q * (rotation p₀ p * rotation q₀ q * (p * q)) =
        (p * rotation p₀ p * p) * (q * rotation q₀ q * q) := by
      calc _ = p * (q * rotation p₀ p) * (rotation q₀ q * p) * q := by simp only [mul_assoc]
        _ = p * rotation p₀ p * (q * p) * rotation q₀ q * q := by
            rw [← hup.eq, huq.eq]; simp only [mul_assoc]
        _ = _ := by rw [← h.eq]; simp only [mul_assoc]
    rw [h3]
    refine Commute.mul_nonneg (nonneg_mul_rotation_mul hp₀ hp hpn)
      (nonneg_mul_rotation_mul hq₀ hq hqn) ?_
    have h4 : Commute p (q * rotation q₀ q * q) := (h.mul_right huq.symm).mul_right h
    exact (h4.mul_left ((hup.mul_right huu).mul_right hup)).mul_left h4

/-! ### Homomorphisms and tensor products -/

variable {B C : Type*} [CStarAlgebra B] [CStarAlgebra C]

/-- **A homomorphism maps the direct rotation to the direct rotation** of the images. -/
theorem map_rotation (f : A →⋆ₐ[ℂ] C) (hp₀ : IsStarProjection p₀) (hp : IsStarProjection p)
    (h : ‖p - p₀‖ < 1) : f (rotation p₀ p) = rotation (f p₀) (f p) := by
  have hf : Continuous f := map_continuous f
  have hexp : ∀ S : A, f (NormedSpace.exp S) = NormedSpace.exp (f S) := fun S ↦ by
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    let _ : NormedAlgebra ℚ C := NormedAlgebra.restrictScalars ℚ ℂ C
    exact NormedSpace.map_exp f hf S
  rw [rotation, rotation, hexp]
  congr 1
  refine eq_generator (hp₀.map f) (hp.map f) ?_ ?_ ?_ ?_
  · rw [← map_star, star_generator, map_neg]
  · have h1 := isOffDiag_generator hp₀ hp h
    rw [IsOffDiag] at h1 ⊢
    simpa using congrArg f h1
  · rw [← map_neg, ← hexp, ← hexp, ← map_mul, ← map_mul, exp_generator_conj hp₀ hp h]
  · exact (NonUnitalStarAlgHom.norm_apply_le f _).trans_lt (norm_generator_lt hp₀ hp h)

/-- **Weak multiplicativity for two algebras in a third** with commuting images, such as the two
factors of any C*-tensor product. Source: arXiv:1105.0675, `lemma:mult`, line 743. -/
theorem rotation_map_mul_map (f : A →⋆ₐ[ℂ] C) (g : B →⋆ₐ[ℂ] C) (hfg : ∀ a b, Commute (f a) (g b))
    {q q₀ : B} (hp : IsStarProjection p) (hp₀ : IsStarProjection p₀) (hq : IsStarProjection q)
    (hq₀ : IsStarProjection q₀) (hpn : ‖p - p₀‖ < 1) (hqn : ‖q - q₀‖ < 1) :
    ‖f p * g q - f p₀ * g q₀‖ < 1 ∧
      rotation (f p₀ * g q₀) (f p * g q) * (f p * g q) =
        f (rotation p₀ p) * g (rotation q₀ q) * (f p * g q) := by
  have h1 : ‖f p - f p₀‖ < 1 := by
    rw [← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le f _).trans_lt hpn
  have h2 : ‖g q - g q₀‖ < 1 := by
    rw [← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le g _).trans_lt hqn
  rw [map_rotation f hp₀ hp hpn, map_rotation g hq₀ hq hqn]
  exact ⟨norm_mul_sub_mul_lt_one (hp.map f) (hp₀.map f) (hq.map g) (hq₀.map g) (hfg _ _)
      (hfg _ _) (hfg _ _) (hfg _ _) h1 h2,
    rotation_mul_mul (hp.map f) (hp₀.map f) (hq.map g) (hq₀.map g) (hfg _ _) (hfg _ _)
      (hfg _ _) (hfg _ _) h1 h2⟩

open scoped Matrix.Norms.L2Operator in
/-- **Weak multiplicativity for Kronecker products of projection matrices**, the setting of the
source. Source: arXiv:1105.0675, `prop:ABclose` and `lemma:mult`, lines 709 and 743. -/
theorem rotation_kronecker {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {p p₀ : Matrix m m ℂ} {q q₀ : Matrix n n ℂ} (hp : IsStarProjection p)
    (hp₀ : IsStarProjection p₀) (hq : IsStarProjection q) (hq₀ : IsStarProjection q₀)
    (hpn : ‖p - p₀‖ < 1) (hqn : ‖q - q₀‖ < 1) :
    ‖p ⊗ₖ q - p₀ ⊗ₖ q₀‖ < 1 ∧
      rotation (p₀ ⊗ₖ q₀) (p ⊗ₖ q) * (p ⊗ₖ q) =
        (rotation p₀ p ⊗ₖ rotation q₀ q) * (p ⊗ₖ q) := by
  have h := rotation_map_mul_map (Matrix.leftKroneckerEmbed (m := m) (n := n))
    (Matrix.rightKroneckerEmbed (m := m) (n := n))
    (fun a b ↦ Matrix.kronecker_one_mul_one_kronecker_comm a b) hp hp₀ hq hq₀ hpn hqn
  simpa only [Matrix.leftKroneckerEmbed_apply, Matrix.rightKroneckerEmbed_apply,
    ← Matrix.mul_kronecker_mul, mul_one, one_mul] using h

end ManyBody.DirectRotation
