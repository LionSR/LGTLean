/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Ring.Idempotent
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.Projection
import Mathlib.Tactic.NoncommRing

/-!
# Block-diagonal and block-off-diagonal elements with respect to a projection

Let `p` be an idempotent of a ring. An element `x` is block-off-diagonal with respect to `p` when
`p x p = 0` and `(1 - p) x (1 - p) = 0`; in terms of one linear equation, `p x + x p = x`
(`ManyBody.IsOffDiag`). It is block-diagonal when it commutes with `p`. The commutator with a
block-off-diagonal element exchanges the two classes. Every `x` is the sum of its diagonal part
`p x p + (1 - p) x (1 - p)` and of its off-diagonal part `p x (1 - p) + (1 - p) x p`; for a
self-adjoint `p` in a C*-algebra both parts have norm at most `‖x‖`.

These are the superoperators `𝒟` and `𝒪` of Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011)
2793, arXiv:1105.0675, `longSWpaper_v5.tex`, lines 884–899. The file states no gauge theory and
belongs in QICLean; it is stated here with the Schrieffer–Wolff transformation of
`LGTLean.Net.SchriefferWolff`.

## Main definitions

* `ManyBody.IsOffDiag` — block-off-diagonal elements.
* `ManyBody.offDiag`, `ManyBody.diag` — the two parts of an element.
-/

namespace ManyBody

section Ring

variable {R : Type*} [Ring R] {p x y : R}

/-- **Block-off-diagonal elements**: `p x + x p = x`. For an idempotent `p` this says
`p x p = 0` and `(1 - p) x (1 - p) = 0` (`ManyBody.isOffDiag_iff`). Source: arXiv:1105.0675, line
893. -/
def IsOffDiag (p x : R) : Prop :=
  p * x + x * p = x

theorem isOffDiag_iff (hp : IsIdempotentElem p) :
    IsOffDiag p x ↔ p * x * p = 0 ∧ (1 - p) * x * (1 - p) = 0 := by
  have hpp : p * p = p := hp
  have e : (1 - p) * x * (1 - p) = x - (p * x + x * p) + p * x * p := by noncomm_ring
  constructor
  · intro h
    have h1 : p * x * p = 0 := by
      have h2 := congrArg (fun z ↦ p * z * p) h
      have h3 : p * (p * x + x * p) * p = p * x * p + p * x * p := by
        rw [mul_add, add_mul, ← mul_assoc, hpp, ← mul_assoc, mul_assoc (p * x), hpp]
      simpa only [h3, add_eq_right] using h2
    exact ⟨h1, by rw [e, h1, h, sub_self, add_zero]⟩
  · rintro ⟨h1, h2⟩
    rw [e, h1, add_zero, sub_eq_zero] at h2
    exact h2.symm

theorem IsOffDiag.mul_left_eq (h : IsOffDiag p x) : p * x = x * (1 - p) := by
  rw [mul_sub, mul_one, eq_sub_iff_add_eq]
  exact h

theorem IsOffDiag.mul_right_eq (h : IsOffDiag p x) : x * p = (1 - p) * x := by
  rw [sub_mul, one_mul, eq_sub_iff_add_eq, add_comm]
  exact h

theorem IsOffDiag.one_sub (h : IsOffDiag p x) : IsOffDiag (1 - p) x := by
  rw [IsOffDiag, ← h.mul_right_eq, mul_sub, mul_one, add_sub_cancel]

theorem isOffDiag_zero : IsOffDiag p 0 := by simp [IsOffDiag]

theorem IsOffDiag.add (hx : IsOffDiag p x) (hy : IsOffDiag p y) : IsOffDiag p (x + y) := by
  rw [IsOffDiag] at *
  rw [mul_add, add_mul, add_add_add_comm, hx, hy]

theorem IsOffDiag.neg (hx : IsOffDiag p x) : IsOffDiag p (-x) := by
  rw [IsOffDiag] at *
  rw [mul_neg, neg_mul, ← neg_add, hx]

theorem IsOffDiag.sub (hx : IsOffDiag p x) (hy : IsOffDiag p y) : IsOffDiag p (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem IsOffDiag.smul {𝕜 : Type*} [CommSemiring 𝕜] [Algebra 𝕜 R] (hx : IsOffDiag p x) (c : 𝕜) :
    IsOffDiag p (c • x) := by
  rw [IsOffDiag] at *
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hx]

theorem isOffDiag_sum {ι : Type*} {s : Finset ι} {f : ι → R} (h : ∀ i ∈ s, IsOffDiag p (f i)) :
    IsOffDiag p (∑ i ∈ s, f i) := by
  rw [IsOffDiag, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl h

/-- The product of two block-off-diagonal elements is block-diagonal. -/
theorem IsOffDiag.commute_mul (hx : IsOffDiag p x) (hy : IsOffDiag p y) : Commute p (x * y) := by
  rw [Commute, SemiconjBy, ← mul_assoc, hx.mul_left_eq, mul_assoc, ← hy.mul_right_eq, mul_assoc]

theorem IsOffDiag.mul_of_commute (hx : IsOffDiag p x) (hy : Commute p y) :
    IsOffDiag p (x * y) := by
  rw [IsOffDiag, mul_assoc x, ← hy.eq, ← mul_assoc, ← mul_assoc, ← add_mul, hx]

theorem IsOffDiag.mul_of_commute_left (hx : IsOffDiag p x) (hy : Commute p y) :
    IsOffDiag p (y * x) := by
  rw [IsOffDiag, ← mul_assoc, hy.eq, mul_assoc, mul_assoc, ← mul_add, hx]

theorem IsOffDiag.commute_lie (hx : IsOffDiag p x) (hy : IsOffDiag p y) : Commute p ⁅x, y⁆ := by
  rw [Ring.lie_def]
  exact (hx.commute_mul hy).sub_right (hy.commute_mul hx)

theorem IsOffDiag.lie (hx : IsOffDiag p x) (hy : Commute p y) : IsOffDiag p ⁅x, y⁆ := by
  rw [Ring.lie_def]
  exact (hx.mul_of_commute hy).sub (hx.mul_of_commute_left hy)

theorem IsOffDiag.lie_left (hx : IsOffDiag p x) (hy : Commute p y) : IsOffDiag p ⁅y, x⁆ := by
  rw [Ring.lie_def]
  exact (hx.mul_of_commute_left hy).sub (hx.mul_of_commute hy)

/-- An element that is both block-diagonal and block-off-diagonal vanishes. -/
theorem IsOffDiag.eq_zero (hp : IsIdempotentElem p) (hx : IsOffDiag p x) (h : Commute p x) :
    x = 0 := by
  have h1 := ((isOffDiag_iff hp).mp hx).1
  rw [h.eq, mul_assoc, hp] at h1
  rw [← hx, h.eq, h1, add_zero]

/-- The block-off-diagonal part `p x (1 - p) + (1 - p) x p`. Source: arXiv:1105.0675, line 888
(the superoperator `𝒪`). -/
def offDiag (p x : R) : R :=
  p * x * (1 - p) + (1 - p) * x * p

/-- The block-diagonal part `p x p + (1 - p) x (1 - p)`. Source: arXiv:1105.0675, line 888 (the
superoperator `𝒟`). -/
def diag (p x : R) : R :=
  p * x * p + (1 - p) * x * (1 - p)

theorem diag_add_offDiag (p x : R) : diag p x + offDiag p x = x := by
  rw [diag, offDiag]
  noncomm_ring

theorem isOffDiag_offDiag (hp : IsIdempotentElem p) (x : R) : IsOffDiag p (offDiag p x) := by
  have hpp : p * p = p := hp
  have h1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hpp, sub_self]
  have h2 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hpp, sub_self]
  rw [IsOffDiag, offDiag, mul_add, add_mul, mul_assoc _ (1 - p) p, h2, mul_zero, zero_add,
    ← mul_assoc p ((1 - p) * x), ← mul_assoc p (1 - p), h1, zero_mul, zero_mul, add_zero,
    ← mul_assoc, ← mul_assoc, hpp, mul_assoc _ p p, hpp]

theorem commute_diag (hp : IsIdempotentElem p) (x : R) : Commute p (diag p x) := by
  have hpp : p * p = p := hp
  have h1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hpp, sub_self]
  have h2 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hpp, sub_self]
  rw [Commute, SemiconjBy, diag, mul_add, add_mul, mul_assoc _ (1 - p) p, h2, mul_zero, add_zero,
    ← mul_assoc p ((1 - p) * x), ← mul_assoc p (1 - p), h1, zero_mul, zero_mul, add_zero,
    ← mul_assoc, ← mul_assoc, hpp, mul_assoc _ p p, hpp]

theorem IsOffDiag.offDiag_eq (hp : IsIdempotentElem p) (hx : IsOffDiag p x) : offDiag p x = x := by
  obtain ⟨h1, h2⟩ := (isOffDiag_iff hp).mp hx
  have := diag_add_offDiag p x
  rwa [diag, h1, h2, add_zero, zero_add] at this

theorem offDiag_eq_zero (hp : IsIdempotentElem p) (hx : Commute p x) : offDiag p x = 0 := by
  have hpp : p * p = p := hp
  have h1 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hpp, sub_self]
  have h2 : (1 - p) * p = 0 := by rw [sub_mul, one_mul, hpp, sub_self]
  rw [offDiag, hx.eq, mul_assoc x, h1, mul_assoc _ x, ← hx.eq, ← mul_assoc _ p, h2, mul_zero,
    zero_mul, add_zero]

theorem diag_eq_self (hp : IsIdempotentElem p) (hx : Commute p x) : diag p x = x := by
  have := diag_add_offDiag p x
  rwa [offDiag_eq_zero hp hx, add_zero] at this

theorem offDiag_add (p x y : R) : offDiag p (x + y) = offDiag p x + offDiag p y := by
  simp only [offDiag]
  noncomm_ring

theorem IsOffDiag.of_eq_offDiag (hp : IsIdempotentElem p) (h : offDiag p x = x) :
    IsOffDiag p x :=
  h ▸ isOffDiag_offDiag hp x

/-- With the reflection `r = 2 p - 1`, the off-diagonal part of `x` is `(x - r x r) / 2`. -/
theorem two_mul_offDiag (p x : R) :
    2 * offDiag p x = x - (2 * p - 1) * x * (2 * p - 1) := by
  rw [offDiag]
  noncomm_ring

/-- With the reflection `r = 2 p - 1`, the diagonal part of `x` is `(x + r x r) / 2`. -/
theorem two_mul_diag (p x : R) :
    2 * diag p x = x + (2 * p - 1) * x * (2 * p - 1) := by
  rw [diag]
  noncomm_ring

end Ring

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A] {p x : A}

/-- **Reflections**: `x` is block-off-diagonal exactly when the reflection `r = 2 p - 1` changes
its sign, `r x r = -x`. -/
theorem isOffDiag_iff_reflection (hp : IsIdempotentElem p) :
    IsOffDiag p x ↔ (2 * p - 1) * x * (2 * p - 1) = -x := by
  have h1 := two_mul_offDiag p x
  constructor
  · intro h
    rw [h.offDiag_eq hp, eq_sub_iff_add_eq, two_mul, ← eq_sub_iff_add_eq'] at h1
    rw [h1]
    abel
  · intro h
    rw [h, sub_neg_eq_add, ← two_mul] at h1
    refine .of_eq_offDiag hp ?_
    have h2 : (2 : ℂ) • offDiag p x = (2 : ℂ) • x := by
      rwa [two_smul, two_smul, ← two_mul, ← two_mul]
    exact smul_right_injective A two_ne_zero h2

end Algebra

section CStar

variable {A : Type*} [CStarAlgebra A] {p x : A}

theorem norm_reflection_conj (hp : IsStarProjection p) (x : A) :
    ‖(2 * p - 1) * x * (2 * p - 1)‖ = ‖x‖ := by
  rw [CStarRing.norm_mul_mem_unitary _ hp.two_mul_sub_one_mem_unitary,
    CStarRing.norm_mem_unitary_mul _ hp.two_mul_sub_one_mem_unitary]

private theorem norm_le_of_two_mul {x y z : A} (h : 2 * y = x + z) (hz : ‖z‖ = ‖x‖) :
    ‖y‖ ≤ ‖x‖ := by
  have h1 : ‖(2 : ℂ) • y‖ ≤ ‖x‖ + ‖x‖ := by
    rw [two_smul, ← two_mul, h]
    exact (norm_add_le _ _).trans (by rw [hz])
  rw [norm_smul, Complex.norm_ofNat] at h1
  linarith

/-- `‖𝒪(x)‖ ≤ ‖x‖`. -/
theorem norm_offDiag_le (hp : IsStarProjection p) (x : A) : ‖offDiag p x‖ ≤ ‖x‖ :=
  norm_le_of_two_mul ((two_mul_offDiag p x).trans (sub_eq_add_neg _ _))
    (by rw [norm_neg, norm_reflection_conj hp])

/-- `‖𝒟(x)‖ ≤ ‖x‖`. -/
theorem norm_diag_le (hp : IsStarProjection p) (x : A) : ‖diag p x‖ ≤ ‖x‖ :=
  norm_le_of_two_mul (two_mul_diag p x) (norm_reflection_conj hp x)

theorem star_offDiag (hp : IsSelfAdjoint p) (x : A) : star (offDiag p x) = offDiag p (star x) := by
  simp only [offDiag, star_add, star_mul, star_sub, star_one, hp.star_eq, mul_assoc]
  exact add_comm _ _

theorem star_diag (hp : IsSelfAdjoint p) (x : A) : star (diag p x) = diag p (star x) := by
  simp only [diag, star_add, star_mul, star_sub, star_one, hp.star_eq, mul_assoc]

theorem isStarOrtho_blocks (hp : IsStarProjection p) (x : A) :
    IsStarOrtho (p * x * (1 - p)) ((1 - p) * x * p) where
  star_mul_eq_zero := by
    simp only [star_mul, star_sub, star_one, hp.isSelfAdjoint.star_eq, mul_assoc]
    rw [← mul_assoc (1 - p) p, hp.one_sub_mul_self, zero_mul, mul_zero, mul_zero]
  mul_star_eq_zero := by
    simp only [star_mul, star_sub, star_one, hp.isSelfAdjoint.star_eq, mul_assoc]
    rw [← mul_assoc (1 - p) p, hp.one_sub_mul_self, zero_mul, mul_zero, mul_zero]

/-- The norm of the block-off-diagonal part is the larger of the norms of its two blocks. -/
theorem norm_offDiag (hp : IsStarProjection p) (x : A) :
    ‖offDiag p x‖ = max ‖p * x * (1 - p)‖ ‖(1 - p) * x * p‖ :=
  (isStarOrtho_blocks hp x).norm_add

end CStar

end ManyBody
