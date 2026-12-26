/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Projection.Geometry
import Mathlib.Tactic.Linarith

/-!
# A gap for sums of constrained projections

Let `Q i` be commuting projections and `C i` commuting projections, the *constraints*, such that
`C i` commutes with `Q j` unless `Touch i j`. If `Touch` is never symmetric, has at most four
entries in each row and column, and the constraint `C i` fails with small amplitude on the kernel
of `Q j` whenever `Touch i j`, then `A = ∑ i, C i * Q i` satisfies `A² ≥ (3/7) A`
(`sq_ge_of_touch`). The proof bounds the anticommutators of the projections `C i * Q i` from below
and applies the finite-overlap martingale lemma of QICLean.

Nothing here refers to gauge theory: the file belongs in QICLean and moves there with the next
change of the pin.
-/

open Finset
open scoped InnerProductSpace

namespace LGT.WegnerDual

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The product of two commuting symmetric projections. -/
lemma isSymmetricProjection_mul {P Q : Module.End ℂ E} (hP : P.IsSymmetricProjection)
    (hQ : Q.IsSymmetricProjection) (h : Commute P Q) : (P * Q).IsSymmetricProjection :=
  ⟨hP.isIdempotentElem.mul_of_commute h hQ.isIdempotentElem, fun x y ↦ by
    rw [Module.End.mul_apply, hP.isSymmetric, hQ.isSymmetric, ← Module.End.mul_apply, ← h.eq]⟩

lemma projection_twice {P : Module.End ℂ E} (hP : P.IsSymmetricProjection) (v : E) :
    P (P v) = P v :=
  LinearMap.IsIdempotentElem.apply_apply hP.isIdempotentElem v

lemma re_inner_projection {P : Module.End ℂ E} (hP : P.IsSymmetricProjection) (v : E) :
    (⟪P v, v⟫_ℂ).re = ‖P v‖ ^ 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
  exact (LinearMap.IsSymmetricProjection.re_inner_apply_apply_self hP v).symm

/-- A symmetric projection does not increase the norm. -/
lemma projection_norm_le {P : Module.End ℂ E} (hP : P.IsSymmetricProjection) (v : E) :
    ‖P v‖ ≤ ‖v‖ := by
  have h : ‖P v‖ ^ 2 ≤ ‖P v‖ * ‖v‖ := by
    rw [← re_inner_projection hP]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  nlinarith [norm_nonneg (P v), norm_nonneg v]

/-- The estimate for one pair: `Q` a projection, `C` a constraint which fails with amplitude at
most `1/16` on the kernel of `Q`. -/
lemma re_inner_constraint_ge {Q C : Module.End ℂ E} (hQ : Q.IsSymmetricProjection)
    (hC : C.IsSymmetricProjection)
    (hs : ∀ v, Q v = 0 → ‖v - C v‖ ≤ 1 / 16 * ‖v‖) (w : E) :
    -(1 / 28) * (‖Q w‖ ^ 2 + ‖C w‖ ^ 2) ≤ (⟪Q w, C w⟫_ℂ).re := by
  set f := w - Q w with hf
  have hQf : Q f = 0 := by rw [hf, map_sub, projection_twice hQ, sub_self]
  have h1 := hs f hQf
  have hCf : C f = C w - C (Q w) := by rw [hf, map_sub]
  have h2 : ‖f‖ ≤ ‖C w‖ + ‖C (Q w)‖ + 1 / 16 * ‖f‖ := by
    calc ‖f‖ = ‖C f + (f - C f)‖ := by congr 1; abel
      _ ≤ ‖C f‖ + ‖f - C f‖ := norm_add_le _ _
      _ ≤ _ := by refine add_le_add ?_ h1; rw [hCf]; exact norm_sub_le _ _
  have h0 : ⟪Q w, f⟫_ℂ = 0 := by rw [hQ.isSymmetric, hQf, inner_zero_right]
  have h3 : (⟪Q w, C w⟫_ℂ).re = ‖C (Q w)‖ ^ 2 - (⟪Q w, f - C f⟫_ℂ).re := by
    have e : C w = C (Q w) + f - (f - C f) := by rw [hCf]; abel
    have e2 : (⟪Q w, C (Q w)⟫_ℂ).re = ‖C (Q w)‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), hC.isSymmetric, projection_twice hC]; rfl
    rw [e, inner_sub_right, inner_add_right, h0, add_zero, Complex.sub_re, e2]
  have h4 : (⟪Q w, f - C f⟫_ℂ).re ≤ ‖Q w‖ * ‖f - C f‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  rw [h3]
  have h5 : ‖Q w‖ * ‖f - C f‖ ≤ ‖Q w‖ * (1 / 15 * (‖C w‖ + ‖C (Q w)‖)) :=
    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  nlinarith [sq_nonneg (‖C (Q w)‖ - ‖Q w‖ / 30), sq_nonneg (‖Q w‖ - ‖C w‖), sq_nonneg ‖Q w‖,
    sq_nonneg ‖C w‖]

/-- The estimate for two constrained projections. -/
lemma re_inner_constrained_ge {Q C Q' C' : Module.End ℂ E} (hQ : Q.IsSymmetricProjection)
    (hC : C.IsSymmetricProjection) (hQ' : Q'.IsSymmetricProjection)
    (hC' : C'.IsSymmetricProjection) (hCQ : Commute C Q) (hCQ' : Commute C Q')
    (hQQ' : Commute Q Q') (hCC' : Commute C C') (hC'Q' : Commute C' Q')
    (hs : ∀ v, Q v = 0 → ‖v - C' v‖ ≤ 1 / 16 * ‖v‖) (v : E) :
    -(1 / 28) * (‖(C * Q) v‖ ^ 2 + ‖(C' * Q') v‖ ^ 2) ≤ (⟪(C * Q) v, (C' * Q') v⟫_ℂ).re := by
  have hc {P R : Module.End ℂ E} (h : Commute P R) (x : E) : P (R x) = R (P x) :=
    LinearMap.congr_fun h.eq x
  have h := re_inner_constraint_ge hQ hC' hs (C (Q' v))
  have e1 : Q (C (Q' v)) = Q' ((C * Q) v) := by
    rw [Module.End.mul_apply, ← hc hCQ, hc hQQ', hc hCQ']
  have e2 : C' (C (Q' v)) = C ((C' * Q') v) := (hc hCC' _).symm
  have e3 : ⟪Q' ((C * Q) v), C ((C' * Q') v)⟫_ℂ = ⟪(C * Q) v, (C' * Q') v⟫_ℂ := by
    have a1 : C ((C * Q) v) = (C * Q) v := projection_twice hC _
    have a2 : Q' ((C' * Q') v) = (C' * Q') v := by
      rw [Module.End.mul_apply, ← hc hC'Q', projection_twice hQ']
    rw [hQ'.isSymmetric, ← hc hCQ', ← hC.isSymmetric, a1, a2]
  rw [e1, e2, e3] at h
  have h1 := projection_norm_le hQ' ((C * Q) v)
  have h2 := projection_norm_le hC ((C' * Q') v)
  have h1' := pow_le_pow_left₀ (norm_nonneg _) h1 2
  have h2' := pow_le_pow_left₀ (norm_nonneg _) h2 2
  linarith

/-- **A gap for constrained projections**: `A = ∑ i, C i * Q i` satisfies `A² ≥ (3/7) A`. -/
theorem sq_ge_of_touch {ι : Type*} [Fintype ι] [DecidableEq ι] {Q C : ι → Module.End ℂ E}
    (Touch : ι → ι → Prop) [DecidableRel Touch] (hQ : ∀ i, (Q i).IsSymmetricProjection)
    (hC : ∀ i, (C i).IsSymmetricProjection) (hQQ : ∀ i j, Commute (Q i) (Q j))
    (hCC : ∀ i j, Commute (C i) (C j)) (hCQ : ∀ i j, ¬ Touch i j → Commute (C i) (Q j))
    (hirr : ∀ i, ¬ Touch i i) (hasymm : ∀ i j, Touch i j → ¬ Touch j i)
    (hs : ∀ i j, Touch i j → ∀ v, Q j v = 0 → ‖v - C i v‖ ≤ 1 / 16 * ‖v‖)
    (hrow : ∀ i, #{j | Touch i j} ≤ 4) (hcol : ∀ j, #{i | Touch i j} ≤ 4) (v : E) :
    3 / 7 * (⟪(∑ i, C i * Q i) v, v⟫_ℂ).re ≤
      (⟪(∑ i, C i * Q i) v, (∑ i, C i * Q i) v⟫_ℂ).re := by
  have hP (i : ι) : (C i * Q i).IsSymmetricProjection :=
    isSymmetricProjection_mul (hC i) (hQ i) (hCQ i i (hirr i))
  have hsw (i j : ι) (v : E) : (⟪(C j * Q j) v, (C i * Q i) v⟫_ℂ).re =
      (⟪(C i * Q i) v, (C j * Q j) v⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have hcard (i : ι) : #{j | Touch i j ∨ Touch j i} ≤ 8 := by
    rw [filter_or]
    exact (card_union_le _ _).trans (add_le_add (hrow i) (hcol i))
  have key (i j : ι) (h : Touch i j) (v : E) : -(1 / 28) * (‖(C j * Q j) v‖ ^ 2 +
      ‖(C i * Q i) v‖ ^ 2) ≤ (⟪(C j * Q j) v, (C i * Q i) v⟫_ℂ).re :=
    re_inner_constrained_ge (hQ j) (hC j) (hQ i) (hC i) (hCQ _ _ (hirr j))
      (hCQ _ _ (hasymm _ _ h)) (hQQ _ _) (hCC _ _) (hCQ _ _ (hirr i)) (hs i j h) v
  refine ProjectionGeometry.quadraticForm_sum_projections_of_finite_overlap_anticommutator
    (by norm_num) (fun i ↦ C i * Q i) hP (fun i j ↦ Touch i j ∨ Touch j i) (m := 8) (by norm_num)
    (fun i ↦ (card_le_card (filter_subset_filter _ (subset_univ _))).trans (hcard i))
    (fun j ↦ (card_le_card (filter_subset_filter _ (subset_univ _))).trans ?_) ?_ ?_ v
  · simpa only [or_comm] using hcard j
  · intro i j _ h v
    push Not at h
    have hc : Commute (C i * Q i) (C j * Q j) :=
      ((hCC i j).mul_right (hCQ i j h.1)).mul_left ((hCQ j i h.2).symm.mul_right (hQQ i j))
    have h1 : (⟪(C i * Q i) v, (C j * Q j) v⟫_ℂ).re = ‖((C i * Q i) * (C j * Q j)) v‖ ^ 2 := by
      have h2 := isSymmetricProjection_mul (hP i) (hP j) hc
      rw [← re_inner_projection h2, hc.eq, Module.End.mul_apply (C j * Q j), (hP j).isSymmetric]
    rw [hsw i j, h1]; positivity
  · intro i j _ h v
    rw [hsw i j, re_inner_projection (hP i), re_inner_projection (hP j)]
    rcases h with h | h
    · have := key i j h v
      rw [hsw] at this
      norm_num at this ⊢
      linarith
    · have := key j i h v
      norm_num at this ⊢
      linarith

end LGT.WegnerDual
