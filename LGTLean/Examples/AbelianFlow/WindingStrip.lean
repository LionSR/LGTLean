/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Analysis.Norm.MatrixToEuclidean
import LGTLean.Examples.AbelianFlow.Sparse
import LGTLean.Net.SpectralFlow.Localization
import QICLean.Analysis.FunctionalCalculus.ModularExpectation

/-!
# An observable on a thin strip that changes the low state

At zero field a nontrivial winding shift, supported on one column of horizontal links, carries
one ground vector to an orthogonal one. Transport both vectors and the shift, and truncate
only the latter. The resulting contraction still carries the first vector close in norm to
the second one. This complements the scalar compression estimates for arbitrary small supports.
-/

open Matrix Finset ManyBody ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality GroupElement

variable {G : Type*} [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- A column of horizontal links, supporting a change of row holonomy. -/
def windingColumn (x : ZMod L) : Finset (TorusLink L L) :=
  univ.image fun y ↦ ((x, y), false)

theorem card_windingColumn (x : ZMod L) : (windingColumn x).card = L := by
  rw [windingColumn, card_image_of_injective _ (by intro a b; simp), card_univ, ZMod.card]

/-- All links in the open strip of radius `r` around column `x`. -/
def windingStrip (x : ZMod L) (r : ℕ) : Finset (TorusLink L L) :=
  ((univ.filter fun y ↦ cycleDist x y < r) ×ˢ univ) ×ˢ univ

theorem card_windingStrip_le (x : ZMod L) (r : ℕ) :
    (windingStrip x r).card ≤ (2 * r - 1) * L * 2 := by
  rw [windingStrip, card_product, card_product, card_univ, card_univ, Fintype.card_bool, ZMod.card]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_cycleDist_lt_le _ _))

theorem windingStrip_separation (x : ZMod L) (r : ℕ) :
    ∀ e ∈ windingColumn x, ∀ f ∉ windingStrip x r,
      (r : ℝ) ≤ (linkGeometry L).dist e f := by
  intro e he f hf
  obtain ⟨y, -, rfl⟩ := mem_image.1 he
  simp only [windingStrip, mem_product, mem_filter, mem_univ, true_and, and_true, not_lt] at hf
  exact Nat.cast_le.2 (hf.trans (Nat.le_add_right _ _))

/-- For every column and strip width, a supported contraction takes one unit vector of the
subspace close to another orthogonal unit vector of the same subspace. -/
def HasStripTransition (W : Submodule ℂ (EuclideanSpace ℂ (TorusLink L L → G)))
    (A c α : ℝ) : Prop :=
  ∀ (x : ZMod L) (r : ℕ), ∃ O ∈ (linkNet G L).region (windingStrip x r), ‖O‖ ≤ 1 ∧
    ∃ v ∈ W, ∃ w ∈ W, ‖v‖ = 1 ∧ ‖w‖ = 1 ∧ ⟪w, v⟫_ℂ = 0 ∧
      ‖toEuclideanLin O v - w‖ ≤ A * L * Real.exp (-(c * (r : ℝ) ^ α))

variable [CommGroup G]

theorem windingShift_mem_column (x : ZMod L) (i : G) :
    windingShift (x, 0) (i, 1) ∈ (linkNet G L).region (windingColumn x) := by
  refine regularRep_mem_supportedOperators fun e he ↦ ?_
  obtain ⟨⟨s, t⟩, _ | _⟩ := e
  · have h : s ≠ x := by
      rintro rfl
      exact he (mem_image.2 ⟨t, mem_univ _, rfl⟩)
    exact ite_eq_right h
  · simp [windingLoop]

private theorem mul_conj_apply {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ unitary (Matrix n n ℂ)) (A : Matrix n n ℂ)
    (v : EuclideanSpace ℂ n) :
    toEuclideanLin (U * A * star U) (toEuclideanLin U v) =
      toEuclideanLin U (toEuclideanLin A v) := by
  rw [← toEuclideanLin_mul_apply, Matrix.mul_assoc, Unitary.star_mul_self_of_mem hU,
    Matrix.mul_one, toEuclideanLin_mul_apply]

/-- **A winding transition at every column.** The error controls the full output vector,
including the part outside the band. -/
theorem HasRayGap.stripTransition [Nontrivial G] {a b J h s M : ℝ} {p : ℕ}
    {w : Fin (Fintype.card G ^ 2) → EuclideanSpace ℂ (TorusLink L L → G)}
    (hgap : HasRayGap w a b J h s) (hp : 1 ≤ p) (hs : 0 < s)
    (hM : |a| + |b| + |J| + |h| ≤ M) :
    HasStripTransition (Submodule.span ℂ (Set.range w)) (localizationCost p s 8 2 M)
      (rate p s 8 2 M / 2) (kernelExponent p) := by
  obtain ⟨H, B, U, e, x, hH, hT, hB, hU, hx0, hx, hmap⟩ := hgap.exists_transport hp hs hM
  obtain ⟨i, hi⟩ := exists_ne (1 : G)
  have hi' : (i, (1 : G)) ≠ 1 := fun he ↦ hi (congrArg Prod.fst he)
  have hM0 : 0 ≤ M := le_trans (by positivity) hM
  intro z r
  let V := windingShift (z, 0) (i, (1 : G))
  have hv : V ∈ unitary (LinkMatrix G L) :=
    regularRep_mem_unitaryGroup (TorusLink L L → G) (windingLoop z 0 i 1)
  obtain ⟨y, hy, hy1, hyv, horth⟩ := exists_orthogonal_shift (q := holonomies G (z, 0))
    (H := twoFieldMatrix G L 0 b J 0) (Y := V) (commute_zeroField_labelTest b J (z, 0))
    (commute_zeroField_windingShift b J (z, 0) (i, 1)) hi'
    (labelTest_mul_windingShift (z, 0) (i, 1)) hx0 (norm_ne_zero_iff.1 (by rw [hx]; simp))
  obtain ⟨O, hO, hnorm, herr⟩ := hU.localize (O := V) hp hs (by norm_num) hM0 hH hT hB
    (Nat.cast_nonneg r) (windingStrip_separation z r) (windingShift_mem_column z i)
  have hn := CStarRing.norm_of_mem_unitary hv
  refine ⟨O, hO, hnorm.trans_eq hn, toEuclideanLin U y, hmap hy,
    toEuclideanLin U (toEuclideanLin V y), hmap hyv, (norm_toEuclideanLin_of_unitary hU.1 _).trans
        hy1, ?_, ?_, ?_⟩
  · rw [norm_toEuclideanLin_of_unitary hU.1, norm_toEuclideanLin_of_unitary hv, hy1]
  · rw [inner_unitary hU.1, horth]
  · rw [← mul_conj_apply hU.1, norm_sub_rev, ← LinearMap.sub_apply, ← map_sub]
    rw [card_windingColumn, hn, mul_one] at herr
    exact (Matrix.norm_toEuclideanLin_apply_le _ _).trans
      (by rw [norm_toEuclideanLin_of_unitary hU.1, hy1, mul_one]; exact herr)

end LGT.AbelianFields

end
