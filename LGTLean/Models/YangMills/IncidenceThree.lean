/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballMatrixThree

/-!
# Matrix-free application of the SU(3) magnetic kernel

Each face adds a record of one real and two complex numbers to each
of its four incident links. A second pass reads these four records
and applies a local two-by-two correction. The input may vary on
every face. The incidence count below is for these two passes and
assumes indexed access to the incidence lists and link records.
-/

open Finset Matrix

noncomputable section

namespace LGT.YangMills

variable {L D : ℕ} [NeZero L]

/-- Row support bounded independently of the number of lattice sites. -/
theorem glueballMatrixThree_row (hL : 3 ≤ L) (a : ℝ) (β : PlaquetteIndex L D → ℂ)
    (i : PlaquetteIndex L D × Bool) :
    #{j | glueballMatrixThree a β i j ≠ 0} ≤ 2 * (8 * D - 11) := by
  have : Fact (1 < L) := ⟨by omega⟩
  let S := univ.filter (fun q ↦ q ≠ i.1 ∧ ¬Disjoint (faceLinks i.1) (faceLinks q))
  have hc : S.card + 12 = 8 * D := card_common_link_all hL i.1
  have hn : i.1 ∉ S := by simp [S]
  have hs : univ.filter (fun j ↦ glueballMatrixThree a β i j ≠ 0) ⊆
      (insert i.1 S) ×ˢ (univ : Finset Bool) := by
    intro j hj
    have h := (mem_filter.mp hj).2
    simp only [mem_product, mem_insert, S, mem_filter, mem_univ, true_and, and_true]
    by_cases he : j.1 = i.1
    · exact .inl he
    refine .inr ⟨he, fun h' ↦ ?_⟩
    have hne : i ≠ j := fun h ↦ he (congrArg Prod.fst h.symm)
    refine h ?_
    rw [glueballMatrixThree, Matrix.of_apply, glueballFormThree, ite_eq_right hne,
      ite_eq_right (Ne.symm he), sharedCorrection_eq_sum, disjoint_iff_inter_eq_empty.mp h']
    simp
  refine (card_le_card hs).trans ?_
  rw [card_product, card_insert_of_notMem hn, card_univ, Fintype.card_bool]
  omega

namespace MagneticThree

/-- One real weight and one complex amplitude for each traversal. -/
abbrev Record := ℝ × (Bool → ℂ)

variable (β : PlaquetteIndex L D → ℂ) (v : PlaquetteIndex L D × Bool → ℂ)

/-- Contribution of face `q` to one of its four link records. -/
def contribution (q : PlaquetteIndex L D) (e : TorusEdge L D) : Record :=
  (‖β q‖ ^ 2, fun u ↦ ∑ t, (if u = squareDirection (q, t) e then 1 / 144 else 3 / 272 : ℂ) *
    star (loopCoefficient β (q, t)) * v (q, t))

/-- Pass one. Each summand is a single indexed update. -/
def scatter : TorusEdge L D → Record :=
  ∑ q, ∑ e ∈ faceLinks q, Pi.single e (contribution β v q e)

/-- Pass two. The two slots are read in the order of the traversals of `p`. -/
def gather (B : TorusEdge L D → Record) (p : PlaquetteIndex L D) : Record :=
  ∑ e ∈ faceLinks p, ((B e).1, fun s ↦ (B e).2 (squareDirection (p, s) e))

/-- The number of record updates, and also of reads, in a full pass. -/
theorem incidence_count [Fact (1 < L)] :
    (univ.sigma (fun q : PlaquetteIndex L D ↦ faceLinks q)).card =
      4 * Fintype.card (PlaquetteIndex L D) := by
  rw [Finset.card_sigma]
  simp only [faceLinks, card_links_hypercubicSquares, sum_const, card_univ, smul_eq_mul]
  rw [mul_comm]

theorem scatter_apply (e : TorusEdge L D) :
    scatter β v e = ∑ q, if e ∈ faceLinks q then contribution β v q e else 0 := by
  simp only [scatter, Finset.sum_apply, Pi.single_apply, sum_ite_eq]

theorem gather_weight (p : PlaquetteIndex L D) :
    (gather (scatter β v) p).1 =
      ∑ q, ((faceLinks p ∩ faceLinks q).card : ℝ) * ‖β q‖ ^ 2 := by
  simp only [gather, scatter_apply, Prod.fst_sum, apply_ite Prod.fst]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [contribution, Prod.fst_zero]
  rw [sum_ite_mem, sum_const, nsmul_eq_mul]

theorem gather_amplitude (p : PlaquetteIndex L D) (s : Bool) :
    (gather (scatter β v) p).2 s = ∑ q, ∑ t,
      (sharedCorrection (p, s) (q, t) : ℂ) * star (loopCoefficient β (q, t)) * v (q, t) := by
  simp only [gather, scatter_apply, Prod.snd_sum, Finset.sum_apply, apply_ite Prod.snd]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [ite_apply, Prod.snd_zero, Pi.zero_apply, contribution]
  rw [sum_ite_mem, sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← sum_mul, ← sum_mul, sharedCorrection_eq_sum, Complex.ofReal_sum]
  simp [apply_ite Complex.ofReal, faceLinks]

theorem gather_weight_eq [Fact (1 < L)] (p : PlaquetteIndex L D) :
    (gather (scatter β v) p).1 = 4 * ‖β p‖ ^ 2 +
      ∑ q ∈ univ.erase p, ((faceLinks p ∩ faceLinks q).card : ℝ) * ‖β q‖ ^ 2 := by
  rw [gather_weight, ← add_sum_erase _ _ (mem_univ p), inter_self]
  simp only [faceLinks, card_links_hypercubicSquares, Nat.cast_ofNat]

omit [NeZero L] in
/-- The same face contributes four times, with an orientation-dependent weight. -/
theorem self_exchange [Fact (1 < L)] (p : PlaquetteIndex L D) (s t : Bool) :
    sharedCorrection (p, s) (p, t) = if s = t then 1 / 36 else 3 / 68 := by
  rw [sharedCorrection_eq_sum, inter_self]
  have hc : (faceLinks p).card = 4 := card_links_hypercubicSquares p
  by_cases h : s = t
  · subst t
    norm_num [card_links_hypercubicSquares]
  have ht : t = !s := by cases s <;> cases t <;> simp_all
  rw [ite_eq_right h, ht]
  have hs (e) (he : e ∈ faceLinks p) : squareDirection (p, s) e ≠ squareDirection (p, !s) e := by
    have hf : squareDirection (p, !s) e = !squareDirection (p, s) e :=
      squareDirection_flipLoop (i := (p, s)) he
    rw [hf]
    cases squareDirection (p, s) e <;> decide
  rw [Finset.sum_congr rfl fun e he ↦ ite_eq_right (hs e he), sum_const, hc]
  norm_num

/-- Final local correction, applied to the two amplitudes of one face.
The constants `1/36, 3/68` undo the self term of the link sums. -/
def finish (a : ℝ) (z : ℂ) (x : Bool → ℂ) (R : Record) (s : Bool) : ℂ :=
  let w := if s then star z else z
  let d := (23 / 80 * ‖z‖ ^ 2 - 11 / 612 * (R.1 - 4 * ‖z‖ ^ 2) : ℝ)
  ((d : ℂ) + 1 / 36 * (‖z‖ : ℂ) ^ 2) / a * x s +
    (star w + (3 / 80 + 3 / 68) * w ^ 2 / a) * x (!s) -
    w / a * R.2 s

/-- Matrix-free product, sharing a single array of link records among all rows. -/
def applyKernel (a : ℝ) : PlaquetteIndex L D × Bool → ℂ :=
  let B := scatter β v
  fun i ↦ finish a (β i.1) (fun s ↦ v (i.1, s)) (gather B i.1) i.2

private theorem local_term [Fact (1 < L)] (a : ℝ) (p : PlaquetteIndex L D) (s : Bool) :
    let w := loopCoefficient β (p, s)
    ((diagonalThree β p : ℂ) + 1 / 36 * (‖β p‖ : ℂ) ^ 2) / a * v (p, s) +
      (star w + (3 / 80 + 3 / 68) * w ^ 2 / a) * v (p, !s) =
    (∑ t, glueballMatrixThree a β (p, s) (p, t) * v (p, t)) +
      w / a * ∑ t, (sharedCorrection (p, s) (p, t) : ℂ) *
        star (loopCoefficient β (p, t)) * v (p, t) := by
  have hsum (f : Bool → ℂ) : ∑ t, f t = f s + f (!s) := by
    cases s <;> simp [add_comm]
  have hn : s ≠ !s := by cases s <;> decide
  dsimp only
  rw [hsum, hsum]
  have hf : loopCoefficient β (p, !s) = star (loopCoefficient β (p, s)) :=
    loopCoefficient_flipLoop β (p, s)
  simp only [glueballMatrixThree, Matrix.of_apply, glueballFormThree, Prod.mk.injEq,
    true_and, ite_true, ite_eq_right hn, self_exchange, hf, star_star]
  push_cast
  have hw : loopCoefficient β (p, s) * star (loopCoefficient β (p, s)) = (‖β p‖ : ℂ) ^ 2 := by
    rw [mul_comm, loopCoefficient_norm]
    push_cast
    rfl
  linear_combination -(1 / 36 / (a : ℂ) * v (p, s)) * hw

private theorem sum_off_face {I : Type*} [Fintype I] (i : I) (w : ℂ) (f g : I → ℂ)
    (h : ∀ j, j ≠ i → f j = -(w * g j)) :
    f i + w * g i - w * ∑ j, g j = ∑ j, f j := by
  classical
  rw [← add_sum_erase _ g (mem_univ i), ← add_sum_erase _ f (mem_univ i), mul_add,
    mul_sum, Finset.sum_congr (s₁ := univ.erase i) (f := f) rfl fun j hj ↦
      h j (mem_erase.mp hj).1, sum_neg_distrib]
  ring

/-- **Two passes over the incidence list suffice for the full product.**
The `4F` updates and `4F` reads from `incidence_count` replace a sum over
all pairs of faces. Each output orientation uses only a fixed scalar
expression once these shared records are available. -/
theorem applyKernel_eq_mulVec [Fact (1 < L)] (a : ℝ) :
    applyKernel β v a = glueballMatrixThree a β *ᵥ v := by
  funext ⟨p, s⟩
  simp only [applyKernel, finish, Matrix.mulVec, dotProduct, Fintype.sum_prod_type (α₂ := Bool)]
  rw [show (if s then star (β p) else β p) = loopCoefficient β (p, s) from rfl]
  rw [gather_weight_eq β v p, add_sub_cancel_left, ← diagonalThree.eq_def β p,
    gather_amplitude, local_term]
  refine sum_off_face p (loopCoefficient β (p, s) / (a : ℂ))
    (fun q ↦ ∑ t, glueballMatrixThree a β (p, s) (q, t) * v (q, t))
    (fun q ↦ ∑ t, (sharedCorrection (p, s) (q, t) : ℂ) *
      star (loopCoefficient β (q, t)) * v (q, t)) fun q hq ↦ ?_
  rw [mul_sum, ← sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [glueballMatrixThree, Matrix.of_apply, glueballFormThree, Prod.mk.injEq,
    Ne.symm hq, false_and, ite_false]
  push_cast
  ring

end MagneticThree

end LGT.YangMills

end
