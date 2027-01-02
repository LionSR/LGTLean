/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.GlueballMatrixThree

/-!
# Application of the `SU(3)` glueball matrix in linear time

For `SU(3)` on the torus `(ℤ/L)^D` with the Hamiltonian `a ∑_e E_e² + ∑_p (β_p tr U_p + h.c.)` the
one-glueball states have, through the second order in `β`, the matrix `glueballMatrixThree a β` on
the oriented plaquettes (`GlueballMatrixThree.lean`). The coefficients `β_p` may be different for
all plaquettes. Two plaquettes `p ≠ q` have a nonzero matrix element only if they have a common
link, hence a row has at most `2 (8 D - 11)` nonzero elements, for `L ≥ 3`.

The product with a vector `v` is computed in two passes over the incidences of links and plaquettes.

* *Scatter.* Every plaquette `q` adds to each of its four links a record of one real number,
  `|β_q|²`, and two complex numbers, one for each direction on the link, built from `β_q` and the
  two amplitudes `v (q, ·)`.
* *Gather.* Every plaquette sums the records of its four links, and a `2 × 2` correction (`finish`)
  removes the contribution of the plaquette to itself and adds the local terms.

If `F` is the number of plaquettes, each pass visits `4 F` incidences (`incidence_count`), instead
of the sum over all pairs of plaquettes.

## Main definitions

* `LGT.YangMills.MagneticThree.scatter`, `LGT.YangMills.MagneticThree.gather`,
  `LGT.YangMills.MagneticThree.finish`: the two passes and the correction.
* `LGT.YangMills.MagneticThree.applyKernel`: their composition.

## Main results

* `LGT.YangMills.glueballMatrixThree_row`: the number of nonzero elements of a row.
* `LGT.YangMills.MagneticThree.applyKernel_eq_mulVec`: the composition is the matrix product.
-/

open Finset Matrix

noncomputable section

namespace LGT.YangMills

variable {L D : ℕ} [NeZero L]

/-- For `L ≥ 3` a row of the matrix has at most `2 (8 D - 11)` nonzero elements, independently of
`L`. -/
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

/-- The data stored at a link: a real number and a complex number for each of the two directions. -/
abbrev Record := ℝ × (Bool → ℂ)

variable (β : PlaquetteIndex L D → ℂ) (v : PlaquetteIndex L D × Bool → ℂ)

/-- The contribution of the plaquette `q` to the record of its link `e`: the number `|β_q|²` and,
for the direction `u`, the sum over the orientations `t` of `β̄_{(q,t)} v_{(q,t)}` with the weight
`1/144` if `(q, t)` traverses `e` in the direction `u`, and `3/272` otherwise. -/
def contribution (q : PlaquetteIndex L D) (e : TorusEdge L D) : Record :=
  (‖β q‖ ^ 2, fun u ↦ ∑ t, (if u = squareDirection (q, t) e then 1 / 144 else 3 / 272 : ℂ) *
    star (loopCoefficient β (q, t)) * v (q, t))

/-- The first pass: the record of a link is the sum of the contributions of the plaquettes
containing it, written as a sum of updates of one link each. -/
def scatter : TorusEdge L D → Record :=
  ∑ q, ∑ e ∈ faceLinks q, Pi.single e (contribution β v q e)

/-- The second pass: the sum of the records of the four links of the plaquette `p`, in which the
amplitude of the orientation `s` is read in the direction in which `(p, s)` traverses the link. -/
def gather (B : TorusEdge L D → Record) (p : PlaquetteIndex L D) : Record :=
  ∑ e ∈ faceLinks p, ((B e).1, fun s ↦ (B e).2 (squareDirection (p, s) e))

/-- The number of pairs of a plaquette and one of its links, and hence of the updates in each pass,
is four times the number of plaquettes. -/
theorem incidence_count [Fact (1 < L)] :
    (univ.sigma (fun q : PlaquetteIndex L D ↦ faceLinks q)).card =
      4 * Fintype.card (PlaquetteIndex L D) := by
  rw [Finset.card_sigma]
  simp only [faceLinks, card_links_hypercubicSquares, sum_const, card_univ, smul_eq_mul]
  rw [mul_comm]

theorem scatter_apply (e : TorusEdge L D) :
    scatter β v e = ∑ q, if e ∈ faceLinks q then contribution β v q e else 0 := by
  simp only [scatter, Finset.sum_apply, Pi.single_apply, sum_ite_eq]

/-- The real part of the gathered record of `p` is `∑_q |p ∩ q| |β_q|²`, where `|p ∩ q|` is the
number of common links. -/
theorem gather_weight (p : PlaquetteIndex L D) :
    (gather (scatter β v) p).1 =
      ∑ q, ((faceLinks p ∩ faceLinks q).card : ℝ) * ‖β q‖ ^ 2 := by
  simp only [gather, scatter_apply, Prod.fst_sum, apply_ite Prod.fst]
  rw [sum_comm]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp only [contribution, Prod.fst_zero]
  rw [sum_ite_mem, sum_const, nsmul_eq_mul]

/-- The gathered amplitude at the orientation `s` of `p` is the sum over the oriented plaquettes `j`
of `sharedCorrection (p, s) j · β̄_j v_j`. -/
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

/-- The term `q = p` separated from the gathered weight: `4 |β_p|²` plus the sum over the other
plaquettes. -/
theorem gather_weight_eq [Fact (1 < L)] (p : PlaquetteIndex L D) :
    (gather (scatter β v) p).1 = 4 * ‖β p‖ ^ 2 +
      ∑ q ∈ univ.erase p, ((faceLinks p ∩ faceLinks q).card : ℝ) * ‖β q‖ ^ 2 := by
  rw [gather_weight, ← add_sum_erase _ _ (mem_univ p), inter_self]
  simp only [faceLinks, card_links_hypercubicSquares, Nat.cast_ofNat]

omit [NeZero L] in
/-- For the same plaquette the sum of the exchange coefficients over its four links is `1/36` for
equal and `3/68` for opposite orientations. -/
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
      squareDirection_flipDir (i := (p, s)) he
    rw [hf]
    cases squareDirection (p, s) e <;> decide
  rw [Finset.sum_congr rfl fun e he ↦ ite_eq_right (hs e he), sum_const, hc]
  norm_num

/-- The local correction: from the coefficient `z = β_p`, the two amplitudes `x` of `p` and the
gathered record `R` it computes the component `s` of the product. The constants `1/36` and `3/68`
remove the contribution of `p` to its own links. -/
def finish (a : ℝ) (z : ℂ) (x : Bool → ℂ) (R : Record) (s : Bool) : ℂ :=
  let w := if s then star z else z
  let d := (23 / 80 * ‖z‖ ^ 2 - 11 / 612 * (R.1 - 4 * ‖z‖ ^ 2) : ℝ)
  ((d : ℂ) + 1 / 36 * (‖z‖ : ℂ) ^ 2) / a * x s +
    (star w + (3 / 80 + 3 / 68) * w ^ 2 / a) * x (!s) -
    w / a * R.2 s

/-- The product of the glueball matrix with the vector `v`, computed from one array of link
records. -/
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
    loopCoefficient_flipDir β (p, s)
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

/-- **The two passes compute the matrix product**:
`applyKernel β v a = glueballMatrixThree a β *ᵥ v` for `L ≥ 2`. -/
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
