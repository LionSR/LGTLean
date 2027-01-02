/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.DoubleDisc
import LGTLean.Models.DualWeights.UnitaryBalance

/-!
# Negative weights in the expansions of `SU(N)` and `U(N)` gauge theory

Setting: `SU(N)` lattice gauge theory on the torus `(ℤ/L)^d`, with `U_p` the product of the link
variables around the plaquette `p`. In the expansion of the Wilson weight in powers of `tr U_p`
and `tr U_p†`, the occupation numbers `n_p`, `n̄_p` have the weight
`W(n, n̄) = ∫ ∏_p (tr U_p)^{n_p} (tr U_p†)^{n̄_p} dU` (`weight`), with the normalized Haar measure
on the links, as in arXiv:1811.02817, equation `Yang_exp`; for the gauge group `U(N)` the weight
is `unitaryWeight`. For `U(N)` the weight vanishes unless every link occurs as often forwards as
backwards in the traces; such occupations are called balanced (`Balanced`).

For `d ≥ 4`, `L ≥ 3` and every `N ≥ 2` the file gives two balanced occupations with negative
weight, of the plaquettes in the box `{0, 1, 2}⁴` constructed in
`LGTLean/Models/DualWeights/DoubleDisc.lean`:

* `30` plaquettes counted with multiplicity, two of them occupied twice, with the weight
  `-4 N^{-25} / (N (N² - 1))`;
* `38` different plaquettes, with the weight `-4 N^{-33} / (N (N² - 1))`.

Since they are balanced, the weights for `SU(N)` and `U(N)` are equal. So a sum over
representation labels at the links does not make the terms of the expansion nonnegative.

## Main definitions

* `LGT.DualWeights.DoubleDisc.occupation`

## Main results

* `LGT.DualWeights.DoubleDisc.weight_faces`, `LGT.DualWeights.DoubleDisc.weight_binary`,
  `LGT.DualWeights.DoubleDisc.exists_negative`
-/

open Finset MeasureTheory Matrix
open scoped ComplexOrder

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ} [NeZero L]

namespace DoubleDisc

/-- The oriented plaquette of the torus `(ℤ/L)^d`, `d ≥ 4`, that corresponds to a plaquette of the
box `{0, 1, 2}⁴`. -/
def embed (hd : 4 ≤ d) (L : ℕ) (f : Face) : Oriented d L :=
  (plaquette hd L (f.1, f.2.1), f.2.2)

/-- The occupation of the torus given by a list of plaquettes of the box: the number of times that
a plaquette occurs in the list. -/
def occupation (hd : 4 ≤ d) (L : ℕ) (s : List Face) : Occupations d L :=
  fun q ↦ (s.map (embed hd L)).count q

/-- All four corners of the plaquettes in the list lie in the box `{0, 1, 2}⁴`. -/
def InBox (s : List Face) : Prop :=
  ∀ f ∈ s, digit f.1 f.2.1.val.1 < 2 ∧ digit f.1 f.2.1.val.2 < 2

theorem in_box : InBox faces := by unfold InBox; decide +kernel
theorem binary_in_box : InBox binary := by unfold InBox; decide +kernel

/-- The links traversed forwards (`b = true`) or backwards (`b = false`) by the boundaries of the
plaquettes in the list, with repetitions. -/
def pathLinks (s : List Face) (b : Bool) : List Edge :=
  s.flatMap fun f ↦ ((boundary f).filter fun e ↦ e.2 == b).map Prod.fst

private theorem balanced_of_paths (hd : 4 ≤ d) {s : List Face} (hs : InBox s)
    (hb : (pathLinks s true).Perm (pathLinks s false)) :
    Balanced (occupation hd L s) := by
  intro z
  let X (e : Link d L) : Matrix (Fin 1) (Fin 1) ℂ := fun _ _ ↦ (z e : ℂ)
  let D (e : Edge) : ℂ := z (link hd L e)
  let F (q : Oriented d L) := faceTrace q X X
  have h : charge z (occupation hd L s) = ((s.map (embed hd L)).map F).prod := by
    rw [charge_prod, Finset.prod_list_map_count,
      show (instBEqOfDecidableEq : BEq (Oriented d L)) = instBEqProd from
        lawful_beq_subsingleton _ _]
    refine (Finset.prod_subset (f := fun q ↦ F q ^ occupation hd L s q) (subset_univ _) ?_).symm
    intro q _ hq
    rw [occupation, List.count_eq_zero_of_not_mem (by simpa using hq), pow_zero]
  have he : charge z (occupation hd L s) =
      ((pathLinks s true).map D).prod * ((pathLinks s false).map fun e ↦ star (D e)).prod := by
    rw [h, List.map_map]
    simp only [pathLinks, List.map_flatMap]
    simp only [List.flatMap_def, List.prod_flatten, List.map_map]
    rw [← List.prod_map_mul]
    congr 1
    refine List.map_congr_left fun f hf ↦ ?_
    obtain ⟨hi, hj⟩ := hs f hf
    obtain ⟨v, ⟨⟨i, j⟩, hij⟩, b⟩ := f
    cases b <;>
      simp only [F, Function.comp_apply, embed, faceTrace, ite_true, Bool.false_eq_true, ite_false,
        Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
      simp [boundary, side, D, X, link, plaquette, site_shift hd v i hi,
        site_shift hd v j hj, mul_assoc]
  rw [he, (hb.symm.map fun e ↦ star (D e)).prod_eq, ← List.prod_map_mul]
  refine List.prod_eq_one fun x hx ↦ ?_
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
  change (z (link hd L e) : ℂ) * (starRingEnd ℂ) (z (link hd L e)) = 1
  rw [Complex.mul_conj, Circle.normSq_coe]; simp

/-- The occupation of the 30 plaquettes is balanced. -/
theorem balanced (hd : 4 ≤ d) (L : ℕ) [NeZero L] : Balanced (occupation hd L faces) :=
  balanced_of_paths hd in_box (by decide +kernel)

/-- The occupation of the 38 plaquettes is balanced. -/
theorem binary_balanced (hd : 4 ≤ d) (L : ℕ) [NeZero L] : Balanced (occupation hd L binary) :=
  balanced_of_paths hd binary_in_box (by decide +kernel)

private theorem weight_eq (N : ℕ) (hd : 4 ≤ d) {s : List Face} (hs : InBox s) :
    weight N (fun p ↦ occupation hd L s (p, true)) (fun p ↦ occupation hd L s (p, false)) =
      moment N (link hd L) (s.map boundary) := by
  simp only [moment, List.map_map]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U ↦ (prod_loop_boundary hd U s hs).symm)

/-- **A negative weight of order 30**: the occupation by the 30 plaquettes `faces` has the weight
`-4 N^{-25} / (N (N² - 1))`, for `N ≥ 2`, `d ≥ 4` and `L ≥ 3`. -/
theorem weight_faces (hN : 2 ≤ N) (hd : 4 ≤ d) (hL : 3 ≤ L) :
    weight N (fun p ↦ occupation hd L faces (p, true)) (fun p ↦ occupation hd L faces (p, false)) =
      (N : ℂ)⁻¹ ^ 25 * -(4 / ((N : ℂ) * (N ^ 2 - 1))) :=
  (weight_eq N hd in_box).trans (moment_faces hN (link_injective hd hL))

/-- The occupation by the 38 plaquettes `binary` has the weight `-4 N^{-33} / (N (N² - 1))`, for
`N ≥ 2`, `d ≥ 4` and `L ≥ 3`. -/
theorem weight_binary (hN : 2 ≤ N) (hd : 4 ≤ d) (hL : 3 ≤ L) :
    weight N (fun p ↦ occupation hd L binary (p, true))
      (fun p ↦ occupation hd L binary (p, false)) =
        (N : ℂ)⁻¹ ^ 33 * -(4 / ((N : ℂ) * (N ^ 2 - 1))) :=
  (weight_eq N hd binary_in_box).trans (moment_binary hN (link_injective hd hL))

private theorem nodup : (binary.map fun f ↦ (f.1, f.2.1)).Nodup := by decide +kernel

omit [NeZero L] in
/-- In the occupation by `binary` every plaquette occurs at most once, in either orientation. -/
theorem total_le (hd : 4 ≤ d) (hL : 3 ≤ L) (p : Plaquette d L) :
    occupation hd L binary (p, true) + occupation hd L binary (p, false) ≤ 1 := by
  have hn : ((binary.map (embed hd L)).map Prod.fst).Nodup := by
    simpa only [List.map_map, Function.comp_def, embed] using
      nodup.map (plaquette_injective hd hL)
  exact total_count_le hn p

/-- **A negative weight with occupation numbers zero and one.** For `N ≥ 2`, `d ≥ 4` and `L ≥ 3`
there are `n`, `n̄` with `n_p + n̄_p ≤ 1` for all plaquettes `p`, for which the weights of `SU(N)`
and `U(N)` are equal and negative, with the value `-4 N^{-33} / (N (N² - 1))`. -/
theorem exists_negative (hN : 2 ≤ N) (hd : 4 ≤ d) (hL : 3 ≤ L) :
    ∃ n nbar : Plaquette d L → ℕ, (∀ p, n p + nbar p ≤ 1) ∧
      unitaryWeight N n nbar = weight N n nbar ∧
      weight N n nbar = (N : ℂ)⁻¹ ^ 33 * -(4 / ((N : ℂ) * (N ^ 2 - 1))) ∧
      weight N n nbar < 0 := by
  refine ⟨_, _, total_le hd hL, ?_, weight_binary hN hd hL, ?_⟩
  · rw [unitaryWeight_eq hN, neutral, ite_eq_left (binary_balanced hd L), one_mul]
  rw [weight_binary hN hd hL]
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) ^ 2 - 1 := by nlinarith
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_zero, Complex.real_lt_real]
  exact mul_neg_of_pos_of_neg (by positivity) (neg_lt_zero.mpr (by positivity))

end DoubleDisc
end LGT.DualWeights
