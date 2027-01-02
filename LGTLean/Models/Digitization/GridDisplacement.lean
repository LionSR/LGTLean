/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Digitization.TorusForms

/-!
# The mean square of the displacement of a function on a periodic grid

Setting: real functions `f` on the grid `(ℤ/N)^L`, for a finite set `L` of directions (the links
of a `ℤ_N` lattice gauge theory), and the mean over the grid (`gridMean`). For a shift `g` let
`D(f; g)` be the mean of `(f(x + g) - f(x))²`, and let `H(f) = ∑_l mean (N (f(x + e_l) - f(x)))²`
be the sum of the mean squares of the difference quotients.

If all components of `a` are `0`, `1` or `2`, then `D(f; a) ≤ c N⁻² H(f)` and
`D(f; a - (1, …, 1)) ≤ 4 c N⁻² H(f)`, with `c = 4 · 2^{|L|}`. The constant does not depend on `N`.

## Main definitions

* `LGT.Digitization.displacement`, `LGT.Digitization.hopEnergy`

## Main results

* `LGT.Digitization.displacement_le`, `LGT.Digitization.displacement_sub_one_le`
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Digitization

variable {L : Type*} [Fintype L] [DecidableEq L] {N : ℕ} [NeZero N]

/-- The mean `D(f; g)` of `(f(x + g) - f(x))²` over the grid. -/
def displacement (f : (L → ZMod N) → ℝ) (g : L → ZMod N) : ℝ :=
  gridMean fun x ↦ (f (x + g) - f x) ^ 2

theorem displacement_nonneg (f : (L → ZMod N) → ℝ) (g : L → ZMod N) : 0 ≤ displacement f g :=
  gridMean_nonneg fun _ ↦ sq_nonneg _

theorem displacement_zero (f : (L → ZMod N) → ℝ) : displacement f 0 = 0 := by
  simp [displacement, gridMean]

/-- `D(f; -g) = D(f; g)`. -/
theorem displacement_neg (f : (L → ZMod N) → ℝ) (g : L → ZMod N) :
    displacement f (-g) = displacement f g := by
  rw [displacement, ← gridMean_add_right _ g, displacement]
  congr 1; funext x
  rw [add_neg_cancel_right]; ring

/-- `D(f; g + h) ≤ 2 D(f; g) + 2 D(f; h)`. -/
theorem displacement_add_le (f : (L → ZMod N) → ℝ) (g h : L → ZMod N) :
    displacement f (g + h) ≤ 2 * displacement f g + 2 * displacement f h := by
  have h1 : displacement f h = gridMean fun x ↦ (f (x + g + h) - f (x + g)) ^ 2 :=
    (gridMean_add_right (fun x ↦ (f (x + h) - f x) ^ 2) g).symm
  rw [h1, displacement, displacement, ← gridMean_const_mul, ← gridMean_const_mul, ← gridMean_add]
  refine gridMean_mono fun x ↦ ?_
  rw [← add_assoc]
  nlinarith [sq_nonneg ((f (x + g + h) - f (x + g)) - (f (x + g) - f x))]

/-- `D(f; ∑_{l ∈ s} g_l) ≤ 2^{|s|} ∑_{l ∈ s} D(f; g_l)`. -/
theorem displacement_sum_le (f : (L → ZMod N) → ℝ) (s : Finset L) (g : L → L → ZMod N) :
    displacement f (∑ l ∈ s, g l) ≤ 2 ^ s.card * ∑ l ∈ s, displacement f (g l) := by
  induction s using Finset.induction_on with
  | empty => simp [displacement_zero]
  | insert l s hl ih =>
    rw [Finset.sum_insert hl, Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
    have h1 := displacement_add_le f (g l) (∑ l ∈ s, g l)
    have h2 : (1 : ℝ) ≤ 2 ^ s.card := one_le_pow₀ one_le_two
    have h3 := mul_le_mul_of_nonneg_right h2 (displacement_nonneg f (g l))
    rw [pow_succ]
    linarith

/-- The sum `H(f)` over the directions `l` of the mean squares of the difference quotients
`N (f(x + e_l) - f(x))`. -/
def hopEnergy (f : (L → ZMod N) → ℝ) : ℝ := ∑ l, gridMean fun x ↦ hop l f x ^ 2

/-- For the shift by one step in the direction `l`, `D(f; e_l)` is `N⁻²` times the mean square of
the difference quotient in this direction. -/
theorem displacement_single (f : (L → ZMod N) → ℝ) (l : L) :
    displacement f (Pi.single l 1) = ((N : ℝ) ^ 2)⁻¹ * gridMean fun x ↦ hop l f x ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := NeZero.ne _
  rw [displacement, ← gridMean_const_mul]
  congr 1; funext x
  rw [hop, mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hN), one_mul]

/-- `D(f; a e_l) ≤ 4 D(f; e_l)` for `a = 0, 1, 2`. -/
theorem displacement_single_le (f : (L → ZMod N) → ℝ) (l : L) (a : Fin 3) :
    displacement f (Pi.single l ((a : ℕ) : ZMod N)) ≤ 4 * displacement f (Pi.single l 1) := by
  have h0 := displacement_nonneg f (Pi.single l 1)
  fin_cases a
  · simp only [Nat.cast_zero, Pi.single_zero, displacement_zero]; linarith
  · simp only [Nat.cast_one]; linarith
  · have h2 : (Pi.single l (((2 : ℕ)) : ZMod N) : L → ZMod N) =
        Pi.single l 1 + Pi.single l 1 := by
      rw [← Pi.single_add]; congr 1; push_cast; norm_num
    change displacement f (Pi.single l ((2 : ℕ) : ZMod N)) ≤ _
    rw [h2]
    linarith [displacement_add_le f (Pi.single l 1) (Pi.single l 1)]

/-- The constant `c = 4 · 2^{|L|}` of the bounds on displacements. -/
def displacementConst (L : Type*) [Fintype L] : ℝ := 2 ^ Fintype.card L * 4

theorem displacementConst_pos : 0 < displacementConst L := by unfold displacementConst; positivity

/-- If all components of the shift `a` are `0`, `1` or `2`, then `D(f; a) ≤ c N⁻² H(f)` with
`c = 4 · 2^{|L|}`. -/
theorem displacement_le (f : (L → ZMod N) → ℝ) (a : L → Fin 3) :
    displacement f (fun l ↦ ((a l : ℕ) : ZMod N)) ≤
      displacementConst L * (((N : ℝ) ^ 2)⁻¹ * hopEnergy f) := by
  have h1 : (fun l ↦ ((a l : ℕ) : ZMod N)) = ∑ l, Pi.single l ((a l : ℕ) : ZMod N) :=
    (Finset.univ_sum_single _).symm
  rw [h1]
  refine (displacement_sum_le f _ _).trans ?_
  rw [Finset.card_univ, displacementConst, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hopEnergy, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ ↦ (displacement_single_le f l (a l)).trans_eq (by
    rw [displacement_single])

/-- If all components of `a` are `0`, `1` or `2`, then `D(f; a - (1, …, 1)) ≤ 4 c N⁻² H(f)` with
`c = 4 · 2^{|L|}`. The shifts `a - (1, …, 1)` are those by at most one step in every direction. -/
theorem displacement_sub_one_le (f : (L → ZMod N) → ℝ) (a : L → Fin 3) :
    displacement f ((fun l ↦ ((a l : ℕ) : ZMod N)) + -1) ≤
      4 * (displacementConst L * (((N : ℝ) ^ 2)⁻¹ * hopEnergy f)) := by
  have h1 := displacement_le f a
  have h2 := displacement_le f fun _ ↦ 1
  have h3 : (fun _ : L ↦ (((1 : Fin 3) : ℕ) : ZMod N)) = 1 := by funext l; simp
  rw [h3, ← displacement_neg] at h2
  linarith [displacement_add_le f (fun l ↦ ((a l : ℕ) : ZMod N)) (-1)]

end LGT.Digitization
