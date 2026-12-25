/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Digitization.TorusForms

/-!
# Displacements of functions on the grid

The mean square of `f(x + g) - f(x)` over the grid is bounded, for the shifts `g` by at most two
steps in every direction, by `N⁻²` times the mean squares of the difference quotients
(`LGT.Digitization.displacement_le`, `LGT.Digitization.displacement_sub_one_le`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Digitization

variable {L : Type*} [Fintype L] [DecidableEq L] {N : ℕ} [NeZero N]

/-- The mean square of the displacement by `g`. -/
def displacement (f : (L → ZMod N) → ℝ) (g : L → ZMod N) : ℝ :=
  gridMean fun x ↦ (f (x + g) - f x) ^ 2

theorem displacement_nonneg (f : (L → ZMod N) → ℝ) (g : L → ZMod N) : 0 ≤ displacement f g :=
  gridMean_nonneg fun _ ↦ sq_nonneg _

theorem displacement_zero (f : (L → ZMod N) → ℝ) : displacement f 0 = 0 := by
  simp [displacement, gridMean]

theorem displacement_neg (f : (L → ZMod N) → ℝ) (g : L → ZMod N) :
    displacement f (-g) = displacement f g := by
  rw [displacement, ← gridMean_add_right _ g, displacement]
  congr 1; funext x
  rw [add_neg_cancel_right]; ring

theorem displacement_add_le (f : (L → ZMod N) → ℝ) (g h : L → ZMod N) :
    displacement f (g + h) ≤ 2 * displacement f g + 2 * displacement f h := by
  have h1 : displacement f h = gridMean fun x ↦ (f (x + g + h) - f (x + g)) ^ 2 :=
    (gridMean_add_right (fun x ↦ (f (x + h) - f x) ^ 2) g).symm
  rw [h1, displacement, displacement, ← gridMean_const_mul, ← gridMean_const_mul, ← gridMean_add]
  refine gridMean_mono fun x ↦ ?_
  rw [← add_assoc]
  nlinarith [sq_nonneg ((f (x + g + h) - f (x + g)) - (f (x + g) - f x))]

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

/-- The mean squares of the difference quotients in all directions. -/
def hopEnergy (f : (L → ZMod N) → ℝ) : ℝ := ∑ l, gridMean fun x ↦ hop l f x ^ 2

theorem displacement_single (f : (L → ZMod N) → ℝ) (l : L) :
    displacement f (Pi.single l 1) = ((N : ℝ) ^ 2)⁻¹ * gridMean fun x ↦ hop l f x ^ 2 := by
  have hN : (N : ℝ) ≠ 0 := NeZero.ne _
  rw [displacement, ← gridMean_const_mul]
  congr 1; funext x
  rw [hop, mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hN), one_mul]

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

/-- The constant of the displacement bounds. -/
def displacementConst (L : Type*) [Fintype L] : ℝ := 2 ^ Fintype.card L * 4

theorem displacementConst_pos : 0 < displacementConst L := by unfold displacementConst; positivity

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

theorem displacement_sub_one_le (f : (L → ZMod N) → ℝ) (a : L → Fin 3) :
    displacement f ((fun l ↦ ((a l : ℕ) : ZMod N)) + -1) ≤
      4 * (displacementConst L * (((N : ℝ) ^ 2)⁻¹ * hopEnergy f)) := by
  have h1 := displacement_le f a
  have h2 := displacement_le f fun _ ↦ 1
  have h3 : (fun _ : L ↦ (((1 : Fin 3) : ℕ) : ZMod N)) = 1 := by funext l; simp
  rw [h3, ← displacement_neg] at h2
  linarith [displacement_add_le f (fun l ↦ ((a l : ℕ) : ZMod N)) (-1)]

end LGT.Digitization
