/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.Winding.Momentum

/-!
# An individual winding mode with small average response

The three quantitative inputs are the translation character in one twisted direction, a positive
second moment and a bound on the mean squared change over all single
spin flips. Their derivation by the random-cluster argument is separate.
-/

open Matrix Finset

noncomputable section

namespace LGT.Z2

open GroupElement Ising Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L M : ℕ} [NeZero L] {a b d e : ℝ} {s : ℤˣ × ℤˣ}
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂

/-- A mode with a small averaged change gives M orthogonal physical excitations, with
energy at most 2b M² e / d above the minimum of the same sector.
For fixed d and b, e = O(L⁻³) gives a window of width O(M²/L³).
The field a does not enter the coefficient because the bound on squared differences already uses
the ground state of the signed model. -/
theorem hasSectorTower_of_soft_mode (hb : 0 < b) (hd : 0 < d) (he : 0 ≤ e)
    (μ : Fin 2) (hs : (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1)
    {i : 𝒮} (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i)
    {z : ℂ} (hz : ‖z‖ = 1) (hzL : z ^ L = -1) (hM : (M : ℝ) * ‖z - 1‖ < 2)
    {f : 𝒮 → ℂ} (hf : ∀ x, f (signedTranslation L μ x) = z * f x)
    (hm : d ≤ ‖trial (twistedEigenstate (torusSign ![s.2, s.1]) a b i) f‖ ^ 2)
    (hvar : ∑ p, ∑ x, ‖twistedEigenstate (torusSign ![s.2, s.1]) a b i x‖ ^ 2 *
      ‖f (flipSpin p x) - f x‖ ^ 2 ≤ e) :
    HasSectorTower L a b s M (2 * b * (M : ℝ) ^ 2 * e / d) := by
  let T := signedTranslation L μ
  let H := -((twistedMatrix (l := L) (torusSign ![s.2, s.1]) a b).map ((↑) : ℝ → ℂ))
  have hH (x y : 𝒮) : H (T x) (T y) = H x y := by
    simp only [H, T, Matrix.neg_apply, Matrix.map_apply, twistedMatrix_signedTranslation μ hs]
  have A := isFlipHamiltonian_twistedMatrix hb hi
  obtain ⟨v, l, ho, _, hv⟩ := A.exists_angular_tower (half_pos hb).le hd he (NeZero.pos L)
    (twistedEigenstate_signedTranslation μ hs hb hi) (signedTranslation_period μ)
    (matrix_translation_sector hH) flipSpin_flipSpin hz hzL hM hf hm hvar
  refine hasSectorTower_of_even hb hi (v := v) (e := l) le_rfl ho fun j ↦ ?_
  obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hv j
  refine ⟨h₁, h₂, h₃.trans (add_le_add_right ?_ _), h₄⟩
  have hj : (j.val : ℝ) + 1 ≤ M := by exact_mod_cast j.isLt
  rw [show 4 * (b / 2) = 2 * b by ring]
  gcongr

/-- A mode for both translations gives an arithmetic progression in
physical momentum, with a quadratic energy bound along that progression. -/
theorem isSectorProgression_of_joint_mode (hb : 0 < b) (hd : 0 < d) (he : 0 ≤ e)
    (μ : Fin 2) (hs : (![s.2, s.1] : Fin 2 → ℤˣ) μ = -1)
    {i : 𝒮} (hi : ∀ j, sectorEigenvalue (L := L) a b ![s.2, s.1] j ≤
      sectorEigenvalue a b ![s.2, s.1] i)
    {z : ℂ} (hz : ‖z‖ = 1) (hzL : z ^ L = -1) (hM : (M : ℝ) * ‖z - 1‖ < 2)
    {f : 𝒮 → ℂ} (hf : ∀ x, f (signedTranslation L μ x) = z * f x)
    {w : ℂ} (hw : ‖w‖ = 1)
    (hg : ∀ x, f (spinTranslation L ![s.2, s.1] (μ + 1) x) = w * f x)
    (hm : d ≤ ‖trial (twistedEigenstate (torusSign ![s.2, s.1]) a b i) f‖ ^ 2)
    (hvar : ∑ p, ∑ x, ‖twistedEigenstate (torusSign ![s.2, s.1]) a b i x‖ ^ 2 *
      ‖f (flipSpin p x) - f x‖ ^ 2 ≤ e) :
    IsSectorProgression L a b s μ z w M (2 * b * e / d) := by
  let T := signedTranslation L μ
  let S := spinTranslation L ![s.2, s.1] (μ + 1)
  let H := -((twistedMatrix (l := L) (torusSign ![s.2, s.1]) a b).map ((↑) : ℝ → ℂ))
  obtain ⟨_, rfl, hS, hMS, _⟩ := exists_transverse_shift μ hb hi
  have hH (x y : 𝒮) : H (T x) (T y) = H x y := by
    simp only [H, T, Matrix.neg_apply, Matrix.map_apply, twistedMatrix_signedTranslation μ hs]
  have hH' (x y : 𝒮) : H (S x) (S y) = H x y := by
    simp only [H, S, Matrix.neg_apply, Matrix.map_apply, hMS]
  have A := isFlipHamiltonian_twistedMatrix hb hi
  obtain ⟨v, l, ho, hinj, hv⟩ := A.exists_angular_pair (half_pos hb).le hd he (NeZero.pos L)
    (twistedEigenstate_signedTranslation μ hs hb hi) (signedTranslation_period μ)
    (matrix_translation_sector hH) hS (matrix_translation_sector hH')
    flipSpin_flipSpin hz hzL hM hf hw hg hm hvar
  refine ⟨hs, hz, hw, hzL, hM, hinj, fun j ↦ (hv j).2.2.2.2.1,
    realizesMomenta_of_even hb hi (e := l) ho ?_ ?_ (fun j ↦ (hv j).2.2.2.2.2.2)⟩
  · intro j
    obtain ⟨h₁, h₂, h₃, h₄, _⟩ := hv j
    refine ⟨h₁, h₂, h₃.trans_eq ?_, h₄⟩
    unfold sectorEigenvalue
    ring
  intro j
  rw [spinTranslation, ite_eq_left hs]
  exact (hv j).2.2.2.2.2.1

end LGT.Z2
