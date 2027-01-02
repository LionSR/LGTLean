/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.Winding.Momentum

/-!
# Excited levels from one function with a given momentum

Consider the `ℤ₂` gauge theory `a Σ_e (1 - X_e) - b Σ_p W_p` on the `L × L` torus in a sector of
the values `s` of the two 't Hooft loops with `s_μ = -1` for a direction `μ`, and the ground state
`ψ` of the dual Ising model with the signs `s`. The translation `T` of the spins in the direction
`μ`, with signs for the spins that cross the line of negative couplings, satisfies `T^L = `
reversal of all spins. Let `f` be a function of the spins with `f ∘ T = z f`, `z^L = -1`, and let

* `⟨|f|²⟩ ≥ d > 0`, in the probabilities `|ψ(x)|²`;
* `Σ_p ⟨|f(x^p) - f(x)|²⟩ ≤ e`, where `x^p` is `x` with the spin at `p` flipped.

Then for `M |z - 1| < 2` the sector contains `M` orthonormal excited states, with the eigenvalues
`z², z⁴, …, z^{2M}` of the translation, and the `k`-th energy exceeds the lowest one by at most
`2 b k² e / d`. If `d` is fixed and `e` is of order `L⁻³`, this is of order `k² / L³`. The two
bounds are hypotheses.

*Proof.* The trial states are powers of the phase `f / |f|`, multiplied by `|f| ψ`. Only the
transverse field contributes to the difference of the energies, and a phase changes under a flip
by at most a multiple of the change of `f`. The coupling `a` does not occur in the bound, since
`ψ` is the exact ground state.

## Main results

* `LGT.Z2.hasSectorTower_of_soft_mode`: the number of levels.
* `LGT.Z2.isSectorProgression_of_joint_mode`: the levels with their momenta in both directions.
-/

open Matrix Finset

noncomputable section

namespace LGT.Z2

open GroupElement Ising Winding

local notation "ℤ₂" => Multiplicative (ZMod 2)
variable {L M : ℕ} [NeZero L] {a b d e : ℝ} {s : ℤˣ × ℤˣ}
local notation "𝒮" => (Fin 2 → ZMod L) → ℤ₂

/-- Let `f` be a function of the spins with the eigenvalue `z`, `z^L = -1`, of the translation in
a direction `μ` with `s_μ = -1`, with a second moment of at least `d > 0` and a sum over all sites
of the mean squared changes under a flip of at most `e`. If `M |z - 1| < 2`, the sector `s` has at
least `M` levels above its lowest energy by at most `2 b M² e / d`. -/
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

/-- If `f` is in addition an eigenfunction of the translation in the other direction, with the
eigenvalue `w`, the excited states have the eigenvalues `z^{2k}` and `w^{2k}` of the two
translations of the links, `1 ≤ k ≤ M`, and the energy of the `k`-th one exceeds the lowest one by
at most `2 b k² e / d`. -/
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
