/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.SecondOrderResonance

/-!
# A resonance of second order gives a transition with a probability independent of `V`

Let `H_V = H₀ + E + V N` be as in `LGTLean/Net/Leakage/SecondOrderResonance.lean`. If `ψ` and `φ`
are orthogonal eigenvectors of `H₀` with one eigenvalue `e`, and of `N` with one eigenvalue, and if
the matrix element `⟨φ, E 𝒮(E) ψ⟩` of second order is not zero, then there are constants
`s, a > 0` such that `|⟨φ, e^{-it H_V} (ψ + z)⟩| ≥ a` for all large `V` and all times between
`s V / 2` and `s V`. Here `z = (H₀ - e) y` is an arbitrary vector in the range of `H₀ - e`, so that
the initial state does not have to be an eigenvector of `H₀`.

This file mentions no gauge theory and belongs in QICLean, together with
`LGTLean/Net/Leakage/SecondOrderResonance.lean`.

## Main results

* `ManyBody.exists_le_norm_resonant_transition`.
-/

open LGT LGT.PeriodicAverage Matrix NormedSpace ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A resonant transition.** The amplitude from `ψ + (H₀ - e) y` to `φ` is at least a constant
`a > 0` at all times between `s V / 2` and `s V`, for all large `V`. -/
theorem exists_le_norm_resonant_transition {n : ι → ℝ} {H₀ E : Matrix ι ι ℂ}
    (hH₀ : H₀.IsHermitian) (hN : Commute (diagonalReal n) H₀) (hE : E.IsHermitian)
    (hE0 : levelPart n E = 0) {ψ φ : ι → ℂ} {e ν : ℝ} (hψ : H₀ *ᵥ ψ = (e : ℂ) • ψ)
    (hφ : H₀ *ᵥ φ = (e : ℂ) • φ) (hψN : diagonalReal n *ᵥ ψ = (ν : ℂ) • ψ)
    (hφN : diagonalReal n *ᵥ φ = (ν : ℂ) • φ) (horth : star φ ⬝ᵥ ψ = 0)
    (hA : star φ ⬝ᵥ (E * levelPrimitive n E) *ᵥ ψ ≠ 0) (y : ι → ℂ) :
    ∃ s a V₀ : ℝ, 0 < s ∧ 0 < a ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V → ∀ t ∈ Set.Icc (s * V / 2) (s * V),
      a ≤ ‖star φ ⬝ᵥ exp ((-t) • (Complex.I • (H₀ + E + V • diagonalReal n))) *ᵥ
        (ψ + (H₀ *ᵥ y - (e : ℂ) • y))‖ := by
  obtain ⟨C₁, hC₁, hb⟩ := exists_le_norm_transition hH₀ hN hE hE0 hψ hφ hψN hφN horth
  obtain ⟨C₂, hC₂, hb'⟩ := exists_norm_transition_le hH₀ hN hE hE0 hφ y
  set A := ‖star φ ⬝ᵥ (E * levelPrimitive n E) *ᵥ ψ‖
  have hA0 : 0 < A := norm_pos_iff.mpr hA
  generalize ‖toLp 2 ((E * levelPrimitive n E) *ᵥ φ)‖ *
    ‖toLp 2 ((E * levelPrimitive n E) *ᵥ ψ)‖ = B at hb
  set C := C₁ + C₂ with hCdef
  have hC : 0 ≤ C := add_nonneg hC₁ hC₂
  let s : ℝ := A / (4 * (|B| + 1))
  have hs : 0 < s := by positivity
  have hsK : s * |B| ≤ A / 4 := by
    simp only [s]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg B]
  refine ⟨s, s * A / 8, 1 + 8 * C * (1 + s) / (s * A), hs, by positivity,
    le_add_of_nonneg_right (by positivity), fun V hV t ht ↦ ?_⟩
  have hV1 : 1 ≤ V := le_trans (le_add_of_nonneg_right (by positivity)) hV
  have hV0 : 0 < V := one_pos.trans_le hV1
  have h1 := hb V hV1 t
  have h1' := hb' V hV1 t
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  rw [abs_of_nonneg ht0] at h1 h1'
  rw [mulVec_add, dotProduct_add]
  set p := star φ ⬝ᵥ exp ((-t) • (Complex.I • (H₀ + E + V • diagonalReal n))) *ᵥ ψ
  set q := star φ ⬝ᵥ exp ((-t) • (Complex.I • (H₀ + E + V • diagonalReal n))) *ᵥ
    (H₀ *ᵥ y - (e : ℂ) • y)
  have h0 : ‖p‖ - ‖q‖ ≤ ‖p + q‖ := by
    have h := norm_sub_le (p + q) q
    rw [add_sub_cancel_right] at h
    linarith
  set x := t / V with hx
  have x1 : s / 2 ≤ x := by
    rw [hx, le_div_iff₀ hV0]
    linarith [ht.1]
  have x2 : x ≤ s := by
    rw [hx, div_le_iff₀ hV0]
    exact ht.2
  have x0 : 0 ≤ x := le_trans (by positivity) x1
  have h2 : x ^ 2 * B ≤ x * (A / 4) := by
    have h3 : x * B ≤ A / 4 := (mul_le_mul_of_nonneg_left (le_abs_self B) x0).trans
      ((mul_le_mul_of_nonneg_right x2 (abs_nonneg B)).trans hsK)
    calc x ^ 2 * B = x * (x * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 x0
  have h3 : C * (1 / V + t / V ^ 2) ≤ s * A / 8 := by
    have h4 : 8 * C * (1 + s) / (s * A) ≤ V := by linarith
    rw [div_le_iff₀ (by positivity)] at h4
    have h5 : 1 / V + t / V ^ 2 = (1 + x) / V := by
      rw [hx]
      field_simp
    rw [h5, ← mul_div_assoc, div_le_iff₀ hV0]
    nlinarith
  rw [hCdef, add_mul] at h3
  nlinarith

end ManyBody

end
