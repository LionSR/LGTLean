/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SecondOrderBand

/-!
# A small change of the interaction in the second order

The second order `LGT.PatternGap.secondForm` is a polynomial of degree two in the interaction. So if
it is at most `M` for `T₀` and for `T₀ ± S T₁`, then it changes by at most `3 M / S` from `T₀` to
`T₀ + T₁`, `S ≥ 1` (`LGT.PatternGap.norm_secondForm_add_sub_le`). The bounds `M` may contain
cancellations between terms of the size of the volume, which a direct estimate of the mixed terms
would have to repeat.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

/-- A bound of a polynomial of degree two. -/
theorem norm_quadratic_sub_le {a b c : ℂ} {M S : ℝ} (hS : 1 ≤ S) (h0 : ‖a‖ ≤ M)
    (h1 : ‖a + S * b + S ^ 2 * c‖ ≤ M) (h2 : ‖a - S * b + S ^ 2 * c‖ ≤ M) :
    ‖b + c‖ ≤ 3 * M / S := by
  have hS0 : 0 < S := one_pos.trans_le hS
  have hM : 0 ≤ M := (norm_nonneg _).trans h0
  have h3 : S * ‖b‖ ≤ M := by
    have h4 : (2 : ℂ) * (S * b) = (a + S * b + S ^ 2 * c) - (a - S * b + S ^ 2 * c) := by ring
    have h5 := (congrArg norm h4).le.trans ((norm_sub_le _ _).trans (add_le_add h1 h2))
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hS0.le] at h5
    norm_num at h5
    linarith
  have h4 : S ^ 2 * ‖c‖ ≤ 2 * M := by
    have h4 : (2 : ℂ) * (S ^ 2 * c) =
        (a + S * b + S ^ 2 * c) + (a - S * b + S ^ 2 * c) - 2 * a := by ring
    have h5 := (congrArg norm h4).le.trans ((norm_sub_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add h1 h2)) le_rfl))
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hS0.le] at h5
    norm_num at h5
    linarith
  have h5 : S * ‖c‖ ≤ 2 * M := by
    refine le_trans ?_ h4
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hS0.le hS) (norm_nonneg _)
  rw [le_div_iff₀ hS0]
  calc ‖b + c‖ * S ≤ (‖b‖ + ‖c‖) * S := mul_le_mul_of_nonneg_right (norm_add_le _ _) hS0.le
    _ ≤ 3 * M := by linarith

/-- **A small change of the interaction in the second order**: if the second order is at most `M`
for the interactions `T₀` and `T₀ ± S T₁`, then it changes by at most `3 M / S` from `T₀` to
`T₀ + T₁`. -/
theorem norm_secondForm_add_sub_le {X : Type*} {d : X → ℝ} {ε δ δ' : ℝ} (hδ : 0 < δ) (hδ' : 0 < δ')
    (hd : ∀ x, d x = ε ∨ δ ≤ |d x - ε|) (hd' : ∀ x, d x = 0 ∨ δ' ≤ |d x - 0|)
    {T₀ T₁ : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {p : X} {φ ψ : ℓ²(X, ℂ)} {M S : ℝ} (hS : 1 ≤ S)
    (h0 : ‖secondForm d ε T₀ p φ ψ‖ ≤ M)
    (h1 : ‖secondForm d ε (T₀ + (S : ℂ) • T₁) p φ ψ‖ ≤ M)
    (h2 : ‖secondForm d ε (T₀ - (S : ℂ) • T₁) p φ ψ‖ ≤ M) :
    ‖secondForm d ε (T₀ + T₁) p φ ψ - secondForm d ε T₀ p φ ψ‖ ≤ 3 * M / S := by
  set R := bandInverse d ε δ hδ hd with hR
  set R' := bandInverse d 0 δ' hδ' hd' with hR'
  set v : ℓ²(X, ℂ) := ketL2 p with hv
  set b : ℂ := ⟪φ, T₁ ψ⟫_ℂ - ⟪v, T₁ v⟫_ℂ * ⟪φ, ψ⟫_ℂ +
    (-(⟪T₀ φ, R (T₁ ψ)⟫_ℂ + ⟪T₁ φ, R (T₀ ψ)⟫_ℂ) +
      (⟪T₀ v, R' (T₁ v)⟫_ℂ + ⟪T₁ v, R' (T₀ v)⟫_ℂ) * ⟪φ, ψ⟫_ℂ) with hb
  set c : ℂ := -⟪T₁ φ, R (T₁ ψ)⟫_ℂ + ⟪T₁ v, R' (T₁ v)⟫_ℂ * ⟪φ, ψ⟫_ℂ with hc
  have key : ∀ s : ℝ, secondForm d ε (T₀ + (s : ℂ) • T₁) p φ ψ =
      secondForm d ε T₀ p φ ψ + s * b + s ^ 2 * c := fun s ↦ by
    simp only [secondForm, ← inner_bandInverse hδ hd, ← inner_bandInverse hδ' hd', ← hR, ← hR',
      ← hv, _root_.add_apply, _root_.smul_apply, map_add, map_smul, inner_add_left,
      inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hb, hc]
    ring
  have k1 := key S
  have k2 := key (-S)
  have k3 := key 1
  rw [Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg] at k2
  rw [Complex.ofReal_one, one_smul] at k3
  rw [k1] at h1
  rw [k2] at h2
  rw [k3, show secondForm d ε T₀ p φ ψ + 1 * b + 1 ^ 2 * c - secondForm d ε T₀ p φ ψ = b + c by
    ring]
  refine norm_quadratic_sub_le hS h0 h1 (le_of_eq_of_le ?_ h2)
  congr 1
  ring

end PatternGap

end LGT

end
