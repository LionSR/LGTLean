/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.Momentum

/-!
# Fourier modes of observables translated in two directions

Let `Ω` be a finite set, `ψ ∈ ℓ²(Ω)`, and `T`, `S` two permutations of `Ω` with
`ψ ∘ T = ψ ∘ S = ψ`. Let `B_{jk}`, `j ∈ ℤ/N`, `k ∈ ℤ/M`, be functions with
`B_{jk} ∘ T = B_{j+1,k}` and `B_{jk} ∘ S = B_{j,k+1}`. Write `E` for the mean over `(j, k)` and
`f ψ` for the product `LGT.Winding.trial ψ f`. We take the Fourier transform in both variables
(`LGT.Winding.mode`) and prove: if `‖B̂(p, t) ψ‖² ≤ q` for all `t` and all `p` with
`R |exp (2πi p / N) - 1| < 1`, then for every vector `y`

`E |⟨y, B_{jk} ψ⟩|² ≤ q ‖y‖² + R² E |⟨y, B_{j+1,k} ψ⟩ - ⟨y, B_{jk} ψ⟩|²`.

Only the difference in the first direction occurs, and no restriction is placed on the second
momentum `t`. The proof is that of `LGT.Winding.mean_inner_sq_le`, as the modes are orthogonal in
the pair of momenta.

## Main results

* `LGT.Winding.plane_inner_sq_le`: the estimate above.
-/

open Finset AddChar
open scoped BigOperators ComplexConjugate InnerProductSpace

noncomputable section

namespace LGT.Winding

variable {N M : ℕ} [NeZero N] [NeZero M] {Ω : Type*}
  {B : ZMod N → ZMod M → Ω → ℂ} {T S : Equiv.Perm Ω}

/-- The Fourier transform in the second index commutes with the translation `T` in the first
direction. -/
omit [NeZero N] in
theorem transverse_translate (h : ∀ j k x, B j k (T x) = B (j + 1) k x)
    (q : ZMod M) (j : ZMod N) (x : Ω) :
    mode (B j) q (T x) = mode (B (j + 1)) q x := by simp only [mode, h]

/-- Under the translation `S` in the second direction, the mode of momenta `(p, q)` is multiplied
by the character of `q`. -/
theorem transverse_eigen (h : ∀ j k x, B j k (S x) = B j (k + 1) x)
    (q : ZMod M) (p : ZMod N) (x : Ω) :
    mode (fun j ↦ mode (B j) q) p (S x) =
      ZMod.stdAddChar q * mode (fun j ↦ mode (B j) q) p x := by
  conv_lhs => rw [mode]
  conv_rhs => rhs; rw [mode]
  rw [mul_expect]
  exact expect_congr rfl fun j _ ↦ by rw [mode_translate (h j)]; ring

/-- Let `ψ` be invariant under both translations, and let every Fourier mode of momenta `(p, t)`
with `R |exp (2πi p / N) - 1| < 1` satisfy `‖B̂(p, t) ψ‖² ≤ q`. Then the mean over `(j, k)` of
`|⟨y, B_{jk} ψ⟩|²` is at most `q ‖y‖²` plus `R²` times the mean of
`|⟨y, B_{j+1,k} ψ⟩ - ⟨y, B_{jk} ψ⟩|²`. -/
theorem plane_inner_sq_le [Fintype Ω] {ψ : EuclideanSpace ℂ Ω}
    (hT : ∀ x, ψ (T x) = ψ x) (hS : ∀ x, ψ (S x) = ψ x)
    (h₁ : ∀ j k x, B j k (T x) = B (j + 1) k x)
    (h₂ : ∀ j k x, B j k (S x) = B j (k + 1) x)
    {R q : ℝ} (hq : 0 ≤ q)
    (hm : ∀ p t, R * ‖ZMod.stdAddChar p - 1‖ < 1 →
      ‖trial ψ (mode (fun j ↦ mode (B j) t) p)‖ ^ 2 ≤ q)
    (y : EuclideanSpace ℂ Ω) :
    (𝔼 jk : ZMod N × ZMod M, ‖⟪y, trial ψ (B jk.1 jk.2)⟫_ℂ‖ ^ 2) ≤ q * ‖y‖ ^ 2 +
      R ^ 2 * 𝔼 jk : ZMod N × ZMod M, ‖⟪y, trial ψ (B (jk.1 + 1) jk.2)⟫_ℂ -
        ⟪y, trial ψ (B jk.1 jk.2)⟫_ℂ‖ ^ 2 := by
  let C t j := mode (B j) t
  let A (tp : ZMod M × ZMod N) := trial ψ (mode (C tp.1) tp.2)
  have ho : Pairwise fun p q ↦ ⟪A p, A q⟫_ℂ = 0 := by
    rintro ⟨t, p⟩ ⟨t', p'⟩ h
    by_cases hp : p = p'
    · have h' : t ≠ t' := fun ht ↦ h (Prod.ext ht hp)
      exact inner_trial_eq_zero hS (transverse_eigen h₂ t p) (transverse_eigen h₂ t' p')
        (AddChar.norm_apply _ _) (ZMod.injective_stdAddChar.ne h')
    exact inner_trial_eq_zero hT (mode_translate (transverse_translate h₁ t) p)
      (mode_translate (transverse_translate h₁ t') p')
      (AddChar.norm_apply _ _) (ZMod.injective_stdAddChar.ne hp)
  have hl := orthogonal_low_sum (fun p : ZMod M × ZMod N ↦ ZMod.stdAddChar p.2 - 1)
    ho hq (fun p h ↦ hm p.2 p.1 h) y
  have he (j) : (𝔼 k, ‖⟪y, trial ψ (B j k)⟫_ℂ‖ ^ 2) =
      ∑ t, ‖⟪y, trial ψ (C t j)⟫_ℂ‖ ^ 2 := by
    rw [parseval]
    simp_rw [inner_mode]
    rfl
  have he' (j) : (𝔼 k, ‖⟪y, trial ψ (B (j + 1) k)⟫_ℂ - ⟪y, trial ψ (B j k)⟫_ℂ‖ ^ 2) =
      ∑ t, ‖⟪y, trial ψ (C t (j + 1))⟫_ℂ - ⟪y, trial ψ (C t j)⟫_ℂ‖ ^ 2 := by
    rw [parseval]
    simp only [mul_sub, expect_sub_distrib, inner_mode]
    rfl
  have h₃ (t) : (𝔼 j, ‖⟪y, trial ψ (C t j)⟫_ℂ‖ ^ 2) =
      ∑ p, ‖⟪y, A (t, p)⟫_ℂ‖ ^ 2 := by
    rw [parseval]
    simp_rw [inner_mode]
    rfl
  have h₄ (t) : (𝔼 j, ‖⟪y, trial ψ (C t (j + 1))⟫_ℂ - ⟪y, trial ψ (C t j)⟫_ℂ‖ ^ 2) =
      ∑ p, ‖(ZMod.stdAddChar p - 1) * ⟪y, A (t, p)⟫_ℂ‖ ^ 2 := by
    rw [parseval_step (fun j ↦ ⟪y, trial ψ (C t j)⟫_ℂ)]
    simp_rw [inner_mode]
    rfl
  rw [← univ_product_univ, expect_product, expect_product]
  simp only [he, he', expect_sum_comm, h₃, h₄]
  simp only [Fintype.sum_prod_type] at hl
  exact hl

end LGT.Winding
