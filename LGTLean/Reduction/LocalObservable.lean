/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LiebRobinson
import LGTLean.Reduction.FluxTailDynamics
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Expectation values under two dynamics

Let `u` solve `u' = -i k` in a Hilbert space, let `T` be a bounded self-adjoint operator and `O` a
bounded observable. Let `X_s = e^{i(t-s)T} O e^{-i(t-s)T}` be the observable evolved with `T`. Then

`⟨u(t), O u(t)⟩ - ⟨u(0), e^{itT} O e^{-itT} u(0)⟩ = i ∫₀ᵗ (⟨d(s), X_s u(s)⟩ - ⟨u(s), X_s d(s)⟩) ds`,

`d(s) = k(s) - T u(s)` the defect of the state (`LGT.FluxTail.norm_inner_sub_conjEvolution_le`, as
a bound). The operator `H` with `k(s) = H u(s)` may be unbounded and need not be given as an
operator.

Let the defect be a sum `d(s) = Σ_j V_j u(s) + w(s)` of bounded self-adjoint operators and a rest
`w(s)` that does not contribute to the expectation value. The term `j` contributes at most the
smaller one of

* `2 ‖O‖ ‖V_j u(s)‖ ‖u(s)‖`, small if the state does not see `V_j`, and
* `‖[V_j, X_s]‖ ‖u(s)‖²`, small if `V_j` is far from the support of `O`

(`LGT.FluxTail.norm_inner_sub_conjEvolution_le_sum`). With a Lieb–Robinson bound for `X_s` the sum
over `j` is bounded independently of the volume, whereas the error of the state itself grows with
the volume.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.FluxTail.norm_inner_sub_conjEvolution_le` — the first-order formula, as a bound.
* `LGT.FluxTail.norm_inner_sub_conjEvolution_le_sum` — **the error of a local observable** as a
  sum over the terms of the defect.
-/

open ManyBody

noncomputable section

namespace LGT

namespace FluxTail

variable {𝓔 : Type*} [NormedAddCommGroup 𝓔] [InnerProductSpace ℂ 𝓔] [CompleteSpace 𝓔]

/-- The product rule for `A(s) w(s)`. -/
theorem hasDerivAt_clm_apply {A : ℝ → 𝓔 →L[ℂ] 𝓔} {A' : 𝓔 →L[ℂ] 𝓔} {w : ℝ → 𝓔} {w' : 𝓔} {s : ℝ}
    (hA : HasDerivAt A A' s) (hw : HasDerivAt w w' s) :
    HasDerivAt (fun s ↦ A s (w s)) (A' (w s) + A s w') s := by
  have h2 := ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := 𝓔) (F := 𝓔)).hasFDerivAt
    (A s, w s)).restrictScalars ℝ
  have h3 := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (A s, w s)) s h2 (hA.prodMk hw)
  exact h3.congr_deriv (add_comm _ _)

/-- **The expectation value of an observable under two dynamics.** Let `u' = -i k`, let `T` be
bounded and self-adjoint, and let `X_s = e^{i(t-s)T} O e^{-i(t-s)T}`. If
`|⟨d(s), X_s u(s)⟩ - ⟨u(s), X_s d(s)⟩| ≤ c` between the times `0` and `t`, `d = k - T u`, then
`|⟨u(t), O u(t)⟩ - ⟨u(0), e^{itT} O e^{-itT} u(0)⟩| ≤ c |t|`. -/
theorem norm_inner_sub_conjEvolution_le (T O : 𝓔 →L[ℂ] 𝓔) (hT : IsSelfAdjoint T) {u k : ℝ → 𝓔}
    (hu : ∀ t, HasDerivAt u (-Complex.I • k t) t) {c t : ℝ}
    (hc : ∀ s ∈ Set.uIcc 0 t,
      ‖inner ℂ (k s - T (u s)) (conjEvolution T (t - s) O (u s)) -
        inner ℂ (u s) (conjEvolution T (t - s) O (k s - T (u s)))‖ ≤ c) :
    ‖inner ℂ (u t) (O (u t)) - inner ℂ (u 0) (conjEvolution T t O (u 0))‖ ≤ c * |t| := by
  set X : ℝ → 𝓔 →L[ℂ] 𝓔 := fun s ↦ conjEvolution T (t - s) O with hX
  have hXd : ∀ s, HasDerivAt X (-(Complex.I • ⁅T, X s⁆)) s := fun s ↦ by
    have h1 := (hasDerivAt_conjEvolution_const T O (t - s)).scomp s
      ((hasDerivAt_id s).const_sub t)
    simpa [Function.comp_def, hX] using h1
  have hderiv : ∀ s, HasDerivAt (fun s ↦ inner ℂ (u s) (X s (u s)))
      (Complex.I * (inner ℂ (k s - T (u s)) (X s (u s)) - inner ℂ (u s) (X s (k s - T (u s))))) s :=
    fun s ↦ by
      refine (HasDerivAt.inner ℂ (hu s) (hasDerivAt_clm_apply (hXd s) (hu s))).congr_deriv ?_
      have h1 : inner ℂ (u s) (T (X s (u s))) = inner ℂ (T (u s)) (X s (u s)) :=
        ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hT) (u s) (X s (u s))).symm
      have h2 : (⁅T, X s⁆ : 𝓔 →L[ℂ] 𝓔) (u s) = T (X s (u s)) - X s (T (u s)) := by
        rw [Ring.lie_def]
        rfl
      rw [neg_apply, smul_apply, h2, map_smul, inner_add_right, inner_neg_right, inner_smul_right,
        inner_sub_right, h1, inner_smul_right, inner_smul_left, inner_sub_left, map_sub,
        inner_sub_right]
      simp only [map_neg, Complex.conj_I]
      ring
  have hmv := (convex_uIcc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (hderiv s).hasDerivWithinAt)
    (fun s hs ↦ by rw [norm_mul, Complex.norm_I, one_mul]; exact hc s hs)
    Set.left_mem_uIcc Set.right_mem_uIcc
  simpa [hX, conjEvolution_zero] using hmv

/-- **The error of an observable as a sum over the terms of the defect.** Let `u' = -i k` with
`‖u(s)‖ ≤ N`, let `k(s) - T u(s) = Σ_j V_j u(s) + w(s)` with self-adjoint `V_j`, and let
`⟨w(s), X_s u(s)⟩ = ⟨u(s), X_s w(s)⟩` for `X_s = e^{i(t-s)T} O e^{-i(t-s)T}`. If for every `j`
either `‖[V_j, X_s]‖ N² ≤ c_j` for all `s` between `0` and `t`, or `2 ‖O‖ ‖V_j u(s)‖ N ≤ c_j` for
all these `s`, then `|⟨u(t), O u(t)⟩ - ⟨u(0), e^{itT} O e^{-itT} u(0)⟩| ≤ |t| Σ_j c_j`. -/
theorem norm_inner_sub_conjEvolution_le_sum {J : Type*} [Fintype J] {T : 𝓔 →L[ℂ] 𝓔}
    (O : 𝓔 →L[ℂ] 𝓔) (hT : IsSelfAdjoint T) {u k w : ℝ → 𝓔}
    (hu : ∀ t, HasDerivAt u (-Complex.I • k t) t) {N : ℝ} (hN : ∀ s, ‖u s‖ ≤ N)
    {V : J → 𝓔 →L[ℂ] 𝓔} (hV : ∀ j, IsSelfAdjoint (V j))
    (hk : ∀ s, k s = T (u s) + (∑ j, V j (u s) + w s)) {t : ℝ}
    (hw : ∀ s, inner ℂ (w s) (conjEvolution T (t - s) O (u s)) =
      inner ℂ (u s) (conjEvolution T (t - s) O (w s))) {c : J → ℝ}
    (hc : ∀ j, (∀ s ∈ Set.uIcc 0 t, ‖⁅V j, conjEvolution T (t - s) O⁆‖ * N ^ 2 ≤ c j) ∨
      ∀ s ∈ Set.uIcc 0 t, 2 * ‖O‖ * ‖V j (u s)‖ * N ≤ c j) :
    ‖inner ℂ (u t) (O (u t)) - inner ℂ (u 0) (conjEvolution T t O (u 0))‖ ≤ |t| * ∑ j, c j := by
  have hN0 : 0 ≤ N := (norm_nonneg _).trans (hN 0)
  rw [mul_comm]
  refine norm_inner_sub_conjEvolution_le T O hT hu fun s hs ↦ ?_
  set X := conjEvolution T (t - s) O with hX
  have hsplit : inner ℂ (k s - T (u s)) (X (u s)) - inner ℂ (u s) (X (k s - T (u s))) =
      ∑ j, (inner ℂ (V j (u s)) (X (u s)) - inner ℂ (u s) (X (V j (u s)))) := by
    rw [hk, add_sub_cancel_left, inner_add_left, map_add, inner_add_right, ← hw s, sum_inner,
      map_sum, inner_sum, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  refine norm_sum_le_of_le _ fun j _ ↦ ?_
  rcases hc j with h | h
  · have h1 : inner ℂ (V j (u s)) (X (u s)) - inner ℂ (u s) (X (V j (u s))) =
        inner ℂ (u s) ((⁅V j, X⁆ : 𝓔 →L[ℂ] 𝓔) (u s)) := by
      have h2 : inner ℂ (V j (u s)) (X (u s)) = inner ℂ (u s) (V j (X (u s))) :=
        (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hV j)) (u s) (X (u s))
      rw [h2, ← inner_sub_right, Ring.lie_def]
      rfl
    rw [h1]
    refine le_trans ?_ (h s hs)
    calc ‖inner ℂ (u s) ((⁅V j, X⁆ : 𝓔 →L[ℂ] 𝓔) (u s))‖
        ≤ ‖u s‖ * (‖⁅V j, X⁆‖ * ‖u s‖) := (norm_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ N * (‖⁅V j, X⁆‖ * N) := by
          have := hN s
          gcongr
      _ = _ := by ring
  · refine le_trans ?_ (h s hs)
    have hXn : ‖X‖ = ‖O‖ := norm_conjEvolution hT _ _
    have h1 : ‖inner ℂ (V j (u s)) (X (u s))‖ ≤ ‖V j (u s)‖ * (‖O‖ * N) := by
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [← hXn]
      exact (X.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hN s) (norm_nonneg _))
    have h2 : ‖inner ℂ (u s) (X (V j (u s)))‖ ≤ N * (‖O‖ * ‖V j (u s)‖) := by
      refine (norm_inner_le_norm _ _).trans
        (mul_le_mul (hN s) ?_ (norm_nonneg _) hN0)
      rw [← hXn]
      exact X.le_opNorm _
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    ring

end FluxTail

end LGT
