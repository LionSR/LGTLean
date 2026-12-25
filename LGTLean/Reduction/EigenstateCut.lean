/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyDensity
import LGTLean.Reduction.GroundStateBox

/-!
# The energy of an eigenstate restricted to a set of configurations

Let `H = d + Σ_k (c_k σ_k + h.c.)` on `ℓ²(X)`, `|c_k| ≤ b_k`, let `H ψ = E ψ`, and let `B` be a set
of configurations. Let `A_k` contain both ends of every step of `σ_k` that enters or leaves `B`. The
restriction `ψ_B` of `ψ` to `B` satisfies

`⟨ψ_B, H ψ_B⟩ ≤ E ‖ψ_B‖² + Σ_k b_k Σ_{x ∈ A_k} |ψ(x)|²`

(`LGT.FluxTail.energy_cut_le`): the energy grows by the weight of `ψ` at the boundary of `B` only,
and to first order in the weight, not in its square root.

The statement mentions no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.FluxTail.energy_cut_le` — **the energy of a restricted eigenstate**.
-/

open scoped ComplexConjugate lp

noncomputable section

namespace LGT

namespace FluxTail

open Finset

variable {X K : Type*} [Fintype K]

/-- **The energy of an eigenstate restricted to a set** `B` exceeds `E ‖ψ_B‖²` by at most
`Σ_k b_k Σ_{x ∈ A_k} |ψ(x)|²`, `A_k` a set that contains `x` and `σ_k x` whenever one of them lies
in `B` and the other does not. -/
theorem energy_cut_le (𝓗 : HopData X K) {ψ : ℓ²(X, ℂ)} {E : ℝ}
    (hE : ∀ x, 𝓗.act ψ x = E * ψ x) (hb : ∀ k, 0 ≤ 𝓗.bound k) {B : Set X} {A : K → Set X}
    (hA : ∀ k x, ¬(x ∈ B ↔ 𝓗.perm k x ∈ B) → x ∈ A k ∧ 𝓗.perm k x ∈ A k) :
    energy 𝓗.diag (hoppingPart 𝓗) (cut B ψ) ≤ E * ‖cut B ψ‖ ^ 2 +
      ∑ k, 𝓗.bound k * ‖cut (A k) ψ‖ ^ 2 := by
  classical
  set G : X → ℝ := B.indicator 1 with hG
  have hG1 : ∀ x, |G x| ≤ 1 := fun x ↦ by
    by_cases hx : x ∈ B <;> simp [hG, hx]
  have hGx : ∀ x, cut B ψ x = (G x : ℂ) * ψ x := fun x ↦ by
    by_cases hx : x ∈ B
    · rw [cut_apply_of_mem hx]
      simp [hG, hx]
    · rw [cut_apply_of_notMem hx]
      simp [hG, hx]
  have h1 := form_weight 𝓗 (lp.memℓp ψ) (φ := fun _ ↦ 0) zero_memℓp (E₀ := E)
    (fun x ↦ by rw [hE, sub_self]) hG1
  have h2 : 𝓗.form (fun x ↦ (G x : ℂ) * ψ x) =
      energy 𝓗.diag (hoppingPart 𝓗) (cut B ψ) := by
    rw [energy, ← form_eq, funext hGx]
  have h3 : ∑' x, ‖(G x : ℂ) * ψ x‖ ^ 2 = ‖cut B ψ‖ ^ 2 := by
    rw [← tsum_norm_sq]
    exact tsum_congr fun x ↦ by rw [hGx]
  simp only [mul_zero, tsum_zero, Complex.zero_re, zero_sub] at h1
  have h4 : ∀ k, |(∑' x, (((G x - G (𝓗.perm k x)) ^ 2 : ℝ) : ℂ) *
      (conj (ψ x) * (𝓗.coeff k x * ψ (𝓗.perm k x)))).re| ≤
        𝓗.bound k * ‖cut (A k) ψ‖ ^ 2 := fun k ↦ by
    set a : X → ℝ := (A k).indicator fun x ↦ ‖ψ x‖ ^ 2 with ha
    have hs : Summable a := (summable_norm_sq ψ).indicator _
    have hs' : Summable fun x ↦ a (𝓗.perm k x) := (𝓗.perm k).summable_iff.2 hs
    have ha0 : ∀ x, 0 ≤ a x := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) _
    refine (Complex.abs_re_le_norm _).trans ((tsum_of_norm_bounded
      (((hs.add hs').mul_left (𝓗.bound k / 2)).hasSum) fun x ↦ ?_).trans (le_of_eq ?_))
    · by_cases hx : x ∈ B ↔ 𝓗.perm k x ∈ B
      · have h5 : G x = G (𝓗.perm k x) := by
          by_cases h : x ∈ B
          · simp [hG, h, hx.1 h]
          · simp [hG, h, mt hx.2 h]
        rw [h5, sub_self]
        simpa using mul_nonneg (div_nonneg (hb k) zero_le_two) (add_nonneg (ha0 x) (ha0 _))
      · obtain ⟨h5, h6⟩ := hA k x hx
        have h7 : (G x - G (𝓗.perm k x)) ^ 2 = 1 := by
          by_cases h : x ∈ B
          · have h' : 𝓗.perm k x ∉ B := fun h' ↦ hx ⟨fun _ ↦ h', fun _ ↦ h⟩
            simp [hG, h, h']
          · have h' : 𝓗.perm k x ∈ B := by
              by_contra h'
              exact hx ⟨fun h'' ↦ absurd h'' h, fun h'' ↦ absurd h'' h'⟩
            simp [hG, h, h']
        rw [h7, ha, Set.indicator_of_mem h5, Set.indicator_of_mem h6, Complex.ofReal_one, one_mul,
          norm_mul, norm_mul, RCLike.norm_conj]
        have h8 := mul_le_mul_of_nonneg_right (𝓗.norm_coeff_le k x) (norm_nonneg (ψ (𝓗.perm k x)))
        have h9 := mul_le_mul_of_nonneg_left h8 (norm_nonneg (ψ x))
        nlinarith [mul_nonneg (hb k) (sq_nonneg (‖ψ x‖ - ‖ψ (𝓗.perm k x)‖))]
    · rw [tsum_mul_left, hs.tsum_add hs', (𝓗.perm k).tsum_eq a, norm_sq_cut]
      ring
  rw [h2, h3] at h1
  have h5 : -∑ k, (∑' x, (((G x - G (𝓗.perm k x)) ^ 2 : ℝ) : ℂ) *
      (conj (ψ x) * (𝓗.coeff k x * ψ (𝓗.perm k x)))).re ≤
        ∑ k, 𝓗.bound k * ‖cut (A k) ψ‖ ^ 2 := by
    rw [← sum_neg_distrib]
    exact sum_le_sum fun k _ ↦ (neg_le_abs _).trans (h4 k)
  linarith

end FluxTail

end LGT
