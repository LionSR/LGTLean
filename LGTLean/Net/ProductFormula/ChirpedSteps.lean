/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.InvariantObservable

/-!
# Steps interlaced with unitaries, with a free evolution of any size

Let `𝒞 = (R_{n-1} U) ⋯ (R_0 U)` with unitary elements of a C*-algebra, and let `K` commute with the
`R_k` and with a unitary element `u`, the *free step*. The step `U` need not be close to one, but
`w = u* U` is close to one on `K`: `w* K w - K` is the sum of terms `X_b` up to an error `ξ`. In the
applications `u = e^{-iτD}`, where `D` is unbounded and commutes with `K`, and `U = e^{-iτ(D + W)}`
with bounded `W`.

Let the free step multiply `X_b` by a unitary element, `u* X_b u = X_b θ_b`, as the evolution under
an electric energy multiplies an operator that changes the flux by a phase that depends on the flux,
and let the products `S_k = R_{k-1} ⋯ R_0` multiply it by numbers, `S_k* X_b S_k = φ_{b,k} X_b`. If
`‖Σ_{j<k} φ_{b,j} θ_b^j‖ ≤ c` for all `k ≤ n`, then
```
‖𝒞* K 𝒞 - K‖ ≤ Σ_b ‖X_b‖ c (1 + n η_b) + n ξ,
```
where `η_b` bounds the change of the conjugates of `X_b` under one step `w`
(`ManyBody.norm_conjIsometry_stepProd_sub_le_of_free`). The size of `u - 1` enters only through `c`:
for `φ_{b,j} = ζ^j` the sum is as large as `k` if `θ_b` has the spectral value `ζ⁻¹`, and for the
phases of `LGTLean.Net.ProductFormula.QuadraticPhases` it is small for every `θ_b`.

*Proof.* Summation by parts, in the form of a corrector
(`ManyBody.norm_conjIsometry_stepProd_sub_le_of_corrector`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset

namespace ManyBody

variable {A : Type*} [CStarAlgebra A]

/-- The conjugates of a term under the free steps: if `u* X u = X θ` and `θ` commutes with `u`, then
`u^{-j} X u^j = X θ^j`. -/
theorem conjIsometry_pow_apply_eq {u : unitary A} {X θ : A} (hX : conjIsometry u X = X * θ)
    (hθ : Commute (u : A) θ) (j : ℕ) : conjIsometry (u ^ j) X = X * θ ^ j := by
  induction j with
  | zero => simp [conjIsometry_apply]
  | succ j ih =>
    rw [pow_succ, conjIsometry_mul_apply, ih, conjIsometry_mul, hX,
      conjIsometry_apply_of_commute (hθ.pow_right j), mul_assoc, ← pow_succ']

/-- **Steps interlaced with unitaries, with a free evolution of any size.** Let `K` commute with the
unitaries `u` and `R_k`, which commute with each other, and put `S_k = R_{k-1} ⋯ R_0` and
`w = u* U`. Let `X_b` be finitely many elements with `u* X_b u = X_b θ_b`, `θ_b` commuting with `u`,
and `S_k* X_b S_k = φ_{b,k} X_b` for numbers with `|φ_{b,k}| = 1`. Assume
* `‖w* K w - K - Σ_b X_b‖ ≤ ξ`;
* `‖w* Z w - Z‖ ≤ η_b ‖Z‖` for the elements `Z` of a subspace that contains `X_b` and is preserved
  by `Z ↦ u Z u*`;
* `‖Σ_{j<k} φ_{b,j} θ_b^j‖ ≤ c` for `k ≤ n`.

Then the circuit `𝒞 = (R_{n-1} U) ⋯ (R_0 U)` satisfies
`‖𝒞* K 𝒞 - K‖ ≤ Σ_b ‖X_b‖ c (1 + n η_b) + n ξ`. -/
theorem norm_conjIsometry_stepProd_sub_le_of_free {β : Type*} [Fintype β] {u U : unitary A}
    {R : ℕ → unitary A} {K : A} (huK : Commute (u : A) K) (hRK : ∀ k, Commute (R k : A) K)
    (huR : ∀ k, Commute (u : A) (R k : A)) {X θ : β → A}
    (hX : ∀ b, conjIsometry u (X b) = X b * θ b) (hθ : ∀ b, Commute (u : A) (θ b))
    {φ : β → ℕ → ℂ} (hφ : ∀ b k, conjIsometry (stepProd R k) (X b) = φ b k • X b)
    (hφ1 : ∀ b k, ‖φ b k‖ = 1) {n : ℕ} {ξ c : ℝ} {η : β → ℝ} (hη : ∀ b, 0 ≤ η b)
    (hξ : ‖conjIsometry (star u * U) K - K - ∑ b, X b‖ ≤ ξ) {L : β → Submodule ℂ A}
    (hXL : ∀ b, X b ∈ L b) (hL : ∀ b, ∀ Z ∈ L b, conjIsometry (star u) Z ∈ L b)
    (hLw : ∀ b, ∀ Z ∈ L b, ‖conjIsometry (star u * U) Z - Z‖ ≤ η b * ‖Z‖)
    (hc : ∀ b, ∀ k ≤ n, ‖∑ j ∈ range k, φ b j • θ b ^ j‖ ≤ c) :
    ‖conjIsometry (stepProd (fun k ↦ R k * U) n) K - K‖ ≤
      ∑ b, ‖X b‖ * c * (1 + n * η b) + n * ξ := by
  set w := star u * U with hw
  have hU : U = u * w := by rw [hw, ← mul_assoc, Unitary.mul_star_self, one_mul]
  -- the free circuit
  set F : ℕ → unitary A := fun k ↦ stepProd R k * u ^ k with hF
  have hSu : ∀ k, Commute (u : A) ((stepProd R k : unitary A) : A) := fun k ↦ (commute_stepProd
    (fun k ↦ (huR k).symm) k).symm
  have hF1 : ∀ k, F (k + 1) = R k * u * F k := fun k ↦ Subtype.ext <| by
    simp only [hF, stepProd_succ, Submonoid.coe_mul, SubmonoidClass.coe_pow, pow_succ']
    have := (hSu k).eq
    calc (R k : A) * (stepProd R k : unitary A) * (u * u ^ k) =
          R k * ((stepProd R k : unitary A) * u) * u ^ k := by
          simp only [mul_assoc]
      _ = _ := by rw [← this]; simp only [mul_assoc]
  -- the terms in the frame of the free circuit
  set G : β → ℕ → A := fun b k ↦ ∑ j ∈ range k, φ b j • θ b ^ j with hG
  have hFX : ∀ b j, conjIsometry (F j) (X b) = X b * φ b j • θ b ^ j := fun b j ↦ by
    rw [hF, conjIsometry_mul_apply, hφ, map_smul, conjIsometry_pow_apply_eq (hX b) (hθ b),
      mul_smul_comm]
  have hsumF : ∀ b k, ∑ j ∈ range k, conjIsometry (F j) (X b) = X b * G b k := fun b k ↦ by
    rw [hG, mul_sum]
    exact sum_congr rfl fun j _ ↦ hFX b j
  set Y : ℕ → A := fun k ↦ -∑ b, conjIsometry (star (F k)) (X b * G b k) with hY
  have hstar : ∀ (C : unitary A) Z, conjIsometry C (conjIsometry (star C) Z) = Z := fun C Z ↦ by
    rw [← conjIsometry_mul_apply, Unitary.star_mul_self, conjIsometry_apply]
    simp
  -- one free step of the corrector
  have hYs : ∀ b k, conjIsometry (R k * u) (conjIsometry (star (F (k + 1))) (X b * G b (k + 1))) =
      conjIsometry (star (F k)) (X b * G b (k + 1)) := fun b k ↦ by
    rw [← conjIsometry_mul_apply, hF1, star_mul, mul_assoc, Unitary.star_mul_self, mul_one]
  have hYX : ∀ b k, conjIsometry (star (F k)) (X b * G b (k + 1)) =
      conjIsometry (star (F k)) (X b * G b k) + X b := fun b k ↦ by
    rw [← hsumF, sum_range_succ, map_add, hsumF, ← conjIsometry_mul_apply, Unitary.mul_star_self,
      conjIsometry_apply_of_commute (R := 1) (Commute.one_left _)]
  have hYn : ∀ b, ∀ k ≤ n, ‖conjIsometry (star (F k)) (X b * G b k)‖ ≤ ‖X b‖ * c :=
    fun b k hk ↦ by
      rw [LinearIsometryEquiv.norm_map]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hc b k hk) (norm_nonneg _))
  have hYn' : ∀ b, ∀ k < n, ‖conjIsometry (star (F k)) (X b * G b (k + 1))‖ ≤ ‖X b‖ * c :=
    fun b k hk ↦ by
      rw [LinearIsometryEquiv.norm_map]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hc b _ hk) (norm_nonneg _))
  -- the corrector stays in the subspace
  have hpow : ∀ b (i : ℕ), ∀ Z ∈ L b, conjIsometry (star u ^ i) Z ∈ L b := fun b i ↦ by
    induction i with
    | zero => intro Z hZ; simpa [conjIsometry_apply] using hZ
    | succ i ih =>
      intro Z hZ
      rw [pow_succ, conjIsometry_mul_apply]
      exact hL b _ (ih Z hZ)
  have hYL : ∀ b k, conjIsometry (star (F k)) (X b * G b (k + 1)) ∈ L b := fun b k ↦ by
    rw [← hsumF, map_sum]
    refine sum_mem fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h1 : conjIsometry (star (F k)) (conjIsometry (F j) (X b)) =
        (φ b j * (φ b k)⁻¹) • conjIsometry (star u ^ (k - j)) (X b) := by
      have h2 : ∀ k, φ b k ≠ 0 := fun k ↦ norm_ne_zero_iff.mp (by rw [hφ1]; exact one_ne_zero)
      have h3 : conjIsometry (star (stepProd R k)) (X b) = (φ b k)⁻¹ • X b := by
        apply (conjIsometry (stepProd R k)).injective
        rw [hstar, map_smul, hφ, smul_smul, inv_mul_cancel₀ (h2 k), one_smul]
      have h4 : F j * star (F k) = stepProd R j * (star u ^ (k - j) * star (stepProd R k)) := by
        have h5 : u ^ j * star (u ^ k) = star u ^ (k - j) := by
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
          rw [Nat.add_sub_cancel_left, add_comm, pow_add, star_mul, ← mul_assoc,
            Unitary.mul_star_self, one_mul, star_pow]
        rw [hF, star_mul, mul_assoc, ← mul_assoc (u ^ j), h5]
      have h7 : star u ^ (k - j) * star (stepProd R k) =
          star (stepProd R k) * star u ^ (k - j) := Subtype.ext <| by
        have h8 : Commute (star (u : A)) (star ((stepProd R k : unitary A) : A)) :=
          (hSu k).star_star
        have := (h8.pow_left (k - j)).eq
        simpa using this
      rw [← conjIsometry_mul_apply, h4, conjIsometry_mul_apply, hφ, h7, conjIsometry_mul_apply,
        map_smul, map_smul, h3, map_smul, smul_smul]
    rw [h1]
    exact (L b).smul_mem _ (hpow b _ _ (hXL b))
  -- the change in one step
  have hstep : ∀ k < n, ‖conjIsometry (R k * U) (K + Y (k + 1)) - (K + Y k)‖ ≤
      ξ + ∑ b, η b * (‖X b‖ * c) := fun k hk ↦ by
    have hEK : ∀ Z, conjIsometry (R k * U) Z = conjIsometry w (conjIsometry (R k * u) Z) :=
      fun Z ↦ by rw [hU, ← mul_assoc, conjIsometry_mul_apply]
    have hK : conjIsometry (R k * u) K = K := by
      rw [conjIsometry_mul_apply, conjIsometry_apply_of_commute (hRK k),
        conjIsometry_apply_of_commute huK]
    have h1 : conjIsometry (R k * U) (K + Y (k + 1)) - (K + Y k) =
        (conjIsometry w K - K - ∑ b, X b) -
          ∑ b, (conjIsometry w (conjIsometry (star (F k)) (X b * G b (k + 1))) -
            conjIsometry (star (F k)) (X b * G b (k + 1))) := by
      rw [map_add, hEK, hEK, hK, hY]
      simp only [map_neg, map_sum, hYs, sum_sub_distrib]
      rw [show ∑ b, conjIsometry (star (F k)) (X b * G b (k + 1)) =
        ∑ b, conjIsometry (star (F k)) (X b * G b k) + ∑ b, X b by
          rw [← sum_add_distrib]; exact sum_congr rfl fun b _ ↦ hYX b k]
      abel
    rw [h1]
    refine (norm_sub_le _ _).trans (add_le_add hξ ((norm_sum_le _ _).trans
      (sum_le_sum fun b _ ↦ (hLw b _ (hYL b k)).trans ?_)))
    exact mul_le_mul_of_nonneg_left (hYn' b k hk) (hη b)
  have hmain := norm_conjIsometry_stepProd_sub_le_of_corrector (fun k ↦ R k * U) (fun _ ↦ K) Y n
  have hY0 : ‖Y 0‖ = 0 := by simp [hY, hG]
  have hYN : ‖Y n‖ ≤ ∑ b, ‖X b‖ * c := by
    rw [hY, norm_neg]
    exact (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ hYn b n le_rfl)
  refine hmain.trans ((add_le_add (add_le_add hYN hY0.le)
    (sum_le_sum fun k hk ↦ hstep k (mem_range.mp hk))).trans_eq ?_)
  rw [sum_const, card_range, nsmul_eq_mul, mul_add, mul_sum]
  simp only [mul_add, mul_one, sum_add_distrib, add_zero]
  have : ∀ b, (n : ℝ) * (η b * (‖X b‖ * c)) = ‖X b‖ * c * (n * η b) := fun b ↦ by ring
  simp only [this]
  ring

end ManyBody
