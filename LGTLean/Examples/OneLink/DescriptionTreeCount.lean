/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.DescriptionTreeSeries
import LGTLean.Examples.OneLink.LimitCoeff

/-!
# The planar one-link integral counts description trees

The coefficients `R_n(u)` of the planar `SU(N)` one-link integral satisfy
`R_0 = u / (1 + u)`, `R_n = u R_{n-1}''' / (n (n + 1) (2 n + 1))` (equation `gRec` of
arXiv:2611.11670; `LGT.OneLink.planarCoeff`). Equation `eq:gww-tree-refinement` there, also in
arXiv:2609.31189 and in the comments of OEIS A336110, is the conjecture

`R_s(u) = u B_s(-u) / (1 + u)^{3 s + 1}`, `B_s(z) = Σ_τ z^{ν(τ) - 2}`, `s ≥ 1`,

the sum over the description trees of type `(2, 2)` of Cori and Schaeffer with `s` edges, `ν` the
number of leaves and of maximal internal vertices; it was compared there for `s ≤ 9`. It is proved
here for every `s` (`LGT.OneLink.planarCoeff_eq_sum_descriptionTrees`), and in the form that the
coefficient of `z^n` in the numerator is the number of trees with `ν = n + 2`
(`LGT.OneLink.coeff_numerator_eq_card`).

The proof compares two power series in `K`: the generating function of the trees is
`LGT.OneLink.Param.mk_forestSum_eq`, and `Σ_s R_s T^{s+1}` is recovered from `K / (1 - K)`, whose
coefficients are known products (`LGT.OneLink.Param.coeff_coeff_W_eq`), by a first-order identity
(`LGT.OneLink.Param.euler_forestValue`).
-/

open Finset PowerSeries

open scoped Nat

namespace LGT.OneLink

/-- The coefficients `R_n(u)` of the planar one-link integral, as formal power series in `u`:
`R_0 = u / (1 + u)`, `R_n = u R_{n-1}''' / (n (n + 1) (2 n + 1))`, equation `gRec` of
arXiv:2611.11670. -/
noncomputable def planarCoeff : ℕ → ℝ⟦X⟧
  | 0 => X * (1 + X)⁻¹
  | n + 1 => C (1 / ((n + 1) * (n + 2) * (2 * n + 3)) : ℝ) *
      (X * d⁄dX (d⁄dX (d⁄dX (planarCoeff n))))

private theorem omega_rec (k j : ℕ) :
    ((k + 1) * (k + 2) * (2 * k + 3) : ℝ) * omega (k + 1) (j + 1) =
      (j + 1) * (j + 2) * (j + 3) * omega k (j + 3) := by
  have h1 : omega k (j + 3) = omega k ((j + 2) + 1) := rfl
  rw [h1, omega_succ, omega_succ, prod_range_succ']
  have h2 : ∏ i ∈ range k, ((j + 3 : ℝ) / 2 + ((i + 1 : ℕ) : ℝ)) =
      ∏ i ∈ range k, ((((j + 2 : ℕ) : ℝ) + 3) / 2 + i) :=
    prod_congr rfl fun i _ ↦ by push_cast; ring
  have h3 : 2 * (k + 1) + j = 2 * k + (j + 2) := by ring
  have h4 : 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 := by ring
  rw [h2, h3, h4, Nat.factorial_succ (2 * k + 1 + 1), Nat.factorial_succ (2 * k + 1),
    Nat.factorial_succ (k + 1), Nat.factorial_succ (j + 1), Nat.factorial_succ j]
  push_cast
  field_simp
  ring

/-- The coefficients of `R_n` are, up to a sign, the numbers `Ω(n, m)` of equation `Px_def` of
arXiv:2008.00773. -/
theorem coeff_planarCoeff (n : ℕ) : coeff 0 (planarCoeff n) = 0 ∧
    ∀ j, coeff (j + 1) (planarCoeff n) = (-1) ^ j * omega n (j + 1) := by
  induction n with
  | zero =>
    refine ⟨by simp [planarCoeff], fun j ↦ ?_⟩
    have h1 : (1 + X : ℝ⟦X⟧)⁻¹ = PowerSeries.mk fun n ↦ (-1 : ℝ) ^ n := by
      rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp)]
      ext n
      cases n with
      | zero => simp
      | succ n => rw [mul_add, mul_one, map_add, coeff_succ_mul_X]; simp [pow_succ, coeff_one]
    have h2 : omega 0 (j + 1) = 1 := by
      rw [omega_succ]; simp [Nat.factorial_ne_zero]
    rw [planarCoeff, coeff_succ_X_mul, h1, coeff_mk, h2, mul_one]
  | succ n ih =>
    refine ⟨by simp [planarCoeff], fun j ↦ ?_⟩
    rw [planarCoeff, coeff_C_mul, coeff_succ_X_mul, coeff_derivative, coeff_derivative,
      coeff_derivative, ih.2 (j + 2)]
    have h := omega_rec n j
    have h0 : ((n + 1) * (n + 2) * (2 * n + 3) : ℝ) ≠ 0 := by positivity
    have h3 : omega (n + 1) (j + 1) = (j + 1) * (j + 2) * (j + 3) * omega n (j + 3) /
        ((n + 1) * (n + 2) * (2 * n + 3)) := by
      rw [eq_div_iff h0, ← h]; ring
    rw [h3, show j + 2 + 1 = j + 3 from rfl]
    push_cast
    field_simp
    ring

/-- The numbers `R_s`, `s ≥ 1`, are the coefficients of `h² / 4 - P(x)`, the large-`N` limit of
`N⁻² log H_N` of arXiv:2008.00773, multiplied by `-(s + 1)`. -/
theorem planarCoeff_eq_limitSeries {s : ℕ} (hs : 1 ≤ s) :
    planarCoeff s = -(C ((s + 1 : ℕ) : ℝ) * limitSeries (s + 1)) := by
  ext m
  rw [map_neg, coeff_C_mul, limitSeries, coeff_mk]
  cases m with
  | zero => rw [(coeff_planarCoeff s).1]; simp [show s ≠ 0 by omega]
  | succ j =>
    rw [(coeff_planarCoeff s).2]
    have : ((s + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    field_simp
    ring

namespace Param

variable (P : Param)

/-- `(1 - K) ((1 - K) + x (1 + K)²) / ((1 - K) + x (1 + K))²`. -/
noncomputable def forestGamma : Biv :=
  (1 - P.K) * ((1 - P.K) + xx * (1 + P.K) ^ 2) * P.r ^ 2

theorem invOne_mul_forestValue : invOne * P.forestValue = P.forestGamma := by
  rw [forestValue, forestGamma]
  linear_combination ((1 - P.K) * ((1 - P.K) + xx * (1 + P.K) ^ 2) * P.r ^ 2) * invOne_mul

/-- `-T (2 θ + x ∂/∂x) γ = x K / (1 - K)`. -/
theorem euler_forestValue :
    -(X * (2 * dT P.forestGamma + xx * dx P.forestGamma)) = xx * P.W := by
  have h2 := der_inv dT P.hr
  have h4 := der_inv dx P.hr
  simp only [forestGamma, W, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    h2, h4, map_sub, map_add, Derivation.map_one_eq_zero, dx_xx, dT_xx]
  let g : Biv →+* FractionRing Biv := algebraMap _ _
  have hg : Function.Injective g := IsFractionRing.injective _ _
  have a1 := congrArg g P.eq
  have a2 := congrArg g P.hp
  have a3 := congrArg g P.hr
  have a4 := congrArg g P.dT_K
  have a5 := congrArg g P.dx_K
  have a6 : g P.Y ≠ 0 := (map_ne_zero_iff g hg).mpr P.Y_ne_zero
  have a7 : (1 + P.K) ≠ 0 := by
    intro h
    have := congrArg (fun f : Biv ↦ constantCoeff f) h
    simp [P.K_zero] at this
  have a8 : g (1 + P.K) ≠ 0 := (map_ne_zero_iff g hg).mpr a7
  rw [Y] at a4 a5 a6
  apply hg
  push_cast
  simp only [map_mul, map_add, map_sub, map_neg, map_pow, map_one, map_ofNat, map_zero]
    at a1 a2 a3 a4 a5 a6 a8 ⊢
  generalize g P.K = K at *
  generalize g P.p = p at *
  generalize g P.r = r at *
  generalize g (dT P.K) = a at *
  generalize g (dx P.K) = b at *
  generalize g X = T at *
  generalize g xx = x at *
  have c1 : 1 - K ≠ 0 := right_ne_zero_of_mul_eq_one a2
  have c2 : 1 - K + x * (1 + K) ≠ 0 := right_ne_zero_of_mul_eq_one a3
  have c3 : 1 - K ^ 2 ≠ 0 := by
    have : 1 - K ^ 2 = (1 - K) * (1 + K) := by ring
    rw [this]; exact mul_ne_zero c1 a8
  obtain rfl : p = 1 / (1 - K) := by field_simp; exact a2
  obtain rfl : r = 1 / (1 - K + x * (1 + K)) := by field_simp; exact a3
  obtain rfl : T = K * (1 - K + x * (1 + K)) ^ 2 / (1 - K ^ 2) ^ 2 := by
    field_simp; exact a1.symm
  obtain ⟨D, hD⟩ : ∃ D, D = (1 - K) ^ 3 + x * (1 + K) ^ 3 := ⟨_, rfl⟩
  have hY : (1 - K + x * (1 + K)) ^ 2 + 2 * K * (1 - K + x * (1 + K)) * (x - 1) +
      4 * (K * (1 - K + x * (1 + K)) ^ 2 / (1 - K ^ 2) ^ 2) * K * (1 - K ^ 2) =
      (1 - K + x * (1 + K)) * D / (1 - K ^ 2) := by
    rw [hD]
    field_simp
    ring
  rw [hY] at a4 a5 a6
  have hD0 : D ≠ 0 := by
    rintro rfl
    simp at a6
  obtain rfl : a = K * (1 - K + x * (1 + K)) * (1 - K ^ 2) / D := by
    apply mul_right_cancel₀ a6
    rw [a4]
    field_simp
  obtain rfl : b = -(2 * K * (1 + K) * (1 - K ^ 2)) / D := by
    apply mul_right_cancel₀ a6
    rw [a5]
    field_simp
  clear a1 a2 a3 a4 a5 a6 hY
  field_simp
  rw [hD]
  ring

theorem coeff_forestGamma {s : ℕ} (hs : 1 ≤ s) : coeff s P.forestGamma = -planarCoeff s := by
  have h := congrArg (coeff (s + 1)) P.euler_forestValue
  have e2 : (2 : Biv) = C (C 2) := by rw [map_ofNat, map_ofNat]
  rw [map_neg, coeff_succ_X_mul, map_add, e2, coeff_C_mul, xx, coeff_C_mul, coeff_C_mul, coeff_dT,
    coeff_dx] at h
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have e3 : (s : ℝ⟦X⟧) = C (s : ℝ) := by rw [map_natCast]
  rw [e3] at h
  ext m
  have h1 := congrArg (coeff m) h
  rw [map_neg, map_add, coeff_C_mul, coeff_C_mul] at h1
  cases m with
  | zero =>
    rw [coeff_zero_X_mul, coeff_zero_X_mul, add_zero, neg_eq_zero] at h1
    rw [map_neg, (coeff_planarCoeff s).1, neg_zero]
    have := (mul_eq_zero.mp h1).resolve_left two_ne_zero
    exact (mul_eq_zero.mp this).resolve_left hs0
  | succ j =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_derivative, coeff_coeff_W_eq] at h1
    rw [map_neg, (coeff_planarCoeff s).2]
    have h2 : (2 * s + j + 1 : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ h2
    linear_combination -h1

end Param

/-- **The conjecture `eq:gww-tree-refinement` of arXiv:2611.11670.** For every `s ≥ 1`,
`R_s(u) = u B_s(-u) / (1 + u)^{3 s + 1}` with `B_s(z) = Σ_τ z^{ν(τ) - 2}`, the sum over the
description trees of type `(2, 2)` with `s` edges. -/
theorem planarCoeff_eq_sum_descriptionTrees {s : ℕ} (hs : 1 ≤ s) :
    (1 + X) ^ (3 * s + 1) * planarCoeff s =
      X * ∑ t ∈ descriptionTrees s, (-X) ^ (t.stat - 2) := by
  obtain ⟨P⟩ := nonempty_param
  have h1 := P.coeff_forestGamma hs
  rw [← P.invOne_mul_forestValue, ← P.mk_forestSum_eq, invOne, coeff_C_mul, coeff_mk,
    ← sum_descriptionTrees hs] at h1
  have h2 : (1 + X : ℝ⟦X⟧) * (1 + X)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp)
  have h3 : (1 + X : ℝ⟦X⟧) ^ (3 * s + 1) * ((1 + X)⁻¹ * ((1 + X)⁻¹ ^ 3) ^ s) = 1 := by
    rw [← pow_mul, ← pow_succ', ← mul_pow, h2, one_pow]
  have h4 : planarCoeff s = X * ((1 + X)⁻¹ * ((1 + X)⁻¹ ^ 3) ^ s) *
      ∑ t ∈ descriptionTrees s, (-X) ^ (t.stat - 2) := by
    linear_combination h1
  rw [h4]
  linear_combination (X * ∑ t ∈ descriptionTrees s, (-X : ℝ⟦X⟧) ^ (t.stat - 2)) * h3

/-- **The numerators count trees**: if `(1 + u)^{3 s + 1} R_s(u) = u B(-u)` for a polynomial `B`,
the coefficient of `z^n` in `B` is the number of description trees with `s` edges and
`ν = n + 2`. -/
theorem coeff_numerator_eq_card {s : ℕ} (hs : 1 ≤ s) {B : Polynomial ℝ}
    (hB : (1 + X) ^ (3 * s + 1) * planarCoeff s =
      X * ((B.comp (-Polynomial.X) : Polynomial ℝ) : ℝ⟦X⟧)) (n : ℕ) :
    B.coeff n = #{t ∈ descriptionTrees s | t.stat = n + 2} := by
  let B' : Polynomial ℝ := ∑ t ∈ descriptionTrees s, Polynomial.X ^ (t.stat - 2)
  have h1 : ((B.comp (-Polynomial.X) : Polynomial ℝ) : ℝ⟦X⟧) =
      ((B'.comp (-Polynomial.X) : Polynomial ℝ) : ℝ⟦X⟧) := by
    apply mul_left_cancel₀ (X_ne_zero (R := ℝ))
    rw [← hB, planarCoeff_eq_sum_descriptionTrees hs]
    congr 1
    rw [← Polynomial.coe_compRingHom_apply, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum,
      map_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    simp
  have h2 : B = B' := by
    have h3 := congrArg (fun p : Polynomial ℝ ↦ p.comp (-Polynomial.X))
      (Polynomial.coe_injective ℝ h1)
    simpa [Polynomial.comp_assoc] using h3
  rw [h2, Polynomial.finsetSum_coeff, card_filter]
  push_cast
  refine sum_congr rfl fun t ht ↦ ?_
  obtain ⟨l, f, rfl, hf, rfl, -, -⟩ := mem_descriptionTrees.mp ht
  have h4 := PlaneForest.one_le_stat hf
  have h5 : (PlaneForest.cons (2 + f.labelSum) f .nil).stat = f.stat + 1 := by
    rw [PlaneForest.stat_cons _ _ _ (by omega) le_rfl]
    simp only [ite_true, PlaneForest.stat, PlaneForest.leaves, PlaneForest.maximal]
    omega
  rw [Polynomial.coeff_X_pow, h5]
  congr 1
  exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩

end LGT.OneLink
