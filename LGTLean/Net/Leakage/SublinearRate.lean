/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.LinearMonomial

/-!
# Rates `χ (F + 1)^r`, `r < 1`, as linear rates

Let `H` change a function `F ≥ 0` of the configurations at most by one per matrix element, with the
rate `∑_j |H_jk| |F_j - F_k| ≤ χ (F_k + 1)^r`, `0 ≤ r < 1`. For every `γ > 0`
```
χ (F + 1)^r ≤ γ (F + 1) + χ (χ / γ)^(r / (1 - r)) ,
```
so that the theorems for linear rates (`LGTLean/Net/Leakage/LinearRate.lean`,
`LinearTruncation.lean`) apply for every `γ`. With `γ = 1 / |t|` the exponential `e^{γ |t|}` is a
constant, and for a state with `F ≤ ℓ` the part of `U(t) x` with `F ≥ Λ` has norm at most `ε ‖x‖` if
```
Λ ≥ 3 ℓ + 2 + 2 (χ |t|)^(1 / (1 - r)) + 3 log (1/ε)
```
(`ManyBody.IsLinearRate.leakage_le_of_cutoff_rpow`). For `r = 1/2`, a coupling linear in creation
and annihilation operators, the cutoff grows with the square of the time. The error of the truncated
evolution is at most `ε ‖x‖` for
`Λ ≥ 6 (ℓ + 2 + (χ |t|)^(1 / (1 - r)) + log (4 N (1 + c |t|) / (3 ε)))`, with `N` cutoffs
(`ManyBody.IsLinearRate.truncation_le_rpow`). For a sum of monomial operators see
`ManyBody.IsGeneratedBy.leakage_of_adjointPairs_rpow` and
`ManyBody.IsGeneratedBy.truncation_of_adjointPairs_rpow`.

*Comparison.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`,
`eq:m_truncation_threshold_scaling_state` (lines 253–256) and
`eq:m_truncation_threshold_scaling_hamiltonian` (lines 270–273), have
`Λ^(1-r) = Λ₀^(1-r) + Õ((χ T + 1) polylog(1/ε))`, with `N/ε` in place of `1/ε` for the truncated
Hamiltonian and without explicit constants. So the power `(χ T)^(1/(1-r))` of the time is the same.
Here the logarithm of `1/ε` is added to the power of the time and is not multiplied with it, the
constants are explicit, and `H` needs no decomposition into a part that preserves the quantum
number and a part that changes it: only the sums of the matrix elements enter. On the other hand
the coefficient of `ℓ` is `3` here, and `1` in `ManyBody.UnitaryFlow.IsEvolution.leakage_long_time`,
which needs the decomposition. By their example `H = b + b†` (line 261) the power is optimal for
`r = 1/2`.

This file mentions no gauge theory and belongs in QICLean. The statements are not taken from a
source.
-/

open LGT
open scoped lp

noncomputable section

namespace ManyBody

/-- **A power below the first is bounded by linear functions**:
`χ y^r ≤ γ y + χ (χ / γ)^(r / (1 - r))` for `0 ≤ r < 1` and `γ > 0`. -/
theorem mul_rpow_le_linear {χ r γ y : ℝ} (hχ : 0 ≤ χ) (hr0 : 0 ≤ r) (hr1 : r < 1) (hγ : 0 < γ)
    (hy : 0 ≤ y) : χ * y ^ r ≤ γ * y + χ * (χ / γ) ^ (r / (1 - r)) := by
  have h1r : 0 < 1 - r := by linarith
  have hq : 0 ≤ χ / γ := div_nonneg hχ hγ.le
  by_cases h : y ^ (1 - r) ≤ χ / γ
  · have h1 : y ^ r ≤ (χ / γ) ^ (r / (1 - r)) := by
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hy _) h (div_nonneg hr0 h1r.le)
      rwa [← Real.rpow_mul hy, mul_div_cancel₀ _ h1r.ne'] at h2
    exact (mul_le_mul_of_nonneg_left h1 hχ).trans (le_add_of_nonneg_left (by positivity))
  · rw [not_le, div_lt_iff₀ hγ] at h
    have h2 : y ^ (1 - r) * y ^ r = y := by
      rw [← Real.rpow_add' hy (by norm_num), sub_add_cancel, Real.rpow_one]
    have h3 := mul_le_mul_of_nonneg_right h.le (Real.rpow_nonneg hy r)
    have h4 : γ * (y ^ (1 - r) * y ^ r) = γ * y := by rw [h2]
    have h5 : 0 ≤ χ * (χ / γ) ^ (r / (1 - r)) := by positivity
    linarith

/-- The constants of the linear rate with `γ = 1 / T`. -/
private theorem rpow_const_eq {χ r T : ℝ} (hχ : 0 ≤ χ) (hr1 : r < 1) (hT : 0 < T) :
    (1 / T + χ * (χ / (1 / T)) ^ (r / (1 - r))) / (1 / T) = 1 + (χ * T) ^ (1 / (1 - r)) := by
  have h1r : 0 < 1 - r := by linarith
  have h1 : (χ * T) ^ (1 / (1 - r)) = χ * T * (χ * T) ^ (r / (1 - r)) := by
    rcases (mul_nonneg hχ hT.le).eq_or_lt with h | h
    · rw [← h, zero_mul, Real.zero_rpow (one_div_pos.mpr h1r).ne']
    · conv_rhs => rw [← Real.rpow_one (χ * T), ← Real.rpow_mul h.le, ← Real.rpow_add h]
      congr 1
      field_simp
      ring
  rw [h1, div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one]
  field_simp

/-- At the time zero a state inside the cutoff has no leakage. -/
private theorem leakage_zero {κ : Type*} {U : UnitaryFlow ℓ²(κ, ℂ)} {ℓ Λ ε : ℝ} {f : κ → ℝ}
    {x : ℓ²(κ, ℂ)} (hx : x ∈ cutoffSpace fun k ↦ f k ≤ ℓ) {P : κ → Prop}
    (hP : ∀ k, ¬P k → Λ ≤ f k) (hε : 0 ≤ ε) (hΛ : ℓ < Λ) :
    ‖U 0 x - (cutoffSpace P).starProjection (U 0 x)‖ ≤ ε * ‖x‖ := by
  rw [U.map_zero, Submodule.starProjection_eq_self_iff.mpr (show x ∈ cutoffSpace P from
    fun k hk ↦ hx k (not_le.mpr (hΛ.trans_le (hP k hk)))), sub_self, norm_zero]
  positivity

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {H : Module.End ℂ M} {U U' : UnitaryFlow ℓ²(κ, ℂ)} {χ r : ℝ}

/-- **A sublinear rate is a family of linear rates**: if
`∑_j a_{ji} |F_j - F_i| ≤ χ (F_i + 1)^r` with `0 ≤ r < 1`, then `H` changes `F` at the rate
`γ (F + 1) + χ (χ / γ)^(r / (1 - r))` for every `γ > 0`. -/
theorem IsLinearRate.of_rpow {B : Type*} {π : κ → B} {F : B → ℝ} {a : B → B → ℝ} {γ₀ β₀ : ℝ}
    (h : IsLinearRate b H π F a γ₀ β₀) (hχ : 0 ≤ χ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hF : ∀ i (s : Finset B), ∑ j ∈ s, a j i * |F j - F i| ≤ χ * (F i + 1) ^ r) {γ : ℝ}
    (hγ : 0 < γ) : IsLinearRate b H π F a γ (γ + χ * (χ / γ) ^ (r / (1 - r))) :=
  { h with
    sum_le := fun i s ↦ by
      have h1 := mul_rpow_le_linear hχ hr0 hr1 hγ (by linarith [h.nonneg i] : 0 ≤ F i + 1)
      linarith [hF i s] }

/-! ### The leakage -/

section Leakage

/-- **The cutoff for a rate `χ (F + 1)^r`, `r < 1`.** Let `U` be generated by `H`, whose closure is
self-adjoint, let `F ≤ ℓ` in the state `x`, and let `F ≥ Λ` outside `P`. If
`Λ ≥ 3 ℓ + 2 + 2 (χ |t|)^(1/(1-r)) + 3 log (1/ε)`, `ε ≤ 1`, then the part of `U(t) x` outside `P`
has norm at most `ε ‖x‖`. The hypothesis on the rate is that of `ManyBody.IsLinearRate.of_rpow`. -/
theorem IsLinearRate.leakage_le_of_cutoff_rpow {B : Type*} {π : κ → B} {F : B → ℝ}
    {a : B → B → ℝ} (h : ∀ γ > 0, IsLinearRate b H π F a γ (γ + χ * (χ / γ) ^ (r / (1 - r))))
    (hχ : 0 ≤ χ) (hr1 : r < 1) (hU : IsGeneratedBy b U H)
    (hH : IsSelfAdjoint (operatorOn (toL2 b) H).closure) {ℓ Λ : ℝ} {x : ℓ²(κ, ℂ)}
    (hx : x ∈ cutoffSpace fun k ↦ F (π k) ≤ ℓ) {P : κ → Prop} (hP : ∀ k, ¬P k → Λ ≤ F (π k))
    (hℓ : 0 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {t : ℝ}
    (hΛ : 3 * ℓ + 2 + 2 * (χ * |t|) ^ (1 / (1 - r)) + 3 * Real.log (1 / ε) ≤ Λ) :
    ‖U t x - (cutoffSpace P).starProjection (U t x)‖ ≤ ε * ‖x‖ := by
  have h1 : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg (by rw [one_div]; exact (one_le_inv₀ hε).mpr hε1)
  have h2 : 0 ≤ (χ * |t|) ^ (1 / (1 - r)) := by positivity
  rcases eq_or_ne t 0 with rfl | ht
  · exact leakage_zero hx hP hε.le (by linarith)
  have hT : 0 < |t| := abs_pos.mpr ht
  have hγ : 0 < 1 / |t| := one_div_pos.mpr hT
  refine (h _ hγ).leakage_le_of_cutoff hγ.le (by positivity) hU hH hx hP hγ hε (by linarith) ?_
  rw [rpow_const_eq hχ hr1 hT, one_div_mul_cancel hT.ne']
  have h3 := Real.exp_one_lt_d9.le
  have h4 := mul_le_mul_of_nonneg_right
    (show 13 / 12 * Real.exp 1 ≤ 3 by norm_num at h3 ⊢; linarith)
    (by positivity : 0 ≤ ℓ + (1 + (χ * |t|) ^ (1 / (1 - r))) + Real.log (1 / ε))
  linarith

section Pairs

variable {J : Type*} [Fintype J] {ω : κ → ℝ} {A A' : J → Module.End ℂ M} {a a' : J → κ → ℂ}
  {σ σ' : J → κ → κ} (h : ∀ j, IsAdjointPair b (A j) (A' j) (a j) (a' j) (σ j) (σ' j))
include h

/-- **Leakage for a Hamiltonian with monomial terms whose rate grows sublinearly.** Let `F ≥ 0` be
a function of the configurations that every term changes at most by one, with the rate
`∑_j (|a_j| |F ∘ σ_j - F| + |a'_j| |F ∘ σ'_j - F|) ≤ χ (F + 1)^r`, `0 ≤ r < 1`. If `F ≤ ℓ` in the
state `x`, `F ≥ Λ` outside `P` and `Λ ≥ 3 ℓ + 2 + 2 (χ |t|)^(1/(1-r)) + 3 log (1/ε)`, `ε ≤ 1`, then
the part of `U(t) x` outside `P` has norm at most `ε ‖x‖`. -/
theorem IsGeneratedBy.leakage_of_adjointPairs_rpow
    (hU : IsGeneratedBy b U (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j)))
    (hH : IsSelfAdjoint (operatorOn (toL2 b)
      (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j))).closure)
    {F : κ → ℝ} (h0 : ∀ k, 0 ≤ F k) (h1 : ∀ j k, a j k ≠ 0 → |F (σ j k) - F k| ≤ 1)
    (hχ : 0 ≤ χ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h2 : ∀ k, ∑ j, (‖a j k‖ * |F (σ j k) - F k| + ‖a' j k‖ * |F (σ' j k) - F k|) ≤
      χ * (F k + 1) ^ r) {ℓ Λ : ℝ} {x : ℓ²(κ, ℂ)} (hx : x ∈ cutoffSpace fun k ↦ F k ≤ ℓ)
    {P : κ → Prop} (hP : ∀ k, ¬P k → Λ ≤ F k) (hℓ : 0 ≤ ℓ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {t : ℝ} (hΛ : 3 * ℓ + 2 + 2 * (χ * |t|) ^ (1 / (1 - r)) + 3 * Real.log (1 / ε) ≤ Λ) :
    ‖U t x - (cutoffSpace P).starProjection (U t x)‖ ≤ ε * ‖x‖ :=
  IsLinearRate.leakage_le_of_cutoff_rpow (fun γ hγ ↦ IsLinearRate.of_adjointPairs h h0 h1 fun k ↦ by
    have h3 := mul_rpow_le_linear hχ hr0 hr1 hγ (by linarith [h0 k] : 0 ≤ F k + 1)
    linarith [h2 k]) hχ hr1 hU hH hx hP hℓ hε hε1 hΛ

end Pairs

end Leakage

/-! ### The error of the truncated evolution -/

section Truncation

variable {I : Type*} [Fintype I] [Nonempty I]

/-- The condition of the theorems for linear rates, with `γ = 1 / T`. -/
private theorem rpow_cutoff_le {T ℓ Λ c ε : ℝ} (hT : 0 < T) (hχ : 0 ≤ χ) (hr1 : r < 1)
    (hℓ : 0 ≤ ℓ) (hc : 0 ≤ c) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hΛ : 6 * (ℓ + 2 + (χ * T) ^ (1 / (1 - r)) +
      Real.log (4 * Fintype.card I * (1 + c * T) / (3 * ε))) ≤ Λ) :
    0 ≤ Λ ∧ 13 / 6 * Real.exp (1 / T * T) *
      (ℓ + (1 / T + χ * (χ / (1 / T)) ^ (r / (1 - r))) / (1 / T) + 1 / T * T +
        Real.log (4 * Fintype.card I * (1 + c * T) / (3 * ε))) ≤
      Λ + (1 / T + χ * (χ / (1 / T)) ^ (r / (1 - r))) / (1 / T) := by
  have hN : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos (α := I)
  have h1 : 0 ≤ Real.log (4 * Fintype.card I * (1 + c * T) / (3 * ε)) := by
    refine Real.log_nonneg ((one_le_div (by positivity)).mpr ?_)
    nlinarith [mul_nonneg hc hT.le]
  have h2 : 0 ≤ (χ * T) ^ (1 / (1 - r)) := by positivity
  refine ⟨le_trans (by positivity) hΛ, ?_⟩
  rw [rpow_const_eq hχ hr1 hT, one_div_mul_cancel hT.ne']
  have h3 := Real.exp_one_lt_d9.le
  have h4 := mul_le_mul_of_nonneg_right
    (show 13 / 6 * Real.exp 1 ≤ 6 by norm_num at h3 ⊢; linarith)
    (by positivity : 0 ≤ ℓ + (1 + (χ * T) ^ (1 / (1 - r))) + 1 +
      Real.log (4 * Fintype.card I * (1 + c * T) / (3 * ε)))
  linarith

variable {p : κ → Prop} [DecidablePred p] {P : I → κ → Prop} [∀ i, DecidablePred (P i)]

/-- **The truncation error for rates `χ (F_i + 1)^r`, `r < 1`.** In the setting of
`ManyBody.IsLinearRate.truncation_le` let the functions `F_i` have the rates `χ (F_i + 1)^r`. If
`Λ ≥ 6 (ℓ + 2 + (χ |t|)^(1/(1-r)) + log (4 |I| (1 + c |t|) / (3 ε)))`, then
`‖e^{-itH} x - e^{-it p H p} x‖ ≤ ε ‖x‖`. -/
theorem IsLinearRate.truncation_le_rpow {B : I → Type*} {π : ∀ i, κ → B i} {F : ∀ i, B i → ℝ}
    {a : ∀ i, B i → B i → ℝ} {C : I → ℝ} {ℓ Λ c ε : ℝ}
    (h : ∀ i, ∀ γ > 0, IsLinearRate b H (π i) (F i) (a i) γ (γ + χ * (χ / γ) ^ (r / (1 - r))))
    (hχ : 0 ≤ χ) (hr1 : r < 1) (hU : IsGeneratedBy b U H)
    (hH : IsSelfAdjoint (operatorOn (toL2 b) H).closure)
    (hU' : IsGeneratedBy b U' (cutoffEnd b p * H * cutoffEnd b p))
    (hp : ∀ k, (∀ i, P i k) → p k) (hP : ∀ i k, ¬P i k → Λ ≤ F i (π i k)) (hC0 : ∀ i, 0 ≤ C i)
    (hC : ∀ x, ‖toL2 b ((cutoffEnd b p * H * cutoffEnd b fun k ↦ ¬p k) x)‖ ≤
      ∑ i, C i * ‖toL2 b x - toL2 b (cutoffEnd b (P i) x)‖) (hc : 0 ≤ c)
    (hCc : ∀ i, C i ≤ c * (Λ + 1)) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, x ∈ cutoffSpace fun k ↦ F i (π i k) ≤ ℓ) (hxp : x ∈ cutoffSpace p) (hℓ : 0 ≤ ℓ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {t : ℝ}
    (hΛ : 6 * (ℓ + 2 + (χ * |t|) ^ (1 / (1 - r)) +
      Real.log (4 * Fintype.card I * (1 + c * |t|) / (3 * ε))) ≤ Λ) :
    ‖U t x - U' t x‖ ≤ ε * ‖x‖ := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [U.map_zero, U'.map_zero, sub_self, norm_zero]
    positivity
  have hT : 0 < |t| := abs_pos.mpr ht
  have hγ : 0 < 1 / |t| := one_div_pos.mpr hT
  obtain ⟨h1, h2⟩ := rpow_cutoff_le (I := I) hT hχ hr1 hℓ hc hε hε1 hΛ
  exact IsLinearRate.truncation_le (fun i ↦ h i _ hγ) hγ (by positivity) hU hH hU' hp hP hC0 hC hc
    hCc hx hxp hℓ h1 hε hε1 h2

variable [DecidableEq I] {J : Type*} [Fintype J] {ω : κ → ℝ} {A A' : J → Module.End ℂ M}
  {a a' : J → κ → ℂ} {σ σ' : J → κ → κ}

omit [∀ i, DecidablePred (P i)] in
/-- **The truncation error for a Hamiltonian with monomial terms whose rates grow sublinearly.** In
the setting of `ManyBody.IsGeneratedBy.truncation_of_adjointPairs` let the rates be at most
`χ (F_i + 1)^r`, `0 ≤ r < 1`. If
`Λ ≥ 6 (ℓ + 2 + (χ |t|)^(1/(1-r)) + log (4 |I| (1 + c |t|) / (3 ε)))`, then
`‖e^{-itH} x - e^{-it p H p} x‖ ≤ ε ‖x‖`. -/
theorem IsGeneratedBy.truncation_of_adjointPairs_rpow
    (h : ∀ j, IsAdjointPair b (A j) (A' j) (a j) (a' j) (σ j) (σ' j))
    (hp : ∀ k, p k ↔ ∀ i, P i k) {S : J → Finset I}
    (hS : ∀ j k, a j k ≠ 0 → ∀ i ∉ S j, (P i (σ j k) ↔ P i k)) {C : J → ℝ} (hC0 : ∀ j, 0 ≤ C j)
    (hC : ∀ j k, p k ∨ p (σ j k) → ‖a j k‖ ≤ C j)
    (hU : IsGeneratedBy b U (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j)))
    (hH : IsSelfAdjoint (operatorOn (toL2 b)
      (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j))).closure)
    (hU' : IsGeneratedBy b U' (cutoffEnd b p *
      (diagonalEnd b (fun k ↦ (ω k : ℂ)) + ∑ j, (A j + A' j)) * cutoffEnd b p))
    {F : I → κ → ℝ} {ℓ Λ c ε : ℝ} (h0 : ∀ i k, 0 ≤ F i k)
    (h1 : ∀ i j k, a j k ≠ 0 → |F i (σ j k) - F i k| ≤ 1) (hχ : 0 ≤ χ) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (h2 : ∀ i k, ∑ j, (‖a j k‖ * |F i (σ j k) - F i k| + ‖a' j k‖ * |F i (σ' j k) - F i k|) ≤
      χ * (F i k + 1) ^ r) (hP : ∀ i k, ¬P i k → Λ ≤ F i k) (hc : 0 ≤ c)
    (hCc : ∀ i, ∑ j with i ∈ S j, 2 * C j ≤ c * (Λ + 1)) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, x ∈ cutoffSpace fun k ↦ F i k ≤ ℓ) (hℓ : 0 ≤ ℓ) (hε : 0 < ε) (hε1 : ε ≤ 1) {t : ℝ}
    (hΛ : 6 * (ℓ + 2 + (χ * |t|) ^ (1 / (1 - r)) +
      Real.log (4 * Fintype.card I * (1 + c * |t|) / (3 * ε))) ≤ Λ) :
    ‖U t x - U' t x‖ ≤ ε * ‖x‖ := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [U.map_zero, U'.map_zero, sub_self, norm_zero]
    positivity
  have hT : 0 < |t| := abs_pos.mpr ht
  have hγ : 0 < 1 / |t| := one_div_pos.mpr hT
  obtain ⟨h3, h4⟩ := rpow_cutoff_le (I := I) hT hχ hr1 hℓ hc hε hε1 hΛ
  refine IsGeneratedBy.truncation_of_adjointPairs h hp hS hC0 hC hU hH hU' h0 h1 (fun i k ↦ ?_) hγ
    (by positivity) hP hc hCc hx hℓ h3 hε hε1 h4
  have h5 := mul_rpow_le_linear hχ hr0 hr1 hγ (by linarith [h0 i k] : 0 ≤ F i k + 1)
  linarith [h2 i k]

end Truncation

end ManyBody

end
