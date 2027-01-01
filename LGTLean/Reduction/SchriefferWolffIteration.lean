/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.Conservation
import LGTLean.Net.LocalSchriefferWolff.Solutions
import LGTLean.Reduction.SchriefferWolff

/-!
# The second-order effective Hamiltonian as the first step of the iteration

`LGTLean.Reduction.SchriefferWolff` computes, for `λ N + H` with `exp (2 π i N) = 1`, the effective
Hamiltonian `λ N + 𝒟(H) + T₂` with `T₂ = 𝒟(½ [S, H + 𝒟(H)])`, `S = λ⁻¹ 𝒮(H)`. The iteration of
`LGTLean.Net.LocalSchriefferWolff.Iteration` produces the effective Hamiltonians `λ N + D_n` at all
orders. Here it is shown that the two agree to second order: the terms of `D_1 - 𝒟(H)` of first
order in `λ⁻¹` add up to `T₂`, and with `D = 𝒟(H)`, `V = H - D` and `r = 2 π ‖V‖_κ / (λ κ)`
```
‖D_1 - (𝒟(H) + T₂)‖ ≤ |V| r² / (1 - r) (‖D‖_κ + ‖V‖_κ),
```
of second order in `λ⁻¹` per site. The two transformations are not equal: the second rotation of
the former file removes only the terms of first order in `λ⁻¹`, that of the iteration all of `V_1`.
The bound of the former file has the smaller constants for terms that each fail to commute with at
most `z` others; the present one holds for potentials with exponentially decaying terms.

This file mentions no gauge theory and belongs in QICLean.

Source: `T₂` is the second-order term of arXiv:1105.0675, section on the local Schrieffer–Wolff
transformation, lines 1799–2145; the iteration is that of arXiv:1509.05386, lines 922–1082 and
1236–1300.

## Main results

* `ManyBody.CommutatorSolution.linTerms_total` — the first-order terms add up to `½ [S, H + 𝒟(H)]`.
* `ManyBody.CommutatorSolution.norm_total_diagPot_one_sub_le` — the bound.
-/

open Finset NormedSpace

namespace ManyBody

open Potential LGT

namespace CommutatorSolution

open LocalSplitting

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*}

section General

variable [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {𝔄 : LocalNet ℂ V A} {N : A}
  {c : ℝ} (C : CommutatorSolution 𝔄 (fun _ ↦ N) c) {lam : ℝ}

/-- The terms of `W` linear in the generator, `[Q, D] + ½ [Q, V]`. -/
noncomputable def linTerms (lam : ℝ) (D Ψ : Finset V → A) : Finset V → A :=
  adPot (C.gen lam Ψ) D + (1 / 2 : ℝ) • adPot (C.gen lam Ψ) Ψ

omit [Fintype V] in
private theorem adSeries_eq_linear {a : ℕ → ℝ} (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹)
    (h0 : a 0 = 0) (Q Φ : Finset V → A) :
    adSeries a Q Φ = a 1 • adPot Q Φ + adSeries (fun m ↦ if m < 2 then 0 else a m) Q Φ := by
  have hb : ∀ m, |if m < 2 then 0 else a m| ≤ (m.factorial : ℝ)⁻¹ := fun m ↦ by
    split_ifs
    · simp
    · exact ha m
  have h1 : HasSum (fun m : ℕ ↦ (if m = 1 then a 1 else 0) • (adPot Q)^[m] Φ)
      (a 1 • adPot Q Φ) := by
    refine (hasSum_ite_eq (1 : ℕ) (a 1 • adPot Q Φ)).congr_fun fun m ↦ ?_
    split_ifs with hm
    · simp [hm]
    · simp
  have h2 := h1.add (hasSum_adSeries hb Q Φ)
  refine (hasSum_adSeries ha Q Φ).unique (h2.congr_fun fun m ↦ ?_)
  rw [← add_smul]
  congr 1
  match m with
  | 0 => simp [h0]
  | 1 => simp
  | m + 2 => simp

omit [Fintype V] in
/-- **The new terms to first order in the generator**: with `r = 4 c e^{-κ'} ‖V‖_κ / (λ (κ - κ'))`,
`‖W - ([Q, D] + ½ [Q, V])‖_{κ'} ≤ r² / (1 - r) (‖D‖_κ + ‖V‖_κ)`. -/
theorem localNorm_newTerms_sub_le (hl : 0 < lam) {κ κ' : ℝ} (hκ' : 0 ≤ κ') (h : κ' < κ)
    (D Ψ : Finset V → A) (hr : stepRate c lam κ κ' * localNorm κ Ψ < 1)
    (hD : HasFiniteNorm κ D := by finite_norm) (hΨ : HasFiniteNorm κ Ψ := by finite_norm) :
    localNorm κ' (C.newTerms lam D Ψ - C.linTerms lam D Ψ) ≤
      (stepRate c lam κ κ' * localNorm κ Ψ) ^ 2 / (1 - stepRate c lam κ κ' * localNorm κ Ψ) *
        (localNorm κ D + localNorm κ Ψ) := by
  set Q := C.gen lam Ψ with hQ
  have ha : ∀ m : ℕ, |if m = 0 then (0 : ℝ) else (m.factorial : ℝ)⁻¹| ≤ (m.factorial : ℝ)⁻¹ :=
    fun m ↦ by
      split_ifs
      · simp
      · exact abs_inv_factorial_le m
  have hb : ∀ a : ℕ → ℝ, (∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) →
      ∀ m, |if m < 2 then 0 else a m| ≤ (m.factorial : ℝ)⁻¹ := fun a ha m ↦ by
    split_ifs
    · simp
    · exact ha m
  have e1 : C.newTerms lam D Ψ - C.linTerms lam D Ψ =
      adSeries (fun m ↦ if m < 2 then 0 else if m = 0 then (0 : ℝ) else (m.factorial : ℝ)⁻¹) Q D +
        adSeries (fun m ↦ if m < 2 then 0 else gapCoeff m) Q Ψ := by
    rw [newTerms, linTerms, ← hQ, conjPot_sub, adSeries_eq_linear ha (by simp),
      adSeries_eq_linear abs_gapCoeff_le gapCoeff_zero]
    have h2 : gapCoeff 1 = 1 / 2 := by norm_num [gapCoeff, Nat.factorial]
    rw [h2]
    simp only [one_ne_zero, ite_false, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
    abel
  have hQf : HasFiniteNorm κ (C.gen lam Ψ) := (C.normLE_gen hl hΨ.normLE .one).hasFiniteNorm
  have hr' : 4 * Real.exp (-κ') * localNorm κ (C.gen lam Ψ) / (κ - κ') ≤
      stepRate c lam κ κ' * localNorm κ Ψ := by
    have hδ : 0 < κ - κ' := sub_pos.mpr h
    refine le_trans ?_ (rate_gen_eq c lam κ κ' (localNorm κ Ψ)).le
    gcongr
    exact C.localNorm_gen_le hl κ Ψ
  have hz : ∀ a : ℕ → ℝ, ∀ m < 2, (if m < 2 then 0 else a m) = 0 := fun a m hm ↦ ite_eq_left hm
  have e2 := NormLE.adSeries_pow (hb _ ha) (hz _) (hQf.normLE .one) (hD.normLE .one) .one hκ' h
    hr' hr
  have e3 := NormLE.adSeries_pow (hb _ abs_gapCoeff_le) (hz _) (hQf.normLE .one) (hΨ.normLE .one)
    .one hκ' h hr' hr
  rw [e1, mul_add]
  have hr0 : 0 ≤ (stepRate c lam κ κ' * localNorm κ Ψ) ^ 2 /
      (1 - stepRate c lam κ κ' * localNorm κ Ψ) := div_nonneg (sq_nonneg _) (sub_pos.mpr hr).le
  exact (e2.add e3 .one).localNorm_le (add_nonneg (mul_nonneg hr0 (localNorm_nonneg _ _))
    (mul_nonneg hr0 (localNorm_nonneg _ _)))

end General

variable [CStarAlgebra A] {𝔄 : LocalNet ℂ V A} {N : A} (hN : IsSelfAdjoint N)
  (hper : exp ((2 * Real.pi) • (Complex.I • N)) = 1) (hloc : IsLocallyGenerated 𝔄 N)
  (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A)) {H : Finset V → A} (hH : IsLocal 𝔄 H) {lam : ℝ}

include hH in
/-- **The linear terms of the first step add up to** `½ [S, H + 𝒟(H)]`, `S = λ⁻¹ 𝒮(H)`. -/
theorem linTerms_total :
    total ((periodic hN hper hloc hcl).linTerms lam ((periodic hN hper hloc hcl).diagPot lam H 0)
      ((periodic hN hper hloc hcl).offDiagPot lam H 0)) =
      SchriefferWolff.pairTerm N (total H) (total H) lam := by
  set C := periodic hN hper hloc hcl with hC
  have hD := C.isLocal_diagPot (lam := lam) hcl hH 0
  have hΨ := C.isLocal_offDiagPot (lam := lam) hcl hH 0
  have hQ : IsLocal 𝔄 (C.gen lam (C.offDiagPot lam H 0)) := C.isLocal_genPot hcl hH 0
  have h1 : total (C.gen lam (C.offDiagPot lam H 0)) =
      SchriefferWolff.generator N (total H) lam := by
    rw [SchriefferWolff.generator, total, total, map_sum, smul_sum]
    refine sum_congr rfl fun Z _ ↦ ?_
    have h2 : C.prim Z (C.diag Z (H Z)) = 0 :=
      PeriodicAverage.primitive_of_commute (C.commute_diag (Subset.refl Z) (hH Z)).symm
    rw [gen, offDiagPot_zero, map_sub, h2, sub_zero]
    rfl
  have h2 : total (C.diagPot lam H 0) = PeriodicAverage.average N (total H) := by
    rw [total, total, map_sum]
    rfl
  have h3 : total (C.offDiagPot lam H 0) = total H - PeriodicAverage.average N (total H) := by
    rw [← h2]
    simp only [total, offDiagPot_zero, diagPot_zero, sum_sub_distrib]
  have h4 : total ((1 / 2 : ℝ) • adPot (C.gen lam (C.offDiagPot lam H 0))
      (C.offDiagPot lam H 0)) = (1 / 2 : ℝ) • total (adPot (C.gen lam (C.offDiagPot lam H 0))
        (C.offDiagPot lam H 0)) := by
    simp only [total, Pi.smul_apply, smul_sum]
  rw [linTerms, total_add, h4, total_adPot hQ hD, total_adPot hQ hΨ, h1, h2, h3,
    SchriefferWolff.pairTerm]
  generalize SchriefferWolff.generator N (total H) lam = S
  generalize PeriodicAverage.average N (total H) = D
  have h5 : ⁅S, D⁆ = (1 / 2 : ℝ) • ⁅S, D⁆ + (1 / 2 : ℝ) • ⁅S, D⁆ := by
    rw [← add_smul]
    norm_num
  rw [h5, ← smul_add, ← smul_add]
  congr 1
  simp only [Ring.lie_def]
  noncomm_ring

include hH in
/-- **The first step of the iteration is the second-order effective Hamiltonian** up to terms of
second order in `λ⁻¹`: with `r = 2 π ‖V‖_κ / (λ κ) < 1`,
`‖D_1 - (𝒟(H) + T₂)‖ ≤ |V| r² / (1 - r) (‖D‖_κ + ‖V‖_κ)`. -/
theorem norm_total_diagPot_one_sub_le (hl : 0 < lam) {κ : ℝ} (hκ : 0 < κ)
    (hr : 2 * Real.pi / (lam * κ) *
      localNorm κ (fun Z ↦ H Z - PeriodicAverage.average N (H Z)) < 1) :
    ‖total ((periodic hN hper hloc hcl).diagPot lam H 1) -
        (PeriodicAverage.average N (total H) + SchriefferWolff.secondOrder N (total H) lam)‖ ≤
      Fintype.card V * ((2 * Real.pi / (lam * κ) *
          localNorm κ (fun Z ↦ H Z - PeriodicAverage.average N (H Z))) ^ 2 /
        (1 - 2 * Real.pi / (lam * κ) *
          localNorm κ (fun Z ↦ H Z - PeriodicAverage.average N (H Z))) *
        (localNorm κ (fun Z ↦ PeriodicAverage.average N (H Z)) +
          localNorm κ (fun Z ↦ H Z - PeriodicAverage.average N (H Z)))) := by
  set C := periodic hN hper hloc hcl with hC
  have hrate : stepRate (Real.pi / 2) lam κ 0 = 2 * Real.pi / (lam * κ) := by
    rw [stepRate, neg_zero, Real.exp_zero, sub_zero]
    ring
  set D := C.diagPot lam H 0 with hD
  set Ψ := C.offDiagPot lam H 0 with hΨ
  set T := C.newTerms lam D Ψ - C.linTerms lam D Ψ with hT
  have h1 : total (C.diagPot lam H 1) - (PeriodicAverage.average N (total H) +
      SchriefferWolff.secondOrder N (total H) lam) = PeriodicAverage.average N (total T) := by
    have h2 : total (C.diagPot lam H 1) =
        PeriodicAverage.average N (total H) +
          PeriodicAverage.average N (total (C.newTerms lam D Ψ)) := by
      rw [diagPot_succ, total_add]
      simp only [total, map_sum]
      rfl
    rw [h2, SchriefferWolff.secondOrder, ← linTerms_total hN hper hloc hcl hH,
      add_sub_add_left_eq_sub, ← map_sub, ← total_sub]
  have h0 : T ∅ = 0 := by
    have hz : ∀ (a : ℕ → ℝ) (Φ : Finset V → A), (∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) → a 0 = 0 →
        adSeries a (C.gen lam Ψ) Φ ∅ = 0 := fun a Φ ha ha0 ↦ by
      rw [← (hasSum_adSeries_apply ha (C.gen lam Ψ) Φ ∅).tsum_eq]
      refine (tsum_congr fun m ↦ ?_).trans tsum_zero
      cases m with
      | zero => rw [ha0, zero_smul]
      | succ m => rw [Function.iterate_succ_apply', adPot_empty, smul_zero]
    rw [hT, newTerms, linTerms, conjPot_sub]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, adPot_empty, smul_zero, add_zero]
    rw [hz _ _ (fun m ↦ by
      split_ifs
      · simp
      · exact abs_inv_factorial_le m) (by simp), hz _ _ abs_gapCoeff_le gapCoeff_zero]
    simp
  rw [h1]
  refine (PeriodicAverage.norm_average_le _ hN).trans ((norm_total_le h0).trans ?_)
  have h2 := C.localNorm_newTerms_sub_le hl le_rfl hκ D Ψ (by rw [hrate]; exact hr)
  rw [hrate] at h2
  exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)

end CommutatorSolution

end ManyBody
