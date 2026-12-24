/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.SecondOrder

/-!
# The fourth order of the local Schrieffer–Wolff transformation

Let `D_n` be the potentials of the effective Hamiltonian of the iterated transformation
(`LGTLean.Net.LocalSchriefferWolff.Iteration`) for a reduced solution of the commutator equation,
`D = 𝒟(H)`, `V = H - D` and `S = λ⁻¹ 𝒮(V)`. The potential
```
F(D, V) = 𝒟([S, V] / 2 + ad_S² (D / 2 + V / 3) + ad_S³ (D / 6 + V / 8) + [λ⁻¹ 𝒮(V'), V'] / 2),
V' = (1 - 𝒟) [S, D + V / 2],
```
contains the orders two to four in `1 / λ`, where the bracket of two potentials runs over the pairs
of regions that meet. For `n ≥ 2`, `λ ≥ n λ₀` and the energy `λ₀` of
`LGTLean.Net.LocalSchriefferWolff.Theorem`,
```
‖D_n - D - F(D, V)‖_{κ'} ≤ (1 / 20) n² (λ₀ / λ)⁴ ‖V‖_{κ₀},
```
per site and uniformly in the size of the system, which may be infinite.

Two facts are used. A step of the iteration changes the block-diagonal part only by a term that is
quadratic in the off-diagonal one, `‖D_{j+1} - D_j‖ ≤ (3 / 4) μ_j ‖V_j‖²`, since
`𝒟 [𝒮(X), 𝒟(Y)] = 0`; so the step `j`, with `V_j` of the order `λ^{-j}`, contributes from the order
`2 j + 1` on, and the first two steps contain the first four orders. And the series of commutators
of one step can be cut at any order.

**Neglecting a part of `D`.** If `D = D₁ + D₂` with `𝒟(D₂) = D₂`, the terms of `F` that contain
`D₂` are at most `(1 / 10) (λ₀ / λ)² ‖D₂‖`
(`ManyBody.CommutatorSolution.normLE_fourthPot_add_sub`): if the energies in `D₂` are of the fourth
order, `F(D₁, V)` can replace `F(D, V)`.

The file states no gauge theory and belongs in QICLean.

Source of the iteration: arXiv:1509.05386, lines 950–1050. The bounds here are ours.

## Main definitions

* `ManyBody.LocalSplitting.truncTerms` — the new terms of one step up to an order.
* `ManyBody.LocalSplitting.fourthPot` — the potential `F(D, V)`.

## Main results

* `ManyBody.CommutatorSolution.normLE_diag_newTerms` — the quadratic bound for one step.
* `ManyBody.CommutatorSolution.normLE_diagPot_sub_fourthPot` — the bound of the fourth order.
* `ManyBody.CommutatorSolution.normLE_fourthPot_add_sub` — neglecting a part of `D`.
-/

open Finset

namespace ManyBody

variable {V : Type*} [DecidableEq V] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

namespace Potential

theorem adPot_add_right (Q Φ Ψ : Finset V → A) : adPot Q (Φ + Ψ) = adPot Q Φ + adPot Q Ψ := by
  simpa using adPot_add_smul Q Φ Ψ 1

theorem adPot_sub_right (Q Φ Ψ : Finset V → A) : adPot Q (Φ - Ψ) = adPot Q Φ - adPot Q Ψ := by
  have h := adPot_add_smul Q Φ Ψ (-1)
  rwa [neg_one_smul, neg_one_smul, ← sub_eq_add_neg, ← sub_eq_add_neg] at h

omit [NormedAlgebra ℂ A] in
theorem adPot_sub_left (Q R Φ : Finset V → A) : adPot (Q - R) Φ = adPot Q Φ - adPot R Φ := by
  funext Z
  simp only [adPot, Pi.sub_apply, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  simp only [Ring.lie_def, sub_mul, mul_sub]
  abel

theorem iterate_adPot_add (Q Φ Ψ : Finset V → A) (m : ℕ) :
    (adPot Q)^[m] (Φ + Ψ) = (adPot Q)^[m] Φ + (adPot Q)^[m] Ψ := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, adPot_add_right]

/-- **A series of commutators without its first `k` terms.** -/
theorem adSeries_sub_sum [CompleteSpace A] {a : ℕ → ℝ} (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹)
    (Q Φ : Finset V → A) (k : ℕ) :
    adSeries a Q Φ - ∑ m ∈ range k, a m • (adPot Q)^[m] Φ =
      adSeries (fun m ↦ if m < k then 0 else a m) Q Φ := by
  have h0 : HasSum (fun m : ℕ ↦ (if m < k then a m else 0) • (adPot Q)^[m] Φ)
      (∑ m ∈ range k, a m • (adPot Q)^[m] Φ) := by
    have h : HasSum (fun m : ℕ ↦ (if m < k then a m else 0) • (adPot Q)^[m] Φ)
        (∑ m ∈ range k, (if m < k then a m else 0) • (adPot Q)^[m] Φ) :=
      hasSum_sum_of_ne_finset_zero fun m hm ↦ by
        rw [ite_eq_right (by simpa using hm), zero_smul]
    rwa [sum_congr rfl fun m hm ↦ by rw [ite_eq_left (mem_range.mp hm)]] at h
  have h := (hasSum_adSeries ha Q Φ).sub h0
  simp only [← sub_smul] at h
  refine h.tsum_eq.symm.trans (tsum_congr fun m ↦ ?_)
  by_cases hm : m < k <;> simp [hm]

end Potential

open Potential

namespace LocalSplitting

variable {𝔄 : LocalNet ℂ V A} {c M : ℝ} (C : LocalSplitting 𝔄 c M)

/-- **The new terms of one step up to the order `k`**,
`Σ_{1 ≤ m < k} (ad_S^m D / m! + (1 / m! - 1 / (m + 1)!) ad_S^m V)` with `S = λ⁻¹ 𝒮(V)`. -/
noncomputable def truncTerms (lam : ℝ) (D Ψ : Finset V → A) (k : ℕ) : Finset V → A :=
  ∑ m ∈ Ico 1 k, ((m.factorial : ℝ)⁻¹ • (adPot (C.gen lam Ψ))^[m] D +
    gapCoeff m • (adPot (C.gen lam Ψ))^[m] Ψ)

/-- `V' = (1 - 𝒟) [S, D + V / 2]`, the off-diagonal part after one step to second order. -/
noncomputable def middlePot (lam : ℝ) (D Ψ : Finset V → A) : Finset V → A :=
  fun Z ↦ C.truncTerms lam D Ψ 2 Z - C.diag Z (C.truncTerms lam D Ψ 2 Z)

/-- **The orders two to four of the effective Hamiltonian**, as a function of the block-diagonal
and the off-diagonal part of the perturbation. -/
noncomputable def fourthPot (lam : ℝ) (D Ψ : Finset V → A) : Finset V → A :=
  fun Z ↦ C.diag Z ((C.truncTerms lam D Ψ 4 +
    (1 / 2 : ℝ) • adPot (C.gen lam (C.middlePot lam D Ψ)) (C.middlePot lam D Ψ)) Z)

omit [DecidableEq V] in
theorem gen_sub (lam : ℝ) (Φ Ψ : Finset V → A) :
    C.gen lam (Φ - Ψ) = C.gen lam Φ - C.gen lam Ψ := by
  funext Z
  simp only [gen, Pi.sub_apply, map_sub, smul_sub]

variable {u : Finset V → ℝ} {lam κ κ' d v p : ℝ} {D Ψ Φ : Finset V → A}

theorem isLocal_truncTerms (hD : IsLocal 𝔄 D) (hΨ : IsLocal 𝔄 Ψ) (k : ℕ) :
    IsLocal 𝔄 (C.truncTerms lam D Ψ k) := fun Z ↦ by
  have hit : ∀ {Φ : Finset V → A}, IsLocal 𝔄 Φ → ∀ (r : ℝ) (m : ℕ),
      (r • (adPot (C.gen lam Ψ))^[m] Φ) Z ∈ 𝔄.region Z := fun {Φ} h r m ↦ by
    rw [Pi.smul_apply, ← Complex.coe_smul]
    refine (𝔄.region Z).smul_mem ?_ _
    have h1 : IsLocal 𝔄 ((adPot (C.gen lam Ψ))^[m] Φ) := by
      induction m with
      | zero => exact h
      | succ m ih => rw [Function.iterate_succ_apply']; exact (C.isLocal_gen hΨ).adPot ih
    exact h1 Z
  rw [truncTerms, Finset.sum_apply]
  exact sum_mem fun m _ ↦ add_mem (hit hD _ m) (hit hΨ _ m)

theorem isLocal_middlePot (hD : IsLocal 𝔄 D) (hΨ : IsLocal 𝔄 Ψ) :
    IsLocal 𝔄 (C.middlePot lam D Ψ) := fun Z ↦
  sub_mem (C.isLocal_truncTerms hD hΨ 2 Z) (C.diag_mem (C.isLocal_truncTerms hD hΨ 2 Z))

/-- The terms before the averages of `ManyBody.LocalSplitting.fourthPot` are local. -/
theorem isLocal_truncTerms_add (hD : IsLocal 𝔄 D) (hΨ : IsLocal 𝔄 Ψ) :
    IsLocal 𝔄 (C.truncTerms lam D Ψ 4 +
      (1 / 2 : ℝ) • adPot (C.gen lam (C.middlePot lam D Ψ)) (C.middlePot lam D Ψ)) := fun Z ↦ by
  refine add_mem (C.isLocal_truncTerms hD hΨ 4 Z) ?_
  rw [Pi.smul_apply, ← Complex.coe_smul]
  exact (𝔄.region Z).smul_mem ((C.isLocal_gen (C.isLocal_middlePot hD hΨ)).adPot
    (C.isLocal_middlePot hD hΨ) Z) _

/-- `F(D, V)` is a local potential. -/
theorem isLocal_fourthPot (hD : IsLocal 𝔄 D) (hΨ : IsLocal 𝔄 Ψ) :
    IsLocal 𝔄 (C.fourthPot lam D Ψ) := fun Z ↦ C.diag_mem (C.isLocal_truncTerms_add hD hΨ Z)

theorem truncTerms_two : C.truncTerms lam D Ψ 2 = adPot (C.gen lam Ψ) (D + (1 / 2 : ℝ) • Ψ) := by
  have h5 : gapCoeff 1 = 1 / 2 := by norm_num [gapCoeff, Nat.factorial]
  rw [truncTerms, adPot_add_smul]
  simp [h5]

section Bounds

variable [CompleteSpace A]

omit [CompleteSpace A] in
/-- `‖ad_S^m Φ‖_{κ'} ≤ m! (μ ‖Ψ‖_κ)^m ‖Φ‖_κ` for `S = λ⁻¹ 𝒮(Ψ)` and
`μ = 4 c e^{-κ'} / (λ (κ - κ'))`. -/
theorem normLE_iterate_adPot_gen (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ) (hΨ : NormLE κ Ψ v u)
    (hΦ : NormLE κ Φ p u) (hu : IsWeight u) (m : ℕ) :
    NormLE κ' ((adPot (C.gen lam Ψ))^[m] Φ)
      (m.factorial * (stepRate c lam κ κ' * v) ^ m * p) u := by
  have h1 := NormLE.iterate_adPot (C.normLE_gen hl hΨ hu) hΦ hu hκ' h m
  rwa [rate_gen_eq] at h1

omit [CompleteSpace A] in
theorem normLE_adPot_gen (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ) (hΨ : NormLE κ Ψ v u)
    (hΦ : NormLE κ Φ p u) (hu : IsWeight u) :
    NormLE κ' (adPot (C.gen lam Ψ) Φ) (stepRate c lam κ κ' * v * p) u := by
  simpa using C.normLE_iterate_adPot_gen hl hκ' h hΨ hΦ hu 1

/-- **The new terms of one step after the order `k`**: with `r = μ ‖V‖_κ < 1` they are at most
`r^k / (1 - r) (‖D‖_κ + ‖V‖_κ)`. -/
theorem normLE_newTerms_sub_truncTerms (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ)
    (hD : NormLE κ D d u) (hΨ : NormLE κ Ψ v u) (hu : IsWeight u)
    (hr1 : stepRate c lam κ κ' * v < 1) {k : ℕ} (hk : 0 < k) :
    NormLE κ' (C.newTerms lam D Ψ - C.truncTerms lam D Ψ k)
      ((stepRate c lam κ κ' * v) ^ k / (1 - stepRate c lam κ κ' * v) * (d + v)) u := by
  have hr := (rate_gen_eq c lam κ κ' v).le
  have hQ := C.normLE_gen hl hΨ hu
  have ha : ∀ {a : ℕ → ℝ}, (∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) →
      ∀ m, |if m < k then 0 else a m| ≤ (m.factorial : ℝ)⁻¹ := fun h m ↦ by
    split_ifs
    · rw [abs_zero]
      positivity
    · exact h m
  have h0 : ∀ a : ℕ → ℝ, ∀ m < k, (if m < k then 0 else a m) = 0 := fun a m hm ↦ ite_eq_left hm
  have h1 := NormLE.adSeries_pow (ha abs_inv_factorial_le) (h0 _) hQ hD hu hκ' h hr hr1
  have h2 := NormLE.adSeries_pow (ha abs_gapCoeff_le) (h0 _) hQ hΨ hu hκ' h hr hr1
  rw [← adSeries_sub_sum abs_inv_factorial_le] at h1
  rw [← adSeries_sub_sum abs_gapCoeff_le] at h2
  have h3 := h1.add h2 hu
  have h4 : C.newTerms lam D Ψ - C.truncTerms lam D Ψ k =
      adSeries (fun m ↦ (m.factorial : ℝ)⁻¹) (C.gen lam Ψ) D -
          ∑ m ∈ range k, (m.factorial : ℝ)⁻¹ • (adPot (C.gen lam Ψ))^[m] D +
        (adSeries gapCoeff (C.gen lam Ψ) Ψ -
          ∑ m ∈ range k, gapCoeff m • (adPot (C.gen lam Ψ))^[m] Ψ) := by
    rw [newTerms, conjPot, truncTerms, sum_add_distrib, sum_range_eq_add_Ico _ hk,
      sum_range_eq_add_Ico _ hk, gapCoeff_zero, zero_smul, zero_add]
    simp only [Function.iterate_zero, id_eq, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    abel
  rw [h4]
  exact h3.mono (le_of_eq (by ring))

omit [CompleteSpace A] in
/-- `Φ ↦ (1 - 𝒟) Φ` has norm at most `2 M`. -/
theorem normLE_sub_diag (hΦ : NormLE κ Φ p u) (hu : IsWeight u) :
    NormLE κ (fun Z ↦ Φ Z - C.diag Z (Φ Z)) (2 * M * p) u := by
  have hM := C.one_le
  refine hΦ.of_norm_le_mul (by positivity) hu fun Z ↦ ?_
  have h1 := C.norm_diag_le Z (Φ Z)
  have h2 := norm_sub_le (Φ Z) (C.diag Z (Φ Z))
  nlinarith [norm_nonneg (Φ Z)]

omit [CompleteSpace A] in
/-- `‖V'‖_{κ'} ≤ 2 M μ ‖V‖_κ (‖D‖_κ + ‖V‖_κ)`. -/
theorem normLE_middlePot (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ) (hD : NormLE κ D d u)
    (hΨ : NormLE κ Ψ v u) (hu : IsWeight u) :
    NormLE κ' (C.middlePot lam D Ψ) (2 * M * (stepRate c lam κ κ' * v * (d + v))) u := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact fun x ↦ hV.elim x
  refine C.normLE_sub_diag ?_ hu
  rw [truncTerms_two]
  refine C.normLE_adPot_gen hl hκ' h hΨ (hD.add ?_ hu) hu
  refine (hΨ.of_norm_le_mul (Ψ := (1 / 2 : ℝ) • Ψ) (c := 1) zero_le_one hu fun Z ↦ ?_).mono
    (one_mul v).le
  rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  nlinarith [norm_nonneg (Ψ Z)]

end Bounds

end LocalSplitting

namespace CommutatorSolution

open LocalSplitting

variable {𝔄 : LocalNet ℂ V A} {N : Finset V → A} {c M lam : ℝ} {H D Ψ : Finset V → A}
  {C : CommutatorSolution 𝔄 N c M} (hC : C.IsReduced)
include hC

/-- **`𝒟 [λ⁻¹ 𝒮(Ψ), D] = 0`** for potentials, if `𝒟(D) = D`. -/
theorem diag_adPot_gen (hD : IsLocal 𝔄 D) (hΨ : IsLocal 𝔄 Ψ) (hDd : ∀ Z, C.diag Z (D Z) = D Z)
    (Z : Finset V) : C.diag Z (adPot (C.gen lam Ψ) D Z) = 0 := by
  rw [adPot, map_sum]
  refine sum_eq_zero fun p hp ↦ ?_
  obtain ⟨-, -, hZ⟩ := mem_filter.mp hp
  have h2 : p.1 ⊆ Z := hZ ▸ subset_union_left
  have h3 : p.2 ⊆ Z := hZ ▸ subset_union_right
  change C.diag Z ⁅lam⁻¹ • C.prim p.1 (Ψ p.1), D p.2⁆ = 0
  rw [← prim_eq_of_subset hC h2 (hΨ _), ← hDd p.2, ← diag_eq_of_subset hC h3 (hD _), Ring.lie_def,
    smul_mul_assoc, mul_smul_comm, ← smul_sub, ← Ring.lie_def, ← Complex.coe_smul, map_smul,
    diag_lie_prim_diag hC (𝔄.mem_region_of_subset h2 (hΨ _))
      (𝔄.mem_region_of_subset h3 (hD _)), smul_zero]

variable [CompleteSpace A] {u : Finset V → ℝ} {κ κ' d v E : ℝ}

/-- **The block-diagonal part of the new terms of one step**: up to `𝒟 [S, V] / 2` it is at most
`M r² / (1 - r) (‖D‖ + ‖V‖)` with `r = μ ‖V‖`. -/
theorem normLE_diag_newTerms_sub (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ) (hD : IsLocal 𝔄 D)
    (hΨ : IsLocal 𝔄 Ψ) (hDd : ∀ Z, C.diag Z (D Z) = D Z) (hDn : NormLE κ D d u)
    (hΨn : NormLE κ Ψ v u) (hu : IsWeight u) (hr1 : stepRate c lam κ κ' * v < 1) :
    NormLE κ' (fun Z ↦ C.diag Z (C.newTerms lam D Ψ Z) -
        (1 / 2 : ℝ) • C.diag Z (adPot (C.gen lam Ψ) Ψ Z))
      (M * ((stepRate c lam κ κ' * v) ^ 2 / (1 - stepRate c lam κ κ' * v) * (d + v))) u := by
  refine (C.normLE_newTerms_sub_truncTerms hl hκ' h hDn hΨn hu hr1 two_pos).of_norm_le_mul
    (zero_le_one.trans C.one_le) hu fun Z ↦ ?_
  have h1 : C.diag Z (C.newTerms lam D Ψ Z) - (1 / 2 : ℝ) • C.diag Z (adPot (C.gen lam Ψ) Ψ Z) =
      C.diag Z ((C.newTerms lam D Ψ - C.truncTerms lam D Ψ 2) Z) := by
    rw [truncTerms_two, adPot_add_smul, Pi.sub_apply, map_sub, Pi.add_apply, map_add,
      diag_adPot_gen hC hD hΨ hDd, zero_add, Pi.smul_apply, ← Complex.coe_smul,
      ← Complex.coe_smul, map_smul]
  rw [h1]
  exact C.norm_diag_le _ _

/-- **A step changes the block-diagonal part by a quadratic term**: with
`μ = 4 M c e^{-κ'} / (λ (κ - κ'))`, `‖D‖ + ‖V‖ ≤ E` and `5 μ E ≤ 1`, the block-diagonal part of the
new terms is at most `(3 / 4) μ ‖V‖²`. -/
theorem normLE_diag_newTerms (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ) (hD : IsLocal 𝔄 D)
    (hΨ : IsLocal 𝔄 Ψ) (hDd : ∀ Z, C.diag Z (D Z) = D Z) (hDn : NormLE κ D d u)
    (hΨn : NormLE κ Ψ v u) (hu : IsWeight u) (hE : d + v ≤ E)
    (hμ : 5 * (stepRate (M * c) lam κ κ' * E) ≤ 1) :
    NormLE κ' (fun Z ↦ C.diag Z (C.newTerms lam D Ψ Z))
      (3 / 4 * stepRate (M * c) lam κ κ' * v ^ 2) u := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact fun x ↦ hV.elim x
  have hd0 := hDn.nonneg
  have hv0 := hΨn.nonneg
  have hM := C.one_le
  have hs0 : 0 ≤ stepRate c lam κ κ' := stepRate_nonneg C.nonneg hl h
  rw [stepRate_mul] at hμ ⊢
  set s := stepRate c lam κ κ' with hs
  have hMs : s ≤ M * s := le_mul_of_one_le_left hs0 hM
  have hE0 : 0 ≤ E := (add_nonneg hd0 hv0).trans hE
  have h1 : s * E ≤ 1 / 5 := by nlinarith
  have h2 : s * v ≤ 1 / 5 := by nlinarith
  have h3 := (normLE_diag_newTerms_sub hC hl hκ' h hD hΨ hDd hDn hΨn hu (by linarith)).add
    (((C.normLE_adPot_gen hl hκ' h hΨn hΨn hu).of_norm_le_mul
      (Ψ := fun Z ↦ (1 / 2 : ℝ) • C.diag Z (adPot (C.gen lam Ψ) Ψ Z)) (c := M / 2) (by positivity)
      hu fun Z ↦ by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        have := C.norm_diag_le Z (adPot (C.gen lam Ψ) Ψ Z)
        linarith)) hu
  have h4 : ((fun Z ↦ C.diag Z (C.newTerms lam D Ψ Z) -
      (1 / 2 : ℝ) • C.diag Z (adPot (C.gen lam Ψ) Ψ Z)) +
        fun Z ↦ (1 / 2 : ℝ) • C.diag Z (adPot (C.gen lam Ψ) Ψ Z)) =
      fun Z ↦ C.diag Z (C.newTerms lam D Ψ Z) := funext fun Z ↦ sub_add_cancel _ _
  rw [h4] at h3
  refine h3.mono ?_
  have h5 : (s * v) ^ 2 / (1 - s * v) * (d + v) ≤ 1 / 4 * (s * v ^ 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    calc (s * v) ^ 2 * (d + v) ≤ (s * v) ^ 2 * E := by gcongr
      _ = s * v ^ 2 * (s * E) := by ring
      _ ≤ s * v ^ 2 * (1 / 5) := by gcongr
      _ = 1 / 4 * (s * v ^ 2) * (1 - 1 / 5) := by ring
      _ ≤ _ := by gcongr
  calc _ ≤ M * (1 / 4 * (s * v ^ 2)) + M / 2 * (s * v * v) := by gcongr
    _ = _ := by ring

/-! ### The bound of the fourth order -/

section Rates

omit hC [CompleteSpace A]

variable (C : LocalSplitting 𝔄 c M) {κ₀ : ℝ} {n : ℕ}

/-- The rate of the first step: `μ_0 (‖D‖ + ‖V‖) ≤ λ₀ / (5 λ)`. -/
theorem _root_.ManyBody.LocalSplitting.stepRate_zero_mul_le (hl : 0 < lam) (h : κ' < κ₀)
    (hu : IsWeight u) (n : ℕ) :
    stepRate (M * c) lam (decayRate κ₀ κ' n 0) (decayRate κ₀ κ' n 1) *
        (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) u +
          localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u) ≤ C.scale H κ₀ κ' u / lam / 5 := by
  have hδ : 0 < κ₀ - κ' := sub_pos.mpr h
  have hv := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) hu
  have hd := localNorm_nonneg κ₀ (fun Z ↦ C.diag Z (H Z)) hu
  have hc := C.bound_nonneg
  have hr1 : decayRate κ₀ κ' n 1 = κ' + (κ₀ - κ') / 2 := by simp [decayRate]
  have hr : κ' ≤ decayRate κ₀ κ' n 1 := by rw [hr1]; linarith
  set E := localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) u + localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u
    with hE
  have hg : κ₀ - decayRate κ₀ κ' n 1 = (κ₀ - κ') / 2 := by rw [hr1]; ring
  calc _ = 4 * (M * c) * Real.exp (-decayRate κ₀ κ' n 1) / (lam * ((κ₀ - κ') / 2)) * E := by
        rw [stepRate, ← hg]
        rfl
    _ ≤ 4 * (M * c) * Real.exp (-κ') / (lam * ((κ₀ - κ') / 2)) * E := by
        have hE0 : 0 ≤ E := add_nonneg hd hv
        gcongr
    _ = _ := by
        rw [scale, ← hE]
        field_simp
        ring

/-- The rates of the other steps: `μ_j (‖D‖ + ‖V‖) ≤ n λ₀ / (5 λ)`. -/
theorem _root_.ManyBody.LocalSplitting.stepRate_succ_mul_le (hl : 0 < lam) (h : κ' < κ₀)
    (hu : IsWeight u) {j : ℕ} (hj : j + 1 < n) :
    stepRate (M * c) lam (decayRate κ₀ κ' n (j + 1)) (decayRate κ₀ κ' n (j + 1 + 1)) *
        (localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) u +
          localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u) ≤
      n * (C.scale H κ₀ κ' u / lam) / 5 := by
  have hδ : 0 < κ₀ - κ' := sub_pos.mpr h
  have hv := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) hu
  have hd := localNorm_nonneg κ₀ (fun Z ↦ C.diag Z (H Z)) hu
  have hc := C.bound_nonneg
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hj
  have hr : κ' ≤ decayRate κ₀ κ' n (j + 1 + 1) := by
    have h5 : ((j + 1 : ℕ) : ℝ) / n ≤ 1 := by
      rw [div_le_one hn]
      exact_mod_cast hj.le
    have h6 : 0 ≤ (κ₀ - κ') / 2 * (1 - ((j + 1 : ℕ) : ℝ) / n) :=
      mul_nonneg (by positivity) (by linarith)
    rw [decayRate]
    linarith
  have hg : decayRate κ₀ κ' n (j + 1) - decayRate κ₀ κ' n (j + 1 + 1) = (κ₀ - κ') / (2 * n) := by
    simp only [decayRate]
    push_cast
    field_simp
    ring
  set E := localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) u + localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u
    with hE
  calc _ = 4 * (M * c) * Real.exp (-decayRate κ₀ κ' n (j + 1 + 1)) /
        (lam * ((κ₀ - κ') / (2 * n))) * E := by rw [stepRate, hg]
    _ ≤ 4 * (M * c) * Real.exp (-κ') / (lam * ((κ₀ - κ') / (2 * n))) * E := by
        have hE0 : 0 ≤ E := add_nonneg hd hv
        gcongr
    _ = _ := by
        rw [scale, ← hE]
        field_simp
        ring

end Rates

omit hC in
/-- One step after its first `k` orders, with `5 μ (‖D‖ + ‖V‖) ≤ x ≤ 1`. -/
private theorem normLE_newTerms_cut (C : LocalSplitting 𝔄 c M) {x : ℝ} (hl : 0 < lam)
    (hκ' : 0 ≤ κ') (h : κ' < κ) (hDn : NormLE κ D d u) (hΨn : NormLE κ Ψ v u) (hu : IsWeight u)
    (hE : d + v ≤ E) (hv : 0 ≤ v) (hd : 0 ≤ d) (hx1 : x ≤ 1)
    (hμ : M * stepRate c lam κ κ' * E ≤ x / 5) {k : ℕ} (hk : 0 < k) :
    NormLE κ' (C.newTerms lam D Ψ - C.truncTerms lam D Ψ k)
      (5 / 4 * ((stepRate c lam κ κ' * v) ^ k * E)) u := by
  have hM := C.one_le
  have hs0 : 0 ≤ stepRate c lam κ κ' := stepRate_nonneg C.nonneg hl h
  set s := stepRate c lam κ κ' with hs
  have h1 : s * v ≤ 1 / 5 := by
    calc s * v ≤ M * s * E := by
          gcongr
          · exact le_mul_of_one_le_left hs0 hM
          · linarith
      _ ≤ _ := by linarith
  refine (C.normLE_newTerms_sub_truncTerms hl hκ' h hDn hΨn hu (by linarith) hk).mono ?_
  rw [← hs, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  have hE0 : 0 ≤ E := by linarith
  calc (s * v) ^ k * (d + v) ≤ (s * v) ^ k * E := by gcongr
    _ = 5 / 4 * ((s * v) ^ k * E) * (4 / 5) := by ring
    _ ≤ _ := by gcongr; linarith

omit hC in
/-- The first step up to the fourth order, and its off-diagonal part up to the second. -/
private theorem normLE_first_step (C : LocalSplitting 𝔄 c M) {x : ℝ} (hl : 0 < lam)
    (hκ' : 0 ≤ κ') (h : κ' < κ) (hDn : NormLE κ D d u) (hΨn : NormLE κ Ψ v u) (hu : IsWeight u)
    (hE : d + v ≤ E) (hv : 0 ≤ v) (hd : 0 ≤ d) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hμ : M * stepRate c lam κ κ' * E ≤ x / 5) :
    NormLE κ' (fun Z ↦ C.diag Z ((C.newTerms lam D Ψ - C.truncTerms lam D Ψ 4) Z))
        (x ^ 4 * v / 500) u ∧
      NormLE κ' (C.middlePot lam D Ψ) (2 / 5 * (x * v)) u ∧
      NormLE κ' ((fun Z ↦ C.newTerms lam D Ψ Z - C.diag Z (C.newTerms lam D Ψ Z)) -
        C.middlePot lam D Ψ) (x ^ 2 * v / 10) u := by
  have hM := C.one_le
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hs0 : 0 ≤ stepRate c lam κ κ' := stepRate_nonneg C.nonneg hl h
  have hE0 : 0 ≤ E := by linarith
  have hvE : v ≤ E := by linarith
  have hcut := fun k hk ↦ normLE_newTerms_cut (k := k) C hl hκ' h hDn hΨn hu hE hv hd hx1 hμ hk
  have hmid := C.normLE_middlePot hl hκ' h hDn hΨn hu
  set s := stepRate c lam κ κ' with hs
  have hsE : s * E ≤ x / 5 := by
    refine le_trans ?_ hμ
    gcongr
    exact le_mul_of_one_le_left hs0 hM
  have hsv : s * v ≤ x / 5 := (mul_le_mul_of_nonneg_left hvE hs0).trans hsE
  have hMsv : M * (s * v) ≤ x / 5 := by
    calc M * (s * v) = M * s * v := by ring
      _ ≤ M * s * E := by gcongr
      _ ≤ _ := hμ
  refine ⟨?_, ?_, ?_⟩
  · refine ((hcut 4 (by norm_num)).of_norm_le_mul hM0 hu fun Z ↦ C.norm_diag_le _ _).mono ?_
    calc M * (5 / 4 * ((s * v) ^ 4 * E)) = 5 / 4 * (M * (s * v)) * (s * v) ^ 2 * (s * E) * v := by
          ring
      _ ≤ 5 / 4 * (x / 5) * (x / 5) ^ 2 * (x / 5) * v := by gcongr
      _ = _ := by ring
  · refine hmid.mono ?_
    calc 2 * M * (s * v * (d + v)) = 2 * (M * s * (d + v)) * v := by ring
      _ ≤ 2 * (M * s * E) * v := by gcongr
      _ ≤ 2 * (x / 5) * v := by gcongr
      _ = _ := by ring
  · have h1 : (fun Z ↦ C.newTerms lam D Ψ Z - C.diag Z (C.newTerms lam D Ψ Z)) -
        C.middlePot lam D Ψ = fun Z ↦ (C.newTerms lam D Ψ - C.truncTerms lam D Ψ 2) Z -
          C.diag Z ((C.newTerms lam D Ψ - C.truncTerms lam D Ψ 2) Z) := by
      funext Z
      simp only [middlePot, Pi.sub_apply, map_sub]
      abel
    rw [h1]
    refine (C.normLE_sub_diag (hcut 2 two_pos) hu).mono ?_
    calc 2 * M * (5 / 4 * ((s * v) ^ 2 * E)) = 5 / 2 * (M * (s * v)) * (s * E) * v := by ring
      _ ≤ 5 / 2 * (x / 5) * (x / 5) * v := by gcongr
      _ = _ := by ring

/-- The second step up to the fourth order: `V₁` replaced by its leading part `V'`. -/
private theorem normLE_second_step {x y w d₁ : ℝ} {D₁ Ψ₁ Φ : Finset V → A} (hl : 0 < lam)
    (hκ' : 0 ≤ κ') (h : κ' < κ) (hD : IsLocal 𝔄 D₁) (hΨ : IsLocal 𝔄 Ψ₁)
    (hDd : ∀ Z, C.diag Z (D₁ Z) = D₁ Z) (hDn : NormLE κ D₁ d₁ u) (hΨn : NormLE κ Ψ₁ w u)
    (hu : IsWeight u) (hE : d₁ + w ≤ E) (hd₁ : 0 ≤ d₁) (hw0 : 0 ≤ w) (hv : 0 ≤ v) (hvE : v ≤ E)
    (hw : w ≤ x * v / 2) (hx0 : 0 ≤ x) (hy1 : y ≤ 1)
    (hμ : M * stepRate c lam κ κ' * E ≤ y / 5) (hΦ : NormLE κ Φ (2 / 5 * (x * v)) u)
    (hΨΦ : NormLE κ (Ψ₁ - Φ) (x ^ 2 * v / 10) u) :
    NormLE κ' ((fun Z ↦ C.diag Z (C.newTerms lam D₁ Ψ₁ Z)) -
        fun Z ↦ C.diag Z ((1 / 2 : ℝ) • adPot (C.gen lam Φ) Φ Z))
      (y ^ 2 * x ^ 2 * v / 80 + 9 / 1000 * (y * x ^ 3 * v)) u := by
  have hM := C.one_le
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hs0 : 0 ≤ stepRate c lam κ κ' := stepRate_nonneg C.nonneg hl h
  have hE0 : 0 ≤ E := by linarith
  have hA := normLE_diag_newTerms_sub hC hl hκ' h hD hΨ hDd hDn hΨn hu
  have hB1 := C.normLE_adPot_gen hl hκ' h hΨΦ (hΨn.mono hw) hu
  have hB2 := C.normLE_adPot_gen hl hκ' h hΦ hΨΦ hu
  set s := stepRate c lam κ κ' with hs
  have hsE : s * E ≤ y / 5 := by
    refine le_trans ?_ hμ
    gcongr
    exact le_mul_of_one_le_left hs0 hM
  have hy0 : 0 ≤ y := by linarith [mul_nonneg hs0 hE0]
  have hMsv : M * s * v ≤ y / 5 := le_trans (by gcongr) hμ
  have hsw : s * w ≤ 1 / 5 :=
    ((mul_le_mul_of_nonneg_left (by linarith : w ≤ E) hs0).trans hsE).trans (by linarith)
  have h1 : NormLE κ' (fun Z ↦ C.diag Z (C.newTerms lam D₁ Ψ₁ Z) -
      (1 / 2 : ℝ) • C.diag Z (adPot (C.gen lam Ψ₁) Ψ₁ Z)) (y ^ 2 * x ^ 2 * v / 80) u := by
    refine (hA (by linarith)).mono ?_
    have h2 : (s * w) ^ 2 / (1 - s * w) * (d₁ + w) ≤ 5 / 4 * ((s * w) ^ 2 * E) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      calc _ ≤ (s * w) ^ 2 * E := by gcongr
        _ = 5 / 4 * ((s * w) ^ 2 * E) * (4 / 5) := by ring
        _ ≤ _ := by gcongr; linarith
    calc _ ≤ M * (5 / 4 * ((s * w) ^ 2 * E)) := by gcongr
      _ = 5 / 4 * (M * s * w ^ 2) * (s * E) := by ring
      _ ≤ 5 / 4 * (M * s * (x * v / 2) ^ 2) * (y / 5) := by gcongr
      _ = 5 / 4 * (M * s * v) * v * x ^ 2 / 4 * (y / 5) := by ring
      _ ≤ 5 / 4 * (y / 5) * v * x ^ 2 / 4 * (y / 5) := by gcongr
      _ = _ := by ring
  have h3 : adPot (C.gen lam Ψ₁) Ψ₁ - adPot (C.gen lam Φ) Φ =
      adPot (C.gen lam (Ψ₁ - Φ)) Ψ₁ + adPot (C.gen lam Φ) (Ψ₁ - Φ) := by
    rw [C.gen_sub, adPot_sub_left, adPot_sub_right]
    abel
  have h4 := hB1.add hB2 hu
  rw [← h3] at h4
  have h5 : NormLE κ' (fun Z ↦ (1 / 2 : ℝ) • C.diag Z ((adPot (C.gen lam Ψ₁) Ψ₁ -
      adPot (C.gen lam Φ) Φ) Z)) (9 / 1000 * (y * x ^ 3 * v)) u := by
    refine (h4.of_norm_le_mul (c := M / 2) (by positivity) hu fun Z ↦ ?_).mono ?_
    · rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [C.norm_diag_le Z ((adPot (C.gen lam Ψ₁) Ψ₁ - adPot (C.gen lam Φ) Φ) Z)]
    · calc _ = 9 / 200 * (M * s * v) * (x ^ 3 * v) := by ring
        _ ≤ 9 / 200 * (y / 5) * (x ^ 3 * v) := by gcongr
        _ = _ := by ring
  convert h1.add h5 hu using 1
  funext Z
  simp only [Pi.sub_apply, Pi.add_apply, map_sub, smul_sub]
  rw [← Complex.coe_smul (1 / 2 : ℝ) (adPot (C.gen lam Φ) Φ Z), map_smul, Complex.coe_smul]
  abel

variable {κ₀ : ℝ} {n : ℕ}

omit hC [CompleteSpace A] in
private theorem step_size_le {s y w : ℝ} (h : s * E ≤ y / 5) (hw : 0 ≤ w) :
    (2 + 1 / 2) * s * E * w ≤ y / 2 * w := by
  calc (2 + 1 / 2) * s * E * w = (2 + 1 / 2) * (s * E) * w := by ring
    _ ≤ (2 + 1 / 2) * (y / 5) * w := by gcongr
    _ = _ := by ring

omit hC [CompleteSpace A] in
private theorem step_sizes_le {w : ℕ → ℝ} {y z : ℝ} (hw : ∀ j, 0 ≤ w j) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (h1 : w 1 ≤ z) (hstep : ∀ j, j + 1 < n → w (j + 1 + 1) ≤ y / 2 * w (j + 1)) (j : ℕ) :
    j + 2 ≤ n → w (j + 2) ≤ (1 / 2) ^ j * (y / 2 * z) := by
  induction j with
  | zero =>
    intro hj
    rw [pow_zero, one_mul]
    exact (hstep 0 hj).trans (by gcongr)
  | succ j ih =>
    intro hj
    calc _ ≤ y / 2 * w (j + 2) := hstep (j + 1) hj
      _ ≤ 1 / 2 * ((1 / 2) ^ j * (y / 2 * z)) := by
          gcongr
          · exact hw _
          · exact ih (Nat.le_of_succ_le hj)
      _ = _ := by ring

omit hC in
/-- **The sizes of the off-diagonal parts**: `‖V_1‖ ≤ (λ₀ / (2 λ)) ‖V‖` and
`‖V_{j+2}‖ ≤ 2^{-j} n (λ₀ / λ)² ‖V‖ / 4`, each at its own rate. -/
theorem _root_.ManyBody.LocalSplitting.localNorm_offDiagPot_le_pow (C : LocalSplitting 𝔄 c M)
    (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hn : 0 < n)
    (hlam : n * C.scale H κ₀ κ' u ≤ lam) (hu : IsWeight u) (hHf : HasFiniteNorm κ₀ H u) :
    localNorm (decayRate κ₀ κ' n 1) (C.offDiagPot lam H 1) u ≤
        C.scale H κ₀ κ' u / lam * localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u / 2 ∧
      ∀ j, j + 2 ≤ n → localNorm (decayRate κ₀ κ' n (j + 2)) (C.offDiagPot lam H (j + 2)) u ≤
        (1 / 2) ^ j * (n * (C.scale H κ₀ κ' u / lam) ^ 2 *
          localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u / 4) := by
  have hS := C.schedule_half hl hκ' h hn hlam hu hHf
  have hs0 := C.stepRate_zero_mul_le (H := H) hl h hu n
  have hs : ∀ j, j + 1 < n → _ := fun j hj ↦ C.stepRate_succ_mul_le (H := H) (u := u) hl h hu hj
  have hv := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) hu
  have hw0 : ∀ j, 0 ≤ localNorm (decayRate κ₀ κ' n j) (C.offDiagPot lam H j) u := fun j ↦
    localNorm_nonneg _ _ hu
  have hx0 : 0 ≤ C.scale H κ₀ κ' u / lam := div_nonneg (C.scale_nonneg h hu) hl.le
  have hnx : n * (C.scale H κ₀ κ' u / lam) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hl]
    exact hlam
  have h1 := hS.localNorm_offDiagPot_succ_le hn
  have h2 : ∀ j, j + 1 < n → _ := fun j hj ↦ hS.localNorm_offDiagPot_succ_le (j := j + 1) hj
  set x := C.scale H κ₀ κ' u / lam
  set v := localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u with hvdef
  set E := localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) u + v
  have hw1 : localNorm (decayRate κ₀ κ' n 1) (C.offDiagPot lam H 1) u ≤ x * v / 2 := by
    exact h1.trans ((step_size_le hs0 hv).trans_eq (by ring))
  have hstep : ∀ j, j + 1 < n →
      localNorm (decayRate κ₀ κ' n (j + 1 + 1)) (C.offDiagPot lam H (j + 1 + 1)) u ≤
        n * x / 2 * localNorm (decayRate κ₀ κ' n (j + 1)) (C.offDiagPot lam H (j + 1)) u :=
    fun j hj ↦ (h2 j hj).trans (step_size_le (hs j hj) (hw0 _))
  refine ⟨hw1, fun j hj ↦ (step_sizes_le hw0 (by positivity) hnx hw1 hstep j hj).trans_eq ?_⟩
  ring

/-- The first two steps up to the fourth order. -/
private theorem normLE_two_steps (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
    (hH : IsLocal 𝔄 H) (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hn : 2 ≤ n)
    (hlam : n * C.scale H κ₀ κ' u ≤ lam) (hu : IsWeight u) (hHf : HasFiniteNorm κ₀ H u) {x v : ℝ}
    (hx : x = C.scale H κ₀ κ' u / lam) (hv : v = localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u) :
    NormLE (decayRate κ₀ κ' n 2)
      (C.diagPot lam H 2 - C.diagPot lam H 0 -
        C.fourthPot lam (C.diagPot lam H 0) (C.offDiagPot lam H 0))
      (x ^ 4 * v / 500 + ((n * x) ^ 2 * x ^ 2 * v / 80 + 9 / 1000 * (n * x * x ^ 3 * v))) u := by
  have hn0 : 0 < n := two_pos.trans_le hn
  have hS := C.schedule_half hl hκ' h hn0 hlam hu hHf
  have hs0 := C.stepRate_zero_mul_le (H := H) hl h hu n
  have hs1 := C.stepRate_succ_mul_le (H := H) (u := u) hl h hu (j := 0) hn
  have hw1 := (C.localNorm_offDiagPot_le_pow hl hκ' h hn0 hlam hu hHf).1
  have hv0 : 0 ≤ v := hv ▸ localNorm_nonneg _ _ hu
  have hd := localNorm_nonneg κ₀ (fun Z ↦ C.diag Z (H Z)) hu
  have hx0 : 0 ≤ x := hx ▸ div_nonneg (C.scale_nonneg h hu) hl.le
  have hnx : n * x ≤ 1 := by
    rw [hx, ← mul_div_assoc, div_le_one hl]
    exact hlam
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hx1 : x ≤ 1 := by nlinarith
  rw [stepRate_mul, ← hx, ← hv] at hs0 hs1
  rw [← hx, ← hv] at hw1
  have hE1 := hS.strength_le (j := 1) hn0
  rw [← hv] at hE1
  obtain ⟨h1, h2, h3⟩ := normLE_first_step C.toLocalSplitting (x := x) hl (hS.rate_nonneg 0 hn0)
    (hS.rate_lt 0 hn0) (hS.finite_diag.normLE hu) ((hS.finite_offDiag.normLE hu).mono hv.ge) hu
    le_rfl hv0 hd hx0 hx1 hs0
  rw [← C.offDiagPot_succ 0] at h3
  have h4 := normLE_second_step hC (y := n * x) hl (hS.rate_nonneg 1 hn) (hS.rate_lt 1 hn)
    (C.isLocal_diagPot hcl hH 1) (C.isLocal_offDiagPot hcl hH 1) (C.diag_diagPot 1)
    ((hS.finite_diagPot hn0).normLE hu) ((hS.finite_offDiagPot hn0).normLE hu) hu hE1
    (localNorm_nonneg _ _ hu) (localNorm_nonneg _ _ hu) hv0 (le_add_of_nonneg_left hd) hw1 hx0 hnx
    hs1 h2 h3
  convert (h1.mono_rate hu (hS.rate_lt 1 hn).le).add h4 hu using 1
  funext Z
  simp only [C.diagPot_succ 1, C.diagPot_succ 0, fourthPot, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, map_sub, map_add]
  abel

/-- **The effective Hamiltonian to fourth order**: for `n ≥ 2` and `λ ≥ n λ₀`,
`‖D_n - 𝒟(H) - F(𝒟(H), V)‖_{κ'} ≤ (1 / 20) n² (λ₀ / λ)⁴ ‖V‖_{κ₀}`. The bound is per site and does
not depend on the number of sites, which may be infinite. -/
theorem normLE_diagPot_sub_fourthPot (hcl : ∀ Z, IsClosed (𝔄.region Z : Set A))
    (hH : IsLocal 𝔄 H) (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀) (hn : 2 ≤ n)
    (hlam : n * C.scale H κ₀ κ' u ≤ lam) (hu : IsWeight u) (hHf : HasFiniteNorm κ₀ H u) :
    NormLE κ' (C.diagPot lam H n - (fun Z ↦ C.diag Z (H Z)) -
        C.fourthPot lam (fun Z ↦ C.diag Z (H Z)) (fun Z ↦ H Z - C.diag Z (H Z)))
      (1 / 20 * n ^ 2 * (C.scale H κ₀ κ' u / lam) ^ 4 *
        localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u) u := by
  have hn0 : 0 < n := two_pos.trans_le hn
  have hS := C.schedule_half hl hκ' h hn0 hlam hu hHf
  have hs : ∀ j, j + 1 < n → _ := fun j hj ↦ C.stepRate_succ_mul_le (H := H) (u := u) hl h hu hj
  have hw := (C.localNorm_offDiagPot_le_pow hl hκ' h hn0 hlam hu hHf).2
  have h2 := normLE_two_steps hC hcl hH hl hκ' h hn hlam hu hHf rfl rfl
  have hd := localNorm_nonneg κ₀ (fun Z ↦ C.diag Z (H Z)) hu
  have hv := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) hu
  have hx0 : 0 ≤ C.scale H κ₀ κ' u / lam := div_nonneg (C.scale_nonneg h hu) hl.le
  have hnx : n * (C.scale H κ₀ κ' u / lam) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hl]
    exact hlam
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  change NormLE κ' (C.diagPot lam H n - C.diagPot lam H 0 -
    C.fourthPot lam (C.diagPot lam H 0) (C.offDiagPot lam H 0)) _ u
  have hvE : localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u ≤
      localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) u + localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u :=
    le_add_of_nonneg_left hd
  generalize C.scale H κ₀ κ' u / lam = x at *
  generalize localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u = v at *
  generalize localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) u + v = E at *
  generalize C.fourthPot lam (C.diagPot lam H 0) (C.offDiagPot lam H 0) = F at *
  -- The steps after the second one.
  have h3 : ∀ j, j + 2 ≤ n → NormLE (decayRate κ₀ κ' n (j + 2))
      (C.diagPot lam H (j + 2) - C.diagPot lam H 0 - F)
      (x ^ 4 * v / 500 + ((n * x) ^ 2 * x ^ 2 * v / 80 + 9 / 1000 * (n * x * x ^ 3 * v)) +
        (∑ i ∈ range j, (1 / 4) ^ i) * (3 / 320 * (n ^ 2 * x ^ 4 * v))) u := by
    intro j
    induction j with
    | zero => intro _; simpa using h2
    | succ j ih =>
      intro hj
      have hj' : j + 2 < n := hj
      have hr0 := stepRate_nonneg C.bound_nonneg hl (hS.rate_lt _ hj')
      have hr := hs (j + 1) hj'
      have h9 := localNorm_nonneg (decayRate κ₀ κ' n (j + 2)) (C.offDiagPot lam H (j + 2)) hu
      have hwj := hw j hj'.le
      have h4 := normLE_diag_newTerms hC hl (hS.rate_nonneg _ hj') (hS.rate_lt _ hj')
        (C.isLocal_diagPot hcl hH _) (C.isLocal_offDiagPot hcl hH _) (C.diag_diagPot _)
        ((hS.finite_diagPot hj'.le).normLE hu) ((hS.finite_offDiagPot hj'.le).normLE hu) hu
        (hS.strength_le hj'.le) (by linarith)
      have h5 := h4.add ((ih hj'.le).mono_rate hu (hS.rate_lt _ hj').le) hu
      have h6 : (fun Z ↦ C.diag Z (C.newTerms lam (C.diagPot lam H (j + 2))
          (C.offDiagPot lam H (j + 2)) Z)) + (C.diagPot lam H (j + 2) - C.diagPot lam H 0 - F) =
          C.diagPot lam H (j + 1 + 2) - C.diagPot lam H 0 - F := by
        rw [show j + 1 + 2 = j + 2 + 1 from rfl, C.diagPot_succ (j + 2)]
        abel
      rw [h6] at h5
      refine h5.mono ?_
      have h7 : 3 / 4 * stepRate (M * c) lam (decayRate κ₀ κ' n (j + 2))
            (decayRate κ₀ κ' n (j + 2 + 1)) *
          localNorm (decayRate κ₀ κ' n (j + 2)) (C.offDiagPot lam H (j + 2)) u ^ 2 ≤
          (1 / 4) ^ j * (3 / 320 * (n ^ 2 * x ^ 4 * v)) := by
        have h8 := (mul_le_mul_of_nonneg_left hvE hr0).trans (hr.trans (by linarith :
          (n : ℝ) * x / 5 ≤ 1 / 5))
        generalize stepRate (M * c) lam (decayRate κ₀ κ' n (j + 2))
          (decayRate κ₀ κ' n (j + 2 + 1)) = μ at *
        generalize localNorm (decayRate κ₀ κ' n (j + 2)) (C.offDiagPot lam H (j + 2)) u = w at *
        calc _ ≤ 3 / 4 * μ * ((1 / 2) ^ j * (n * x ^ 2 * v / 4)) ^ 2 := by gcongr
          _ = 3 / 64 * ((1 / 2) ^ j) ^ 2 * (n ^ 2 * x ^ 4 * v) * (μ * v) := by ring
          _ ≤ 3 / 64 * ((1 / 2) ^ j) ^ 2 * (n ^ 2 * x ^ 4 * v) * (1 / 5) := by gcongr
          _ = _ := by rw [← pow_mul, mul_comm j 2, pow_mul]; norm_num; ring
      rw [sum_range_succ, add_mul]
      linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ((h3 j le_rfl).mono_rate hu (rate_le_decayRate h hn0)).mono ?_
  have h4 : ∑ i ∈ range j, (1 / 4 : ℝ) ^ i ≤ 4 / 3 := by
    have h5 := (summable_geometric_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num)
      (by norm_num)).sum_le_tsum (range j) (fun _ _ ↦ by positivity)
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h5
    linarith
  have h5 : 0 ≤ x ^ 4 * v := by positivity
  generalize ((j + 2 : ℕ) : ℝ) = m at *
  have h6 : x ^ 4 * v ≤ m ^ 2 * x ^ 4 * v := by
    calc x ^ 4 * v = 1 * (x ^ 4 * v) := (one_mul _).symm
      _ ≤ m ^ 2 * (x ^ 4 * v) := by gcongr; nlinarith
      _ = _ := by ring
  have h7 : m * x * x ^ 3 * v ≤ m ^ 2 * x ^ 4 * v := by
    calc m * x * x ^ 3 * v = m * (x ^ 4 * v) := by ring
      _ ≤ m ^ 2 * (x ^ 4 * v) := by gcongr; nlinarith
      _ = _ := by ring
  calc _ ≤ m ^ 2 * x ^ 4 * v / 500 + ((m * x) ^ 2 * x ^ 2 * v / 80 +
        9 / 1000 * (m ^ 2 * x ^ 4 * v)) + 4 / 3 * (3 / 320 * (m ^ 2 * x ^ 4 * v)) := by gcongr
    _ ≤ _ := by nlinarith

/-! ### Neglecting a part of the block-diagonal terms -/

omit hC [CompleteSpace A] in
theorem _root_.ManyBody.LocalSplitting.truncTerms_add (C : LocalSplitting 𝔄 c M)
    (D Φ Ψ : Finset V → A) (k : ℕ) :
    C.truncTerms lam (D + Φ) Ψ k = C.truncTerms lam D Ψ k +
      ∑ m ∈ Ico 1 k, (m.factorial : ℝ)⁻¹ • (adPot (C.gen lam Ψ))^[m] Φ := by
  rw [truncTerms, truncTerms, ← sum_add_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [iterate_adPot_add, smul_add]
  abel

omit [CompleteSpace A] in
/-- `V'` changes by `[S, Φ]` if `D` changes by a block-diagonal `Φ`. -/
theorem middlePot_add (hΨ : IsLocal 𝔄 Ψ) {Φ : Finset V → A} (hΦ : IsLocal 𝔄 Φ)
    (hΦd : ∀ Z, C.diag Z (Φ Z) = Φ Z) :
    C.middlePot lam (D + Φ) Ψ = C.middlePot lam D Ψ + adPot (C.gen lam Ψ) Φ := by
  funext Z
  have h1 := diag_adPot_gen (lam := lam) hC hΦ hΨ hΦd Z
  simp only [middlePot, truncTerms_two, adPot_add_right, Pi.add_apply, map_add, h1]
  abel

omit [CompleteSpace A] in
/-- **Neglecting a part of the block-diagonal terms**: if `𝒟(Φ) = Φ`, the terms of the fourth-order
potential that contain `Φ` are at most `(1 / 10) x² ‖Φ‖`, where `x / 5` bounds the rates of the
commutators from `κ` to a rate `κ₁` between `κ'` and `κ`, and from there to `κ'`, times
`E ≥ ‖D‖ + ‖Φ‖ + ‖V‖`. -/
theorem normLE_fourthPot_add_sub {κ₁ f x : ℝ} {Φ : Finset V → A} (hl : 0 < lam) (hκ' : 0 ≤ κ')
    (h : κ' < κ₁) (h₁ : κ₁ < κ) (hΨ : IsLocal 𝔄 Ψ) (hΦ : IsLocal 𝔄 Φ)
    (hΦd : ∀ Z, C.diag Z (Φ Z) = Φ Z) (hDn : NormLE κ D d u) (hΦn : NormLE κ Φ f u)
    (hΨn : NormLE κ Ψ v u) (hu : IsWeight u) (hE : d + f + v ≤ E) (hx1 : x ≤ 1)
    (hμ₀ : M * stepRate c lam κ κ₁ * E ≤ x / 5) (hμ₁ : M * stepRate c lam κ₁ κ' * E ≤ x / 5) :
    NormLE κ' (C.fourthPot lam (D + Φ) Ψ - C.fourthPot lam D Ψ) (1 / 10 * x ^ 2 * f) u := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact fun x ↦ hV.elim x
  have hd := hDn.nonneg
  have hf := hΦn.nonneg
  have hv := hΨn.nonneg
  have hκ₁ : 0 ≤ κ₁ := hκ'.trans h.le
  have hM := C.one_le
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hs0 : 0 ≤ stepRate c lam κ κ₁ := stepRate_nonneg C.nonneg hl h₁
  have hs1 : 0 ≤ stepRate c lam κ₁ κ' := stepRate_nonneg C.nonneg hl h
  have hE0 : 0 ≤ E := by linarith
  -- The changes of the two parts.
  have hA2 := (C.normLE_iterate_adPot_gen hl hκ₁ h₁ hΨn hΦn hu 2).mono_rate hu h.le
  have hA3 := (C.normLE_iterate_adPot_gen hl hκ₁ h₁ hΨn hΦn hu 3).mono_rate hu h.le
  have hδ := C.normLE_adPot_gen hl hκ₁ h₁ hΨn hΦn hu
  have hV0 := C.normLE_middlePot hl hκ₁ h₁ hDn hΨn hu
  have hV1 := C.normLE_middlePot hl hκ₁ h₁ (hDn.add hΦn hu) hΨn hu
  set δ := adPot (C.gen lam Ψ) Φ with hδdef
  set W := C.middlePot lam D Ψ with hW
  have hWδ : C.middlePot lam (D + Φ) Ψ = W + δ := middlePot_add hC hΨ hΦ hΦd
  rw [hWδ] at hV1
  have hB := (C.normLE_adPot_gen hl hκ' h hδ hV1 hu).add
    (C.normLE_adPot_gen hl hκ' h hV0 hδ hu) hu
  have e1 : adPot (C.gen lam δ) (W + δ) + adPot (C.gen lam W) δ =
      adPot (C.gen lam (W + δ)) (W + δ) - adPot (C.gen lam W) W := by
    have h1 : C.gen lam δ = C.gen lam (W + δ) - C.gen lam W := by
      rw [← C.gen_sub, add_sub_cancel_left]
    rw [h1, adPot_sub_left, adPot_add_right (C.gen lam W)]
    abel
  rw [e1] at hB
  have e2 : C.fourthPot lam (D + Φ) Ψ - C.fourthPot lam D Ψ = fun Z ↦
      C.diag Z ((((1 / 2 : ℝ) • (adPot (C.gen lam Ψ))^[2] Φ +
        (1 / 6 : ℝ) • (adPot (C.gen lam Ψ))^[3] Φ) + (1 / 2 : ℝ) •
          (adPot (C.gen lam (W + δ)) (W + δ) - adPot (C.gen lam W) W)) Z) := by
    funext Z
    have h1 := diag_adPot_gen (lam := lam) hC hΦ hΨ hΦd Z
    have h2 : ∑ m ∈ Ico 1 4, (m.factorial : ℝ)⁻¹ • (adPot (C.gen lam Ψ))^[m] Φ =
        adPot (C.gen lam Ψ) Φ + ((1 / 2 : ℝ) • (adPot (C.gen lam Ψ))^[2] Φ +
          (1 / 6 : ℝ) • (adPot (C.gen lam Ψ))^[3] Φ) := by
      rw [sum_Ico_succ_top (by norm_num), sum_Ico_succ_top (by norm_num),
        sum_Ico_succ_top (by norm_num), Ico_self, sum_empty, zero_add, add_assoc]
      norm_num [Nat.factorial]
    simp only [fourthPot, truncTerms_add, hWδ, ← hW, h2, Pi.sub_apply, Pi.add_apply, map_add, h1,
      smul_sub, map_sub]
    abel
  have hN2 : NormLE κ' ((1 / 2 : ℝ) • (adPot (C.gen lam Ψ))^[2] Φ)
      ((stepRate c lam κ κ₁ * v) ^ 2 * f) u := by
    refine (hA2.of_norm_le_mul (c := 1 / 2) (by norm_num) hu fun Z ↦ ?_).mono ?_
    · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
    · norm_num [Nat.factorial]
      exact le_of_eq (by ring)
  have hN3 : NormLE κ' ((1 / 6 : ℝ) • (adPot (C.gen lam Ψ))^[3] Φ)
      ((stepRate c lam κ κ₁ * v) ^ 3 * f) u := by
    refine (hA3.of_norm_le_mul (c := 1 / 6) (by norm_num) hu fun Z ↦ ?_).mono ?_
    · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
    · norm_num [Nat.factorial]
      exact le_of_eq (by ring)
  have hN4 := hB.of_norm_le_mul (c := 1 / 2) (Ψ := (1 / 2 : ℝ) •
    (adPot (C.gen lam (W + δ)) (W + δ) - adPot (C.gen lam W) W)) (by norm_num) hu fun Z ↦ by
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  rw [e2]
  refine ((((hN2.add hN3 hu).add hN4 hu)).of_norm_le_mul hM0 hu fun Z ↦ C.norm_diag_le _ _).mono ?_
  generalize stepRate c lam κ κ₁ = s at *
  generalize stepRate c lam κ₁ κ' = t at *
  have hvE : v ≤ E := by linarith
  have hsv : M * (s * v) ≤ x / 5 := by
    calc M * (s * v) = M * s * v := by ring
      _ ≤ M * s * E := by gcongr
      _ ≤ _ := hμ₀
  have htv : M * t * v ≤ x / 5 := le_trans (by gcongr) hμ₁
  have hsv0 : 0 ≤ s * v := mul_nonneg hs0 hv
  have hsv1 : s * v ≤ x / 5 := (le_mul_of_one_le_left hsv0 hM).trans hsv
  have hx0 : 0 ≤ x := by linarith
  calc M * ((s * v) ^ 2 * f + (s * v) ^ 3 * f + 1 / 2 *
        (t * (s * v * f) * (2 * M * (s * v * (d + f + v))) +
          t * (2 * M * (s * v * (d + v))) * (s * v * f)))
      ≤ M * ((s * v) ^ 2 * f + (s * v) ^ 3 * f + 1 / 2 *
        (t * (s * v * f) * (2 * M * (s * v * E)) + t * (2 * M * (s * v * E)) * (s * v * f))) := by
        gcongr
        linarith
    _ = M * (s * v) * (s * v) * f + M * (s * v) * (s * v) ^ 2 * f +
        2 * (M * t * v) * (M * s * E) * (s * v) * f := by ring
    _ ≤ x / 5 * (x / 5) * f + x / 5 * (x / 5) ^ 2 * f + 2 * (x / 5) * (x / 5) * (x / 5) * f := by
        gcongr
    _ = (1 / 25 + 3 / 125 * x) * x ^ 2 * f := by ring
    _ ≤ 1 / 10 * x ^ 2 * f := by
        gcongr
        linarith

end CommutatorSolution

end ManyBody
