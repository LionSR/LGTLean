/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LocalSchriefferWolff.RegionComparison
import LGTLean.Net.LocalSchriefferWolff.Theorem
import LGTLean.Net.SchriefferWolff.SplittingOrders

/-!
# The second order of the local Schrieffer–Wolff transformation

Let `D_n` be the potentials of the effective Hamiltonian of the iterated transformation
(`LGTLean.Net.LocalSchriefferWolff.Iteration`), `D = 𝒟(H)`, `V = H - D` and `S_0 = λ⁻¹ 𝒮(V)`. The
potential
```
K₂(Z) = 𝒟_Z ([S_0, D + V / 2]_Z),
[S_0, Φ]_Z = Σ_{X ∪ Y = Z, X ∩ Y ≠ ∅} [S_0(X), Φ(Y)],
```
is the second order of `D_n` in `1 / λ`, per site and uniformly in the size of the system, which may
be infinite: for `n ≥ 1`, `λ ≥ n λ₀` and the energy `λ₀` of
`LGTLean.Net.LocalSchriefferWolff.Theorem`,
```
‖D_n - D - K₂‖_{κ'} ≤ (5 / 16) n (λ₀ / λ)² ‖V‖_{κ₀}.
```
No reducedness and no commutation with `N` are used. If the range of `𝒟` commutes with `N` and the
solution is reduced, then `K₂(Z) = (1 / 2) 𝒟_Z ([S_0, V]_Z)`, and in every finite region the
operator of `K₂` is the term of second order of the transformation of that region as one system,
`(K₂)_Λ = λ (1 / 2) 𝒟_Λ [𝒮_Λ(λ⁻¹ H_Λ), λ⁻¹ (H_Λ - 𝒟_Λ H_Λ)]`
(`ManyBody.BlockSplitting.effectiveCoeff`). The series of one region converges only for `λ` larger
than a multiple of `‖H_Λ‖`; the bound above says that its first and second order terms describe the
effective Hamiltonian without this condition. For two blocks and a sum of single-spin operators
`N`, arXiv:1105.0675 compares the orders of the two methods up to a unitary of the low-energy space
(`thm:iso`, line 2205), with constants that depend on the order and are not specified.

The file states no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.LocalSplitting.secondPot` — the potential `K₂`.

## Main results

* `ManyBody.Potential.adSeries_sub_first` — a series of commutators without its first two terms.
* `ManyBody.LocalSplitting.Schedule.normLE_diagPot_sub_secondPot`,
  `ManyBody.LocalSplitting.normLE_diagPot_sub_secondPot_scale` — the bound.
* `ManyBody.CommutatorSolution.secondPot_eq` — `K₂(Z) = (1 / 2) 𝒟_Z ([S_0, V]_Z)`.
* `ManyBody.CommutatorSolution.totalOn_secondPot` — the comparison with the series of one region.
-/

open Finset

namespace ManyBody

variable {V : Type*} [DecidableEq V] {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-! ### A series of commutators without its first two terms -/

namespace Potential

variable [CompleteSpace A] {a : ℕ → ℝ}

/-- `Σ_m a_m ad_Q^m Φ - a_0 Φ - a_1 [Q, Φ] = Σ_{m ≥ 2} a_m ad_Q^m Φ`. -/
theorem adSeries_sub_first (ha : ∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) (Q Φ : Finset V → A) :
    adSeries a Q Φ - (a 0 • Φ + a 1 • adPot Q Φ) =
      adSeries (fun m ↦ if m < 2 then 0 else a m) Q Φ := by
  have h0 : HasSum (fun m : ℕ ↦ (if m < 2 then a m else 0) • (adPot Q)^[m] Φ)
      (a 0 • Φ + a 1 • adPot Q Φ) := by
    have h : HasSum (fun m : ℕ ↦ (if m < 2 then a m else 0) • (adPot Q)^[m] Φ)
        (∑ m ∈ range 2, (if m < 2 then a m else 0) • (adPot Q)^[m] Φ) :=
      hasSum_sum_of_ne_finset_zero fun m hm ↦ by
        rw [ite_eq_right (by simpa using hm), zero_smul]
    simpa [sum_range_succ] using h
  have h := (hasSum_adSeries ha Q Φ).sub h0
  simp only [← sub_smul] at h
  refine h.tsum_eq.symm.trans (tsum_congr fun m ↦ ?_)
  by_cases hm : m < 2 <;> simp [hm]

omit [CompleteSpace A] in
theorem adPot_add_smul (Q Φ Ψ : Finset V → A) (t : ℝ) :
    adPot Q (Φ + t • Ψ) = adPot Q Φ + t • adPot Q Ψ := by
  funext Z
  simp only [adPot, Pi.add_apply, Pi.smul_apply, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [Ring.lie_def, Ring.lie_def, Ring.lie_def, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    smul_sub]
  abel

end Potential

open Potential

/-! ### The bound -/

namespace LocalSplitting

variable {𝔄 : LocalNet ℂ V A} {c M : ℝ} (C : LocalSplitting 𝔄 c M)

/-- **The second order of the effective Hamiltonian**, `K₂(Z) = 𝒟_Z ([S_0, D + V / 2]_Z)`. -/
noncomputable def secondPot (lam : ℝ) (H : Finset V → A) : Finset V → A :=
  fun Z ↦ C.diag Z (adPot (C.genPot lam H 0)
    (C.diagPot lam H 0 + (1 / 2 : ℝ) • C.offDiagPot lam H 0) Z)

variable [CompleteSpace A] {lam : ℝ} {H : Finset V → A} {u : Finset V → ℝ}

/-- **The new terms of one step after their first commutators**: with
`r = 4 c e^{-κ'} ‖Ψ‖_κ / (λ (κ - κ')) < 1`,
`‖W - [Q, D + Ψ / 2]‖_{κ'} ≤ r² / (1 - r) (‖D‖_κ + ‖Ψ‖_κ)`. -/
theorem normLE_newTerms_sub (hl : 0 < lam) {κ κ' d v : ℝ} (hκ' : 0 ≤ κ') (h : κ' < κ)
    {D Ψ : Finset V → A} (hD : NormLE κ D d u) (hΨ : NormLE κ Ψ v u) (hu : IsWeight u)
    (hr1 : stepRate c lam κ κ' * v < 1) :
    NormLE κ' (C.newTerms lam D Ψ - adPot (C.gen lam Ψ) (D + (1 / 2 : ℝ) • Ψ))
      ((stepRate c lam κ κ' * v) ^ 2 / (1 - stepRate c lam κ κ' * v) * (d + v)) u := by
  have hr := (rate_gen_eq c lam κ κ' v).le
  have hQ := C.normLE_gen hl hΨ hu
  have ha : ∀ {a : ℕ → ℝ}, (∀ m, |a m| ≤ (m.factorial : ℝ)⁻¹) →
      ∀ m, |if m < 2 then 0 else a m| ≤ (m.factorial : ℝ)⁻¹ := fun h m ↦ by
    split_ifs
    · rw [abs_zero]
      positivity
    · exact h m
  have h0 : ∀ a : ℕ → ℝ, ∀ m < 2, (if m < 2 then 0 else a m) = 0 := fun a m hm ↦ ite_eq_left hm
  have h1 := NormLE.adSeries_pow (ha abs_inv_factorial_le) (h0 _) hQ hD hu hκ' h hr hr1
  have h2 := NormLE.adSeries_pow (ha abs_gapCoeff_le) (h0 _) hQ hΨ hu hκ' h hr hr1
  rw [← adSeries_sub_first abs_inv_factorial_le] at h1
  rw [← adSeries_sub_first abs_gapCoeff_le] at h2
  have h3 := h1.add h2 hu
  have h4 : C.newTerms lam D Ψ - adPot (C.gen lam Ψ) (D + (1 / 2 : ℝ) • Ψ) =
      adSeries (fun m ↦ (m.factorial : ℝ)⁻¹) (C.gen lam Ψ) D -
          (((Nat.factorial 0 : ℕ) : ℝ)⁻¹ • D +
            ((Nat.factorial 1 : ℕ) : ℝ)⁻¹ • adPot (C.gen lam Ψ) D) +
        (adSeries gapCoeff (C.gen lam Ψ) Ψ -
          (gapCoeff 0 • Ψ + gapCoeff 1 • adPot (C.gen lam Ψ) Ψ)) := by
    have h5 : gapCoeff 1 = 1 / 2 := by norm_num [gapCoeff, Nat.factorial]
    rw [newTerms, conjPot, adPot_add_smul, gapCoeff_zero, h5]
    simp only [Nat.factorial, Nat.cast_one, inv_one, one_smul, zero_smul, mul_one]
    abel
  rw [h4]
  exact h3.mono (le_of_eq (by ring))

variable {C} {κ : ℕ → ℝ} {ρ E : ℝ} {n : ℕ}

/-- **The effective Hamiltonian to second order**, for any decay rates: with the size `e_0` of the
first rotation, `‖D_n - D_0 - K₂‖_{κ_n} ≤ e_0 E (e_0 + m / (1 - ρ))`, where `m` bounds the factor
`(2 + ρ) μ_1 E` of the second step, if there is one. -/
theorem Schedule.normLE_diagPot_sub_secondPot (hS : C.Schedule H lam κ ρ E n u) (hn : 0 < n)
    {m : ℝ} (hm0 : 0 ≤ m) (hm : 1 < n → (2 + ρ) * stepRate (M * c) lam (κ 1) (κ 2) * E ≤ m) :
    NormLE (κ n) (C.diagPot lam H n - C.diagPot lam H 0 - C.secondPot lam H)
      (C.rotationSize lam H κ ρ 0 u * E * (C.rotationSize lam H κ ρ 0 u + m / (1 - ρ))) u := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact fun x ↦ hV.elim x
  have hu := hS.weight
  have hρ := hS.factor_pos
  have hρ1 : ρ < 1 := by linarith [hS.factor_le]
  have hE0 := hS.nonneg
  have hM := C.one_le
  set e := C.rotationSize lam H κ ρ 0 u with he
  have he0 : 0 ≤ e := hS.rotationSize_nonneg hn
  -- the first step
  have h1 : NormLE (κ 1) (C.diagPot lam H 1 - C.diagPot lam H 0 - C.secondPot lam H)
      (e * E * e) u := by
    set v := localNorm (κ 0) (C.offDiagPot lam H 0) u with hv
    set d := localNorm (κ 0) (C.diagPot lam H 0) u with hd
    set μ := stepRate c lam (κ 0) (κ 1) with hμ
    have hv0 : 0 ≤ v := localNorm_nonneg _ _ hu
    have hd0 : 0 ≤ d := localNorm_nonneg _ _ hu
    have hμ0 : 0 ≤ μ := stepRate_nonneg C.nonneg hS.lam_pos (hS.rate_lt 0 hn)
    have hMμ : stepRate (M * c) lam (κ 0) (κ 1) = M * μ := stepRate_mul c lam _ _
    have hdv : d + v ≤ E := hS.norm_le
    have h2 := hS.step_le 0 hn
    rw [hMμ] at h2
    have he' : e = (2 + ρ) / 2 * (M * (μ * v)) := by
      rw [he, rotationSize, hMμ]
      ring
    set r := μ * v with hr
    have hr0 : 0 ≤ r := mul_nonneg hμ0 hv0
    have h3 : r ≤ M * μ * E := by
      rw [hr]
      calc μ * v ≤ M * μ * v := by
            gcongr
            exact le_mul_of_one_le_left hμ0 hM
        _ ≤ _ := by
            gcongr
            linarith
    have h4 : (2 + ρ) * r ≤ ρ := le_trans (by nlinarith) h2
    obtain ⟨h5, h6⟩ := div_one_sub_le hρ hr0 h4
    have h7 := (C.normLE_newTerms_sub hS.lam_pos (hS.rate_nonneg 0 hn) (hS.rate_lt 0 hn)
      (hS.finite_diag.normLE hu) (hS.finite_offDiag.normLE hu) hu h5).of_norm_le_mul
        (Ψ := C.diagPot lam H 1 - C.diagPot lam H 0 - C.secondPot lam H)
        (zero_le_one.trans hM) hu fun Z ↦ by
          have h8 : (C.diagPot lam H 1 - C.diagPot lam H 0 - C.secondPot lam H) Z =
              C.diag Z ((C.newTerms lam (C.diagPot lam H 0) (C.offDiagPot lam H 0) -
                adPot (C.gen lam (C.offDiagPot lam H 0))
                  (C.diagPot lam H 0 + (1 / 2 : ℝ) • C.offDiagPot lam H 0)) Z) := by
            rw [C.diagPot_succ, add_sub_cancel_left, Pi.sub_apply, Pi.sub_apply, map_sub]
            rfl
          rw [h8]
          exact C.norm_diag_le _ _
    refine h7.mono ?_
    have h9 : r ≤ e := by
      rw [he']
      nlinarith [mul_nonneg (sub_nonneg.mpr hM) hr0, mul_nonneg hρ.le (mul_nonneg
        (zero_le_one.trans hM) hr0)]
    calc M * (r ^ 2 / (1 - r) * (d + v)) = M * (r / (1 - r)) * r * (d + v) := by ring
      _ ≤ M * ((2 + ρ) / 2 * r) * e * E := by gcongr
      _ = e * E * e := by
          rw [he']
          ring
  -- the other steps
  have h2 : ∀ j, j + 1 < n → C.rotationSize lam H κ ρ (j + 1) u ≤ ρ ^ j * (m * e) := by
    intro j
    induction j with
    | zero =>
      intro hj
      have h3 := (hS.step' hn).2
      have h4 := stepRate_nonneg C.bound_nonneg hS.lam_pos (hS.rate_lt 1 hj)
      have h5 := hm hj
      calc C.rotationSize lam H κ ρ 1 u
          ≤ (2 + ρ) / 2 * stepRate (M * c) lam (κ 1) (κ 2) * (2 * (e * E)) := by
            rw [rotationSize]
            gcongr
        _ = (2 + ρ) * stepRate (M * c) lam (κ 1) (κ 2) * E * e := by ring
        _ ≤ ρ ^ 0 * (m * e) := by
            rw [pow_zero, one_mul]
            gcongr
    | succ j ih =>
      intro hj
      have hj' : j + 1 < n := Nat.lt_of_succ_lt hj
      have h3 := (hS.step' hj').2
      have h4 := stepRate_nonneg C.bound_nonneg hS.lam_pos (hS.rate_lt _ hj)
      have h5 := hS.step_le _ hj
      have h6 := hS.rotationSize_nonneg hj'
      calc C.rotationSize lam H κ ρ (j + 1 + 1) u
          ≤ (2 + ρ) / 2 * stepRate (M * c) lam (κ (j + 1 + 1)) (κ (j + 1 + 1 + 1)) *
              (2 * (C.rotationSize lam H κ ρ (j + 1) u * E)) := by
            rw [rotationSize]
            gcongr
        _ = (2 + ρ) * stepRate (M * c) lam (κ (j + 1 + 1)) (κ (j + 1 + 1 + 1)) * E *
              C.rotationSize lam H κ ρ (j + 1) u := by ring
        _ ≤ ρ * (ρ ^ j * (m * e)) := by
            gcongr
            exact ih hj'
        _ = _ := by ring
  have h3 : ∀ j < n, NormLE (κ (j + 1))
      (C.diagPot lam H (j + 1) - C.diagPot lam H 0 - C.secondPot lam H)
      (e * E * e + (∑ i ∈ range j, ρ ^ i) * (m * e) * E) u := by
    intro j
    induction j with
    | zero => simpa using fun _ ↦ h1
    | succ j ih =>
      intro hj
      have hj' : j < n := Nat.lt_of_succ_lt hj
      have h4 := (hS.step' hj).1.add ((ih hj').mono_rate hu (hS.rate_lt _ hj).le) hu
      have h5 : C.diagPot lam H (j + 1 + 1) - C.diagPot lam H (j + 1) +
          (C.diagPot lam H (j + 1) - C.diagPot lam H 0 - C.secondPot lam H) =
          C.diagPot lam H (j + 1 + 1) - C.diagPot lam H 0 - C.secondPot lam H := by abel
      rw [h5] at h4
      refine h4.mono ?_
      have h6 := mul_le_mul_of_nonneg_right (h2 j hj) hE0
      rw [sum_range_succ]
      linarith
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  refine (h3 j j.lt_succ_self).mono ?_
  have h4 : ∑ i ∈ range j, ρ ^ i ≤ (1 - ρ)⁻¹ :=
    ((summable_geometric_of_lt_one hρ.le hρ1).sum_le_tsum _
      (fun _ _ ↦ by positivity)).trans_eq (tsum_geometric_of_lt_one hρ.le hρ1)
  calc _ ≤ e * E * e + (1 - ρ)⁻¹ * (m * e) * E := by gcongr
    _ = _ := by ring

variable (C) {κ₀ κ' : ℝ}

/-- **The effective Hamiltonian to second order**: for `n ≥ 1` and `λ ≥ n λ₀`,
`‖D_n - 𝒟(H) - K₂‖_{κ'} ≤ (5 / 16) n (λ₀ / λ)² ‖V‖_{κ₀}`. The bound is per site and does not depend
on the number of sites, which may be infinite. -/
theorem normLE_diagPot_sub_secondPot_scale (hl : 0 < lam) (hκ' : 0 ≤ κ') (h : κ' < κ₀)
    (hn : 0 < n) (hlam : n * C.scale H κ₀ κ' u ≤ lam) (hu : IsWeight u)
    (hHf : HasFiniteNorm κ₀ H u) :
    NormLE κ' (C.diagPot lam H n - (fun Z ↦ C.diag Z (H Z)) - C.secondPot lam H)
      (5 / 16 * n * (C.scale H κ₀ κ' u / lam) ^ 2 *
        localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u) u := by
  have hS := C.schedule_half hl hκ' h hn hlam hu hHf
  have h0 := C.rotationSize_zero_le (H := H) hl h n hu
  have hv := localNorm_nonneg κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) hu
  have hd := localNorm_nonneg κ₀ (fun Z ↦ C.diag Z (H Z)) hu
  have hs := C.scale_nonneg (H := H) h hu
  have he := hS.rotationSize_nonneg hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hδ : 0 < κ₀ - κ' := sub_pos.mpr h
  have hc := C.bound_nonneg
  set v := localNorm κ₀ (fun Z ↦ H Z - C.diag Z (H Z)) u with hvdef
  set d := localNorm κ₀ (fun Z ↦ C.diag Z (H Z)) u with hddef
  set e := C.rotationSize lam H (decayRate κ₀ κ' n) (1 / 2) 0 u with hedef
  set x := C.scale H κ₀ κ' u / lam with hx
  have hx0 : 0 ≤ x := div_nonneg hs hl.le
  have h1 : e * (d + v) ≤ x / 4 * v := by
    have h2 : C.scale H κ₀ κ' u / (2 * lam) = x / 2 := by rw [hx]; field_simp
    rw [h2, show e / (1 - 1 / 2) = 2 * e by ring] at h0
    linarith
  have h2 : e ≤ x / 4 := by
    rcases (add_nonneg hd hv).eq_or_lt with hE | hE
    · have hv0 : v = 0 := by linarith
      have h3 : e = 0 := by
        change _ * v = 0
        rw [hv0, mul_zero]
      rw [h3]
      positivity
    · exact le_of_mul_le_mul_right (h1.trans (by gcongr; linarith)) hE
  have hm : 1 < n → (2 + 1 / 2) * stepRate (M * c) lam (decayRate κ₀ κ' n 1)
      (decayRate κ₀ κ' n 2) * (d + v) ≤ n * x / 2 := by
    intro hn1
    have hn2 : (0 : ℝ) < n := by linarith
    have h3 : decayRate κ₀ κ' n 1 - decayRate κ₀ κ' n 2 = (κ₀ - κ') / (2 * n) := by
      simp only [decayRate]
      push_cast
      field_simp
      ring
    have h4 : κ' ≤ decayRate κ₀ κ' n 2 := by
      have h5 : ((1 : ℕ) : ℝ) / n ≤ 1 := by
        rw [div_le_one hn2]
        exact_mod_cast hn1.le
      have h6 : 0 ≤ (κ₀ - κ') / 2 * (1 - ((1 : ℕ) : ℝ) / n) :=
        mul_nonneg (by positivity) (by linarith)
      rw [decayRate]
      linarith
    calc _ ≤ (2 + 1 / 2) * (4 * (M * c) * Real.exp (-κ') / (lam * ((κ₀ - κ') / (2 * n)))) *
          (d + v) := by
          rw [stepRate, h3]
          gcongr
      _ = n * x / 2 := by
          rw [hx, scale, ← hvdef, ← hddef]
          field_simp
          ring
  have h3 := hS.normLE_diagPot_sub_secondPot hn (m := n * x / 2) (by positivity) hm
  refine (h3.mono_rate hu (rate_le_decayRate h hn)).mono ?_
  calc e * (d + v) * (e + n * x / 2 / (1 - 1 / 2))
      ≤ x / 4 * v * (x / 4 + n * x / 2 / (1 - 1 / 2)) := by gcongr
    _ = (1 / 16 + n / 4) * x ^ 2 * v := by ring
    _ ≤ 5 / 16 * n * x ^ 2 * v := by
        gcongr
        linarith

end LocalSplitting

/-! ### The comparison with the transformation of one region -/

namespace CommutatorSolution

open LocalSplitting LocalBlockSplitting

variable {𝔄 : LocalNet ℂ V A} {N : Finset V → A} {c M lam : ℝ} {H : Finset V → A} {Λ : Finset V}
  {C : CommutatorSolution 𝔄 N c M} (hC : C.IsReduced)
include hC

omit [DecidableEq V] in
/-- `𝒟_Λ [N_Λ, X] = 0`. -/
theorem diag_lie {X : A} (hX : X ∈ 𝔄.region Λ) (h : ⁅N Λ, X⁆ ∈ 𝔄.region Λ) :
    C.diag Λ ⁅N Λ, X⁆ = 0 := by
  have h1 := C.lie_prim (Finset.Subset.refl Λ) h
  have h2 := (C.commute_diag (Finset.Subset.refl Λ) hX).eq
  have h3 : ⁅X - C.diag Λ X, N Λ⁆ = -⁅N Λ, X⁆ := by
    rw [Ring.lie_def, Ring.lie_def, sub_mul, mul_sub, h2]
    abel
  rw [hC.prim_lie hX h, h3] at h1
  exact sub_eq_neg_self.mp h1.symm

omit [DecidableEq V] in
/-- `𝒟_Λ [𝒮_Λ X, 𝒟_Λ Y] = 0`: the commutator is `[N_Λ, [𝒮_Λ 𝒮_Λ X, 𝒟_Λ Y]]`. -/
theorem diag_lie_prim_diag {X Y : A} (hX : X ∈ 𝔄.region Λ)
    (hY : Y ∈ 𝔄.region Λ) : C.diag Λ ⁅C.prim Λ X, C.diag Λ Y⁆ = 0 := by
  have hs := C.prim_mem hX
  have hD := C.diag_mem hY
  have hlie : ∀ {X Y : A}, X ∈ 𝔄.region Λ → Y ∈ 𝔄.region Λ → ⁅X, Y⁆ ∈ 𝔄.region Λ := fun h h' ↦ by
    rw [Ring.lie_def]
    exact sub_mem (mul_mem h h') (mul_mem h' h)
  have h1 := C.lie_prim (Finset.Subset.refl Λ) hs
  rw [hC.diag_prim hX, zero_sub, Ring.lie_def] at h1
  have h2 := (C.commute_diag (Finset.Subset.refl Λ) hY).eq
  have h3 : ⁅N Λ, ⁅C.prim Λ (C.prim Λ X), C.diag Λ Y⁆⁆ = ⁅C.prim Λ X, C.diag Λ Y⁆ := by
    set s := C.prim Λ X
    set t := C.prim Λ s
    set D := C.diag Λ Y
    calc ⁅N Λ, ⁅t, D⁆⁆ = -(t * N Λ - N Λ * t) * D + D * (t * N Λ - N Λ * t) +
          (t * (N Λ * D - D * N Λ) - (N Λ * D - D * N Λ) * t) := by
          simp only [Ring.lie_def]
          noncomm_ring
      _ = ⁅s, D⁆ := by
          rw [h1, h2, Ring.lie_def]
          noncomm_ring
  rw [← h3]
  exact diag_lie hC (hlie (C.prim_mem hs) hD) (by rw [h3]; exact hlie hs hD)

/-- `K₂(Z) = (1 / 2) 𝒟_Z ([S_0, V]_Z)`. -/
theorem secondPot_eq (hH : IsLocal 𝔄 H) (Z : Finset V) :
    C.secondPot lam H Z =
      (1 / 2 : ℝ) • C.diag Z (adPot (C.genPot lam H 0) (C.offDiagPot lam H 0) Z) := by
  have h1 : C.diag Z (adPot (C.genPot lam H 0) (C.diagPot lam H 0) Z) = 0 := by
    rw [adPot, map_sum]
    refine sum_eq_zero fun p hp ↦ ?_
    obtain ⟨-, -, hZ⟩ := mem_filter.mp hp
    have h2 : p.1 ⊆ Z := hZ ▸ subset_union_left
    have h3 : p.2 ⊆ Z := hZ ▸ subset_union_right
    have h4 : H p.1 - C.diag p.1 (H p.1) ∈ 𝔄.region p.1 :=
      sub_mem (hH _) (C.diag_mem (hH _))
    change C.diag Z ⁅lam⁻¹ • C.prim p.1 (H p.1 - C.diag p.1 (H p.1)), C.diag p.2 (H p.2)⁆ = 0
    rw [← prim_eq_of_subset hC h2 h4, ← diag_eq_of_subset hC h3 (hH _), Ring.lie_def,
      smul_mul_assoc, mul_smul_comm, ← smul_sub, ← Ring.lie_def, ← Complex.coe_smul, map_smul,
      diag_lie_prim_diag hC (𝔄.mem_region_of_subset h2 h4)
        (𝔄.mem_region_of_subset h3 (hH _)), smul_zero]
  rw [secondPot, adPot_add_smul, Pi.add_apply, Pi.smul_apply, map_add, h1, zero_add,
    ← Complex.coe_smul, map_smul, Complex.coe_smul]

/-- **The operator of `K₂` in a finite region is the second order of the transformation of that
region**, for the perturbation `λ⁻¹ H_Λ` of `N_Λ`. -/
theorem totalOn_secondPot (hN : N Λ ∈ 𝔄.region Λ) (hl : lam ≠ 0) (hH : IsLocal 𝔄 H) :
    totalOn Λ (C.secondPot lam H) =
      lam • ((C.toBlockSplitting hN).effectiveCoeff ((lam⁻¹ : ℂ) • regionPot hH Λ) 2 : A) := by
  have hP := isReduced_toBlockSplitting hC hN
  have hd := isClosedDerivation_inner (⟨N Λ, hN⟩ : 𝔄.region Λ)
  have hk := diag_mem_graph_toBlockSplitting (C := C) hN
  have hl' : (lam : ℂ) ≠ 0 := by exact_mod_cast hl
  have hT : totalOn Λ H ∈ 𝔄.region Λ := (regionPot hH Λ).property
  have hDl : IsLocal 𝔄 (C.diagPot lam H 0) := fun Z ↦ C.diag_mem (hH Z)
  have hVl : IsLocal 𝔄 (C.offDiagPot lam H 0) := fun Z ↦ sub_mem (hH Z) (C.diag_mem (hH Z))
  have hQl : IsLocal 𝔄 (C.genPot lam H 0) := fun Z ↦ by
    change lam⁻¹ • C.prim Z (C.offDiagPot lam H 0 Z) ∈ _
    rw [← Complex.coe_smul]
    exact (𝔄.region Z).smul_mem (C.prim_mem (hVl Z)) _
  have hsum : IsLocal 𝔄 (C.diagPot lam H 0 + (1 / 2 : ℝ) • C.offDiagPot lam H 0) :=
    hDl.add fun Z ↦ by
      rw [Pi.smul_apply, ← Complex.coe_smul]
      exact (𝔄.region Z).smul_mem (hVl Z) _
  have h1 : totalOn Λ (C.diagPot lam H 0) = C.diag Λ (totalOn Λ H) := (diag_totalOn hC hH).symm
  have h2 : totalOn Λ (C.offDiagPot lam H 0) = totalOn Λ H - C.diag Λ (totalOn Λ H) := by
    rw [diag_totalOn hC hH, totalOn, totalOn, totalOn, ← sum_sub_distrib]
    rfl
  have h3 : totalOn Λ (C.diagPot lam H 0 + (1 / 2 : ℝ) • C.offDiagPot lam H 0) =
      C.diag Λ (totalOn Λ H) + (1 / 2 : ℝ) • (totalOn Λ H - C.diag Λ (totalOn Λ H)) := by
    rw [← h2, ← h1, totalOn, totalOn, totalOn, smul_sum, ← sum_add_distrib]
    rfl
  have h4 := diag_totalOn (Λ := Λ) hC (hQl.adPot hsum)
  refine h4.symm.trans ?_
  rw [totalOn_adPot hQl hsum, totalOn_genPot_zero hC hH, h3,
    BlockSplitting.effectiveCoeff_two _ (BlockSplitting.diag_lie_prim_diag _ hP
      (hP.diag_diag_mul hd hk) (hP.diag_mul_diag hd hk)), BlockSplitting.generatorCoeff_one]
  have h5 := diag_lie_prim_diag hC hT hT
  have h6 : (((1 / 2 : ℂ) • (C.toBlockSplitting hN).diag
      ⁅(C.toBlockSplitting hN).prim ((lam⁻¹ : ℂ) • regionPot hH Λ),
        (lam⁻¹ : ℂ) • regionPot hH Λ -
          (C.toBlockSplitting hN).diag ((lam⁻¹ : ℂ) • regionPot hH Λ)⁆ : 𝔄.region Λ) : A) =
      (1 / 2 : ℂ) • C.diag Λ ⁅C.prim Λ ((lam⁻¹ : ℂ) • totalOn Λ H),
        (lam⁻¹ : ℂ) • totalOn Λ H - C.diag Λ ((lam⁻¹ : ℂ) • totalOn Λ H)⁆ := rfl
  rw [h6]
  set T := totalOn Λ H
  simp only [← Complex.coe_smul, map_smul, Ring.lie_def, mul_add, add_mul, map_sub, map_add,
    smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul, smul_sub, smul_add, smul_smul] at h5 ⊢
  rw [sub_eq_zero] at h5
  rw [h5]
  push_cast
  match_scalars
  all_goals field_simp
  ring

end CommutatorSolution

end ManyBody
