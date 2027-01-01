/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroundStateClustering
import LGTLean.Net.LocalPerturbation

/-!
# A distant term of a gapped Hamiltonian and the ground state

`H_s = Σ_x D_x + Σ_k h_k + s B`, `0 ≤ s ≤ 1`, with `D_x` on the site `x`, of any norm, `h_k` on the
sites in `S k`, and `B` on those in `S k₀`. Let all `H_s` have a unique ground state `Ω_s` and a gap
of at least `Δ > 0`. If `A` is an operator on sites `Z` at the distance `r` from `S k₀`, then

`|⟨A⟩_{Ω_1} - ⟨A⟩_{Ω_0}| ≤ C (|Z| + 1) ‖A‖ e^{-κ r}`

with `C`, `κ > 0` that depend on `Δ`, a bound for the terms and one for `‖B‖` only
(`ManyBody.exists_distant_change_le`). So a term of any size can be switched on or off.

*Proof.* `ManyBody.norm_expectation_sub_le_of_chain`, for steps of `s` with the change `Δ / 4`, and
the propagation bound `ManyBody.norm_heisenberg_commutator_le_onsite`.

**Where the exponential rate comes from.** One often finds a decay faster than every power only,
since a filter in time that gives the ground state exactly cannot decay exponentially. Here only
expectation values in a ground state above which there is a gap are compared, for a change of the
Hamiltonian by at most `Δ / 4`, and the filter is a Gaussian of the variance `h`. It leaves an error
`e^{-h Δ²/2}`; cut off at the time `T` it leaves `e^{-T²/(2h)}`; and up to the time `T` the
propagation bound gives `e^{w T - r}`, with a velocity `w` that depends on the terms `h_k` only, not
on the size of the `D_x`. With `T` proportional to `r` and `h = T / Δ` all three are exponentially
small in `r`. The number of steps, about `4 ‖B‖ / Δ`, does not depend on `r`.

That a local change of a gapped Hamiltonian changes its ground state locally is due to S. Bachmann,
S. Michalakis, B. Nachtergaele and R. Sims, arXiv:1102.0842, by the spectral flow; with an
exponential rate it is due to W. De Roeck and M. Schütz, arXiv:1501.04571.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset Matrix GaussianFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody

/-- **A distant term changes a gapped ground state little.** -/
theorem exists_distant_change_le {Δ v β : ℝ} (hΔ : 0 < Δ) (hv0 : 0 < v) (hβ : 0 ≤ β) :
    ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ {V K : Type*} [Fintype V] [DecidableEq V] [Fintype K]
      [DecidableEq K] {n : Type*} [Fintype n] [DecidableEq n] {𝔄 : LocalNet ℂ V (Matrix n n ℂ)}
      {S : K → Finset V} {D : V → Matrix n n ℂ} {h : ℝ → K → Matrix n n ℂ} {B : Matrix n n ℂ}
      {k₀ : K}, (∀ x, D x ∈ 𝔄.region {x}) → (∀ x, (D x).IsHermitian) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k, h s k ∈ 𝔄.region (S k)) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ k, (h s k).IsHermitian) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j, ∑ k ∈ near S j, ‖h s k‖ ≤ v) →
      B ∈ 𝔄.region (S k₀) → ‖B‖ ≤ β →
      (∀ s s', ∑ k, h s' k - ∑ k, h s k = ((s' - s : ℝ) : ℂ) • B) →
      ∀ {E : ℝ → ℝ} {Ω : ℝ → EuclideanSpace ℂ n},
      (∀ s ∈ Set.Icc (0 : ℝ) 1, IsGapped (∑ x, D x + ∑ k, h s k) (E s) Δ) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1,
        groundSpace (∑ x, D x + ∑ k, h s k) (E s) = Submodule.span ℂ {Ω s}) →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, ‖Ω s‖ = 1) →
      ∀ {d : V → ℕ}, (∀ k, ∀ x ∈ S k, ∀ y ∈ S k, d x ≤ d y + 1) → (∀ y ∈ S k₀, d y = 0) →
      ∀ {Z : Finset V} {r : ℕ}, (∀ z ∈ Z, r ≤ d z) → ∀ {A : Matrix n n ℂ}, A ∈ 𝔄.region Z →
        ‖⟪Ω 1, toEuclideanLin A (Ω 1)⟫_ℂ - ⟪Ω 0, toEuclideanLin A (Ω 0)⟫_ℂ‖ ≤
          C * (Z.card + 1) * ‖A‖ * Real.exp (-(κ * r)) := by
  set w := 2 * Real.exp 1 * v with hw
  have hw0 : 0 < w := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * β / Δ)
  have hM0 : (0 : ℝ) < M := lt_of_le_of_lt (by positivity) hM
  set C := 2 * M * (4 + 4 * β / w) with hC
  refine ⟨C + 2, min (Δ / (4 * w)) (1 / 4), by positivity, by positivity, ?_⟩
  intro V K _ _ _ _ n _ _ 𝔄 S D h B k₀ hD hDs hh hhs hv hB hBβ hdiff E Ω hgap hline hΩ d hd hd0 Z r
    hZ A hA
  have hnorm : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖⟪Ω s, toEuclideanLin A (Ω s)⟫_ℂ‖ ≤ ‖A‖ := fun s hs ↦ by
    refine (norm_inner_le_norm _ _).trans ?_
    have h1 := l2_opNorm_mulVec A (Ω s)
    rw [hΩ s hs, mul_one] at h1
    rw [hΩ s hs, one_mul]
    exact h1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h1 := (norm_sub_le _ _).trans (add_le_add (hnorm 1 ⟨zero_le_one, le_rfl⟩)
      (hnorm 0 ⟨le_rfl, zero_le_one⟩))
    refine h1.trans ?_
    rw [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    have h2 : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
    have h3 : 0 ≤ C := by positivity
    have h4 : 2 ≤ (C + 2) * (Z.card + 1) := by nlinarith
    nlinarith [norm_nonneg A]
  have hmem : ∀ j ≤ M, ((j : ℝ) / M) ∈ Set.Icc (0 : ℝ) 1 := fun j hj ↦
    ⟨by positivity, (div_le_one hM0).2 (Nat.cast_le.2 hj)⟩
  have hdiffj : ∀ j : ℕ, (∑ x, D x + ∑ k, h (((j + 1 : ℕ) : ℝ) / M) k) -
      (∑ x, D x + ∑ k, h ((j : ℝ) / M) k) = ((1 / M : ℝ) : ℂ) • B := fun j ↦ by
    rw [add_sub_add_left_eq_sub, hdiff]
    congr 2
    push_cast
    ring
  have hB' : ‖((1 / M : ℝ) : ℂ) • B‖ ≤ β / M := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right hBβ hM0.le
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hβM : β / M ≤ β := div_le_self hβ hM1
  have main := norm_expectation_sub_le_of_chain (M := M)
    (H := fun j ↦ ∑ x, D x + ∑ k, h ((j : ℝ) / M) k) (E := fun j ↦ E ((j : ℝ) / M))
    (Ω := fun j ↦ Ω ((j : ℝ) / M)) hΔ
    (fun j hj ↦ IsHermitian.add (isSelfAdjoint_sum _ fun x _ ↦ hDs x)
      (isSelfAdjoint_sum _ fun k _ ↦ hhs _ (hmem j hj) k))
    (fun j hj ↦ hgap _ (hmem j hj)) (fun j hj ↦ hline _ (hmem j hj))
    (fun j hj ↦ hΩ _ (hmem j hj)) (fun j hj ↦ by
      rw [hdiffj]
      refine hB'.trans ?_
      rw [div_le_div_iff₀ hM0 (by norm_num : (0 : ℝ) < 4)]
      have h1 := (div_lt_iff₀ hΔ).1 hM
      linarith) A
    (C₀ := 2 * ‖A‖ * β * Z.card) (w := w) (r := r) (by positivity) hw0 (Nat.cast_nonneg r)
    (fun j hj t ↦ by
      rw [hdiffj]
      refine (norm_heisenberg_commutator_le_onsite hD hDs (hh _ (hmem j hj.le))
        (hhs _ (hmem j hj.le)) hv0 (hv _ (hmem j hj.le)) hd hd0 hr hZ
        (Subalgebra.smul_mem _ hB _) hA t).trans ?_
      have h1 : Real.exp (w * |t|) - 1 ≤ Real.exp (w * |t|) := by linarith
      have h2 := hB'.trans hβM
      have h3 : 0 ≤ Real.exp (w * |t|) - 1 := sub_nonneg.2 (Real.one_le_exp (by positivity))
      calc _ ≤ 2 * ‖A‖ * β * Z.card * Real.exp (-r) * (Real.exp (w * |t|) - 1) := by gcongr
        _ ≤ _ := by gcongr)
  rw [div_self hM0.ne', Nat.cast_zero, zero_div] at main
  refine main.trans ?_
  set κ := min (Δ / (4 * w)) (1 / 4) with hκ
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have e1 : Real.exp (-(Δ * r) / (4 * w)) ≤ Real.exp (-(κ * r)) := by
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right (min_le_left (Δ / (4 * w)) (1 / 4)) hr0
    have h2 : -(Δ * r) / (4 * w) = -(Δ / (4 * w) * r) := by ring
    rw [h2]
    linarith
  have e2 : r * Real.exp (-(r : ℝ) / 2) ≤ 4 * Real.exp (-(κ * r)) := by
    have h1 := Real.add_one_le_exp ((r : ℝ) / 4)
    have h2 : Real.exp (-(r : ℝ) / 2) = Real.exp (-(r / 4)) * Real.exp (-(r / 4)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h3 : (r : ℝ) ≤ 4 * Real.exp (r / 4) := by linarith
    have h4 : Real.exp ((r : ℝ) / 4) * Real.exp (-(r / 4)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h5 : Real.exp (-((r : ℝ) / 4)) ≤ Real.exp (-(κ * r)) := by
      refine Real.exp_le_exp.2 ?_
      have h6 := mul_le_mul_of_nonneg_right (min_le_right (Δ / (4 * w)) (1 / 4)) hr0
      linarith
    calc (r : ℝ) * Real.exp (-(r : ℝ) / 2) ≤
          4 * Real.exp (r / 4) * (Real.exp (-(r / 4)) * Real.exp (-(r / 4))) := by
          rw [h2]
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 4 * Real.exp (-(r / 4)) := by linear_combination 4 * Real.exp (-((r : ℝ) / 4)) * h4
      _ ≤ _ := by linarith
  have e3 : 2 * ‖A‖ * β * Z.card * (r / (2 * w)) * Real.exp (-(r : ℝ) / 2) ≤
      ‖A‖ * Z.card * (4 * β / w) * Real.exp (-(κ * r)) := by
    have h1 := mul_le_mul_of_nonneg_left e2 (show 0 ≤ ‖A‖ * β * Z.card / w by positivity)
    calc _ = ‖A‖ * β * Z.card / w * (r * Real.exp (-(r : ℝ) / 2)) := by field_simp
      _ ≤ _ := h1
      _ = _ := by ring
  calc _ ≤ 2 * M * (4 * ‖A‖ * Real.exp (-(κ * r)) +
        ‖A‖ * Z.card * (4 * β / w) * Real.exp (-(κ * r))) := by gcongr
    _ ≤ (C + 2) * (Z.card + 1) * ‖A‖ * Real.exp (-(κ * r)) := by
      have h1 : 2 * M * (4 * ‖A‖ * Real.exp (-(κ * r)) +
          ‖A‖ * Z.card * (4 * β / w) * Real.exp (-(κ * r))) =
          (2 * M * (4 + Z.card * (4 * β / w))) * (‖A‖ * Real.exp (-(κ * r))) := by ring
      rw [h1, mul_assoc ((C + 2) * _)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h2 : (0 : ℝ) ≤ Z.card := Nat.cast_nonneg _
      have h3 : 0 ≤ 4 * β / w := by positivity
      rw [hC]
      nlinarith [mul_nonneg hM0.le h2, mul_nonneg hM0.le h3]

end ManyBody
