/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AlgebraEntropyLower

/-!
# Gibbs states of `u + T` on `ℓ²` and the variational principle

Let `u ≥ 0` be a function on a set `Z`, not bounded, and `T` a bounded self-adjoint operator of
`ℓ²(Z)`. A **thermal family** of `H = u + T` at the inverse temperature `β`
(`LGT.IsThermalFamily`) is an orthonormal family of eigenvectors `H ψ_k = λ_k ψ_k` with the weights
`p_k = e^{-β λ_k} / z`, `∑_k p_k = 1`. It is the spectral decomposition of the Gibbs state
`ρ = ∑_k p_k |ψ_k⟩⟨ψ_k|` on the closed span of the family, which is the whole space or a subspace
such as that of the gauge-invariant functions. Trace class operators are not used: the entropy is
`S(ρ) = ∑_k η(p_k)`, `η t = -t log t`, in `[0, ∞]`.

**The variational principle** (`LGT.IsThermalFamily.tsum_negMulLog_le`). Let
`σ = ∑_i q_i |φ_i⟩⟨φ_i|` with orthonormal `φ_i` in the closed span of the family and
`∑_i q_i = 1`. If the expectation value of `u` in `σ` is at most that in `ρ`, then

`S(σ) ≤ S(ρ) + β (tr (σ T) - tr (ρ T))`.

There is no hypothesis on the finiteness of the energies or of the entropies.

*Proof.* If `S(ρ) = ∞` there is nothing to prove. Otherwise the energies are finite. For
`w_{ik} = |⟨ψ_k, φ_i⟩|²` one has `η(q_i) ≤ ∑_k w_{ik} (p_k - q_i - q_i log p_k)`, and
`∑_k w_{ik} λ_k ≤ ⟨φ_i, H φ_i⟩` in the sense of forms
(`LGT.IsThermalFamily.sum_mul_sq_norm_inner_le`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody
open scoped InnerProductSpace lp ENNReal

noncomputable section

namespace LGT

variable {Z η : Type*}

/-- **The expectation value of a function** `u ≥ 0` in the state of a vector, in `[0, ∞]`. -/
def potentialEnergy (u : Z → ℝ) (φ : ℓ²(Z, ℂ)) : ℝ≥0∞ := ∑' x, ENNReal.ofReal (u x * ‖φ x‖ ^ 2)

/-- The expectation value of the potential in a normalized eigenvector of `u + T`. -/
theorem hasSum_potential_of_eigen {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {ψ : ℓ²(Z, ℂ)} {l : ℝ}
    (hψ : ‖ψ‖ = 1) (h : ∀ x, u x * ψ x + T ψ x = l * ψ x) :
    HasSum (fun x ↦ u x * ‖ψ x‖ ^ 2) (l - (⟪ψ, T ψ⟫_ℂ).re) := by
  have h1 := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) ψ ((l : ℂ) • ψ - T ψ))
  rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ] at h1
  have h2 : ((l : ℂ) * ((1 : ℝ) : ℂ) ^ 2 - ⟪ψ, T ψ⟫_ℂ).re = l - (⟪ψ, T ψ⟫_ℂ).re := by simp
  rw [← h2]
  refine h1.congr_fun fun x ↦ ?_
  have h3 : ((l : ℂ) • ψ - T ψ) x = u x * ψ x := by
    rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    linear_combination -h x
  rw [h3, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

theorem abs_re_inner_le (T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) (χ : ℓ²(Z, ℂ)) :
    |(⟪χ, T χ⟫_ℂ).re| ≤ ‖T‖ * ‖χ‖ ^ 2 := by
  calc _ ≤ ‖⟪χ, T χ⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖χ‖ * ‖T χ‖ := norm_inner_le_norm _ _
    _ ≤ ‖χ‖ * (‖T‖ * ‖χ‖) := by gcongr; exact T.le_opNorm χ
    _ = _ := by ring

/-- **A thermal family** of `H = u + T`: orthonormal eigenvectors `ψ_k` with the eigenvalues `λ_k`,
and the weights `p_k = e^{-β λ_k} / z` with the sum one. -/
structure IsThermalFamily (u : Z → ℝ) (T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) (β : ℝ) (ψ : η → ℓ²(Z, ℂ))
    (lam p : η → ℝ) (z : ℝ) : Prop where
  /-- The vectors are orthonormal. -/
  orthonormal : Orthonormal ℂ ψ
  /-- They are eigenvectors of `u + T`. -/
  eigen : ∀ k x, u x * ψ k x + T (ψ k) x = lam k * ψ k x
  /-- The partition function is positive. -/
  pos : 0 < z
  /-- The weights. -/
  weight_eq : ∀ k, p k = Real.exp (-(β * lam k)) / z
  /-- The sum of the weights is one. -/
  hasSum : HasSum p 1

namespace IsThermalFamily

variable {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ} {ψ : η → ℓ²(Z, ℂ)} {lam p : η → ℝ}
  {z : ℝ} (h : IsThermalFamily u T β ψ lam p z)

include h

theorem weight_pos (k : η) : 0 < p k := by
  rw [h.weight_eq]
  exact div_pos (Real.exp_pos _) h.pos

theorem weight_le_one (k : η) : p k ≤ 1 := by
  simpa using sum_le_hasSum {k} (fun i _ ↦ (h.weight_pos i).le) h.hasSum

theorem log_weight (k : η) : Real.log (p k) = -(β * lam k) - Real.log z := by
  rw [h.weight_eq, Real.log_div (Real.exp_pos _).ne' h.pos.ne', Real.log_exp]

/-- The potential times a finite combination of the eigenvectors is square summable. -/
theorem potential_mul (F : Finset η) (c : η → ℂ) (x : Z) :
    (u x : ℂ) * (∑ k ∈ F, c k • ψ k) x =
      (∑ k ∈ F, (c k * lam k) • ψ k - T (∑ k ∈ F, c k • ψ k)) x := by
  have h1 : ∀ d : η → ℂ, (∑ k ∈ F, d k • ψ k) x = ∑ k ∈ F, d k * ψ k x := fun d ↦ by
    rw [lp.coeFn_sum, Finset.sum_apply]
    rfl
  rw [lp.coeFn_sub, Pi.sub_apply, h1, h1, map_sum, lp.coeFn_sum, Finset.sum_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  linear_combination c k * h.eigen k x

/-- The expectation value of the potential in an eigenvector. -/
theorem hasSum_potential (k : η) :
    HasSum (fun x ↦ u x * ‖ψ k x‖ ^ 2) (lam k - (⟪ψ k, T (ψ k)⟫_ℂ).re) :=
  hasSum_potential_of_eigen (h.orthonormal.1 k) (h.eigen k)

variable (hu : ∀ x, 0 ≤ u x) (hT : IsSelfAdjoint T)

include hu in
theorem neg_le_eigenvalue (k : η) : -‖T‖ ≤ lam k := by
  have h1 := (h.hasSum_potential k).nonneg fun x ↦ mul_nonneg (hu x) (sq_nonneg _)
  have h2 := abs_re_inner_le T (ψ k)
  rw [h.orthonormal.1, one_pow, mul_one] at h2
  linarith [(abs_le.1 h2).1]

include hu hT in
/-- **The mean energy of a vector, by its components in the eigenvectors**: a bound by the form of
`H`, for a vector with a finite expectation value `e` of the potential. -/
theorem sum_mul_sq_norm_inner_le {φ : ℓ²(Z, ℂ)} {e : ℝ}
    (he : HasSum (fun x ↦ u x * ‖φ x‖ ^ 2) e) (F : Finset η) :
    ∑ k ∈ F, (lam k + ‖T‖) * ‖⟪ψ k, φ⟫_ℂ‖ ^ 2 ≤ e + (⟪φ, T φ⟫_ℂ).re + ‖T‖ * ‖φ‖ ^ 2 := by
  classical
  set c : η → ℂ := fun k ↦ ⟪ψ k, φ⟫_ℂ with hc
  set g := ∑ k ∈ F, c k • ψ k with hg
  set Hg := ∑ k ∈ F, (c k * lam k) • ψ k with hHg
  set s : ℝ := ∑ k ∈ F, lam k * ‖c k‖ ^ 2 with hs
  set m : ℝ := ∑ k ∈ F, ‖c k‖ ^ 2 with hm
  have hinner : ∀ d : η → ℂ, ⟪φ, ∑ k ∈ F, d k • ψ k⟫_ℂ = ∑ k ∈ F, d k * star (c k) := fun d ↦ by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right, ← inner_conj_symm]
    rfl
  have hinner' : ∀ d : η → ℂ, ⟪g, ∑ k ∈ F, d k • ψ k⟫_ℂ = ∑ k ∈ F, d k * star (c k) := fun d ↦ by
    rw [hg, h.orthonormal.inner_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hs' : ∑ k ∈ F, c k * lam k * star (c k) = (s : ℂ) := by
    rw [hs]
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_right_comm, ← Complex.mul_conj', mul_comm]
    rfl
  have hm' : ∑ k ∈ F, c k * star (c k) = (m : ℂ) := by
    rw [hm]
    push_cast
    exact Finset.sum_congr rfl fun k _ ↦ Complex.mul_conj' _
  have h1 : ⟪φ, Hg⟫_ℂ = s := (hinner _).trans hs'
  have h2 : ⟪g, Hg⟫_ℂ = s := (hinner' _).trans hs'
  have h3 : ⟪φ, g⟫_ℂ = m := (hinner _).trans hm'
  have h4 : ⟪g, g⟫_ℂ = m := (hinner' _).trans hm'
  -- the potential in `φ - g`
  have h5 := (he.sub ((Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) φ (Hg - T g))).mul_left 2)).add
    (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) g (Hg - T g)))
  have h6 : 0 ≤ e - 2 * (⟪φ, Hg - T g⟫_ℂ).re + (⟪g, Hg - T g⟫_ℂ).re := by
    refine h5.nonneg fun x ↦ ?_
    have h7 : (Hg - T g) x = (u x : ℂ) * g x := (h.potential_mul F c x).symm
    have h8 : u x * ‖φ x - g x‖ ^ 2 = u x * ‖φ x‖ ^ 2 -
        2 * (⟪φ x, (Hg - T g) x⟫_ℂ).re + (⟪g x, (Hg - T g) x⟫_ℂ).re := by
      rw [h7, RCLike.inner_apply, RCLike.inner_apply, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
        Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    exact h8 ▸ mul_nonneg (hu x) (sq_nonneg _)
  -- the bounded part in `φ - g`
  have h9 := (abs_le.1 (abs_re_inner_le T (φ - g))).1
  have h10 : (⟪g, T φ⟫_ℂ).re = (⟪φ, T g⟫_ℂ).re := by
    have h11 : ⟪T g, φ⟫_ℂ = ⟪g, T φ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]
    rw [← h11, ← inner_conj_symm, Complex.conj_re]
  have h12 : ‖φ - g‖ ^ 2 = ‖φ‖ ^ 2 - m := by
    have h13 := norm_sub_sq (𝕜 := ℂ) φ g
    have h14 : ‖g‖ ^ 2 = m := by
      have := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g
      rw [h4] at this
      exact Complex.ofReal_injective (by simpa using this.symm)
    rw [h13, h3, h14]
    simp
    ring
  have h15 : (⟪φ - g, T (φ - g)⟫_ℂ).re =
      (⟪φ, T φ⟫_ℂ).re - 2 * (⟪φ, T g⟫_ℂ).re + (⟪g, T g⟫_ℂ).re := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    simp only [Complex.sub_re, h10]
    ring
  rw [h12, h15] at h9
  rw [inner_sub_right, inner_sub_right, h1, h2, Complex.sub_re, Complex.sub_re,
    Complex.ofReal_re] at h6
  have h16 : ∑ k ∈ F, (lam k + ‖T‖) * ‖⟪ψ k, φ⟫_ℂ‖ ^ 2 = s + ‖T‖ * m := by
    rw [hs, hm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [h16]
  linarith

include hu hT in
/-- The mean energy of a unit vector in the closed span of the eigenvectors. -/
theorem summable_and_tsum_le {φ : ℓ²(Z, ℂ)} {e : ℝ} (hφ : HasSum (fun k ↦ ‖⟪ψ k, φ⟫_ℂ‖ ^ 2) 1)
    (hφ1 : ‖φ‖ = 1) (he : HasSum (fun x ↦ u x * ‖φ x‖ ^ 2) e) :
    Summable (fun k ↦ ‖⟪ψ k, φ⟫_ℂ‖ ^ 2 * lam k) ∧
      ∑' k, ‖⟪ψ k, φ⟫_ℂ‖ ^ 2 * lam k ≤ e + (⟪φ, T φ⟫_ℂ).re := by
  have h1 := h.sum_mul_sq_norm_inner_le hu hT he
  simp only [hφ1, one_pow, mul_one] at h1
  have h2 : ∀ k, 0 ≤ (lam k + ‖T‖) * ‖⟪ψ k, φ⟫_ℂ‖ ^ 2 := fun k ↦
    mul_nonneg (by linarith [h.neg_le_eigenvalue hu k]) (sq_nonneg _)
  have h3 := summable_of_sum_le h2 h1
  have h4 := h3.hasSum.sub (hφ.mul_left ‖T‖)
  have h5 : HasSum (fun k ↦ ‖⟪ψ k, φ⟫_ℂ‖ ^ 2 * lam k)
      ((∑' k, (lam k + ‖T‖) * ‖⟪ψ k, φ⟫_ℂ‖ ^ 2) - ‖T‖ * 1) := h4.congr_fun fun k ↦ by ring
  refine ⟨h5.summable, ?_⟩
  rw [h5.tsum_eq]
  linarith [h3.tsum_le_of_sum_le h1]

/-- The entropy of the Gibbs state as a real sum. -/
theorem negMulLog_weight (k : η) :
    Real.negMulLog (p k) = p k * (β * lam k + Real.log z) := by
  rw [Real.negMulLog, h.log_weight]
  ring

include hu in
/-- **The energy of a Gibbs state with finite entropy.** -/
theorem hasSum_energy_of_ne_top (hβ : 0 < β)
    (hS : ∑' k, ENNReal.ofReal (Real.negMulLog (p k)) ≠ ⊤) {t : ℝ}
    (ht : HasSum (fun k ↦ p k * (⟪ψ k, T (ψ k)⟫_ℂ).re) t) :
    ∃ U : ℝ, 0 ≤ U ∧ ∑' k, ENNReal.ofReal (p k) * potentialEnergy u (ψ k) = ENNReal.ofReal U ∧
      ∑' k, ENNReal.ofReal (Real.negMulLog (p k)) =
        ENNReal.ofReal (β * (U + t) + Real.log z) := by
  have hη : ∀ k, 0 ≤ Real.negMulLog (p k) := fun k ↦
    Real.negMulLog_nonneg (h.weight_pos k).le (h.weight_le_one k)
  have h1 : Summable fun k ↦ Real.negMulLog (p k) := by
    have h2 := ENNReal.summable_toReal hS
    exact h2.congr fun k ↦ ENNReal.toReal_ofReal (hη k)
  obtain ⟨s, hs⟩ := h1
  have h3 : HasSum (fun k ↦ p k * lam k) (β⁻¹ * (s - Real.log z * 1)) := by
    refine ((hs.sub (h.hasSum.mul_left (Real.log z))).mul_left β⁻¹).congr_fun fun k ↦ ?_
    rw [h.negMulLog_weight]
    field_simp
    ring
  set U := β⁻¹ * (s - Real.log z * 1) - t with hU
  have h4 : HasSum (fun k ↦ p k * (lam k - (⟪ψ k, T (ψ k)⟫_ℂ).re)) U :=
    (h3.sub ht).congr_fun fun k ↦ by ring
  have h5 : ∀ k, 0 ≤ lam k - (⟪ψ k, T (ψ k)⟫_ℂ).re := fun k ↦
    (h.hasSum_potential k).nonneg fun x ↦ mul_nonneg (hu x) (sq_nonneg _)
  have h6 : ∀ k, 0 ≤ p k * (lam k - (⟪ψ k, T (ψ k)⟫_ℂ).re) := fun k ↦
    mul_nonneg (h.weight_pos k).le (h5 k)
  refine ⟨U, h4.nonneg h6, ?_, ?_⟩
  · rw [← h4.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h6 h4.summable]
    refine tsum_congr fun k ↦ ?_
    rw [ENNReal.ofReal_mul (h.weight_pos k).le, potentialEnergy, ← (h.hasSum_potential k).tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun x ↦ mul_nonneg (hu x) (sq_nonneg _))
        (h.hasSum_potential k).summable]
  · rw [← ENNReal.ofReal_tsum_of_nonneg hη hs.summable, hs.tsum_eq, hU]
    congr 1
    field_simp
    ring

include hu hT in
/-- **The variational principle for Gibbs states of `u + T`.** Let `φ_i` be orthonormal vectors in
the closed span of the eigenvectors, with the weights `q_i ≥ 0`, `∑_i q_i = 1`. If the mean of the
potential `u` in this state is at most that in the Gibbs state, its entropy is at most
`S(ρ) + β (t' - t)`, with the mean values `t'` and `t` of `T` in the two states. -/
theorem tsum_negMulLog_le (hβ : 0 < β) {ι : Type*} {φ : ι → ℓ²(Z, ℂ)} (hφ : Orthonormal ℂ φ)
    (hφψ : ∀ i, HasSum (fun k ↦ ‖⟪ψ k, φ i⟫_ℂ‖ ^ 2) 1) {q : ι → ℝ} (hq : ∀ i, 0 ≤ q i)
    (hq1 : HasSum q 1)
    (hU : ∑' i, ENNReal.ofReal (q i) * potentialEnergy u (φ i) ≤
      ∑' k, ENNReal.ofReal (p k) * potentialEnergy u (ψ k)) {t t' : ℝ}
    (ht : HasSum (fun k ↦ p k * (⟪ψ k, T (ψ k)⟫_ℂ).re) t)
    (ht' : HasSum (fun i ↦ q i * (⟪φ i, T (φ i)⟫_ℂ).re) t') :
    ∑' i, ENNReal.ofReal (Real.negMulLog (q i)) ≤
      ∑' k, ENNReal.ofReal (Real.negMulLog (p k)) + ENNReal.ofReal (β * (t' - t)) := by
  by_cases hS : ∑' k, ENNReal.ofReal (Real.negMulLog (p k)) = ⊤
  · rw [hS, top_add]
    exact le_top
  obtain ⟨U, hU0, hU1, hU2⟩ := h.hasSum_energy_of_ne_top hu hβ hS ht
  rw [hU1] at hU
  -- the mean of the potential in the trial state
  set e : ι → ℝ := fun i ↦ (potentialEnergy u (φ i)).toReal with he
  have hfin : ∀ i, 0 < q i → potentialEnergy u (φ i) ≠ ⊤ := fun i hi htop ↦ by
    have h1 := (le_tsum _ i).trans hU
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hi).ne'] at h1
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h1)
  have hqe : ∀ i, ENNReal.ofReal (q i) * potentialEnergy u (φ i) = ENNReal.ofReal (q i * e i) :=
    fun i ↦ by
      rcases (hq i).eq_or_lt with h0 | h0
      · simp [← h0]
      · rw [ENNReal.ofReal_mul (hq i), he, ENNReal.ofReal_toReal (hfin i h0)]
  have hqe0 : ∀ i, 0 ≤ q i * e i := fun i ↦ mul_nonneg (hq i) ENNReal.toReal_nonneg
  simp only [hqe] at hU
  have hqeS : Summable fun i ↦ q i * e i := by
    have h1 := ENNReal.summable_toReal (hU.trans_lt ENNReal.ofReal_lt_top).ne
    exact h1.congr fun i ↦ ENNReal.toReal_ofReal (hqe0 i)
  have hqeU : ∑' i, q i * e i ≤ U := by
    rwa [← ENNReal.ofReal_tsum_of_nonneg hqe0 hqeS, ENNReal.ofReal_le_ofReal_iff hU0] at hU
  -- the weights of the eigenvectors in the trial state
  set w : ι → η → ℝ := fun i k ↦ ‖⟪ψ k, φ i⟫_ℂ‖ ^ 2 with hw
  have hw0 : ∀ i k, 0 ≤ w i k := fun _ _ ↦ sq_nonneg _
  have hwp : ∀ i, Summable fun k ↦ w i k * p k := fun i ↦
    (hφψ i).summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw0 i k) (h.weight_pos k).le)
      fun k ↦ mul_le_of_le_one_right (hw0 i k) (h.weight_le_one k)
  set r : ι → ℝ := fun i ↦ ∑' k, w i k * p k with hr
  have hr0 : ∀ i, 0 ≤ r i := fun i ↦
    tsum_nonneg fun k ↦ mul_nonneg (hw0 i k) (h.weight_pos k).le
  have hrG : ∀ G : Finset ι, ∑ i ∈ G, r i ≤ 1 := fun G ↦ by
    have h1 : HasSum (fun k ↦ ∑ i ∈ G, w i k * p k) (∑ i ∈ G, r i) :=
      hasSum_sum fun i _ ↦ (hwp i).hasSum
    refine hasSum_le (fun k ↦ ?_) h1 h.hasSum
    rw [← Finset.sum_mul]
    refine mul_le_of_le_one_left (h.weight_pos k).le ?_
    have h2 := hφ.sum_inner_products_le (x := ψ k) (s := G)
    rw [h.orthonormal.1, one_pow] at h2
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ ↦ ?_)) h2
    rw [hw]
    simp only
    rw [norm_inner_symm]
  have hrS := summable_of_sum_le hr0 hrG
  have hr1 : ∑' i, r i ≤ 1 := hrS.tsum_le_of_sum_le hrG
  -- one vector of the trial state
  have key : ∀ i, Real.negMulLog (q i) ≤
      r i - q i + (β * (q i * e i + q i * (⟪φ i, T (φ i)⟫_ℂ).re) + Real.log z * q i) := fun i ↦ by
    rcases (hq i).eq_or_lt with h0 | h0
    · simpa [← h0] using hr0 i
    have he1 : HasSum (fun x ↦ u x * ‖φ i x‖ ^ 2) (e i) := by
      have h1 := hfin i h0
      have h2 : ∀ x, 0 ≤ u x * ‖φ i x‖ ^ 2 := fun x ↦ mul_nonneg (hu x) (sq_nonneg _)
      have h3 := (ENNReal.summable_toReal h1).hasSum
      rw [← ENNReal.tsum_toReal_eq fun x ↦ ENNReal.ofReal_ne_top] at h3
      exact h3.congr_fun fun x ↦ (ENNReal.toReal_ofReal (h2 x)).symm
    obtain ⟨h4, h5⟩ := h.summable_and_tsum_le hu hT (hφψ i) (hφ.1 i) he1
    have h6 : HasSum (fun k ↦ w i k * (p k - q i - q i * Real.log (p k)))
        (r i - q i * 1 + (β * q i * ∑' k, w i k * lam k + q i * Real.log z * 1)) := by
      refine (((hwp i).hasSum.sub ((hφψ i).mul_left (q i))).add
        ((h4.hasSum.mul_left (β * q i)).add ((hφψ i).mul_left (q i * Real.log z)))).congr_fun
          fun k ↦ ?_
      rw [h.log_weight]
      ring
    have h7 : HasSum (fun k ↦ w i k * Real.negMulLog (q i)) (1 * Real.negMulLog (q i)) :=
      (hφψ i).mul_right _
    have h8 := hasSum_le (fun k ↦ mul_le_mul_of_nonneg_left
      (Real.negMulLog_le_sub_sub h0 (h.weight_pos k)) (hw0 i k)) h7 h6
    have h9 := mul_le_mul_of_nonneg_left h5 (mul_pos hβ h0).le
    rw [one_mul, mul_one, mul_one] at h8
    linarith
  -- the sum
  have hsum := (hrS.hasSum.sub hq1).add (((hqeS.hasSum.add ht').mul_left β).add
    (hq1.mul_left (Real.log z)))
  have hη : ∀ i, 0 ≤ Real.negMulLog (q i) := fun i ↦ Real.negMulLog_nonneg (hq i)
    (by simpa using sum_le_hasSum {i} (fun j _ ↦ hq j) hq1)
  have hηS := hsum.summable.of_nonneg_of_le hη key
  rw [hU2, ← ENNReal.ofReal_tsum_of_nonneg hη hηS]
  refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
  have h1 := hasSum_le key hηS.hasSum hsum
  have h2 := mul_le_mul_of_nonneg_left hqeU hβ.le
  linarith

end IsThermalFamily

end LGT

end
