/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ThermalState

/-!
# The mean of an energy in a Gibbs state, from a relative bound

Let `ρ = ∑_k p_k |ψ_k⟩⟨ψ_k|` be the Gibbs state of `H` at the inverse temperature `β`, with the
eigenvalues `λ_k`. Let `w ≥ 0` be a function of the configurations, and let `U` be a unitary
transformation such that `c ⟨U ψ_k, w U ψ_k⟩ ≤ λ_k - E + η` for all `k`: up to the constants
`c > 0` and `η`, the Hamiltonian is at least `E` plus the energy `w` in the transformed frame. Let
`H` have an eigenvalue of at most `E + η`. Then

`tr (ρ U* w U) ≤ (2 / (c β)) (log Z + 2 β η)`, `Z = ∑_x e^{-(c β / 2) w(x)}`

(`LGT.IsThermalFamily.mean_energy_le_of_relative`). In a large volume `log Z` is an extensive
quantity that is small at low temperature, if `w` has a gap and few zeros; no other property of `H`
enters.

*Proof.* `p_k ≤ e^{2 β η} e^{-c β q_k}`, where `q_k = ⟨U ψ_k, w U ψ_k⟩`, and
`∑_k e^{-(c β / 2) q_k} ≤ Z` by Jensen's and Bessel's inequalities. The inequality `log t ≤ t - 1`
for `t = e^{-(c β/2) q_k} / (Z p_k)` gives the claim.

`LGT.IsThermalFamily.sum_mean_cut_le` bounds the mean number of excitations in the original frame,
if each of them costs an energy `j` and almost commutes with `U`.
`LGT.IsThermalFamily.exists_eigenvalue_le` finds an eigenvalue close to `E` from an approximate
eigenvector.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Filter Topology ManyBody LGT.FluxTail
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

variable {Z η : Type*}

/-- **The energies of orthonormal vectors.** Let `χ_k` be orthonormal vectors with support in `S`
and `q_k` the mean of the function `w` in `χ_k`. Then `∑_k e^{-b q_k} ≤ ∑_{x ∈ S} e^{-b w(x)}`. -/
theorem sum_exp_neg_energy_le {w : Z → ℝ} (hw : ∀ x, 0 ≤ w x) {S : Set Z} {b : ℝ} (hb : 0 ≤ b)
    (hs : Summable (S.indicator fun x ↦ Real.exp (-(b * w x)))) {χ : η → ℓ²(Z, ℂ)}
    (hχ : Orthonormal ℂ χ) (hS : ∀ k, ∀ x ∉ S, χ k x = 0) {q : η → ℝ}
    (hq : ∀ k, HasSum (fun x ↦ w x * ‖χ k x‖ ^ 2) (q k)) (F : Finset η) :
    ∑ k ∈ F, Real.exp (-(b * q k)) ≤ ∑' x, S.indicator (fun x ↦ Real.exp (-(b * w x))) x := by
  set e := S.indicator fun x ↦ Real.exp (-(b * w x)) with he
  have he0 : ∀ x, 0 ≤ e x := Set.indicator_nonneg fun x _ ↦ (Real.exp_pos _).le
  have he1 : ∀ x, e x ≤ 1 := fun x ↦ by
    refine Set.indicator_le' (fun x _ ↦ ?_) (fun _ _ ↦ zero_le_one) x
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hb (hw x)))
  have h1 : ∀ k, Summable fun x ↦ ‖χ k x‖ ^ 2 * e x := fun k ↦
    (FluxTail.summable_norm_sq (χ k)).of_nonneg_of_le (fun x ↦ mul_nonneg (sq_nonneg _) (he0 x))
      fun x ↦ mul_le_of_le_one_right (sq_nonneg _) (he1 x)
  -- Jensen's inequality for one vector
  have h2 : ∀ k, Real.exp (-(b * q k)) ≤ ∑' x, ‖χ k x‖ ^ 2 * e x := fun k ↦ by
    have h4 := FluxTail.hasSum_norm_sq (χ k)
    rw [hχ.1, one_pow] at h4
    have h5 : HasSum (fun x ↦ ‖χ k x‖ ^ 2 * (Real.exp (-(b * q k)) * (1 - b * (w x - q k))))
        (Real.exp (-(b * q k)) * ((1 + b * q k) * 1 - b * q k)) :=
      (((h4.mul_left (1 + b * q k)).sub ((hq k).mul_left b)).mul_left _).congr_fun fun x ↦ by ring
    refine le_trans (le_of_eq (by ring)) (hasSum_le (fun x ↦ ?_) h5 (h1 k).hasSum)
    by_cases hx : x ∈ S
    · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      rw [he, Set.indicator_of_mem hx]
      have h8 := Real.add_one_le_exp (-(b * (w x - q k)))
      calc _ ≤ Real.exp (-(b * q k)) * Real.exp (-(b * (w x - q k))) :=
            mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ = _ := by rw [← Real.exp_add]; congr 1; ring
    · rw [hS k x hx]
      simp
  refine (Finset.sum_le_sum fun k _ ↦ h2 k).trans ?_
  rw [← Summable.tsum_finsetSum fun k _ ↦ h1 k]
  refine (summable_sum fun k _ ↦ h1 k).tsum_le_tsum (fun x ↦ ?_) hs
  rw [← Finset.sum_mul]
  refine mul_le_of_le_one_left (he0 x) ?_
  have h3 := hχ.sum_inner_products_le (x := ketL2 x) (s := F)
  rw [orthonormal_ketL2.1, one_pow] at h3
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_)) h3
  rw [norm_inner_symm, inner_ketL2]

namespace IsThermalFamily

variable {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β : ℝ} {ψ : η → ℓ²(Z, ℂ)} {lam p : η → ℝ}
  {z : ℝ}

/-- **The mean of an energy from a relative bound.** Let `χ_k` be orthonormal vectors with support
in `S`, for example the images of the eigenvectors `ψ_k` under a unitary operator. Let `q_k` be the
mean of `w ≥ 0` in `χ_k`, let `c q_k ≤ λ_k - E + η` for all `k`, and let one eigenvalue be at most
`E + η`. Then `∑_k p_k q_k ≤ (2 / (c β)) (log Z₀ + 2 β η)`, if
`∑_{x ∈ S} e^{-(c β / 2) w(x)} ≤ Z₀`. -/
theorem mean_energy_le_of_relative (h : IsThermalFamily u T β ψ lam p z) (hβ : 0 < β)
    {Z' : Type*} {w : Z' → ℝ} (hw : ∀ x, 0 ≤ w x) {S : Set Z'} {c E ε Z₀ : ℝ} (hc : 0 < c)
    (hs : Summable (S.indicator fun x ↦ Real.exp (-(c * β / 2 * w x))))
    (hZ : ∑' x, S.indicator (fun x ↦ Real.exp (-(c * β / 2 * w x))) x ≤ Z₀)
    {χ : η → ℓ²(Z', ℂ)} (hχ : Orthonormal ℂ χ) (hS : ∀ k, ∀ x ∉ S, χ k x = 0) {q : η → ℝ}
    (hq : ∀ k, HasSum (fun x ↦ w x * ‖χ k x‖ ^ 2) (q k)) (hrel : ∀ k, c * q k ≤ lam k - E + ε)
    (hlow : ∃ k, lam k ≤ E + ε) :
    Summable (fun k ↦ p k * q k) ∧
      ∑' k, p k * q k ≤ 2 / (c * β) * (Real.log Z₀ + 2 * β * ε) := by
  set b := c * β / 2 with hb
  have hb0 : 0 < b := by positivity
  have hq0 : ∀ k, 0 ≤ q k := fun k ↦ (hq k).nonneg fun x ↦ mul_nonneg (hw x) (sq_nonneg _)
  have hsum := sum_exp_neg_energy_le hw hb0.le hs hχ hS hq
  have h1 := summable_of_sum_le (fun k ↦ (Real.exp_pos _).le) hsum
  have h2 : ∑' k, Real.exp (-(b * q k)) ≤ Z₀ := (h1.tsum_le_of_sum_le hsum).trans hZ
  obtain ⟨k₀, hk₀⟩ := hlow
  have hZ0 : 0 < Z₀ := (h1.tsum_pos (fun k ↦ (Real.exp_pos _).le) k₀ (Real.exp_pos _)).trans_le h2
  -- the weights are small at large energies
  have h3 : ∀ k, Real.log (p k) ≤ 2 * β * ε - 2 * (b * q k) := fun k ↦ by
    have h4 : -(β * (E + ε)) ≤ Real.log z := by
      have h5 := Real.log_nonpos (h.weight_pos k₀).le (h.weight_le_one k₀)
      rw [h.log_weight] at h5
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left (hrel k) hβ.le
    rw [h.log_weight, hb]
    linarith
  -- the inequality for one eigenvector
  have h4 : ∀ k, p k * q k ≤
      1 / b * (p k * (Real.log Z₀ + 2 * β * ε) + (Real.exp (-(b * q k)) / Z₀ - p k)) := fun k ↦ by
    have hp := h.weight_pos k
    have h5 := Real.log_le_sub_one_of_pos
      (show 0 < Real.exp (-(b * q k)) / (Z₀ * p k) by positivity)
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp,
      Real.log_mul hZ0.ne' hp.ne'] at h5
    have h6 := mul_le_mul_of_nonneg_left h5 hp.le
    have h7 : p k * (Real.exp (-(b * q k)) / (Z₀ * p k) - 1) =
        Real.exp (-(b * q k)) / Z₀ - p k := by
      field_simp
    rw [h7] at h6
    have h8 := mul_le_mul_of_nonneg_left (h3 k) hp.le
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hb0]
    nlinarith
  have h5 : HasSum (fun k ↦ 1 / b * (p k * (Real.log Z₀ + 2 * β * ε) +
      (Real.exp (-(b * q k)) / Z₀ - p k))) (1 / b * (1 * (Real.log Z₀ + 2 * β * ε) +
        ((∑' k, Real.exp (-(b * q k))) / Z₀ - 1))) :=
    ((h.hasSum.mul_right _).add ((h1.hasSum.div_const _).sub h.hasSum)).mul_left _
  have h6 := h5.summable.of_nonneg_of_le (fun k ↦ mul_nonneg (h.weight_pos k).le (hq0 k)) h4
  refine ⟨h6, (hasSum_le h4 h6.hasSum h5).trans ?_⟩
  have h7 : (∑' k, Real.exp (-(b * q k))) / Z₀ ≤ 1 := (div_le_one hZ0).2 h2
  have h8 : 2 / (c * β) = 1 / b := by rw [hb]; field_simp
  rw [h8]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Exponential moments of the energy from a relative bound.** The setting is that of
`LGT.IsThermalFamily.mean_energy_le_of_relative`. For `0 ≤ r ≤ b₁ ≤ β` with
`∑_{x ∈ S} e^{-c (b₁ - r) w(x)} ≤ Z₀`,

`∑_k p_k e^{r (λ_k - E)} ≤ e^{2 b₁ ε} Z₀`. -/
theorem tsum_exp_mul_le (h : IsThermalFamily u T β ψ lam p z)
    {Z' : Type*} {w : Z' → ℝ} (hw : ∀ x, 0 ≤ w x) {S : Set Z'} {c E ε Z₀ r b₁ : ℝ} (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hr1 : r ≤ b₁) (hb₁ : b₁ ≤ β) (hε : 0 ≤ ε)
    (hs : Summable (S.indicator fun x ↦ Real.exp (-((b₁ - r) * c * w x))))
    (hZ : ∑' x, S.indicator (fun x ↦ Real.exp (-((b₁ - r) * c * w x))) x ≤ Z₀)
    {χ : η → ℓ²(Z', ℂ)} (hχ : Orthonormal ℂ χ) (hS : ∀ k, ∀ x ∉ S, χ k x = 0) {q : η → ℝ}
    (hq : ∀ k, HasSum (fun x ↦ w x * ‖χ k x‖ ^ 2) (q k)) (hrel : ∀ k, c * q k ≤ lam k - E + ε)
    (hlow : ∃ k, lam k ≤ E + ε) :
    Summable (fun k ↦ p k * Real.exp (r * (lam k - E))) ∧
      ∑' k, p k * Real.exp (r * (lam k - E)) ≤ Real.exp (2 * b₁ * ε) * Z₀ := by
  classical
  have hsum := sum_exp_neg_energy_le hw (mul_nonneg (sub_nonneg.2 hr1) hc) hs hχ hS hq
  obtain ⟨k₀, hk₀⟩ := hlow
  -- the largest weight
  obtain ⟨k₁, hk₁⟩ : ∃ k₁, ∀ k, p k ≤ p k₁ := by
    have h1 := h.hasSum.summable.tendsto_cofinite_zero.eventually (gt_mem_nhds (h.weight_pos k₀))
    have h2 : {k | p k₀ ≤ p k}.Finite :=
      (Filter.eventually_cofinite.1 h1).subset fun k hk ↦ not_lt.2 hk
    obtain ⟨k₁, h3, h4⟩ := h2.exists_maximalFor p _ ⟨k₀, le_refl (p k₀)⟩
    refine ⟨k₁, fun k ↦ ?_⟩
    by_cases h5 : p k₀ ≤ p k
    · by_contra h6
      exact h6 (h4 h5 (not_le.1 h6).le)
    · exact (not_le.1 h5).le.trans h3
  have hβ : 0 ≤ β := hr.trans (hr1.trans hb₁)
  have hlog : ∀ k, Real.log (p k) = -(β * lam k) - Real.log z := fun k ↦ by
    rw [h.weight_eq, Real.log_div (Real.exp_pos _).ne' h.pos.ne', Real.log_exp]
  have hmin : ∀ k, β * lam k₁ ≤ β * lam k := fun k ↦ by
    have h1 := Real.log_le_log (h.weight_pos k) (hk₁ k)
    rw [hlog, hlog] at h1
    linarith
  -- the bound of one term
  have h1 : ∀ k, p k * Real.exp (r * (lam k - E)) ≤
      Real.exp (2 * b₁ * ε) * Real.exp (-((b₁ - r) * c * q k)) := fun k ↦ by
    have h2 : Real.log (p k) ≤ -(b₁ * (lam k - E - ε)) := by
      have h3 := Real.log_nonpos (h.weight_pos k₁).le (h.weight_le_one k₁)
      rw [hlog] at h3
      rw [hlog]
      rcases hβ.eq_or_lt with h0 | h0
      · have h4 : b₁ = 0 := le_antisymm (hb₁.trans h0.ge) (hr.trans hr1)
        rw [← h0] at h3 ⊢
        rw [h4]
        linarith
      · have h4 : lam k₁ ≤ lam k := le_of_mul_le_mul_left (hmin k) h0
        have h5 : lam k₁ ≤ E + ε := (le_of_mul_le_mul_left (hmin k₀) h0).trans hk₀
        have h6 := mul_le_mul_of_nonneg_right hb₁ (sub_nonneg.2 h4)
        have h7 := mul_le_mul_of_nonneg_left h5 (hr.trans hr1)
        linarith
    rw [← Real.exp_log (h.weight_pos k), ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 := mul_le_mul_of_nonneg_left (hrel k) (sub_nonneg.2 hr1)
    have h4 : 0 ≤ r * ε := mul_nonneg hr hε
    linarith
  have h2 := summable_of_sum_le (fun k ↦ (Real.exp_pos _).le) hsum
  have h3 := (h2.mul_left (Real.exp (2 * b₁ * ε)))
  have h4 : ∀ k, 0 ≤ p k * Real.exp (r * (lam k - E)) := fun k ↦
    mul_nonneg (h.weight_pos k).le (Real.exp_pos _).le
  refine ⟨h3.of_nonneg_of_le h4 h1, ((h3.of_nonneg_of_le h4 h1).tsum_le_tsum h1 h3).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left ((h2.tsum_le_of_sum_le hsum).trans hZ) (Real.exp_pos _).le

/-- **An eigenvalue near an approximate eigenvector.** Let the unit vector `χ` be in the closed span
of the eigenvectors, and let `H χ = E χ + φ` with `‖φ‖ ≤ ε`. Then one of the eigenvalues is at most
`E + ε`. -/
theorem exists_eigenvalue_le (h : IsThermalFamily u T β ψ lam p z) (hT : IsSelfAdjoint T)
    {χ φ : ℓ²(Z, ℂ)} (hχ : HasSum (fun k ↦ ‖⟪ψ k, χ⟫_ℂ‖ ^ 2) 1) {E ε : ℝ}
    (hφ : ∀ x, u x * χ x + T χ x = E * χ x + φ x) (hε : ‖φ‖ ≤ ε) : ∃ k, lam k ≤ E + ε := by
  by_contra! hcon
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans hε
  -- the coefficients of the error
  have h1 : ∀ k, ⟪ψ k, φ⟫_ℂ = ((lam k - E : ℝ) : ℂ) * ⟪ψ k, χ⟫_ℂ := fun k ↦ by
    set ξ : ℓ²(Z, ℂ) := (lam k : ℂ) • ψ k - T (ψ k) with hξ
    have k1 : HasSum (fun x ↦ ⟪ξ x, χ x⟫_ℂ) ⟪ξ, χ⟫_ℂ := lp.hasSum_inner ξ χ
    have k2 : HasSum (fun x ↦ ⟪ψ k x, T χ x⟫_ℂ) ⟪ψ k, T χ⟫_ℂ := lp.hasSum_inner (ψ k) (T χ)
    have k3 : HasSum (fun x ↦ ⟪ψ k x, χ x⟫_ℂ) ⟪ψ k, χ⟫_ℂ := lp.hasSum_inner (ψ k) χ
    have k4 : HasSum (fun x ↦ ⟪ψ k x, φ x⟫_ℂ) ⟪ψ k, φ⟫_ℂ := lp.hasSum_inner (ψ k) φ
    have h3 : ∀ x, ⟪ψ k x, φ x⟫_ℂ = ⟪ξ x, χ x⟫_ℂ + ⟪ψ k x, T χ x⟫_ℂ -
        (E : ℂ) * ⟪ψ k x, χ x⟫_ℂ := fun x ↦ by
      have h4 : ξ x = u x * ψ k x := by
        change (lam k : ℂ) * ψ k x - T (ψ k) x = _
        rw [← h.eigen k x, add_sub_cancel_right]
      rw [h4]
      simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
      linear_combination -(starRingEnd ℂ) (ψ k x) * hφ x
    have h4 := k4.unique (((k1.add k2).sub (k3.mul_left (E : ℂ))).congr_fun h3)
    have h5 : ⟪T (ψ k), χ⟫_ℂ = ⟪ψ k, T χ⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hT.adjoint_eq]
    rw [h4, hξ, inner_sub_left, inner_smul_left, h5, Complex.conj_ofReal]
    push_cast
    ring
  have h2 : ∀ F : Finset η, ∑ k ∈ F, (lam k - E) ^ 2 * ‖⟪ψ k, χ⟫_ℂ‖ ^ 2 ≤ ε ^ 2 := fun F ↦ by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun k _ ↦ ?_))
      ((h.orthonormal.sum_inner_products_le (x := φ) (s := F)).trans
        (pow_le_pow_left₀ (norm_nonneg _) hε 2))
    rw [h1, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq : ∀ k, ε ^ 2 < (lam k - E) ^ 2 := fun k ↦
    pow_lt_pow_left₀ (by linarith [hcon k]) hε0 two_ne_zero
  obtain ⟨k₀, hk₀⟩ : ∃ k, ‖⟪ψ k, χ⟫_ℂ‖ ^ 2 ≠ 0 := by
    by_contra! h0
    exact zero_ne_one ((hasSum_zero.congr_fun h0).unique hχ)
  set δ := ((lam k₀ - E) ^ 2 - ε ^ 2) * ‖⟪ψ k₀, χ⟫_ℂ‖ ^ 2 with hδ
  have hδ0 : 0 < δ := mul_pos (by linarith [hsq k₀]) (lt_of_le_of_ne (sq_nonneg _) hk₀.symm)
  have h3 : ε ^ 2 * 1 + δ ≤ ε ^ 2 := by
    classical
    refine le_of_tendsto ((hχ.mul_left (ε ^ 2)).add_const δ) ?_
    filter_upwards [eventually_ge_atTop {k₀}] with F hF
    refine le_trans ?_ (h2 F)
    have h4 := Finset.single_le_sum (s := F)
      (f := fun k ↦ ((lam k - E) ^ 2 - ε ^ 2) * ‖⟪ψ k, χ⟫_ℂ‖ ^ 2)
      (fun k _ ↦ mul_nonneg (by linarith [hsq k]) (sq_nonneg _)) (hF (Finset.mem_singleton_self k₀))
    have h5 : ∑ k ∈ F, (lam k - E) ^ 2 * ‖⟪ψ k, χ⟫_ℂ‖ ^ 2 =
        ∑ k ∈ F, ε ^ 2 * ‖⟪ψ k, χ⟫_ℂ‖ ^ 2 +
          ∑ k ∈ F, ((lam k - E) ^ 2 - ε ^ 2) * ‖⟪ψ k, χ⟫_ℂ‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [h5]
    linarith
  linarith

/-- **The mean number of excitations.** Let `U` be an isometry, `j > 0`, and let `B_e`, `e ∈ E`, be
finitely many sets of configurations with `‖U 1_{B_e} - 1_{B_e} U‖ ≤ s`, such that `w(x)` is at
least `j` times the number of the sets that contain `x`, for all `x ∈ S`. Let the vectors `U ψ_k`
have support in `S`, and let `q_k` be the mean of `w` in `U ψ_k`. Then the mean number of the sets
`B_e` in the Gibbs state is at most `∑_k p_k q_k / j + s |E|`. -/
theorem sum_mean_cut_le (h : IsThermalFamily u T β ψ lam p z) {E : Type*} [Fintype E]
    {B : E → Set Z} {w : Z → ℝ} {S : Set Z} {j s : ℝ} (hj : 0 < j)
    (hw : ∀ x ∈ S, j * ∑ e, (B e).indicator 1 x ≤ w x) {U : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    (hU : ∀ φ χ, ⟪U φ, U χ⟫_ℂ = ⟪φ, χ⟫_ℂ) (hUB : ∀ e, ‖U * cut (B e) - cut (B e) * U‖ ≤ s)
    (hS : ∀ k, ∀ x ∉ S, U (ψ k) x = 0) {q : η → ℝ}
    (hq : ∀ k, HasSum (fun x ↦ w x * ‖U (ψ k) x‖ ^ 2) (q k)) (hpq : Summable fun k ↦ p k * q k) :
    ∑ e, ∑' k, p k * ‖cut (B e) (ψ k)‖ ^ 2 ≤ (∑' k, p k * q k) / j + s * Fintype.card E := by
  have hUn : ∀ k, ‖U (ψ k)‖ = 1 := fun k ↦ by
    rw [@norm_eq_sqrt_re_inner ℂ, hU, ← @norm_eq_sqrt_re_inner ℂ, h.orthonormal.1 k]
  have hcut : ∀ (B : Set Z) (φ : ℓ²(Z, ℂ)), (⟪φ, cut B φ⟫_ℂ).re = ‖cut B φ‖ ^ 2 := fun B φ ↦ by
    have h1 : cut B (cut B φ) = cut B φ := lp.ext (funext fun x ↦ by
      by_cases hx : x ∈ B
      · rw [cut_apply_of_mem hx]
      · rw [cut_apply_of_notMem hx, cut_apply_of_notMem hx])
    have h2 : ⟪φ, cut B φ⟫_ℂ = ⟪cut B φ, cut B φ⟫_ℂ := by
      nth_rw 1 [← h1]
      rw [← ContinuousLinearMap.adjoint_inner_left, (isSelfAdjoint_cut B).adjoint_eq]
    rw [h2, inner_self_eq_norm_sq_to_K]
    change (((‖cut B φ‖ : ℝ) : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  -- one eigenvector
  have h1 : ∀ k e, ‖cut (B e) (ψ k)‖ ^ 2 ≤ ‖cut (B e) (U (ψ k))‖ ^ 2 + s := fun k e ↦ by
    have h2 : ⟪ψ k, cut (B e) (ψ k)⟫_ℂ = ⟪U (ψ k), cut (B e) (U (ψ k))⟫_ℂ +
        ⟪U (ψ k), (U * cut (B e) - cut (B e) * U) (ψ k)⟫_ℂ := by
      rw [← hU, ← inner_add_right]
      congr 1
      change _ = cut (B e) (U (ψ k)) + (U (cut (B e) (ψ k)) - cut (B e) (U (ψ k)))
      rw [add_sub_cancel]
    have h3 : (⟪U (ψ k), (U * cut (B e) - cut (B e) * U) (ψ k)⟫_ℂ).re ≤ s := by
      refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [hUn, one_mul]
      refine ((U * cut (B e) - cut (B e) * U).le_opNorm _).trans ?_
      rw [h.orthonormal.1 k, mul_one]
      exact hUB e
    rw [← hcut, h2, Complex.add_re, hcut]
    linarith
  have h2 : ∀ k, j * ∑ e, ‖cut (B e) (U (ψ k))‖ ^ 2 ≤ q k := fun k ↦ by
    have h3 : HasSum (fun x ↦ j * ∑ e, (B e).indicator (fun x ↦ ‖U (ψ k) x‖ ^ 2) x)
        (j * ∑ e, ‖cut (B e) (U (ψ k))‖ ^ 2) := by
      refine (hasSum_sum fun e _ ↦ ?_).mul_left _
      rw [norm_cut_sq]
      exact ((FluxTail.summable_norm_sq _).indicator _).hasSum
    refine hasSum_le (fun x ↦ ?_) h3 (hq k)
    by_cases hx : x ∈ S
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (hw x hx) (sq_nonneg _))
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases he : x ∈ B e <;> simp [he]
    · have h4 : ∀ e, (B e).indicator (fun x ↦ ‖U (ψ k) x‖ ^ 2) x = 0 := fun e ↦ by
        by_cases he : x ∈ B e <;> simp [he, hS k x hx]
      simp [h4, hS k x hx]
  -- the sum over the eigenvectors
  have hp0 := fun k ↦ (h.weight_pos k).le
  have h3 : ∀ e, Summable fun k ↦ p k * ‖cut (B e) (ψ k)‖ ^ 2 := fun e ↦
    h.hasSum.summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hp0 k) (sq_nonneg _)) fun k ↦ by
      refine mul_le_of_le_one_right (hp0 k) (pow_le_one₀ (norm_nonneg _) ?_)
      exact (norm_cut_apply_le _ _).trans (h.orthonormal.1 k).le
  rw [← Summable.tsum_finsetSum fun e _ ↦ h3 e]
  have h4 := (hpq.hasSum.div_const j).add (h.hasSum.mul_right (s * Fintype.card E))
  rw [one_mul] at h4
  refine hasSum_le (fun k ↦ ?_) (summable_sum fun e _ ↦ h3 e).hasSum h4
  rw [← Finset.mul_sum, mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun e _ ↦ h1 k e).trans ?_) (hp0 k)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm s]
  refine add_le_add ((le_div_iff₀ hj).2 ?_) le_rfl
  rw [mul_comm]
  exact h2 k

end IsThermalFamily

end LGT

end
