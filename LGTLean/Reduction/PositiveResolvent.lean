/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SquareRootDistance
import LGTLean.Reduction.SubspaceGroundEnergy
import LGTLean.Reduction.ThermalMeanEnergy

/-!
# Semigroups that preserve a cone, from their energy forms

Let `H = u + T` with a function `u ≥ 0` of the configurations and a bounded self-adjoint `T`, let
`H ≥ 0`, and let the eigenvectors `ψ_k` of `H`, with the eigenvalues `λ_k`, be a basis. Let `𝒦` be a
closed cone.

* If for every vector `φ` with finite support there is, up to an arbitrarily small error, a vector
  `φ' ∈ 𝒦` of no larger norm and energy with `Re ⟨f, φ⟩ ≤ Re ⟨f, φ'⟩` for all `f ∈ 𝒦`
  (`LGT.HasModulus`), then the resolvents `(1 + r H)⁻¹`, `r > 0`, map `𝒦` into itself
  (`LGT.HasModulus.resolvent_mem`).
* If this holds for `H = u + T` and for `H' = u + T'`, and `T' - T` maps `𝒦` into itself, then so
  does `e^{-t H} - e^{-t H'}` for every `t ≥ 0` (`LGT.HasModulus.exp_sub_mem`).

*Proof.* `w = (1 + r H)⁻¹ f` is the minimum of `Q(φ) = ‖φ‖² + r ⟨φ, H φ⟩ - 2 Re ⟨f, φ⟩`, and
`Q(φ) ≥ Q(w) + ‖φ - w‖²`. For `φ` close to `w` the vector `φ'` has `Q(φ') ≤ Q(φ)` up to a small
error, so it is close to `w`. This is the argument of Beurling and Deny. The second statement
follows from `(1 + r H)⁻¹ - (1 + r H')⁻¹ = (1 + r H)⁻¹ r (T' - T) (1 + r H')⁻¹` and
`e^{-t H} = lim (1 + (t / n) H)^{-n}`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Filter ManyBody Topology LGT.FluxTail
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

/-! ### Functions of an operator with a basis of eigenvectors -/

section Spectral

variable {𝓗 η : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]

/-- **The operator with the eigenvalues** `g k` on the basis `v`. -/
def specOp (v : HilbertBasis η ℂ 𝓗) (g : η → ℝ) (C : ℝ) (hg : ∀ k, |g k| ≤ C) : 𝓗 →L[ℂ] 𝓗 :=
  (v.repr.symm : ℓ²(η, ℂ) →L[ℂ] 𝓗) ∘L mulOp g C hg ∘L (v.repr : 𝓗 →L[ℂ] ℓ²(η, ℂ))

variable (v : HilbertBasis η ℂ 𝓗)

theorem repr_specOp {g : η → ℝ} {C : ℝ} (hg : ∀ k, |g k| ≤ C) (x : 𝓗) (k : η) :
    v.repr (specOp v g C hg x) k = g k * v.repr x k := by
  change v.repr (v.repr.symm (mulOp g C hg (v.repr x))) k = _
  rw [LinearIsometryEquiv.apply_symm_apply, mulOp_apply]

theorem specOp_specOp {g g' g'' : η → ℝ} {C C' C'' : ℝ} (hg : ∀ k, |g k| ≤ C)
    (hg' : ∀ k, |g' k| ≤ C') (hg'' : ∀ k, |g'' k| ≤ C'') (h : ∀ k, g'' k = g k * g' k) (x : 𝓗) :
    specOp v g C hg (specOp v g' C' hg' x) = specOp v g'' C'' hg'' x := by
  refine v.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [repr_specOp, repr_specOp, repr_specOp, h]
  push_cast
  ring

/-- Bounded functions that converge pointwise give operators that converge strongly. -/
theorem tendsto_specOp {g : ℕ → η → ℝ} {g₀ : η → ℝ} {C : ℝ} (hg : ∀ n k, |g n k| ≤ C)
    (hg₀ : ∀ k, |g₀ k| ≤ C) (h : ∀ k, Tendsto (fun n ↦ g n k) atTop (𝓝 (g₀ k))) (x : 𝓗) :
    Tendsto (fun n ↦ specOp v (g n) C (hg n) x) atTop (𝓝 (specOp v g₀ C hg₀ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : ∀ n, ‖specOp v (g n) C (hg n) x - specOp v g₀ C hg₀ x‖ ^ 2 =
      ∑' k, (g n k - g₀ k) ^ 2 * ‖v.repr x k‖ ^ 2 := fun n ↦ by
    rw [← v.repr.norm_map, ← tsum_norm_sq]
    refine tsum_congr fun k ↦ ?_
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, repr_specOp, repr_specOp, ← sub_mul,
      ← Complex.ofReal_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have h2 : Tendsto (fun n ↦ ∑' k, (g n k - g₀ k) ^ 2 * ‖v.repr x k‖ ^ 2) atTop (𝓝 0) := by
    have h3 := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
      (f := fun n k ↦ (g n k - g₀ k) ^ 2 * ‖v.repr x k‖ ^ 2) (g := fun _ ↦ 0)
      (bound := fun k ↦ (2 * C) ^ 2 * ‖v.repr x k‖ ^ 2) ((FluxTail.summable_norm_sq _).mul_left _)
      (fun k ↦ ?_) (.of_forall fun n k ↦ ?_)
    · simpa using h3
    · have h4 := (((h k).sub_const (g₀ k)).pow 2).mul_const (‖v.repr x k‖ ^ 2)
      simpa using h4
    · rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_right (sq_le_sq' ?_ ?_) (sq_nonneg _) <;>
        linarith [abs_le.1 (hg n k), abs_le.1 (hg₀ k), (abs_le.1 (hg n k)).1, (abs_le.1 (hg n k)).2,
          (abs_le.1 (hg₀ k)).1, (abs_le.1 (hg₀ k)).2]
  simp only [← h1] at h2
  have h3 := h2.sqrt
  simpa using h3

end Spectral

/-! ### The resolvent -/

section Resolvent

variable {Z η : Type*} {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {v : HilbertBasis η ℂ ℓ²(Z, ℂ)}
  {lam : η → ℝ} {r : ℝ}

theorem abs_inv_one_add_le (hlam : ∀ k, 0 ≤ lam k) (hr : 0 ≤ r) (k : η) :
    |(1 + r * lam k)⁻¹| ≤ 1 := by
  have h1 := mul_nonneg hr (hlam k)
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (by linarith)

/-- **The resolvent** `(1 + r H)⁻¹` of `H = u + T`, for the eigenvalues `λ_k ≥ 0` of `H`. -/
def resOp (v : HilbertBasis η ℂ ℓ²(Z, ℂ)) {lam : η → ℝ} {r : ℝ} (hlam : ∀ k, 0 ≤ lam k)
    (hr : 0 ≤ r) : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ) :=
  specOp v (fun k ↦ (1 + r * lam k)⁻¹) 1 (abs_inv_one_add_le hlam hr)

variable (hv : ∀ k x, (u x : ℂ) * v k x + T (v k) x = lam k * v k x) (hlam : ∀ k, 0 ≤ lam k)
  (hr : 0 ≤ r)

include hv

/-- The equation of the resolvent. -/
theorem resOp_eq (f : ℓ²(Z, ℂ)) (x : Z) :
    resOp v hlam hr f x + r * (u x * resOp v hlam hr f x + T (resOp v hlam hr f) x) = f x := by
  set w := resOp v hlam hr f with hw
  have h1 : ∀ (A : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) (g : ℓ²(Z, ℂ)),
      HasSum (fun k ↦ v.repr g k * A (v k) x) (A g x) := fun A g ↦ by
    have h2 := ((v.hasSum_repr g).mapL A).mapL (innerSL ℂ (ketL2 x))
    rw [innerSL_apply_apply, inner_ketL2] at h2
    refine h2.congr_fun fun k ↦ ?_
    rw [innerSL_apply_apply, map_smul, inner_smul_right, inner_ketL2]
  have h3 := h1 1 w
  have h4 := h1 T w
  have h5 := h1 1 f
  refine (((h3.add (((h3.mul_left (u x : ℂ)).add h4).mul_left (r : ℂ)))).unique
    (h5.congr_fun fun k ↦ ?_))
  have h6 : v.repr w k = ((1 + r * lam k : ℝ) : ℂ)⁻¹ * v.repr f k := by
    rw [hw, resOp, repr_specOp]
    push_cast
    rfl
  have h7 : ((1 + r * lam k : ℝ) : ℂ) ≠ 0 := by
    have := mul_nonneg hr (hlam k)
    exact_mod_cast (by linarith : (0 : ℝ) < 1 + r * lam k).ne'
  have h8 := hv k x
  change v.repr w k * v k x + r * (u x * (v.repr w k * v k x) + v.repr w k * T (v k) x) =
    v.repr f k * v k x
  have h9 : v.repr f k = ((1 + r * lam k : ℝ) : ℂ) * v.repr w k := by
    rw [h6, mul_inv_cancel_left₀ h7]
  rw [h9]
  push_cast
  linear_combination (v.repr w k * r) * h8

/-- The equation of the resolvent has one solution. -/
theorem eq_resOp (hT : IsSelfAdjoint T) {w g : ℓ²(Z, ℂ)}
    (h : ∀ x, w x + r * (u x * w x + T w x) = g x) : w = resOp v hlam hr g := by
  refine v.repr.injective (lp.ext (funext fun k ↦ ?_))
  rw [resOp, repr_specOp]
  have h1 : ⟪v k, g - w - (r : ℂ) • T w⟫_ℂ = r * ⟪(lam k : ℂ) • v k - T (v k), w⟫_ℂ := by
    refine (lp.hasSum_inner (𝕜 := ℂ) _ _).unique
      (((lp.hasSum_inner (𝕜 := ℂ) ((lam k : ℂ) • v k - T (v k)) w).mul_left (r : ℂ)).congr_fun
        fun x ↦ ?_)
    have h2 : (g - w - (r : ℂ) • T w) x = r * (u x * w x) := by
      change g x - w x - r * T w x = _
      rw [← h x]
      ring
    have h3 : ((lam k : ℂ) • v k - T (v k)) x = u x * v k x := by
      change (lam k : ℂ) * v k x - T (v k) x = _
      linear_combination -hv k x
    rw [h2, h3, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  have h4 : ⟪T (v k), w⟫_ℂ = ⟪v k, T w⟫_ℂ := hT.isSymmetric _ _
  rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_sub_left, inner_smul_left, h4,
    Complex.conj_ofReal, ← v.repr_apply_apply, ← v.repr_apply_apply] at h1
  have h7 : ((1 + r * lam k : ℝ) : ℂ) ≠ 0 := by
    have := mul_nonneg hr (hlam k)
    exact_mod_cast (by linarith : (0 : ℝ) < 1 + r * lam k).ne'
  rw [Complex.ofReal_inv, eq_inv_mul_iff_mul_eq₀ h7]
  push_cast
  linear_combination -h1

/-- **The difference of two resolvents.** -/
theorem resOp_sub_resOp {η' : Type*} {T' : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)}
    {v' : HilbertBasis η' ℂ ℓ²(Z, ℂ)} {lam' : η' → ℝ}
    (hv' : ∀ k x, (u x : ℂ) * v' k x + T' (v' k) x = lam' k * v' k x) (hlam' : ∀ k, 0 ≤ lam' k)
    (hT : IsSelfAdjoint T) (f : ℓ²(Z, ℂ)) :
    resOp v hlam hr f - resOp v' hlam' hr f =
      resOp v hlam hr ((r : ℂ) • (T' - T) (resOp v' hlam' hr f)) := by
  set w := resOp v' hlam' hr f with hw
  have h1 : w = resOp v hlam hr (f - (r : ℂ) • (T' - T) w) := by
    refine eq_resOp hv hlam hr hT fun x ↦ ?_
    have h2 := resOp_eq hv' hlam' hr f x
    change _ = f x - r * (T' w x - T w x)
    rw [← h2]
    ring
  rw [map_sub] at h1
  nth_rewrite 1 [h1]
  abel

end Resolvent

/-! ### Cones -/

section Cone

variable {Z η : Type*} {u : Z → ℝ} {T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β z : ℝ} {ψ : η → ℓ²(Z, ℂ)}
  {lam p : η → ℝ} {𝒦 : Set ℓ²(Z, ℂ)} {r : ℝ}

/-- **Every vector has a modulus in the cone `𝒦` of no larger energy**, for the energy form of
`u + T` on the vectors with finite support, up to an arbitrarily small error. -/
def HasModulus (𝒦 : Set ℓ²(Z, ℂ)) (u : Z → ℝ) (T : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) : Prop :=
  ∀ φ : ℓ²(Z, ℂ), (Function.support φ).Finite → ∀ ε : ℝ, 0 < ε → ∃ φ' ∈ 𝒦, ∃ e : ℝ,
    HasSum (fun x ↦ u x * ‖φ' x‖ ^ 2) e ∧ ‖φ'‖ ^ 2 ≤ ‖φ‖ ^ 2 + ε ∧
      e + (⟪φ', T φ'⟫_ℂ).re ≤ ∑' x, u x * ‖φ x‖ ^ 2 + (⟪φ, T φ⟫_ℂ).re + ε ∧
        ∀ f ∈ 𝒦, (⟪f, φ⟫_ℂ).re ≤ (⟪f, φ'⟫_ℂ).re

/-- The property for `T` implies that for `T` plus a constant. -/
theorem HasModulus.add_const (h : HasModulus 𝒦 u T) {c : ℝ} (hc : 0 ≤ c) :
    HasModulus 𝒦 u (T + (c : ℂ) • 1) := fun φ hφ ε hε ↦ by
  obtain ⟨φ', h1, e, h2, h3, h4, h5⟩ := h φ hφ (ε / (1 + c)) (by positivity)
  have h6 : ∀ χ : ℓ²(Z, ℂ), (⟪χ, (T + (c : ℂ) • (1 : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ))) χ⟫_ℂ).re =
      (⟪χ, T χ⟫_ℂ).re + c * ‖χ‖ ^ 2 := fun χ ↦ by
    change (⟪χ, T χ + (c : ℂ) • χ⟫_ℂ).re = _
    rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, Complex.add_re,
      Complex.re_ofReal_mul]
    norm_cast
  have h7 : ε / (1 + c) ≤ ε := div_le_self hε.le (by linarith)
  have h8 : ε / (1 + c) + c * (ε / (1 + c)) = ε := by
    field_simp
  refine ⟨φ', h1, e, h2, h3.trans (by linarith), ?_, h5⟩
  rw [h6, h6]
  nlinarith [mul_le_mul_of_nonneg_left h3 hc]

/-- **The energy form is bounded below by the resolvent**: `w = (1 + r H)⁻¹ f` is the minimum of
`‖φ‖² + r ⟨φ, H φ⟩ - 2 Re ⟨f, φ⟩`. -/
theorem IsThermalFamily.norm_sub_resOp_sq_le (h : IsThermalFamily u T β ψ lam p z)
    (hu : ∀ x, 0 ≤ u x) (hT : IsSelfAdjoint T) {v : HilbertBasis η ℂ ℓ²(Z, ℂ)} (hv : ⇑v = ψ)
    (hlam : ∀ k, 0 ≤ lam k) (hr : 0 ≤ r) (f : ℓ²(Z, ℂ)) {φ : ℓ²(Z, ℂ)} {e : ℝ}
    (he : HasSum (fun x ↦ u x * ‖φ x‖ ^ 2) e) :
    ‖φ - resOp v hlam hr f‖ ^ 2 ≤ ‖φ‖ ^ 2 + r * (e + (⟪φ, T φ⟫_ℂ).re) - 2 * (⟪f, φ⟫_ℂ).re +
      (⟪f, resOp v hlam hr f⟫_ℂ).re := by
  set w := resOp v hlam hr f with hw
  -- the energy in the basis
  have hφ : HasSum (fun k ↦ ‖v.repr φ k‖ ^ 2) (‖φ‖ ^ 2) := by
    have h1 := FluxTail.hasSum_norm_sq (v.repr φ)
    rwa [v.repr.norm_map] at h1
  have h1 := h.sum_mul_sq_norm_inner_le hu hT he
  have hrep : ∀ k, ⟪ψ k, φ⟫_ℂ = v.repr φ k := fun k ↦ by rw [v.repr_apply_apply, hv]
  simp only [hrep] at h1
  have h2 : ∀ k, 0 ≤ (lam k + ‖T‖) * ‖v.repr φ k‖ ^ 2 := fun k ↦
    mul_nonneg (add_nonneg (hlam k) (norm_nonneg _)) (sq_nonneg _)
  have h3 := summable_of_sum_le h2 h1
  have h4 : HasSum (fun k ↦ lam k * ‖v.repr φ k‖ ^ 2)
      ((∑' k, (lam k + ‖T‖) * ‖v.repr φ k‖ ^ 2) - ‖T‖ * ‖φ‖ ^ 2) :=
    (h3.hasSum.sub (hφ.mul_left ‖T‖)).congr_fun fun k ↦ by ring
  set m := (∑' k, (lam k + ‖T‖) * ‖v.repr φ k‖ ^ 2) - ‖T‖ * ‖φ‖ ^ 2 with hm
  have hmle : m ≤ e + (⟪φ, T φ⟫_ℂ).re := by linarith [h3.tsum_le_of_sum_le h1]
  -- the inner products in the basis
  have hin : ∀ χ : ℓ²(Z, ℂ), HasSum (fun k ↦ (⟪v.repr f k, v.repr χ k⟫_ℂ).re) (⟪f, χ⟫_ℂ).re :=
    fun χ ↦ by
      have h5 := Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) (v.repr f) (v.repr χ))
      rwa [v.repr.inner_map_map] at h5
  have hd : HasSum (fun k ↦ ‖v.repr (φ - w) k‖ ^ 2) (‖φ - w‖ ^ 2) := by
    have h5 := FluxTail.hasSum_norm_sq (v.repr (φ - w))
    rwa [v.repr.norm_map] at h5
  have hR := ((hφ.add (h4.mul_left r)).sub ((hin φ).mul_left 2)).add (hin w)
  refine (hasSum_le (fun k ↦ ?_) hd hR).trans ?_
  · have h5 : v.repr f k = ((1 + r * lam k : ℝ) : ℂ) * v.repr w k := by
      have h6 : ((1 + r * lam k : ℝ) : ℂ) ≠ 0 := by
        have := mul_nonneg hr (hlam k)
        exact_mod_cast (by linarith : (0 : ℝ) < 1 + r * lam k).ne'
      rw [hw, resOp, repr_specOp, Complex.ofReal_inv, mul_inv_cancel_left₀ h6]
    have h6 : v.repr (φ - w) k = v.repr φ k - v.repr w k := by
      rw [map_sub]
      rfl
    have h7 := mul_nonneg hr (hlam k)
    rw [h6, h5, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [mul_nonneg h7 (add_nonneg (sq_nonneg ((v.repr φ k).re - (v.repr w k).re))
      (sq_nonneg ((v.repr φ k).im - (v.repr w k).im)))]
  · nlinarith [mul_le_mul_of_nonneg_left hmle hr]

/-- **The resolvents preserve the cone.** -/
theorem HasModulus.resolvent_mem (hK : HasModulus 𝒦 u T) (hcl : IsClosed 𝒦)
    (h : IsThermalFamily u T β ψ lam p z) (hu : ∀ x, 0 ≤ u x) (hT : IsSelfAdjoint T)
    {v : HilbertBasis η ℂ ℓ²(Z, ℂ)} (hv : ⇑v = ψ) (hlam : ∀ k, 0 ≤ lam k) (hr : 0 < r)
    {f : ℓ²(Z, ℂ)} (hf : f ∈ 𝒦) : resOp v hlam hr.le f ∈ 𝒦 := by
  classical
  set w := resOp v hlam hr.le f with hw
  have heig : ∀ k x, (u x : ℂ) * v k x + T (v k) x = lam k * v k x := fun k x ↦ by
    rw [hv]
    exact h.eigen k x
  refine hcl.closure_eq.subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  -- the energy of the resolvent
  have hU : HasSum (fun x ↦ u x * ‖w x‖ ^ 2)
      (r⁻¹ * ((⟪w, f⟫_ℂ).re - ‖w‖ ^ 2) - (⟪w, T w⟫_ℂ).re) := by
    have h1 := (((Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) w f)).sub
      (FluxTail.hasSum_norm_sq w)).mul_left r⁻¹).sub
        (Complex.hasSum_re (lp.hasSum_inner (𝕜 := ℂ) w (T w)))
    refine h1.congr_fun fun x ↦ ?_
    have h2 := resOp_eq heig hlam hr.le f x
    rw [← hw] at h2
    rw [← h2, RCLike.inner_apply, RCLike.inner_apply, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    ring
  -- the vectors with finite support
  set c : Finset Z → ℓ²(Z, ℂ) := fun F ↦ ∑ x ∈ F, w x • ketL2 x with hc
  have hcx : ∀ F x, c F x = if x ∈ F then w x else 0 := fun F x ↦ by
    rw [hc]
    dsimp only
    rw [lp.coeFn_sum, Finset.sum_apply]
    simp only [lp.coeFn_smul, Pi.smul_apply, ketL2_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
  have hcsupp : ∀ F, (Function.support (c F)).Finite := fun F ↦
    F.finite_toSet.subset fun x hx ↦ by
      by_contra h1
      exact hx (by rw [hcx, ite_eq_right (by simpa using h1)])
  have hcU : ∀ F, ∑' x, u x * ‖c F x‖ ^ 2 = ∑ x ∈ F, u x * ‖w x‖ ^ 2 := fun F ↦ by
    rw [tsum_eq_sum (s := F) fun x hx ↦ by rw [hcx, ite_eq_right hx]; simp]
    exact Finset.sum_congr rfl fun x hx ↦ by rw [hcx, ite_eq_left hx]
  have hclim : Tendsto c atTop (𝓝 w) := hasSum_smul_ketL2 w
  have hU' : Tendsto (fun F ↦ ∑ x ∈ F, u x * ‖w x‖ ^ 2) atTop
      (𝓝 (r⁻¹ * ((⟪w, f⟫_ℂ).re - ‖w‖ ^ 2) - (⟪w, T w⟫_ℂ).re)) := hU
  have hQ : Tendsto (fun F ↦ ‖c F‖ ^ 2 + r * (∑ x ∈ F, u x * ‖w x‖ ^ 2 + (⟪c F, T (c F)⟫_ℂ).re) -
      2 * (⟪f, c F⟫_ℂ).re + (⟪f, w⟫_ℂ).re) atTop (𝓝 0) := by
    have h1 := (((hclim.norm.pow 2).add ((hU'.add (Complex.continuous_re.tendsto _ |>.comp
      (hclim.inner ((T.continuous.tendsto w).comp hclim)))).const_mul r)).sub
        ((Complex.continuous_re.tendsto _ |>.comp
          ((tendsto_const_nhds (x := f)).inner hclim)).const_mul 2)).add_const (⟪f, w⟫_ℂ).re
    convert h1 using 2
    · rfl
    · have h2 : (⟪w, f⟫_ℂ).re = (⟪f, w⟫_ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
      rw [h2]
      field_simp
      ring
  obtain ⟨F, hF⟩ := (hQ.eventually (gt_mem_nhds (by positivity : 0 < ε ^ 2 / 2))).exists
  obtain ⟨φ', h1, e, h2, h3, h4, h5⟩ := hK (c F) (hcsupp F) (ε ^ 2 / (4 * (1 + r)))
    (by positivity)
  refine ⟨φ', h1, ?_⟩
  rw [hcU] at h4
  have h6 := h.norm_sub_resOp_sq_le hu hT hv hlam hr.le f h2
  rw [← hw] at h6
  have h7 := h5 f hf
  have h8 : ε ^ 2 / (4 * (1 + r)) + r * (ε ^ 2 / (4 * (1 + r))) = ε ^ 2 / 4 := by
    field_simp
  have h9 : ‖φ' - w‖ ^ 2 < ε ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left h4 hr.le, sq_pos_of_pos hε]
  rw [dist_comm, dist_eq_norm]
  exact lt_of_pow_lt_pow_left₀ 2 hε.le h9

theorem abs_exp_neg_le (hlam : ∀ k, 0 ≤ lam k) {t : ℝ} (ht : 0 ≤ t) (k : η) :
    |Real.exp (-(t * lam k))| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  exact neg_nonpos.2 (mul_nonneg ht (hlam k))

/-- **The semigroup** `e^{-t H}` of an operator with the eigenvalues `λ_k ≥ 0`. -/
def expOp (v : HilbertBasis η ℂ ℓ²(Z, ℂ)) {lam : η → ℝ} (hlam : ∀ k, 0 ≤ lam k) {t : ℝ}
    (ht : 0 ≤ t) : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ) :=
  specOp v (fun k ↦ Real.exp (-(t * lam k))) 1 (abs_exp_neg_le hlam ht)

theorem abs_inv_pow_le (hlam : ∀ k, 0 ≤ lam k) (hr : 0 ≤ r) (n : ℕ) (k : η) :
    |((1 + r * lam k)⁻¹) ^ n| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_inv_one_add_le hlam hr k)

/-- `(1 + (t / n) H)^{-n}` converges to `e^{-t H}`. -/
theorem tendsto_resOp_pow (v : HilbertBasis η ℂ ℓ²(Z, ℂ)) (hlam : ∀ k, 0 ≤ lam k) {t : ℝ}
    (ht : 0 ≤ t) (f : ℓ²(Z, ℂ)) :
    Tendsto (fun n : ℕ ↦ specOp v (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam k)⁻¹) ^ (n + 1)) 1
      (abs_inv_pow_le hlam (div_nonneg ht (Nat.cast_nonneg _)) (n + 1)) f) atTop
        (𝓝 (expOp v hlam ht f)) := by
  refine tendsto_specOp v (g := fun n k ↦ ((1 + t / (n + 1 : ℕ) * lam k)⁻¹) ^ (n + 1)) _ _
    (fun k ↦ ?_) f
  have h1 := ((Real.tendsto_one_add_div_pow_exp (t * lam k)).comp (tendsto_add_atTop_nat 1)).inv₀
    (Real.exp_pos _).ne'
  rw [← Real.exp_neg] at h1
  refine h1.congr fun n ↦ ?_
  change ((1 + t * lam k / ((n + 1 : ℕ) : ℝ)) ^ (n + 1))⁻¹ = _
  rw [inv_pow, div_mul_eq_mul_div]

variable {η' : Type*} {T' : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {ψ' : η' → ℓ²(Z, ℂ)} {lam' p' : η' → ℝ}
  {β' z' : ℝ}

/-- **The semigroup preserves the cone.** -/
theorem HasModulus.exp_mem (hK : HasModulus 𝒦 u T) (hcl : IsClosed 𝒦)
    (h : IsThermalFamily u T β ψ lam p z) (hu : ∀ x, 0 ≤ u x) (hT : IsSelfAdjoint T)
    {v : HilbertBasis η ℂ ℓ²(Z, ℂ)} (hv : ⇑v = ψ) (hlam : ∀ k, 0 ≤ lam k) {t : ℝ} (ht : 0 < t)
    {f : ℓ²(Z, ℂ)} (hf : f ∈ 𝒦) : expOp v hlam ht.le f ∈ 𝒦 := by
  refine hcl.mem_of_tendsto (tendsto_resOp_pow v hlam ht.le f) (.of_forall fun n ↦ ?_)
  have hr : 0 < t / ((n + 1 : ℕ) : ℝ) := div_pos ht (Nat.cast_pos.2 n.succ_pos)
  have key : ∀ m : ℕ, specOp v (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam k)⁻¹) ^ m) 1
      (abs_inv_pow_le hlam hr.le m) f ∈ 𝒦 := fun m ↦ by
    induction m with
    | zero =>
      have h1 : specOp v (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam k)⁻¹) ^ 0) 1
          (abs_inv_pow_le hlam hr.le 0) f = f :=
        v.repr.injective (lp.ext (funext fun k ↦ by rw [repr_specOp]; simp))
      rwa [h1]
    | succ m ih =>
      rw [← specOp_specOp v (abs_inv_one_add_le hlam hr.le) (abs_inv_pow_le hlam hr.le m)
        (abs_inv_pow_le hlam hr.le (m + 1)) fun k ↦ pow_succ' _ _]
      exact hK.resolvent_mem hcl h hu hT hv hlam hr ih
  exact key (n + 1)

/-- **Comparison of two semigroups.** Let the energy forms of `H = u + T` and of `H' = u + T'` have
the property `LGT.HasModulus` for the closed convex cone `𝒦`, and let `T' - T` map `𝒦` into itself.
Then `e^{-t H} f - e^{-t H'} f ∈ 𝒦` for all `f ∈ 𝒦` and `t > 0`. -/
theorem HasModulus.exp_sub_mem (hK : HasModulus 𝒦 u T) (hK' : HasModulus 𝒦 u T')
    (hcl : IsClosed 𝒦) (hadd : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x + y ∈ 𝒦)
    (hsmul : ∀ c : ℝ, 0 ≤ c → ∀ x ∈ 𝒦, (c : ℂ) • x ∈ 𝒦) (hsub : ∀ x ∈ 𝒦, (T' - T) x ∈ 𝒦)
    (h : IsThermalFamily u T β ψ lam p z) (h' : IsThermalFamily u T' β' ψ' lam' p' z')
    (hu : ∀ x, 0 ≤ u x) (hT : IsSelfAdjoint T) (hT' : IsSelfAdjoint T')
    {v : HilbertBasis η ℂ ℓ²(Z, ℂ)} (hv : ⇑v = ψ) {v' : HilbertBasis η' ℂ ℓ²(Z, ℂ)}
    (hv' : ⇑v' = ψ') (hlam : ∀ k, 0 ≤ lam k) (hlam' : ∀ k, 0 ≤ lam' k) {t : ℝ} (ht : 0 < t)
    {f : ℓ²(Z, ℂ)} (hf : f ∈ 𝒦) : expOp v hlam ht.le f - expOp v' hlam' ht.le f ∈ 𝒦 := by
  refine hcl.mem_of_tendsto ((tendsto_resOp_pow v hlam ht.le f).sub
    (tendsto_resOp_pow v' hlam' ht.le f)) (.of_forall fun n ↦ ?_)
  have hr : 0 < t / ((n + 1 : ℕ) : ℝ) := div_pos ht (Nat.cast_pos.2 n.succ_pos)
  have heig : ∀ k x, (u x : ℂ) * v k x + T (v k) x = lam k * v k x := fun k x ↦ by
    rw [hv]
    exact h.eigen k x
  have heig' : ∀ k x, (u x : ℂ) * v' k x + T' (v' k) x = lam' k * v' k x := fun k x ↦ by
    rw [hv']
    exact h'.eigen k x
  have h0 : ∀ {ζ : Type _} (v : HilbertBasis ζ ℂ ℓ²(Z, ℂ)) {lam : ζ → ℝ} (hlam : ∀ k, 0 ≤ lam k),
      specOp v (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam k)⁻¹) ^ 0) 1
        (abs_inv_pow_le hlam hr.le 0) f = f := fun v _ hlam ↦
    v.repr.injective (lp.ext (funext fun k ↦ by rw [repr_specOp]; simp))
  have h0' : specOp v' (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam' k)⁻¹) ^ 0) 1
      (abs_inv_pow_le hlam' hr.le 0) f = f :=
    v'.repr.injective (lp.ext (funext fun k ↦ by rw [repr_specOp]; simp))
  have key : ∀ m : ℕ, specOp v' (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam' k)⁻¹) ^ m) 1
      (abs_inv_pow_le hlam' hr.le m) f ∈ 𝒦 ∧
      specOp v (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam k)⁻¹) ^ m) 1
        (abs_inv_pow_le hlam hr.le m) f -
      specOp v' (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam' k)⁻¹) ^ m) 1
        (abs_inv_pow_le hlam' hr.le m) f ∈ 𝒦 := fun m ↦ by
    induction m with
    | zero =>
      rw [h0 v hlam, h0', sub_self]
      refine ⟨hf, ?_⟩
      have h1 := hsmul 0 le_rfl f hf
      rwa [Complex.ofReal_zero, zero_smul] at h1
    | succ m ih =>
      obtain ⟨h1, h2⟩ := ih
      rw [← specOp_specOp v (abs_inv_one_add_le hlam hr.le) (abs_inv_pow_le hlam hr.le m)
        (abs_inv_pow_le hlam hr.le (m + 1)) fun k ↦ pow_succ' _ _,
        ← specOp_specOp v' (abs_inv_one_add_le hlam' hr.le) (abs_inv_pow_le hlam' hr.le m)
        (abs_inv_pow_le hlam' hr.le (m + 1)) fun k ↦ pow_succ' _ _]
      set x := specOp v (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam k)⁻¹) ^ m) 1
        (abs_inv_pow_le hlam hr.le m) f
      set y := specOp v' (fun k ↦ ((1 + t / (n + 1 : ℕ) * lam' k)⁻¹) ^ m) 1
        (abs_inv_pow_le hlam' hr.le m) f
      have h3 : resOp v' hlam' hr.le y ∈ 𝒦 := hK'.resolvent_mem hcl h' hu hT' hv' hlam' hr h1
      refine ⟨h3, ?_⟩
      have h4 : resOp v hlam hr.le x - resOp v' hlam' hr.le y =
          resOp v hlam hr.le (x - y) + (resOp v hlam hr.le y - resOp v' hlam' hr.le y) := by
        rw [map_sub]
        abel
      change resOp v hlam hr.le x - resOp v' hlam' hr.le y ∈ 𝒦
      rw [h4, resOp_sub_resOp heig hlam hr.le heig' hlam' hT]
      exact hadd _ (hK.resolvent_mem hcl h hu hT hv hlam hr h2) _
        (hK.resolvent_mem hcl h hu hT hv hlam hr (hsmul _ hr.le _ (hsub _ h3)))
  exact (key (n + 1)).2

end Cone

end LGT

end
