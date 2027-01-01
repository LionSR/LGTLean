/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ExponentialClustering
import LGTLean.Reduction.GapDynamics
import LGTLean.Reduction.InfiniteVolume

/-!
# A distant term changes the ground state little

Let `H = d + V` and `H' = d + V'` on `ℓ²(X)`, with the same unbounded diagonal term `d` and bounded
self-adjoint `V`, `V'`, have the normalized ground states `ψ`, `ψ'` with gaps of at least `m > 0`.

* If `4 ‖V' - V‖ ≤ m` then `|⟨ψ, ψ'⟩| ≥ 1/2`
  (`LGT.FluxTail.IsGappedGroundState.half_le_norm_inner`).
* If the two evolutions of an operator `A` differ by at most `D(t)`, then for every `σ > 0`
  `|⟨ψ', A ψ'⟩ - ⟨ψ, A ψ⟩| |⟨ψ, ψ'⟩| ≤ 2 ‖A‖ e^{-m²/(4σ)} + √(σ/π) ∫ e^{-σ t²} D(t) dt`
  (`LGT.FluxTail.IsGappedGroundState.norm_sub_mul_norm_inner_le`).

Let now `V = Σ_{k ∈ F} h_k`, and let `V'` have one more term `h_j` of norm at most `J ≤ m/4` that is
not reached from the region `Y` in fewer than `r` steps through overlapping supports. By the
Lieb–Robinson bound the evolutions of an operator `A` localized in `Y` differ little for a long
time, and

`|⟨ψ', A ψ'⟩ - ⟨ψ, A ψ⟩| ≤ 8 ‖A‖ e^{-μ r}`, `μ = m²/(m² + 2 v²)`, `v = 2 e q n J`

(`LGT.norm_vectorFunctional_insert_sub_le`). The bound contains neither `d` nor the number of terms
in `F`. Hence for a set `G` of further terms, if all the intermediate Hamiltonians have the gap `m`,
the mean value changes by at most `8 ‖A‖ Σ_{j ∈ G} e^{-μ r(j)}`
(`LGT.norm_vectorFunctional_sub_le_of_subset`).

*The argument.* The mean of `⟨ψ, τ'_t(A) ψ'⟩` over the times with a normalized Gaussian is, by the
gap of `H'`, close to `⟨ψ', A ψ'⟩ ⟨ψ, ψ'⟩`, and that of `⟨ψ, τ_t(A) ψ'⟩` is, by the gap of `H`,
close to `⟨ψ, A ψ⟩ ⟨ψ, ψ'⟩`.

That a perturbation of a system with a gap changes the ground state only in its neighbourhood is
known for quantum spin systems: S. Bachmann, S. Michalakis, B. Nachtergaele and R. Sims,
arXiv:1102.0842, Section 3, Theorem 3.4, under the assumption of a gap along a path of
Hamiltonians. Here no path is used, but the overlap of the two ground states, which is large because
the terms are small compared with the gap and are added one by one. This argument, the statement for
unbounded on-site terms and the constants are the library's own; the constants are not optimal.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.

## Main results

* `LGT.FluxTail.IsGappedGroundState.norm_sub_mul_norm_inner_le` — the comparison of two ground
  states.
* `LGT.FluxTail.IsGappedGroundState.norm_vectorFunctional_sub_le_of_evolution` — the same for
  evolutions that agree up to a high order in the time.
* `LGT.norm_vectorFunctional_insert_sub_le`, `LGT.norm_vectorFunctional_sub_le_of_subset` —
  **distant terms change the ground state little**.
-/

open Filter Finset InnerProductSpace ManyBody MeasureTheory Topology
open scoped ComplexConjugate lp Real

noncomputable section

namespace LGT

open UniformTrotter LocalNet

namespace FluxTail

variable {X : Type*} {d : X → ℝ} {V V' : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {ψ ψ' : ℓ²(X, ℂ)}
  {E E' m : ℝ}

/-- The energies of two ground states differ by at most the norm of the difference of the
Hamiltonians: `E' - E ≤ ‖V' - V‖`. -/
theorem IsGappedGroundState.sub_le_norm_sub {m' : ℝ} (h : IsGappedGroundState d V ψ E m)
    (h' : IsGappedGroundState d V' ψ' E' m') (hV' : IsSelfAdjoint V') (hm : 0 ≤ m') :
    E' - E ≤ ‖V' - V‖ := by
  have h1 : inner ℂ ψ ψ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  have h2 := mul_norm_sq_le_of_isMul (fun y hy ↦ h'.mul_norm_sq_le_energy hV' hm hy.1)
    (y := ψ) (φ := (E : ℂ) • ψ - V ψ) fun x ↦ by
      change (E : ℂ) * ψ x - V ψ x = d x * ψ x
      linear_combination -h.eigen x
  have h3 : (E : ℂ) • ψ - V ψ + V' ψ = (E : ℂ) • ψ + (V' - V) ψ := by
    rw [sub_apply]
    abel
  rw [h3, inner_add_right, inner_smul_right, h1, h.norm_eq_one, mul_one, one_pow, mul_one,
    Complex.add_re, Complex.ofReal_re] at h2
  have h4 : (inner ℂ ψ ((V' - V) ψ)).re ≤ ‖V' - V‖ := by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    simpa [h.norm_eq_one] using (V' - V).le_opNorm ψ
  linarith

/-- **Two ground states overlap** if the difference of the Hamiltonians is small compared with the
gap: `|⟨ψ, ψ'⟩| ≥ 1/2` for `4 ‖V' - V‖ ≤ m`. -/
theorem IsGappedGroundState.half_le_norm_inner (h : IsGappedGroundState d V ψ E m)
    (h' : IsGappedGroundState d V' ψ' E' m) (hV' : IsSelfAdjoint V') (hm : 0 < m)
    (hW : 4 * ‖V' - V‖ ≤ m) : 1 / 2 ≤ ‖inner ℂ ψ ψ'‖ := by
  set W := V' - V with hWdef
  have hψ : inner ℂ ψ ψ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, h.norm_eq_one]; simp
  have h1 : E' - E ≤ ‖W‖ := h.sub_le_norm_sub h' hV' hm.le
  -- the component of `ψ'` orthogonal to `ψ`
  set v := ψ' - inner ℂ ψ ψ' • ψ with hv
  have h5 : m * ‖v‖ ^ 2 ≤ ‖W‖ * ‖v‖ ^ 2 + ‖W‖ * ‖v‖ := by
    have h6 := h.mul_norm_sq_le (u := ψ') (r := ((E' - E : ℝ) : ℂ) • ψ' - W ψ') fun x ↦ by
      change d x * ψ' x + V ψ' x = E * ψ' x + (((E' - E : ℝ) : ℂ) * ψ' x - (V' ψ' x - V ψ' x))
      push_cast
      linear_combination h'.eigen x
    have h7 : inner ℂ v ψ' = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
      have h8 : inner ℂ v ψ = (0 : ℂ) := by
        rw [← inner_conj_symm, hv, inner_sub_right, inner_smul_right, hψ, mul_one, sub_self,
          map_zero]
      have h9 : ψ' = v + inner ℂ ψ ψ' • ψ := (sub_add_cancel _ _).symm
      conv_lhs => rw [h9]
      rw [inner_add_right, inner_smul_right, h8, mul_zero, add_zero, inner_self_eq_norm_sq_to_K]
      simp
    rw [← hv, inner_sub_right, inner_smul_right, h7, Complex.sub_re, ← Complex.ofReal_mul,
      Complex.ofReal_re] at h6
    have h8 : -(inner ℂ v (W ψ')).re ≤ ‖W‖ * ‖v‖ := by
      refine (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans
        ((norm_inner_le_norm _ _).trans ?_))
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa [h'.norm_eq_one] using W.le_opNorm ψ')
        (norm_nonneg v)
    have h9 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖v‖)
    linarith
  have h6 : ‖v‖ ≤ 1 / 2 := by
    by_contra hcon
    have h7 := not_le.1 hcon
    have h8 : 0 < ‖v‖ := lt_trans (by norm_num) h7
    have h9 : m * ‖v‖ ≤ ‖W‖ * ‖v‖ + ‖W‖ := by
      refine le_of_mul_le_mul_right ?_ h8
      calc _ = m * ‖v‖ ^ 2 := by ring
        _ ≤ _ := h5
        _ = _ := by ring
    nlinarith [norm_nonneg W]
  have h7 : (1 : ℝ) ≤ ‖v‖ + ‖inner ℂ ψ ψ'‖ := by
    have h8 := norm_add_le v (inner ℂ ψ ψ' • ψ)
    rwa [hv, sub_add_cancel, ← hv, h'.norm_eq_one, norm_smul, h.norm_eq_one, mul_one] at h8
  linarith

/-- The Fourier transform of a Gaussian. -/
private theorem integral_gaussian_mul_exp {σ : ℝ} (hσ : 0 < σ) (a : ℝ) :
    ∫ t : ℝ, ((√(σ / π) * Real.exp (-σ * t ^ 2) : ℝ) : ℂ) *
      Complex.exp (((t * a : ℝ) : ℂ) * Complex.I) = (Real.exp (-(a ^ 2 / (4 * σ))) : ℝ) := by
  have h1 := fourierIntegral_gaussian (b := (σ : ℂ)) (by simpa using hσ) (a : ℂ)
  have h2 : (π / σ : ℂ) ^ (1 / 2 : ℂ) = (√(π / σ) : ℝ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have h3 : √(σ / π) * √(π / σ) = 1 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_cancel₀ Real.pi_ne_zero, div_self hσ.ne',
      Real.sqrt_one]
  calc _ = (√(σ / π) : ℂ) * ∫ t : ℝ, Complex.exp (Complex.I * a * t) *
        Complex.exp (-(σ : ℂ) * (t : ℂ) ^ 2) := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        push_cast
        rw [show (t : ℂ) * a * Complex.I = Complex.I * a * t by ring]
        ring
    _ = ((√(σ / π) * √(π / σ) : ℝ) : ℂ) * Complex.exp (-(a : ℂ) ^ 2 / (4 * σ)) := by
        rw [h1, h2]
        push_cast
        ring
    _ = _ := by
        rw [h3, Complex.ofReal_one, one_mul, Complex.ofReal_exp]
        congr 1
        push_cast
        ring

/-- **The comparison of two ground states with gaps.** Let `ψ`, `ψ'` be ground states of `d + V` and
`d + V'` with gaps of at least `m ≥ 0`, and let the evolutions of `A` differ by at most `D(t)`. For
every `σ > 0`
`|⟨ψ', A ψ'⟩ - ⟨ψ, A ψ⟩| |⟨ψ, ψ'⟩| ≤ 2 ‖A‖ e^{-m²/(4σ)} + √(σ/π) ∫ e^{-σ t²} D(t) dt`. -/
theorem IsGappedGroundState.norm_sub_mul_norm_inner_le [Countable X]
    (h : IsGappedGroundState d V ψ E m) (h' : IsGappedGroundState d V' ψ' E' m)
    (hV : IsSelfAdjoint V) (hV' : IsSelfAdjoint V') (hm : 0 ≤ m) (A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))
    {σ : ℝ} (hσ : 0 < σ) {D : ℝ → ℝ}
    (hD : ∀ t, ‖heisenberg d hV t A - heisenberg d hV' t A‖ ≤ D t)
    (hDi : Integrable fun t ↦ Real.exp (-σ * t ^ 2) * D t) :
    ‖vectorFunctional ψ' A - vectorFunctional ψ A‖ * ‖inner ℂ ψ ψ'‖ ≤
      2 * (Real.exp (-(m ^ 2 / (4 * σ))) * ‖A‖) +
        √(σ / π) * ∫ t, Real.exp (-σ * t ^ 2) * D t := by
  set f : ℝ → ℂ := fun t ↦ ((√(σ / π) * Real.exp (-σ * t ^ 2) : ℝ) : ℂ) with hf
  have hfi : Integrable f := ((integrable_exp_neg_mul_sq hσ).const_mul _).ofReal
  have hf0 : ∀ a : ℝ, m ≤ a → ‖∫ t, f t * Complex.exp (((t * a : ℝ) : ℂ) * Complex.I)‖ ≤
      Real.exp (-(m ^ 2 / (4 * σ))) := fun a ha ↦ by
    rw [integral_gaussian_mul_exp hσ, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.2 (neg_le_neg (div_le_div_of_nonneg_right (pow_le_pow_left₀ hm ha 2)
      (by positivity)))
  have hf1 : ∫ t, f t = 1 := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun t ↦ ?_))
      ((integral_gaussian_mul_exp hσ 0).trans (by simp))
    simp [hf]
  -- the two mean values over the time
  set X₁ : ℝ → ℂ := fun t ↦ inner ℂ ψ (heisenberg d hV' t A ψ') -
    inner ℂ ψ' (A ψ') * inner ℂ ψ ψ' with hX₁
  set X₂ : ℝ → ℂ := fun t ↦ inner ℂ ψ' (heisenberg d hV t (star A) ψ) -
    inner ℂ ψ (star A ψ) * inner ℂ ψ' ψ with hX₂
  have h1 : ‖∫ t, f t * X₁ t‖ ≤ Real.exp (-(m ^ 2 / (4 * σ))) * ‖A‖ := by
    simpa [h.norm_eq_one] using h'.norm_integral_inner_heisenberg_sub_le hV' ψ A hfi hf0
  have h2 : ‖∫ t, f t * X₂ t‖ ≤ Real.exp (-(m ^ 2 / (4 * σ))) * ‖A‖ := by
    simpa [h'.norm_eq_one, norm_star] using
      h.norm_integral_inner_heisenberg_sub_le hV ψ' (star A) hfi hf0
  have h3 : ∀ t, conj (X₂ t) = inner ℂ ψ (heisenberg d hV t A ψ') -
      inner ℂ ψ (A ψ) * inner ℂ ψ ψ' := fun t ↦ by
    have h4 : ∀ (C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (φ χ : ℓ²(X, ℂ)),
        inner ℂ (star C φ) χ = inner ℂ φ (C χ) := fun C φ χ ↦
      ContinuousLinearMap.adjoint_inner_left C χ φ
    rw [hX₂]
    simp only
    rw [map_sub, map_mul, inner_conj_symm, inner_conj_symm, inner_conj_symm, map_star, h4, h4]
  set X₃ : ℝ → ℂ := fun t ↦ inner ℂ ψ ((heisenberg d hV' t A - heisenberg d hV t A) ψ') with hX₃
  have h4 : ∀ t, f t * ((vectorFunctional ψ' A - vectorFunctional ψ A) * inner ℂ ψ ψ') =
      conj (f t * X₂ t) - f t * X₁ t + f t * X₃ t := fun t ↦ by
    have h5 : conj (f t) = f t := Complex.conj_ofReal _
    rw [map_mul, h3, h5]
    simp only [hX₁, hX₃, sub_apply, inner_sub_right, vectorFunctional_apply]
    ring
  -- integrability
  have hint : ∀ (G : ℝ → ℂ) (C : ℝ), Continuous G → (∀ t, ‖G t‖ ≤ C) →
      Integrable fun t ↦ f t * G t := fun G C hG hC ↦
    hfi.mul_bdd hG.aestronglyMeasurable (ae_of_all _ hC)
  have hbd : ∀ (φ χ : ℓ²(X, ℂ)) (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)), ‖φ‖ = 1 → ‖χ‖ = 1 →
      ‖(inner ℂ φ (B χ) : ℂ)‖ ≤ ‖B‖ := fun φ χ B hφ hχ ↦
    (norm_inner_le_norm _ _).trans (by simpa [hφ, hχ] using B.le_opNorm χ)
  have hc : ∀ (φ χ : ℓ²(X, ℂ)) (B : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) {G : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
      (hG : IsSelfAdjoint G), Continuous fun t ↦ (inner ℂ φ (heisenberg d hG t B χ) : ℂ) :=
    fun φ χ B G hG ↦ continuous_const.inner (continuous_heisenberg_apply d hG B χ)
  have hi1 : Integrable fun t ↦ f t * X₁ t :=
    hint X₁ (‖A‖ + ‖A‖ * 1) ((hc _ _ _ hV').sub continuous_const) fun t ↦
      (norm_sub_le _ _).trans (add_le_add ((hbd _ _ _ h.norm_eq_one h'.norm_eq_one).trans
        (norm_heisenberg d hV' t A).le) (by
          rw [norm_mul]
          refine mul_le_mul (hbd _ _ _ h'.norm_eq_one h'.norm_eq_one) ?_ (norm_nonneg _)
            (norm_nonneg _)
          simpa [h.norm_eq_one, h'.norm_eq_one] using norm_inner_le_norm (𝕜 := ℂ) ψ ψ'))
  have hi2 : Integrable fun t ↦ f t * X₂ t :=
    hint X₂ (‖star A‖ + ‖star A‖ * 1) ((hc _ _ _ hV).sub continuous_const) fun t ↦
      (norm_sub_le _ _).trans (add_le_add ((hbd _ _ _ h'.norm_eq_one h.norm_eq_one).trans
        (norm_heisenberg d hV t _).le) (by
          rw [norm_mul]
          refine mul_le_mul (hbd _ _ _ h.norm_eq_one h.norm_eq_one) ?_ (norm_nonneg _)
            (norm_nonneg _)
          simpa [h.norm_eq_one, h'.norm_eq_one] using norm_inner_le_norm (𝕜 := ℂ) ψ' ψ))
  have hi2' : Integrable fun t ↦ conj (f t * X₂ t) :=
    (LinearIsometryEquiv.integrable_comp_iff Complex.conjLIE).2 hi2
  have h5 : ∀ t, ‖f t * X₃ t‖ ≤ √(σ / π) * (Real.exp (-σ * t ^ 2) * D t) := fun t ↦ by
    rw [norm_mul, hf, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _))
      (Real.sqrt_nonneg _)
    exact (hbd _ _ _ h.norm_eq_one h'.norm_eq_one).trans ((norm_sub_rev _ _).trans_le (hD t))
  have hi3 : Integrable fun t ↦ f t * X₃ t := by
    refine (hDi.const_mul (√(σ / π))).mono' (hfi.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable ?_)) (ae_of_all _ h5)
    simp only [hX₃, sub_apply, inner_sub_right]
    exact (hc _ _ _ hV').sub (hc _ _ _ hV)
  have h6 := norm_integral_le_of_norm_le (hDi.const_mul (√(σ / π))) (ae_of_all _ h5)
  rw [integral_const_mul] at h6
  -- the sum
  have h7 : (vectorFunctional ψ' A - vectorFunctional ψ A) * inner ℂ ψ ψ' =
      conj (∫ t, f t * X₂ t) - (∫ t, f t * X₁ t) + ∫ t, f t * X₃ t := by
    have hi12 : Integrable fun t ↦ conj (f t * X₂ t) - f t * X₁ t := hi2'.sub hi1
    rw [← integral_conj, ← integral_sub hi2' hi1, ← integral_add hi12 hi3]
    simp only [← h4]
    rw [integral_mul_const, hf1, one_mul]
  rw [← norm_mul, h7]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) h6)
  rw [RCLike.norm_conj]
  linarith

/-- **Two ground states whose Hamiltonians give nearly the same evolution of `A`.** Let the ground
states `ψ`, `ψ'` of `d + V` and `d + V'` have gaps of at least `m > 0`, let `4 ‖V' - V‖ ≤ m`, and
let the evolutions of `A` differ by at most `‖A‖ (a |t|)^{r + 1} / (r + 1)!`. Then
`|⟨ψ', A ψ'⟩ - ⟨ψ, A ψ⟩| ≤ 8 ‖A‖ e^{-r m²/(m² + 2 v²)}` with `v = e a`. -/
theorem IsGappedGroundState.norm_vectorFunctional_sub_le_of_evolution [Countable X]
    (h : IsGappedGroundState d V ψ E m) (h' : IsGappedGroundState d V' ψ' E' m)
    (hV : IsSelfAdjoint V) (hV' : IsSelfAdjoint V') (hm : 0 < m) (hVm : 4 * ‖V' - V‖ ≤ m)
    {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {a : ℝ} (ha : 0 ≤ a) {r : ℕ}
    (hev : ∀ t, ‖heisenberg d hV t A - heisenberg d hV' t A‖ ≤
      ‖A‖ * ((a * |t|) ^ (r + 1) / (r + 1).factorial)) :
    ‖vectorFunctional ψ' A - vectorFunctional ψ A‖ ≤
      8 * ‖A‖ * Real.exp (-(r * (m ^ 2 / (m ^ 2 + 2 * (Real.exp 1 * a) ^ 2)))) := by
  -- the overlap of the two ground states
  have hov := h.half_le_norm_inner h' hV' hm hVm
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · have h1 : ∀ {φ : ℓ²(X, ℂ)}, ‖φ‖ = 1 → ‖vectorFunctional φ A‖ ≤ ‖A‖ := fun {φ} hφ ↦
      ((vectorFunctional φ).le_opNorm A).trans (mul_le_of_le_one_left (norm_nonneg _)
        ((norm_vectorFunctional_le φ).trans_eq (by rw [hφ, one_pow])))
    rw [Nat.cast_zero, zero_mul, neg_zero, Real.exp_zero, mul_one]
    linarith [norm_sub_le (vectorFunctional ψ' A) (vectorFunctional ψ A), h1 h.norm_eq_one,
      h1 h'.norm_eq_one, norm_nonneg A]
  set v := Real.exp 1 * a with hv
  have hv0 : 0 ≤ v := by positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hD : 0 < m ^ 2 + 2 * v ^ 2 := by positivity
  set σ := (m ^ 2 + 2 * v ^ 2) / (4 * r) with hσ
  have hσ0 : 0 < σ := by positivity
  set W := ‖A‖ * (Real.exp (-r) * Real.exp (v ^ 2 / (2 * σ))) with hW
  have h1 : ∀ t : ℝ, ‖heisenberg d hV t A - heisenberg d hV' t A‖ ≤
      W * Real.exp (σ / 2 * t ^ 2) := fun t ↦ by
    refine (hev t).trans ?_
    have h2 : (a * |t|) ^ (r + 1) / (r + 1).factorial ≤
        Real.exp (-r) * Real.exp (v * |t|) := by
      have h3 := Real.pow_div_factorial_le_exp (v * |t|) (by positivity) (r + 1)
      have h4 : v * |t| = Real.exp 1 * (a * |t|) := by rw [hv]; ring
      rw [h4, mul_pow, ← Real.exp_natCast_mul, mul_one, mul_div_assoc, ← h4,
        ← le_div_iff₀' (Real.exp_pos _), div_eq_mul_inv (Real.exp _), ← Real.exp_neg,
        mul_comm (Real.exp _)] at h3
      refine h3.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (Real.exp_nonneg _))
      push_cast
      linarith
    have h3 : v * |t| ≤ v ^ 2 / (2 * σ) + σ / 2 * t ^ 2 := by
      have h4 : v ^ 2 / (2 * σ) + σ / 2 * t ^ 2 - v * |t| = (v - σ * |t|) ^ 2 / (2 * σ) := by
        rw [← sq_abs t]
        field_simp
        ring
      have h5 : 0 ≤ (v - σ * |t|) ^ 2 / (2 * σ) := by positivity
      linarith
    rw [hW, mul_assoc ‖A‖, mul_assoc (Real.exp (-r)), ← Real.exp_add (v ^ 2 / (2 * σ))]
    exact mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h3)
      (Real.exp_nonneg _))) (norm_nonneg _)
  have h2 : ∀ t : ℝ, Real.exp (-σ * t ^ 2) * (W * Real.exp (σ / 2 * t ^ 2)) =
      W * Real.exp (-(σ / 2) * t ^ 2) := fun t ↦ by
    rw [mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have h3 := h.norm_sub_mul_norm_inner_le h' hV hV' hm.le A hσ0 h1
    (by simp only [h2]; exact (integrable_exp_neg_mul_sq (half_pos hσ0)).const_mul W)
  simp only [h2] at h3
  rw [integral_const_mul, integral_gaussian] at h3
  -- the exponents
  have h4 : m ^ 2 / (4 * σ) = r * (m ^ 2 / (m ^ 2 + 2 * v ^ 2)) := by
    rw [hσ]
    field_simp
  have h5 : Real.exp (-r) * Real.exp (v ^ 2 / (2 * σ)) =
      Real.exp (-(r * (m ^ 2 / (m ^ 2 + 2 * v ^ 2)))) := by
    rw [← Real.exp_add, hσ]
    congr 1
    field_simp
    ring
  -- the constant
  have h6 : √(σ / π) * √(π / (σ / 2)) ≤ 2 := by
    rw [← Real.sqrt_mul (by positivity), Real.sqrt_le_left two_pos.le,
      show σ / π * (π / (σ / 2)) = 2 by field_simp]
    norm_num
  rw [h4, hW, h5] at h3
  set R := Real.exp (-(r * (m ^ 2 / (m ^ 2 + 2 * v ^ 2)))) with hR
  have h7 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ ‖A‖ * R)
  have h8 := mul_le_mul_of_nonneg_left hov
    (norm_nonneg (vectorFunctional ψ' A - vectorFunctional ψ A))
  linarith

end FluxTail

/-! ### Distant terms -/

section Net

open FluxTail

variable {X V K : Type*} {𝔄 : LocalNet ℂ V (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ))} {S : K → Finset V}
  {Φ : 𝔄.Interaction S} {d : X → ℝ} {n q : ℕ} {J m : ℝ} {A : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
  {Y : Finset V} [DecidableEq K] [IsLocallyFinite S]

/-- One more term, that is not reached from `Y` in fewer than `r` steps, changes the evolution of an
operator localized in `Y` by at most `‖A‖ (2 q n J |t|)^{r+1} / (r+1)!`. -/
theorem norm_localDynamics_sub_insert_le (hΦ : Φ.IsUniform n q J) (hn : 0 < n) (hq : 0 < q)
    (hd : IsOnSite 𝔄 d) (hA : A ∈ 𝔄.region Y) {F : Finset K} {j : K} (hj : j ∉ F) {r : ℕ}
    (hr : j ∉ ball S Y r) (t : ℝ) :
    ‖localDynamics d hΦ.isSelfAdjoint_term F t A -
        localDynamics d hΦ.isSelfAdjoint_term (insert j F) t A‖ ≤
      ‖A‖ * ((2 * (q * n * J) * |t|) ^ (r + 1) / (r + 1).factorial) := by
  have hJ := hΦ.bound_nonneg
  have hJ' : J ≤ q * n * J := by
    refine le_mul_of_one_le_left hJ ?_
    exact_mod_cast Nat.mul_pos hq hn
  have h1 : r ≤ depth S Y r j := by
    by_contra h2
    exact hr (mem_ball.2 ⟨_, not_le.1 h2, mem_reach_depth (not_le.1 h2)⟩)
  have h2 := norm_heisenberg_sub_le (d := d)
    (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ.isSelfAdjoint_term F)
    (LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ.isSelfAdjoint_term (insert j F)) A
    (c := 2 * (q * n * J) * ‖A‖ * ((2 * (q * n * J)) ^ r / r.factorial)) (n := r) (fun s ↦ by
      have h3 : Φ.hamiltonianOn F - Φ.hamiltonianOn (insert j F) = -Φ.term j := by
        rw [LocalNet.Interaction.hamiltonianOn, LocalNet.Interaction.hamiltonianOn,
          sum_insert hj]
        abel
      rw [h3, show ∀ C D : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ), ⁅-C, D⁆ = -⁅C, D⁆ from fun C D ↦ by
        rw [Ring.lie_def, Ring.lie_def, neg_mul, mul_neg, neg_sub_neg, neg_sub], norm_neg]
      refine (norm_lie_localDynamics_term_le hΦ.isSelfAdjoint_term hd hΦ.sum_near_le hA F (R := r)
        r j h1 _ (Φ.mem j) s).trans ?_
      calc _ ≤ 2 * (q * n * J) * ‖A‖ * ((2 * (q * n * J) * |s|) ^ r / r.factorial) := by
            have h4 := (hΦ.norm_term_le j).trans hJ'
            gcongr
        _ = _ := by
            rw [mul_pow]
            ring) t
  refine h2.trans (le_of_eq ?_)
  rw [Nat.factorial_succ]
  have h3 : ((r : ℝ) + 1) ≠ 0 := by positivity
  have h4 : (r.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

/-- **A distant term changes the ground state little.** Let `ψ` and `ψ'` be ground states of
`H_F = d + Σ_{k ∈ F} h_k` and of `H_F + h_j` with gaps of at least `m > 0`. Let the terms have norm
at most `J ≤ m/4`, at most `q` sites in every support and every site in at most `n` supports, and
let `h_j` not be reached from the region `Y` in fewer than `r` steps through overlapping supports.
Then for every operator `A` localized in `Y`, with `v = 2 e q n J`,
`|⟨ψ', A ψ'⟩ - ⟨ψ, A ψ⟩| ≤ 8 ‖A‖ e^{-r m²/(m² + 2 v²)}`, uniformly in `F` and in the on-site term
`d`. -/
theorem norm_vectorFunctional_insert_sub_le [Countable X] {F : Finset K} {j : K} (hj : j ∉ F)
    {ψ ψ' : ℓ²(X, ℂ)} {E E' : ℝ} (h : IsGappedGroundState d (Φ.hamiltonianOn F) ψ E m)
    (h' : IsGappedGroundState d (Φ.hamiltonianOn (insert j F)) ψ' E' m) (hm : 0 < m)
    (hΦ : Φ.IsUniform n q J) (hJm : 4 * J ≤ m) (hn : 0 < n) (hq : 0 < q) (hd : IsOnSite 𝔄 d)
    (hA : A ∈ 𝔄.region Y) {r : ℕ} (hr : j ∉ ball S Y r) :
    ‖vectorFunctional ψ' A - vectorFunctional ψ A‖ ≤
      8 * ‖A‖ * Real.exp (-(r * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2)))) := by
  have hJ := hΦ.bound_nonneg
  have hV := LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ.isSelfAdjoint_term F
  have hV' := LocalNet.Interaction.isSelfAdjoint_hamiltonianOn hΦ.isSelfAdjoint_term (insert j F)
  refine (h.norm_vectorFunctional_sub_le_of_evolution h' hV hV' hm (by
    have h1 : Φ.hamiltonianOn (insert j F) - Φ.hamiltonianOn F = Φ.term j := by
      rw [LocalNet.Interaction.hamiltonianOn, LocalNet.Interaction.hamiltonianOn, sum_insert hj,
        add_sub_cancel_right]
    rw [h1]
    linarith [hΦ.norm_term_le j]) (a := 2 * (q * n * J)) (by positivity)
    fun t ↦ norm_localDynamics_sub_insert_le hΦ hn hq hd hA hj hr t).trans_eq ?_
  rw [show Real.exp 1 * (2 * (q * n * J)) = 2 * Real.exp 1 * q * (n * J) by ring]

/-- **Distant terms change the ground state little.** Let every `H_F = d + Σ_{k ∈ F} h_k` have a
normalized ground state `ψ_F` with a gap of at least `m > 0`, let the terms have norm at most
`J ≤ m/4`, at most `q` sites in every support and every site in at most `n` supports, and let `h_j`
not be reached from `Y` in fewer than `r(j)` steps. For `F ⊆ G` and every operator `A` localized in
`Y`, `|⟨A⟩_G - ⟨A⟩_F| ≤ 8 ‖A‖ Σ_{j ∈ G \ F} e^{-μ r(j)}`, `μ = m²/(m² + 2 v²)`, `v = 2 e q n J`. -/
theorem norm_vectorFunctional_sub_le_of_subset [Countable X] {ψ : Finset K → ℓ²(X, ℂ)}
    (hψ : ∀ F, ∃ E, IsGappedGroundState d (Φ.hamiltonianOn F) (ψ F) E m) (hm : 0 < m)
    (hΦ : Φ.IsUniform n q J) (hJm : 4 * J ≤ m) (hn : 0 < n) (hq : 0 < q) (hd : IsOnSite 𝔄 d)
    (hA : A ∈ 𝔄.region Y) {r : K → ℕ} (hr : ∀ j, j ∉ ball S Y (r j)) {F G : Finset K}
    (hFG : F ⊆ G) :
    ‖vectorFunctional (ψ G) A - vectorFunctional (ψ F) A‖ ≤ 8 * ‖A‖ * ∑ j ∈ G \ F,
      Real.exp (-(r j * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2)))) := by
  have key : ∀ D : Finset K, Disjoint F D →
      ‖vectorFunctional (ψ (F ∪ D)) A - vectorFunctional (ψ F) A‖ ≤ 8 * ‖A‖ * ∑ j ∈ D,
        Real.exp (-(r j * (m ^ 2 / (m ^ 2 + 2 * (2 * Real.exp 1 * q * (n * J)) ^ 2)))) := by
    intro D
    induction D using Finset.induction_on with
    | empty => simp
    | insert j D hj ih =>
      intro hFD
      rw [disjoint_insert_right] at hFD
      obtain ⟨E, h1⟩ := hψ (F ∪ D)
      obtain ⟨E', h2⟩ := hψ (F ∪ insert j D)
      rw [union_insert] at h2 ⊢
      have h3 := norm_vectorFunctional_insert_sub_le (by simp [hFD.1, hj]) h1 h2 hm hΦ hJm hn hq hd
        hA (hr j)
      rw [sum_insert hj, mul_add]
      refine (norm_sub_le_norm_sub_add_norm_sub _ (vectorFunctional (ψ (F ∪ D)) A) _).trans
        (add_le_add h3 (ih hFD.2))
  have h1 := key (G \ F) disjoint_sdiff
  rwa [union_sdiff_of_subset hFG] at h1

end Net

end LGT
