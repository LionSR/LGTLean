/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TracePositivity
import LGTLean.Reduction.PositiveResolvent

/-!
# Comparison of twisted partition functions

Let `H = u + T` and `H' = u + T'` be two Hamiltonians on the square-summable functions on a set `Z`,
with `u ≥ 0` and bounded `T` and `T'`, and let the Hilbert space be identified with the `L²` space
of a finite measure. Let both have the property `LGT.HasModulus` for the cone of the functions that
are not negative: a function has a modulus of no larger energy. Let `Γ` be a bounded operator that
preserves the functions that are not negative, and let `T' - T + c` preserve them too. Then

`e^{-βc} Tr (e^{-βH'} Γ) ≤ Tr (e^{-βH} Γ)`

(`LGT.IsThermalFamily.exp_mul_tsum_inner_le`); in particular the difference of the two sides is a
real number. Also `Tr (e^{-βH} Γ) ≥ 0` (`LGT.IsThermalFamily.tsum_inner_nonneg`).

*Proof.* `e^{-βH} - e^{-βc} e^{-βH'}` preserves the functions that are not negative
(`LGT.HasModulus.exp_sub_mem`), and so does its product with `Γ`. A trace class operator with this
property has a trace that is not negative (`LGT.tsum_inner_nonneg_of_indicator`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory
open scoped InnerProductSpace lp ComplexOrder

noncomputable section

namespace LGT

variable {Z η η' : Type*} {u : Z → ℝ} {T T' : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} {β z z' : ℝ}
  {ψ : η → ℓ²(Z, ℂ)} {ψ' : η' → ℓ²(Z, ℂ)} {lam p : η → ℝ} {lam' p' : η' → ℝ}

namespace IsThermalFamily

/-- A constant in the bounded part of the energy. -/
theorem add_smul_one (h : IsThermalFamily u T β ψ lam p z) (c : ℝ) :
    IsThermalFamily u (T + (c : ℂ) • 1) β ψ (fun k ↦ lam k + c) p (z * Real.exp (-(β * c))) where
  orthonormal := h.orthonormal
  eigen k x := by
    change (u x : ℂ) * ψ k x + (T (ψ k) x + (c : ℂ) * ψ k x) = _
    push_cast
    linear_combination h.eigen k x
  pos := mul_pos h.pos (Real.exp_pos _)
  weight_eq k := by
    rw [h.weight_eq, show -(β * (lam k + c)) = -(β * lam k) + -(β * c) by ring, Real.exp_add,
      mul_div_mul_right _ _ (Real.exp_pos _).ne']
  hasSum := h.hasSum

/-- The Boltzmann factors are summable. -/
theorem summable_exp (h : IsThermalFamily u T β ψ lam p z) :
    Summable fun k ↦ Real.exp (-(β * lam k)) :=
  (h.hasSum.summable.mul_right z).congr fun k ↦ by
    rw [h.weight_eq, div_mul_cancel₀ _ h.pos.ne']

/-- A complete orthonormal family of eigenvectors is a Hilbert basis. -/
theorem exists_hilbertBasis (h : IsThermalFamily u T β ψ lam p z)
    (hψ : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)) :
    ∃ v : HilbertBasis η ℂ ℓ²(Z, ℂ), ⇑v = ψ := by
  refine ⟨HilbertBasis.mk h.orthonormal fun x _ ↦ ?_, HilbertBasis.coe_mk _ _⟩
  exact mem_closure_of_tendsto (h.orthonormal.hasSum_smul_of_hasSum_sq (hψ x))
    (.of_forall fun F ↦ Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- The twisted partition function converges. -/
theorem summable_exp_mul_inner (h : IsThermalFamily u T β ψ lam p z)
    (Γ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) :
    Summable fun k ↦ (Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, Γ (ψ k)⟫_ℂ := by
  refine Summable.of_norm_bounded (h.summable_exp.mul_right ‖Γ‖) fun k ↦ ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (Real.exp_pos _).le
  have h1 := Γ.le_opNorm (ψ k)
  rw [h.orthonormal.1, mul_one] at h1
  rwa [h.orthonormal.1, one_mul]

end IsThermalFamily

/-- The matrix elements of the semigroup in the eigenvectors. -/
theorem hasSum_inner_expOp (v : HilbertBasis η ℂ ℓ²(Z, ℂ)) (hlam : ∀ k, 0 ≤ lam k) {t : ℝ}
    (ht : 0 ≤ t) (e f : ℓ²(Z, ℂ)) :
    HasSum (fun k ↦ (Real.exp (-(t * lam k)) : ℂ) * (⟪e, v k⟫_ℂ * ⟪v k, f⟫_ℂ))
      ⟪e, expOp v hlam ht f⟫_ℂ := by
  have h1 := lp.hasSum_inner (𝕜 := ℂ) (v.repr e) (v.repr (expOp v hlam ht f))
  rw [v.repr.inner_map_map] at h1
  refine h1.congr_fun fun k ↦ ?_
  rw [expOp, repr_specOp, RCLike.inner_apply, v.repr_apply_apply, v.repr_apply_apply,
    inner_conj_symm]
  ring

variable {X : Type*} [MeasurableSpace X] {ρ : Measure X} [IsFiniteMeasure ρ]
  {J : ℓ²(Z, ℂ) ≃ₗᵢ[ℂ] Lp ℂ 2 ρ}

/-- **A twisted partition function is not negative**, `0 ≤ Tr (e^{-βH} Γ)`, `H = u + T`, if `Γ`
preserves the functions that are not negative; in particular it is real. -/
theorem IsThermalFamily.tsum_inner_nonneg (hK : HasModulus (posCone J) u T)
    (h : IsThermalFamily u T β ψ lam p z)
    (hψ : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hu : ∀ x, 0 ≤ u x) (hT : IsSelfAdjoint T) (hβ : 0 < β)
    {Γ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} (hΓ : ∀ x ∈ posCone J, Γ x ∈ posCone J) :
    0 ≤ ∑' k, (Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, Γ (ψ k)⟫_ℂ := by
  obtain ⟨v, hv⟩ := h.exists_hilbertBasis hψ
  have hlam : ∀ k, 0 ≤ lam k + ‖T‖ := fun k ↦ by linarith [h.neg_le_eigenvalue hu k]
  have h0 := h.add_smul_one ‖T‖
  have hsa : IsSelfAdjoint (T + (‖T‖ : ℂ) • (1 : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ))) :=
    hT.add (.smul (Complex.conj_ofReal _) (.one _))
  have key := tsum_inner_nonneg_of_indicator (ρ := ρ) (w := fun k ↦ Real.exp (-(β * (lam k + ‖T‖))))
    (ψ := fun k ↦ J (ψ k)) (χ := fun k ↦ J (ContinuousLinearMap.adjoint Γ (ψ k)))
    (C := ‖ContinuousLinearMap.adjoint Γ‖) (h0.summable_exp.congr fun k ↦ by simp)
    (fun k ↦ by rw [J.norm_map, h.orthonormal.1]) (fun k ↦ by
      rw [J.norm_map]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [h.orthonormal.1, mul_one]))
    fun {S} hS ↦ by
      set e := J.symm (indicatorL2 ρ hS) with he
      have hJe : J e = indicatorL2 ρ hS := J.apply_symm_apply _
      have h1 : ∀ k, ⟪indicatorL2 ρ hS, J (ψ k)⟫_ℂ *
          ⟪J (ContinuousLinearMap.adjoint Γ (ψ k)), indicatorL2 ρ hS⟫_ℂ =
            ⟪e, ψ k⟫_ℂ * ⟪ψ k, Γ e⟫_ℂ := fun k ↦ by
        rw [← hJe, J.inner_map_map, J.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
      simp only [h1]
      have h2 := hasSum_inner_expOp v hlam hβ.le e (Γ e)
      rw [hv] at h2
      rw [h2.tsum_eq, ← J.inner_map_map, hJe]
      exact (hK.add_const (norm_nonneg T)).exp_mem isClosed_posCone h0 hu hsa hv hlam hβ
        (hΓ _ (symm_indicatorL2_mem_posCone hS)) S hS
  have h1 : ∀ k, (Real.exp (-(β * (lam k + ‖T‖))) : ℂ) *
      ⟪J (ContinuousLinearMap.adjoint Γ (ψ k)), J (ψ k)⟫_ℂ =
      (Real.exp (-(β * ‖T‖)) : ℂ) * ((Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, Γ (ψ k)⟫_ℂ) := fun k ↦ by
    rw [J.inner_map_map, ContinuousLinearMap.adjoint_inner_left,
      show -(β * (lam k + ‖T‖)) = -(β * ‖T‖) + -(β * lam k) by ring, Real.exp_add]
    push_cast
    ring
  rw [tsum_congr h1, tsum_mul_left] at key
  have h4 : (0 : ℂ) < (Real.exp (-(β * ‖T‖)) : ℂ) := by exact_mod_cast Real.exp_pos _
  have h5 := mul_nonneg (inv_nonneg.2 h4.le) key
  rwa [inv_mul_cancel_left₀ h4.ne'] at h5

/-- **Comparison of two twisted partition functions.** Let `T' - T + c` and `Γ` preserve the
functions that are not negative. Then `e^{-βc} Tr (e^{-βH'} Γ) ≤ Tr (e^{-βH} Γ)`, `H = u + T`,
`H' = u + T'`; in particular the difference is real. -/
theorem IsThermalFamily.exp_mul_tsum_inner_le (hK : HasModulus (posCone J) u T)
    (hK' : HasModulus (posCone J) u T') {c : ℝ}
    (hsub : ∀ x ∈ posCone J, (T' - T) x + (c : ℂ) • x ∈ posCone J)
    (h : IsThermalFamily u T β ψ lam p z) (h' : IsThermalFamily u T' β ψ' lam' p' z')
    (hψ : ∀ x, HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hψ' : ∀ x, HasSum (fun k ↦ ‖⟪ψ' k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2))
    (hu : ∀ x, 0 ≤ u x) (hT : IsSelfAdjoint T) (hT' : IsSelfAdjoint T') (hβ : 0 < β)
    {Γ : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} (hΓ : ∀ x ∈ posCone J, Γ x ∈ posCone J) :
    (Real.exp (-(β * c)) : ℂ) * ∑' k, (Real.exp (-(β * lam' k)) : ℂ) * ⟪ψ' k, Γ (ψ' k)⟫_ℂ ≤
      ∑' k, (Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, Γ (ψ k)⟫_ℂ := by
  obtain ⟨v, hv⟩ := h.exists_hilbertBasis hψ
  obtain ⟨v', hv'⟩ := h'.exists_hilbertBasis hψ'
  -- a constant that makes the energies positive
  set L := |c| + ‖T‖ + ‖T'‖ with hL
  have hL0 : 0 ≤ L := by positivity
  have hcL : 0 ≤ c + L := by linarith [neg_abs_le c, norm_nonneg T, norm_nonneg T']
  have hlam : ∀ k, 0 ≤ lam k + L := fun k ↦ by
    linarith [h.neg_le_eigenvalue hu k, abs_nonneg c, norm_nonneg T']
  have hlam' : ∀ k, 0 ≤ lam' k + (c + L) := fun k ↦ by
    linarith [h'.neg_le_eigenvalue hu k, neg_abs_le c, norm_nonneg T]
  have hsa : ∀ {S : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)} (r : ℝ), IsSelfAdjoint S →
      IsSelfAdjoint (S + (r : ℂ) • (1 : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ))) := fun r hS ↦
    hS.add (.smul (Complex.conj_ofReal r) (.one _))
  have hcone : ∀ f ∈ posCone J, expOp v hlam hβ.le f - expOp v' hlam' hβ.le f ∈ posCone J :=
    fun f hf ↦ (hK.add_const hL0).exp_sub_mem (hK'.add_const hcL) isClosed_posCone
      (fun x hx y hy ↦ add_mem_posCone hx hy) (fun r hr x hx ↦ smul_mem_posCone hr hx)
      (fun x hx ↦ by
        have h1 : (T' + ((c + L : ℝ) : ℂ) • (1 : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)) -
            (T + (L : ℂ) • (1 : ℓ²(Z, ℂ) →L[ℂ] ℓ²(Z, ℂ)))) x = (T' - T) x + (c : ℂ) • x := by
          change (T' x + ((c + L : ℝ) : ℂ) • x) - (T x + (L : ℂ) • x) = (T' x - T x) + (c : ℂ) • x
          push_cast
          module
        rw [h1]
        exact hsub x hx) (h.add_smul_one L) (h'.add_smul_one (c + L)) hu (hsa _ hT) (hsa _ hT')
        hv hv' hlam hlam' hβ hf
  -- the trace of the difference
  set w : η ⊕ η' → ℝ := Sum.elim (fun k ↦ Real.exp (-(β * (lam k + L))))
    fun k ↦ -Real.exp (-(β * (lam' k + (c + L)))) with hw
  set φ : η ⊕ η' → ℓ²(Z, ℂ) := Sum.elim ψ ψ' with hφ
  have hφ1 : ∀ k, ‖φ k‖ = 1 := by
    rintro (k | k)
    exacts [h.orthonormal.1 k, h'.orthonormal.1 k]
  have hs : ∀ {F : η ⊕ η' → ℂ} {a b : ℂ},
      HasSum (fun k ↦ (Real.exp (-(β * (lam k + L))) : ℂ) * F (.inl k)) a →
      HasSum (fun k ↦ (Real.exp (-(β * (lam' k + (c + L)))) : ℂ) * F (.inr k)) b →
      HasSum (fun k ↦ (w k : ℂ) * F k) (a - b) := fun {F a b} ha hb ↦ by
    rw [sub_eq_add_neg]
    refine HasSum.sum ?_ ?_
    · exact ha
    · refine hb.neg.congr_fun fun k ↦ ?_
      simp [hw]
  have key := tsum_inner_nonneg_of_indicator (ρ := ρ) (w := w) (ψ := fun k ↦ J (φ k))
    (χ := fun k ↦ J (ContinuousLinearMap.adjoint Γ (φ k)))
    (C := ‖ContinuousLinearMap.adjoint Γ‖) ?_ (fun k ↦ by rw [J.norm_map, hφ1])
    (fun k ↦ by
      rw [J.norm_map]
      exact (ContinuousLinearMap.le_opNorm _ _).trans_eq (by rw [hφ1, mul_one])) ?_
  · have h1 : ∀ k, ⟪J (ContinuousLinearMap.adjoint Γ (φ k)), J (φ k)⟫_ℂ = ⟪φ k, Γ (φ k)⟫_ℂ :=
      fun k ↦ by rw [J.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
    simp only [h1] at key
    rw [(hs (F := fun k ↦ ⟪φ k, Γ (φ k)⟫_ℂ)
      ((h.add_smul_one L).summable_exp_mul_inner Γ).hasSum
      ((h'.add_smul_one (c + L)).summable_exp_mul_inner Γ).hasSum).tsum_eq] at key
    have h2 : ∀ k, (Real.exp (-(β * (lam k + L))) : ℂ) * ⟪ψ k, Γ (ψ k)⟫_ℂ =
        (Real.exp (-(β * L)) : ℂ) * ((Real.exp (-(β * lam k)) : ℂ) * ⟪ψ k, Γ (ψ k)⟫_ℂ) := fun k ↦ by
      rw [show -(β * (lam k + L)) = -(β * L) + -(β * lam k) by ring, Real.exp_add]
      push_cast
      ring
    have h3 : ∀ k, (Real.exp (-(β * (lam' k + (c + L)))) : ℂ) * ⟪ψ' k, Γ (ψ' k)⟫_ℂ =
        (Real.exp (-(β * L)) : ℂ) * ((Real.exp (-(β * c)) : ℂ) *
          ((Real.exp (-(β * lam' k)) : ℂ) * ⟪ψ' k, Γ (ψ' k)⟫_ℂ)) := fun k ↦ by
      rw [show -(β * (lam' k + (c + L))) = -(β * L) + (-(β * c) + -(β * lam' k)) by ring,
        Real.exp_add, Real.exp_add]
      push_cast
      ring
    rw [tsum_congr h2, tsum_congr h3, tsum_mul_left, tsum_mul_left, tsum_mul_left,
      ← mul_sub] at key
    have h4 : (0 : ℂ) < (Real.exp (-(β * L)) : ℂ) := by exact_mod_cast Real.exp_pos _
    have h5 := mul_nonneg (inv_nonneg.2 h4.le) key
    rw [inv_mul_cancel_left₀ h4.ne'] at h5
    exact sub_nonneg.1 h5
  · refine (HasSum.sum (f := fun k ↦ |w k|)
      ((h.add_smul_one L).summable_exp.hasSum.congr_fun fun k ↦ ?_)
      ((h'.add_smul_one (c + L)).summable_exp.hasSum.congr_fun fun k ↦ ?_)).summable <;>
      simp [hw]
  · intro S hS
    set e := J.symm (indicatorL2 ρ hS) with he
    have hJe : J e = indicatorL2 ρ hS := J.apply_symm_apply _
    have h1 : ∀ k, ⟪indicatorL2 ρ hS, J (φ k)⟫_ℂ *
        ⟪J (ContinuousLinearMap.adjoint Γ (φ k)), indicatorL2 ρ hS⟫_ℂ =
          ⟪e, φ k⟫_ℂ * ⟪φ k, Γ e⟫_ℂ := fun k ↦ by
      rw [← hJe, J.inner_map_map, J.inner_map_map, ContinuousLinearMap.adjoint_inner_left]
    simp only [h1]
    have h2 := hasSum_inner_expOp v hlam hβ.le e (Γ e)
    have h3 := hasSum_inner_expOp v' hlam' hβ.le e (Γ e)
    rw [hv] at h2
    rw [hv'] at h3
    rw [(hs (F := fun k ↦ ⟪e, φ k⟫_ℂ * ⟪φ k, Γ e⟫_ℂ) h2 h3).tsum_eq, ← inner_sub_right,
      ← J.inner_map_map, hJe]
    exact hcone _ (hΓ _ (symm_indicatorL2_mem_posCone hS)) S hS

end LGT

end
