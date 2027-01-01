/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.ChargeCommutators
import LGTLean.Net.ProductFormula.DiagonalTerms

/-!
# The commutator with a function of the configurations

Let `ω` be a real function of the configurations and let `X` be a bounded operator on `ℓ²(κ, ℂ)`. If
`ω` changes by at most `d` between configurations connected by a matrix element of `X`, then

`‖[ω, X]‖ ≤ d ‖X‖`

(`ProductFormula.norm_lie_diagonal_le`), and `n` such commutators have norm at most `d^n ‖X‖`
(`ProductFormula.norm_adWord_diagonal_le`, for several functions at once). The values of `ω` are
arbitrary. For `ω = q²` with a charge `q ∈ ℤ` that `X` changes by at most one, on charges at most
`Λ` in absolute value, one has `d = 2Λ - 1`, although `‖ω‖ = Λ²`. The constant `1` is optimal, and
`X` may contain a part that preserves `ω`.

*Proof.* As for `ManyBody.IsStep.isL2Bounded_lie`: on `[-d, d]` the function `x` is a combination of
cosines with nonnegative coefficients of sum `d` (`ManyBody.exists_hasSum_cos`), and the operator
with the matrix elements `cos(φ - τ (ω_j - ω_k)) X_{jk}` is the mean of two unitary conjugates of
`X`, up to phases.

These statements mention no gauge theory and belong in QICLean.

*Source.* arXiv:2110.06942 (Tong, Albert, McClean, Preskill and Su), `main_quantum.tex`, uses for
the energy `H` of bosons that `[H, ·]` is smaller than `H`, in the section
`sec:bounding_the_nested_commutators`; the estimate for functions of the configurations is not in
the source.
-/

open ManyBody LGT
open scoped lp

noncomputable section

namespace ProductFormula

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M)

/-- The operator `D` multiplies the coefficients by the real function `ω`. -/
def IsMultiplication (D : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (ω : κ → ℝ) : Prop :=
  ∀ x j, D x j = (ω j : ℂ) * x j

/-- Two bounded operators with the same matrix elements are equal. -/
theorem ext_matrixElement {X Y : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (h : ∀ j k, X (toL2 b (b k)) j = Y (toL2 b (b k)) j) : X = Y := by
  refine ContinuousLinearMap.ext fun x ↦ congrFun ((denseRange_toL2 b).equalizer X.continuous
    Y.continuous (funext fun y ↦ ?_)) x
  have h1 : (X : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) ∘ₗ toL2 b = (Y : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) ∘ₗ toL2 b :=
    b.ext fun k ↦ lp.ext (funext fun j ↦ h j k)
  exact LinearMap.congr_fun h1 y

variable {b}

theorem IsMultiplication.apply_basis {D : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {ω : κ → ℝ}
    (h : IsMultiplication D ω) (k : κ) : D (toL2 b (b k)) = (ω k : ℂ) • toL2 b (b k) := by
  classical
  refine lp.ext (funext fun j ↦ ?_)
  rw [h, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, toL2_apply, b.repr_self, Finsupp.single_apply]
  split_ifs with hj
  · rw [hj]
  · rw [mul_zero, mul_zero]

/-- The matrix elements of the commutator with a multiplication operator. -/
theorem IsMultiplication.lie_apply {D : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {ω : κ → ℝ}
    (h : IsMultiplication D ω) (X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (j k : κ) :
    (⁅D, X⁆ (toL2 b (b k))) j = ((ω j - ω k : ℝ) : ℂ) * (X (toL2 b (b k))) j := by
  rw [Ring.lie_def]
  change (D (X (toL2 b (b k))) - X (D (toL2 b (b k)))) j = _
  rw [h.apply_basis, map_smul, lp.coeFn_sub, Pi.sub_apply, h, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  push_cast
  ring

/-- The bounded extension of a diagonal operator is a multiplication operator. -/
theorem isMultiplication_extendL2 {D : Module.End ℂ M} {ω : κ → ℝ} {C : ℝ}
    (hD : ∀ k, D (b k) = (ω k : ℂ) • b k) (hC : IsL2Bounded b D C) :
    IsMultiplication (extendL2 b D) ω := by
  classical
  intro x j
  refine congrFun ((denseRange_toL2 b).equalizer (g := fun x : ℓ²(κ, ℂ) ↦ extendL2 b D x j)
    (h := fun x : ℓ²(κ, ℂ) ↦ (ω j : ℂ) * x j) ?_ ?_ (funext fun y ↦ ?_)) x
  · exact (lp.lipschitzWith_one_eval 2 j).continuous.comp (ContinuousLinearMap.continuous _)
  · exact continuous_const.mul (lp.lipschitzWith_one_eval 2 j).continuous
  · change extendL2 b _ (toL2 b y) j = _ * toL2 b y j
    rw [extendL2_toL2 hC, toL2_apply, toL2_apply]
    induction b.mem_span y using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      rw [hD, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply]
      by_cases hkj : k = j
      · rw [hkj]
      · rw [ite_eq_right (Ne.symm hkj), mul_zero, mul_zero]
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, Finsupp.add_apply, hy, hz, mul_add]
    | smul a y _ hy => simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hy]; ring

/-- A bounded operator whose matrix elements connect only configurations with equal values of `ω`
commutes with the multiplication by `ω`. -/
theorem IsMultiplication.commute_of_apply_ne_zero {D X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {ω : κ → ℝ}
    (h : IsMultiplication D ω) (hX : ∀ k j, X (toL2 b (b k)) j ≠ 0 → ω j = ω k) :
    Commute D X := by
  have h1 : ⁅D, X⁆ = 0 := ext_matrixElement b fun j k ↦ by
    rw [h.lie_apply]
    by_cases hj : X (toL2 b (b k)) j = 0
    · rw [hj, mul_zero]; rfl
    · rw [hX k j hj, sub_self, Complex.ofReal_zero, zero_mul]; rfl
  rw [Ring.lie_def, sub_eq_zero] at h1
  exact h1

/-- Multiplication operators commute. -/
theorem IsMultiplication.commute {D D' : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {ω ω' : κ → ℝ}
    (h : IsMultiplication D ω) (h' : IsMultiplication D' ω') : Commute D D' :=
  ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun j ↦ by
    change D (D' x) j = D' (D x) j
    rw [h, h', h', h]; ring)

/-- **The commutator with a function of the configurations.** Let `ω` change by at most `d` between
configurations connected by a matrix element of the bounded operator `X`. Then
`‖[ω, X]‖ ≤ d ‖X‖`. -/
theorem norm_lie_diagonal_le {D X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {ω : κ → ℝ} {d : ℝ}
    (hD : IsMultiplication D ω) (hd : 0 ≤ d)
    (hX : ∀ j k, X (toL2 b (b k)) j ≠ 0 → |ω j - ω k| ≤ d) : ‖⁅D, X⁆‖ ≤ d * ‖X‖ := by
  obtain ⟨a, φ, τ, ha, ha', hx⟩ := exists_hasSum_cos hd
  let v : ℝ → ℓ²(κ, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ) := fun s ↦
    phaseIsometry (fun k ↦ Complex.exp ((s * ω k : ℝ) * Complex.I))
      fun k ↦ Complex.norm_exp_ofReal_mul_I _
  let w : ℝ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun s ↦ (v s).toContinuousLinearMap
  have hn : ∀ s, ‖w s‖ ≤ 1 := fun s ↦ LinearIsometry.norm_toContinuousLinearMap_le _
  have hX' : ∀ s, ‖w s * X * w (-s)‖ ≤ ‖X‖ := fun s ↦
    calc _ ≤ ‖w s‖ * ‖X‖ * ‖w (-s)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖X‖ * 1 := by gcongr <;> exact hn _
      _ = ‖X‖ := by ring
  -- the operator with the matrix elements `cos (φ n - τ n (ω j - ω k)) X_{jk}`
  let P : ℕ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun n ↦ (1 / 2 : ℂ) •
    (Complex.exp (φ n * Complex.I) • (w (-τ n) * X * w (- -τ n)) +
      Complex.exp ((-φ n : ℝ) * Complex.I) • (w (τ n) * X * w (-τ n)))
  have hP : ∀ n, ‖(a n : ℂ) • P n‖ ≤ a n * ‖X‖ := fun n ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ha n)]
    refine mul_le_mul_of_nonneg_left ?_ (ha n)
    rw [norm_smul]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    have h1 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h1]
    linarith [hX' (-τ n), hX' (τ n)]
  have hel : ∀ n j k, P n (toL2 b (b k)) j =
      (Real.cos (φ n - τ n * (ω j - ω k)) : ℂ) * X (toL2 b (b k)) j := fun n j k ↦ by
    have h1 : ∀ s u : ℝ, Complex.exp (u * Complex.I) * ((w s * X * w (-s)) (toL2 b (b k))) j =
        Complex.exp ((u + s * (ω j - ω k) : ℝ) * Complex.I) * X (toL2 b (b k)) j := fun s u ↦ by
      change _ * v s (X (v (-s) (toL2 b (b k)))) j = _
      rw [phaseIsometry_apply, phaseIsometry_toL2_basis, map_smul, lp.coeFn_smul, Pi.smul_apply,
        smul_eq_mul, ← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 2
      push_cast; ring
    change (1 / 2 : ℂ) * (Complex.exp (φ n * Complex.I) *
        ((w (-τ n) * X * w (- -τ n)) (toL2 b (b k))) j + Complex.exp ((-φ n : ℝ) * Complex.I) *
          ((w (τ n) * X * w (-τ n)) (toL2 b (b k))) j) = _
    rw [h1, h1, ← add_mul, ← mul_assoc, Complex.ofReal_cos, Complex.cos]
    congr 1
    push_cast
    ring_nf
  have hs : Summable fun n ↦ (a n : ℂ) • P n :=
    .of_norm_bounded (ha'.mul_right ‖X‖).summable hP
  have key : ⁅D, X⁆ = ∑' n, (a n : ℂ) • P n := by
    refine ext_matrixElement b fun j k ↦ ?_
    rw [hD.lie_apply]
    refine HasSum.unique (f := fun n ↦ (a n : ℂ) * P n (toL2 b (b k)) j) ?_
      (((hs.hasSum.mapL (ContinuousLinearMap.apply ℂ _ (toL2 b (b k)))).mapL
        (lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 j)))
    by_cases h0 : X (toL2 b (b k)) j = 0
    · simp [hel, h0]
    · refine ((Complex.hasSum_ofReal.2 (hx _ (hX j k h0))).mul_right _).congr_fun fun n ↦ ?_
      rw [hel]; push_cast; ring
  rw [key]
  exact tsum_of_norm_bounded (ha'.mul_right ‖X‖) hP

/-- **Nested commutators with functions of the configurations.** Let `ω_i` change by at most `d_i`
between configurations connected by a matrix element of the bounded operator `X`. Then
`‖[ω_{i_1}, … [ω_{i_n}, X]]‖ ≤ ‖X‖ ∏_j d_{i_j}`. -/
theorem norm_adWord_diagonal_le {I : Type*} {D : I → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {ω : I → κ → ℝ}
    {d : I → ℝ} (hD : ∀ i, IsMultiplication (D i) (ω i)) (hd : ∀ i, 0 ≤ d i)
    {X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hX : ∀ i j k, X (toL2 b (b k)) j ≠ 0 → |ω i j - ω i k| ≤ d i) (w : List I) :
    ‖adWord D w X‖ ≤ ‖X‖ * (w.map d).prod := by
  have hel : ∀ w : List I, ∀ j k, adWord D w X (toL2 b (b k)) j ≠ 0 → X (toL2 b (b k)) j ≠ 0 :=
    fun w j k ↦ by
      induction w with
      | nil => exact id
      | cons i w ih =>
        rw [adWord_cons, (hD i).lie_apply]
        exact fun h ↦ ih (right_ne_zero_of_mul h)
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [adWord_cons, List.map_cons, List.prod_cons]
    refine (norm_lie_diagonal_le (b := b) (hD i) (hd i)
      fun j k h ↦ hX i j k (hel w j k h)).trans ?_
    refine (mul_le_mul_of_nonneg_left ih (hd i)).trans_eq ?_
    ring

end ProductFormula

end
