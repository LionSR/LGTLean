/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Matrix.Spectrum

/-!
# The largest eigenvalue of a real symmetric matrix, if it is simple

`M` a real symmetric matrix with the eigenvalues `λ_i` and an index `i₀` with `λ_i < λ_{i₀}` for all
`i ≠ i₀`.

* `Matrix.IsHermitian.eq_eigenvalue_of_complex` — a complex eigenvector of `M` has one of the `λ_i`
  as its eigenvalue, and if it is larger than all `λ_i`, `i ≠ i₀`, the vector is a multiple of the
  eigenvector for `i₀`.
* `Matrix.IsHermitian.exists_invariant_top` — if `M` is nonnegative outside the diagonal and
  invariant under a finite group of permutations, there is an invariant eigenvector for the largest
  eigenvalue, simple or not.
* `Matrix.IsHermitian.top_comp_eq` — if `M` is nonnegative outside the diagonal, the eigenvector for
  `i₀` is invariant under every permutation that preserves `M`. This is the argument of Perron and
  Frobenius: the absolute value of the eigenvector is an eigenvector as well.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace Matrix.IsHermitian

variable {X : Type*} [Fintype X] [DecidableEq X] {M : Matrix X X ℝ} (hM : M.IsHermitian)

/-- The eigenvectors as functions. -/
def eigenfunction (i U : X) : ℝ := hM.eigenvectorBasis i U

theorem mulVec_eigenfunction (i : X) :
    M *ᵥ hM.eigenfunction i = hM.eigenvalues i • hM.eigenfunction i := hM.mulVec_eigenvectorBasis i

theorem sum_eigenfunction_mul (i j : X) :
    ∑ U, hM.eigenfunction i U * hM.eigenfunction j U = if i = j then 1 else 0 := by
  have h1 := hM.eigenvectorBasis.inner_eq_ite i j
  rw [← h1, PiLp.inner_apply]
  exact sum_congr rfl fun U _ ↦ by
    simp only [eigenfunction, RCLike.inner_apply, conj_trivial]
    exact mul_comm _ _

theorem sum_eigenfunction_mul' (U U' : X) :
    ∑ i, hM.eigenfunction i U * hM.eigenfunction i U' = if U = U' then 1 else 0 := by
  set A : Matrix X X ℝ := .of fun U i ↦ hM.eigenfunction i U with hA
  have h1 : Aᵀ * A = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hM.sum_eigenfunction_mul]
    rfl
  have h3 : A * Aᵀ = 1 := mul_eq_one_comm.1 h1
  have h2 := congrFun (congrFun h3 U) U'
  rw [Matrix.mul_apply, Matrix.one_apply] at h2
  exact h2

/-- The coefficient of a function. -/
def coefficient (f : X → ℂ) (i : X) : ℂ := ∑ U, (hM.eigenfunction i U : ℂ) * f U

theorem eq_sum_coefficient (f : X → ℂ) (U : X) :
    f U = ∑ i, hM.coefficient f i * (hM.eigenfunction i U : ℂ) := by
  simp only [coefficient, sum_mul]
  rw [sum_comm]
  have h1 : ∀ U', ∑ i, (hM.eigenfunction i U' : ℂ) * f U' * (hM.eigenfunction i U : ℂ) =
      if U' = U then f U' else 0 := fun U' ↦ by
    have h2 := congrArg (fun x : ℝ ↦ (x : ℂ)) (hM.sum_eigenfunction_mul' U' U)
    push_cast at h2
    rw [sum_congr rfl fun i _ ↦ mul_right_comm _ _ _, ← sum_mul, h2]
    split_ifs <;> simp
  rw [sum_congr rfl fun U' _ ↦ h1 U']
  simp

theorem coefficient_mulVec (f : X → ℂ) (i : X) :
    hM.coefficient (M.map ((↑) : ℝ → ℂ) *ᵥ f) i = hM.eigenvalues i * hM.coefficient f i := by
  have hsymm : ∀ U U', M U U' = M U' U := fun U U' ↦ by
    have := hM.apply U U'
    rw [star_trivial] at this
    exact this.symm
  simp only [coefficient, mulVec, dotProduct, mul_sum, Matrix.map_apply]
  rw [sum_comm]
  refine sum_congr rfl fun U' _ ↦ ?_
  have h1 := congrFun (hM.mulVec_eigenfunction i) U'
  simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
  have h2 := congrArg (fun x : ℝ ↦ (x : ℂ)) h1
  push_cast at h2
  rw [← mul_assoc, ← h2, sum_mul]
  exact sum_congr rfl fun U _ ↦ by rw [hsymm U U']; ring

/-- **The eigenvalue of a complex eigenvector.** -/
theorem eq_eigenvalue_of_complex {f : X → ℂ} (hf : f ≠ 0) {z : ℂ}
    (h : M.map ((↑) : ℝ → ℂ) *ᵥ f = z • f) : ∃ i, z = hM.eigenvalues i ∧
      ∀ i₀, (∀ j, j ≠ i₀ → hM.eigenvalues j < z.re) →
        i = i₀ ∧ f = fun U ↦ hM.coefficient f i₀ * (hM.eigenfunction i₀ U : ℂ) := by
  have h1 : ∀ i, hM.coefficient f i ≠ 0 → z = hM.eigenvalues i := fun i hi ↦ by
    have h2 := hM.coefficient_mulVec f i
    rw [h] at h2
    have h3 : hM.coefficient (z • f) i = z * hM.coefficient f i := by
      simp only [coefficient, Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun U _ ↦ by ring
    rw [h3] at h2
    exact mul_right_cancel₀ hi h2
  obtain ⟨i, hi⟩ : ∃ i, hM.coefficient f i ≠ 0 := by
    by_contra! h2
    exact hf (funext fun U ↦ by rw [hM.eq_sum_coefficient f U]; simp [h2])
  refine ⟨i, h1 i hi, fun i₀ h2 ↦ ?_⟩
  have h3 : ∀ j, j ≠ i₀ → hM.coefficient f j = 0 := fun j hj ↦ by
    by_contra h4
    have h5 := h2 j hj
    rw [h1 j h4, Complex.ofReal_re] at h5
    exact lt_irrefl _ h5
  refine ⟨by_contra fun h4 ↦ hi (h3 i h4), funext fun U ↦ ?_⟩
  rw [hM.eq_sum_coefficient f U, sum_eq_single i₀ (fun j _ hj ↦ by rw [h3 j hj, zero_mul])
    fun h ↦ (h (mem_univ _)).elim]

/-- The coefficient of a real function. -/
def realCoefficient (f : X → ℝ) (i : X) : ℝ := ∑ U, hM.eigenfunction i U * f U

theorem eq_sum_realCoefficient (f : X → ℝ) (U : X) :
    f U = ∑ i, hM.realCoefficient f i * hM.eigenfunction i U := by
  simp only [realCoefficient, sum_mul]
  rw [sum_comm]
  have h1 : ∀ U', ∑ i, hM.eigenfunction i U' * f U' * hM.eigenfunction i U =
      if U' = U then f U' else 0 := fun U' ↦ by
    rw [sum_congr rfl fun i _ ↦ mul_right_comm _ _ _, ← sum_mul, hM.sum_eigenfunction_mul' U' U]
    split_ifs <;> simp
  rw [sum_congr rfl fun U' _ ↦ h1 U']
  simp

/-- The energy of a function. -/
theorem sum_mul_mulVec (f : X → ℝ) :
    ∑ U, f U * (M *ᵥ f) U = ∑ i, hM.eigenvalues i * hM.realCoefficient f i ^ 2 := by
  have h1 : M *ᵥ f = fun U ↦ ∑ i, hM.realCoefficient f i * (hM.eigenvalues i *
      hM.eigenfunction i U) := by
    have h2 : f = ∑ i, hM.realCoefficient f i • hM.eigenfunction i := funext fun U ↦ by
      rw [Finset.sum_apply]
      exact hM.eq_sum_realCoefficient f U
    conv_lhs => rw [h2]
    funext U
    rw [mulVec_sum, Finset.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mulVec_smul, mulVec_eigenfunction]
    rfl
  rw [h1]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sq, ← mul_assoc]
  nth_rw 3 [realCoefficient]
  rw [mul_sum]
  exact sum_congr rfl fun U _ ↦ by ring

theorem sum_sq (f : X → ℝ) : ∑ U, f U ^ 2 = ∑ i, hM.realCoefficient f i ^ 2 := by
  have h1 : ∀ U, f U ^ 2 = ∑ i, hM.realCoefficient f i * (hM.eigenfunction i U * f U) :=
    fun U ↦ by
      rw [sq]
      nth_rw 1 [hM.eq_sum_realCoefficient f U]
      rw [sum_mul]
      exact sum_congr rfl fun i _ ↦ by ring
  rw [sum_congr rfl fun U _ ↦ h1 U, sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_sum, sq]
  rfl

variable {i₀ : X} (h₀ : ∀ i, i ≠ i₀ → hM.eigenvalues i < hM.eigenvalues i₀)

include h₀ in
/-- A function with the largest energy is a multiple of the eigenvector. -/
theorem eq_of_le_energy {f : X → ℝ}
    (hf : hM.eigenvalues i₀ * ∑ U, f U ^ 2 ≤ ∑ U, f U * (M *ᵥ f) U) (U : X) :
    f U = hM.realCoefficient f i₀ * hM.eigenfunction i₀ U := by
  rw [hM.sum_sq, hM.sum_mul_mulVec, mul_sum] at hf
  have h1 : ∀ i ∈ univ, hM.eigenvalues i * hM.realCoefficient f i ^ 2 ≤
      hM.eigenvalues i₀ * hM.realCoefficient f i ^ 2 := fun i _ ↦ by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hi : i = i₀
    · rw [hi]
    · exact (h₀ i hi).le
  have h2 := (sum_eq_sum_iff_of_le h1).1 (le_antisymm (sum_le_sum h1) hf)
  have h3 : ∀ i, i ≠ i₀ → hM.realCoefficient f i = 0 := fun i hi ↦ by
    have h4 := h2 i (mem_univ i)
    have h5 : (hM.eigenvalues i - hM.eigenvalues i₀) * hM.realCoefficient f i ^ 2 = 0 := by
      rw [sub_mul, h4, sub_self]
    exact pow_eq_zero_iff two_ne_zero |>.1
      ((mul_eq_zero.1 h5).resolve_left (sub_ne_zero.2 (h₀ i hi).ne))
  rw [hM.eq_sum_realCoefficient f U, sum_eq_single i₀ (fun j _ hj ↦ by rw [h3 j hj, zero_mul])
    fun h ↦ (h (mem_univ _)).elim]

theorem energy_eigenfunction (i : X) : ∑ U, hM.eigenfunction i U *
    (M *ᵥ hM.eigenfunction i) U = hM.eigenvalues i * ∑ U, hM.eigenfunction i U ^ 2 := by
  rw [mulVec_eigenfunction, mul_sum]
  exact sum_congr rfl fun U _ ↦ by rw [Pi.smul_apply, smul_eq_mul]; ring

include h₀ in
/-- **The top eigenvector has the symmetries of the matrix.** -/
theorem top_comp_eq (hpos : ∀ U U', U ≠ U' → 0 ≤ M U U') (π : Equiv.Perm X)
    (hπ : ∀ U U', M (π U) (π U') = M U U') (U : X) :
    hM.eigenfunction i₀ (π U) = hM.eigenfunction i₀ U := by
  set v := hM.eigenfunction i₀ with hv
  have hv1 : ∑ U, v U ^ 2 = 1 := by
    have := hM.sum_eigenfunction_mul i₀ i₀
    rw [ite_eq_left rfl] at this
    rw [← this]
    exact sum_congr rfl fun U _ ↦ sq _
  have hE := hM.energy_eigenfunction i₀
  rw [← hv] at hE
  -- the absolute value
  have habs := hM.eq_of_le_energy h₀ (f := fun U ↦ |v U|) (by
    simp only [sq_abs]
    rw [← hE]
    refine sum_le_sum fun U _ ↦ ?_
    simp only [mulVec, dotProduct, mul_sum]
    refine sum_le_sum fun U' _ ↦ ?_
    by_cases h : U = U'
    · subst h
      have h1 := abs_mul_abs_self (v U)
      refine le_of_eq ?_
      linear_combination -(M U U) * h1
    · have h1 := le_abs_self (v U * v U')
      rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (hpos U U' h)
      nlinarith)
  -- the permuted function
  have hperm := hM.eq_of_le_energy h₀ (f := fun U ↦ v (π U)) (by
    rw [Equiv.sum_comp π fun U ↦ v U ^ 2, ← hE, ← Equiv.sum_comp π]
    refine le_of_eq (sum_congr rfl fun U _ ↦ ?_)
    simp only [mulVec, dotProduct]
    rw [← Equiv.sum_comp π]
    simp only [hπ])
  set c := hM.realCoefficient (fun U ↦ |v U|) i₀ with hc
  set c' := hM.realCoefficient (fun U ↦ v (π U)) i₀ with hc'
  -- the factor is one
  obtain ⟨U₀, hU₀⟩ : ∃ U, v U ≠ 0 := by
    by_contra! h
    simp [h] at hv1
  have hc'sq : c' ^ 2 = 1 := by
    have h1 : ∑ U, v (π U) ^ 2 = c' ^ 2 * ∑ U, v U ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun U _ ↦ ?_
      have := hperm U
      rw [this, mul_pow]
    rw [Equiv.sum_comp π fun U ↦ v U ^ 2, hv1, mul_one] at h1
    exact h1.symm
  have hc'0 : 0 ≤ c' := by
    have h1 := habs (π U₀)
    have h2 := habs U₀
    have h3 := hperm U₀
    rw [← hv] at h1 h2 h3
    have h4 : |v (π U₀)| = c' * |v U₀| := by rw [h1, h3, h2]; ring
    by_contra! h5
    have h6 := mul_neg_of_neg_of_pos h5 (abs_pos.2 hU₀)
    linarith [abs_nonneg (v (π U₀))]
  have hc'1 : c' = 1 := by nlinarith
  have h1 := hperm U
  rw [h1, hc'1, one_mul]

/-- **An invariant eigenvector for the largest eigenvalue.** -/
theorem exists_invariant_top [Nonempty X] (hpos : ∀ U U', U ≠ U' → 0 ≤ M U U') {K : Type*} [Group K]
    [Finite K] (π : K →* Equiv.Perm X) (hπ : ∀ k U U', M (π k U) (π k U') = M U U') :
    ∃ (w : X → ℝ) (i₁ : X), w ≠ 0 ∧ (∀ k U, w (π k U) = w U) ∧
      (∀ i, hM.eigenvalues i ≤ hM.eigenvalues i₁) ∧ M *ᵥ w = hM.eigenvalues i₁ • w := by
  have := Fintype.ofFinite K
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max hM.eigenvalues
  set v := hM.eigenfunction i₁ with hv
  set a : X → ℝ := fun U ↦ |v U| with ha
  have hE := hM.energy_eigenfunction i₁
  rw [← hv] at hE
  -- the absolute value is an eigenvector
  have h1 : hM.eigenvalues i₁ * ∑ U, a U ^ 2 ≤ ∑ U, a U * (M *ᵥ a) U := by
    simp only [ha, sq_abs]
    rw [← hE]
    refine sum_le_sum fun U _ ↦ ?_
    simp only [mulVec, dotProduct, mul_sum]
    refine sum_le_sum fun U' _ ↦ ?_
    by_cases h : U = U'
    · subst h
      have h1 := abs_mul_abs_self (v U)
      refine le_of_eq ?_
      linear_combination -(M U U) * h1
    · have h1 := le_abs_self (v U * v U')
      rw [abs_mul] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (hpos U U' h)
      nlinarith
  rw [hM.sum_sq, hM.sum_mul_mulVec, mul_sum] at h1
  have h2 : ∀ i ∈ univ, hM.eigenvalues i * hM.realCoefficient a i ^ 2 ≤
      hM.eigenvalues i₁ * hM.realCoefficient a i ^ 2 := fun i _ ↦
    mul_le_mul_of_nonneg_right (hi₁ i) (sq_nonneg _)
  have h3 := (sum_eq_sum_iff_of_le h2).1 (le_antisymm (sum_le_sum h2) h1)
  have h4 : ∀ i, hM.realCoefficient a i * hM.eigenvalues i =
      hM.eigenvalues i₁ * hM.realCoefficient a i := fun i ↦ by
    by_cases hc : hM.realCoefficient a i = 0
    · rw [hc, zero_mul, mul_zero]
    · rw [mul_right_cancel₀ (pow_ne_zero 2 hc) (h3 i (mem_univ i)), mul_comm]
  have h5 : M *ᵥ a = hM.eigenvalues i₁ • a := by
    have h6 : a = ∑ i, hM.realCoefficient a i • hM.eigenfunction i := funext fun U ↦ by
      rw [Finset.sum_apply]
      exact hM.eq_sum_realCoefficient a U
    calc M *ᵥ a = ∑ i, M *ᵥ (hM.realCoefficient a i • hM.eigenfunction i) := by
          conv_lhs => rw [h6]
          rw [mulVec_sum]
      _ = ∑ i, hM.eigenvalues i₁ • hM.realCoefficient a i • hM.eigenfunction i :=
          sum_congr rfl fun i _ ↦ by
            rw [mulVec_smul, mulVec_eigenfunction, smul_smul, smul_smul, h4]
      _ = _ := by rw [← smul_sum, ← h6]
  -- the mean over the group
  have ha0 : ∀ U, 0 ≤ a U := fun U ↦ abs_nonneg _
  refine ⟨fun U ↦ ∑ k, a (π k U), i₁, fun h ↦ ?_, fun k U ↦ ?_, hi₁, funext fun U ↦ ?_⟩
  · have h6 : ∀ U, a U = 0 := fun U ↦ by
      have h7 := congrFun h U
      have h8 := (sum_eq_zero_iff_of_nonneg fun k _ ↦ ha0 (π k U)).1 h7 1 (mem_univ 1)
      rwa [map_one] at h8
    have h7 := hM.sum_eigenfunction_mul i₁ i₁
    rw [ite_eq_left rfl] at h7
    have h8 : ∀ U, hM.eigenfunction i₁ U = 0 := fun U ↦ abs_eq_zero.1 (h6 U)
    simp [h8] at h7
  · have h6 : ∀ k', a (π k' (π k U)) = a (π (k' * k) U) := fun k' ↦ by rw [map_mul]; rfl
    dsimp only
    rw [sum_congr rfl fun k' _ ↦ h6 k']
    exact Equiv.sum_comp (Equiv.mulRight k) fun k' ↦ a (π k' U)
  · simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ ↦ ?_
    have h6 := congrFun h5 (π k U)
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h6
    rw [← h6]
    refine Eq.trans ?_ (Equiv.sum_comp (π k) fun U' ↦ M (π k U) U' * a U')
    exact sum_congr rfl fun U' _ ↦ by rw [hπ]

/-- A function with the largest energy is an eigenvector. -/
theorem mulVec_eq_of_le_energy {Λ : ℝ} (hΛ : ∀ i, hM.eigenvalues i ≤ Λ) {a : X → ℝ}
    (h1 : Λ * ∑ U, a U ^ 2 ≤ ∑ U, a U * (M *ᵥ a) U) : M *ᵥ a = Λ • a := by
  rw [hM.sum_sq, hM.sum_mul_mulVec, mul_sum] at h1
  have h2 : ∀ i ∈ univ, hM.eigenvalues i * hM.realCoefficient a i ^ 2 ≤
      Λ * hM.realCoefficient a i ^ 2 := fun i _ ↦
    mul_le_mul_of_nonneg_right (hΛ i) (sq_nonneg _)
  have h3 := (sum_eq_sum_iff_of_le h2).1 (le_antisymm (sum_le_sum h2) h1)
  have h4 : ∀ i, hM.realCoefficient a i * hM.eigenvalues i = Λ * hM.realCoefficient a i :=
    fun i ↦ by
      by_cases hc : hM.realCoefficient a i = 0
      · rw [hc, zero_mul, mul_zero]
      · rw [mul_right_cancel₀ (pow_ne_zero 2 hc) (h3 i (mem_univ i)), mul_comm]
  have h6 : a = ∑ i, hM.realCoefficient a i • hM.eigenfunction i := funext fun U ↦ by
    rw [Finset.sum_apply]
    exact hM.eq_sum_realCoefficient a U
  calc M *ᵥ a = ∑ i, M *ᵥ (hM.realCoefficient a i • hM.eigenfunction i) := by
        conv_lhs => rw [h6]
        rw [mulVec_sum]
    _ = ∑ i, Λ • hM.realCoefficient a i • hM.eigenfunction i :=
        sum_congr rfl fun i _ ↦ by
          rw [mulVec_smul, mulVec_eigenfunction, smul_smul, smul_smul, h4]
    _ = _ := by rw [← smul_sum, ← h6]

omit [DecidableEq X] in
/-- The absolute value has at least the same energy, for nonnegative elements off the diagonal. -/
theorem energy_le_abs (hpos : ∀ U U', U ≠ U' → 0 ≤ M U U') (f : X → ℝ) :
    ∑ U, f U * (M *ᵥ f) U ≤ ∑ U, |f U| * (M *ᵥ fun U ↦ |f U|) U := by
  classical
  refine sum_le_sum fun U _ ↦ ?_
  simp only [mulVec, dotProduct, mul_sum]
  refine sum_le_sum fun U' _ ↦ ?_
  by_cases h : U = U'
  · subst h
    have h1 := abs_mul_abs_self (f U)
    refine le_of_eq ?_
    linear_combination -(M U U) * h1
  · have h1 := le_abs_self (f U * f U')
    rw [abs_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (hpos U U' h)
    nlinarith

/-- **The largest eigenvalue is simple** if the matrix connects all indices: a set of indices that
is not empty and that contains with `U` all `U'` with `M U U' > 0` is everything. -/
theorem eigenvalue_lt_of_connected (hpos : ∀ U U', U ≠ U' → 0 ≤ M U U')
    (hconn : ∀ (Z : Set X) (U₀ : X), U₀ ∈ Z → (∀ U ∈ Z, ∀ U', 0 < M U U' → U ≠ U' → U' ∈ Z) →
      ∀ U, U ∈ Z) {i₀ : X} (h₀ : ∀ i, hM.eigenvalues i ≤ hM.eigenvalues i₀) (i : X)
    (hi : i ≠ i₀) : hM.eigenvalues i < hM.eigenvalues i₀ := by
  refine lt_of_le_of_ne (h₀ i) fun heq ↦ ?_
  set v := hM.eigenfunction i with hv
  set v₀ := hM.eigenfunction i₀ with hv₀
  -- a combination that vanishes at one index
  obtain ⟨x, y, hxy, hne⟩ : ∃ x y : ℝ, x * v i₀ + y * v₀ i₀ = 0 ∧ ¬ (x = 0 ∧ y = 0) := by
    by_cases h1 : v₀ i₀ = 0 ∧ v i₀ = 0
    · exact ⟨1, 0, by rw [h1.1, h1.2]; ring, by norm_num⟩
    · exact ⟨v₀ i₀, -v i₀, by ring, fun h ↦ h1 ⟨h.1, neg_eq_zero.1 h.2⟩⟩
  set f : X → ℝ := x • v + y • v₀ with hf
  have hMf : M *ᵥ f = hM.eigenvalues i₀ • f := by
    rw [hf, mulVec_add, mulVec_smul, mulVec_smul, mulVec_eigenfunction, mulVec_eigenfunction, heq,
      smul_add, smul_comm x, smul_comm y]
  have hE : hM.eigenvalues i₀ * ∑ U, |f U| ^ 2 ≤ ∑ U, |f U| * (M *ᵥ fun U ↦ |f U|) U := by
    refine le_trans (le_of_eq ?_) (energy_le_abs hpos f)
    rw [hMf, mul_sum]
    exact sum_congr rfl fun U _ ↦ by rw [sq_abs, Pi.smul_apply, smul_eq_mul]; ring
  have habs := hM.mulVec_eq_of_le_energy h₀ hE
  -- its zeros
  have hz : ∀ U, f U = 0 := hconn {U | f U = 0} i₀ hxy fun U hU U' hM' hUU' ↦ by
    have h1 := congrFun habs U
    have hU0 : |f U| = 0 := by rw [show f U = 0 from hU, abs_zero]
    rw [Pi.smul_apply, hU0, smul_zero, mulVec, dotProduct] at h1
    have h2 : ∀ W ∈ univ, 0 ≤ M U W * |f W| := fun W _ ↦ by
      by_cases h3 : U = W
      · subst h3
        rw [hU0, mul_zero]
      · exact mul_nonneg (hpos U W h3) (abs_nonneg _)
    have h3 := (sum_eq_zero_iff_of_nonneg h2).1 h1 U' (mem_univ U')
    exact abs_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hM'.ne')
  -- the coefficients vanish
  have hx : ∀ j, x * (if j = i then 1 else 0) + y * (if j = i₀ then 1 else 0) = 0 := fun j ↦ by
    rw [← hM.sum_eigenfunction_mul, ← hM.sum_eigenfunction_mul, mul_sum, mul_sum,
      ← sum_add_distrib]
    refine sum_eq_zero fun U _ ↦ ?_
    have h1 : x * v U + y * v₀ U = 0 := hz U
    linear_combination hM.eigenfunction j U * h1
  have h1 := hx i
  have h2 := hx i₀
  rw [ite_eq_left rfl, ite_eq_right hi] at h1
  rw [ite_eq_right (Ne.symm hi), ite_eq_left rfl] at h2
  exact hne ⟨by linarith, by linarith⟩

end Matrix.IsHermitian

end
