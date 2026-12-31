/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.HeavyDense.FermionInvariants
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The limit `N_c → ∞` at fixed `h₁ > 1`

The effective theory of arXiv:1908.03136 for heavy dense QCD at strong coupling expresses the free
energy by integrals over one `SU(N_c)` matrix (TeX lines 650–662),
`z₀ = ∫ det(1 + h₁ W)^{2 N_f} dW` and `z₍₁₁₎ = ∫ det(1 + h₁ W)^{2 N_f} tr(h₁ W / (1 + h₁ W)) dW`.
To order `κ²` the pressure is `a⁴ p = ln z₀ / N_τ - κ² (6 N_f / N_c) (z₍₁₁₎ / z₀)²` (line 621 and
following). For fixed `h₁ > 1` and `N_c → ∞` this file proves

* `tendsto_pressureZero`: `ln z₀ / (N_τ N_c) → 2 N_f ln h₁ / N_τ`,
* `tendsto_pressureTwo`: the coefficient of `κ²`, divided by `N_c`, tends to `-6 N_f`.

For `N_f = 2` these are the entries `(4 ln h₁ / N_τ) N_c` and `-12 N_c` of the table in line 883.

*Proof.* `det(1 + h W) = h^N det(1 + h⁻¹ W⁻¹)`, so it suffices to show `z₀(q) → 1` and
`z₍₁₁₎(q) → 0` for `q < 1`. The coefficient of `q^k` in `z₀(q)` vanishes unless `N` divides `k`,
and the sum of all coefficients is at most `(N + 1)^(2^M)`, `M = 2 N_f` (`sum_weightOf_le`).

**Scope restriction (effective theory):** the formula of the source for the free energy to order
`κ²` is taken as the definition (`pressureTwo`). Its derivation from the determinant is not
formalized. See `docs/paper-gaps/heavy_dense_pressure.tex`.
-/

open Matrix MeasureTheory Finset Filter Topology LGT.DualWeights
open scoped ComplexOrder

namespace LGT.HeavyDense

variable {N M : ℕ}

/-- The integral `z₀ = ∫ det(1 + h W)^M dW` over `SU(N)`, with `M = 2 N_f`. -/
noncomputable def z₀ (N M : ℕ) (h : ℝ) : ℂ :=
  ∫ W : SU N, (1 + (h : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ)).det ^ M ∂haar N

/-- The integral `z₍₁₁₎ = ∫ det(1 + h W)^M tr (h W / (1 + h W)) dW` over `SU(N)`. -/
noncomputable def z₁₁ (N M : ℕ) (h : ℝ) : ℂ :=
  ∫ W : SU N, (1 + (h : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ)).det ^ M *
    ((h : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ) *
      (1 + (h : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace ∂haar N

/-! ### The derivative of the determinant -/

theorem hasDerivAt_det_zero (B : Matrix (Fin N) (Fin N) ℂ) :
    HasDerivAt (fun t : ℂ ↦ (1 + t • B).det) B.trace 0 := by
  have h := ((1 + (Polynomial.X : Polynomial ℂ) • B.map Polynomial.C).det).hasDerivAt 0
  rw [derivative_det_one_add_X_smul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ det_eq_eval t B)

theorem hasDerivAt_det (W : Matrix (Fin N) (Fin N) ℂ) {h : ℂ} (hd : (1 + h • W).det ≠ 0) :
    HasDerivAt (fun s : ℂ ↦ (1 + s • W).det)
      ((1 + h • W).det * ((1 + h • W)⁻¹ * W).trace) h := by
  have hu : IsUnit (1 + h • W).det := hd.isUnit
  have h1 (s : ℂ) : (1 + s • W).det =
      (1 + h • W).det * (1 + (s - h) • ((1 + h • W)⁻¹ * W)).det := by
    rw [← det_mul, mul_add, mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, mul_nonsing_inv _ hu,
      Matrix.one_mul, sub_smul]
    congr 1
    abel
  have h2 : HasDerivAt (fun s : ℂ ↦ s - h) 1 h := (hasDerivAt_id h).sub_const h
  have h3 := hasDerivAt_det_zero ((1 + h • W)⁻¹ * W)
  rw [← sub_self h] at h3
  have h4 := (HasDerivAt.comp (h₂ := fun t : ℂ ↦ (1 + t • ((1 + h • W)⁻¹ * W)).det)
    (h := fun s : ℂ ↦ s - h) h h3 h2).const_mul (1 + h • W).det
  rw [mul_one] at h4
  exact h4.congr_of_eventuallyEq (Eventually.of_forall h1)

/-- The trace weighted with the determinant counts the fermions. -/
theorem det_pow_mul_trace (W : Matrix (Fin N) (Fin N) ℂ) {h : ℂ} (hd : (1 + h • W).det ≠ 0) :
    (M : ℂ) * ((1 + h • W).det ^ M * (h • W * (1 + h • W)⁻¹).trace) =
      ∑ A : Occupation N M, (number A : ℂ) * h ^ number A * fermionMatrix M W A A := by
  have h1 := (hasDerivAt_det W hd).pow M
  have h2 : HasDerivAt (fun s : ℂ ↦ ∑ A : Occupation N M, s ^ number A * fermionMatrix M W A A)
      (∑ A : Occupation N M, (number A : ℂ) * h ^ (number A - 1) * fermionMatrix M W A A) h :=
    HasDerivAt.fun_sum fun A _ ↦ (hasDerivAt_pow (number A) h).mul_const _
  have h3 := h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ det_pow_eq_sum s W))
  have h4 : (h • W * (1 + h • W)⁻¹).trace = h * ((1 + h • W)⁻¹ * W).trace := by
    rw [smul_mul_assoc, trace_smul, trace_mul_comm, smul_eq_mul]
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp [number]
  · have h5 : (1 + h • W).det ^ M = (1 + h • W).det ^ (M - 1) * (1 + h • W).det := by
      rw [← pow_succ, Nat.sub_add_cancel hM]
    rw [h4, h5]
    calc _ = h * ((M : ℂ) * (1 + h • W).det ^ (M - 1) *
          ((1 + h • W).det * ((1 + h • W)⁻¹ * W).trace)) := by ring
      _ = _ := by
        rw [h3, mul_sum]
        refine sum_congr rfl fun A _ ↦ ?_
        rcases Nat.eq_zero_or_pos (number A) with h0 | h0
        · simp [h0]
        · have : h ^ number A = h * h ^ (number A - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel h0]
          rw [this]; ring

/-- `1 + h W` is invertible for unitary `W` and `0 ≤ h`, `h ≠ 1`. -/
theorem det_ne_zero {h : ℝ} (h1 : h ^ 2 ≠ 1) (W : SU N) :
    (1 + (h : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ)).det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, h2⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  set U := (W : Matrix (Fin N) (Fin N) ℂ) with hU
  have hu : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp W.2.1
  have h3 : v = -((h : ℂ) • (U *ᵥ v)) := by
    rw [add_mulVec, one_mulVec, smul_mulVec] at h2
    exact eq_neg_of_add_eq_zero_left h2
  have h4 : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hu, vecMul_one]
  have h5 : star v ⬝ᵥ v = ((h ^ 2 : ℝ) : ℂ) * (star v ⬝ᵥ v) := by
    conv_lhs => rw [h3]
    rw [star_neg, neg_dotProduct_neg, star_smul, smul_dotProduct, dotProduct_smul, h4]
    simp only [Complex.star_def, Complex.conj_ofReal, smul_eq_mul]
    push_cast; ring
  have h6 : star v ⬝ᵥ v ≠ 0 := fun h ↦ hv (dotProduct_star_self_eq_zero.mp h)
  have h7 : ((h ^ 2 : ℝ) : ℂ) = 1 := by
    have := mul_right_cancel₀ h6 ((one_mul _).trans h5)
    exact this.symm
  exact h1 (by exact_mod_cast h7)

/-! ### The integrals as sums over fermion states -/

theorem projector_eq (A : Occupation N M) : projector N M A A = weightOf A := projector_self A

theorem z₀_eq (N M : ℕ) (h : ℝ) :
    z₀ N M h = ((∑ A : Occupation N M, h ^ number A * weightOf A : ℝ) : ℂ) := by
  simp only [z₀, det_pow_eq_sum]
  have h2 := integral_finsetSum (μ := haar N) univ (f := fun (A : Occupation N M) (W : SU N) ↦
    (h : ℂ) ^ number A * fermionMatrix M (W : Matrix (Fin N) (Fin N) ℂ) A A)
    fun A _ ↦ DualWeights.integrable_of_continuous (continuous_const.mul
      (continuous_fermionMatrix A A))
  rw [h2]
  push_cast
  refine sum_congr rfl fun A _ ↦ ?_
  rw [integral_const_mul, ← projector_eq]
  rfl

theorem mul_z₁₁_eq (N M : ℕ) {h : ℝ} (h1 : h ^ 2 ≠ 1) :
    (M : ℂ) * z₁₁ N M h =
      ((∑ A : Occupation N M, number A * h ^ number A * weightOf A : ℝ) : ℂ) := by
  rw [z₁₁, ← integral_const_mul]
  simp only [det_pow_mul_trace _ (det_ne_zero h1 _)]
  have h2 := integral_finsetSum (μ := haar N) univ (f := fun (A : Occupation N M) (W : SU N) ↦
    (number A : ℂ) * (h : ℂ) ^ number A * fermionMatrix M (W : Matrix (Fin N) (Fin N) ℂ) A A)
    fun A _ ↦ DualWeights.integrable_of_continuous (continuous_const.mul
      (continuous_fermionMatrix A A))
  rw [h2]
  push_cast
  refine sum_congr rfl fun A _ ↦ ?_
  rw [integral_const_mul, ← projector_eq]
  rfl

theorem number_le (A : Occupation N M) : number A ≤ M * N := by
  refine (sum_le_sum (g := fun _ ↦ N) fun j _ ↦ ?_).trans (by simp)
  simpa using card_le_univ (A j)

theorem number_eq_zero {A : Occupation N M} (h : number A = 0) : A = fun _ ↦ ∅ := by
  funext j
  exact card_eq_zero.mp (sum_eq_zero_iff.mp h j (mem_univ j))

theorem weightOf_empty : weightOf (fun _ ↦ ∅ : Occupation N M) = 1 := by
  have h := projector_eq (N := N) (M := M) fun _ ↦ ∅
  have h1 : projector N M (fun _ ↦ ∅) (fun _ ↦ ∅) = 1 := by
    simp [projector, fermionMatrix, minorMatrix_empty]
  rw [h1] at h
  exact_mod_cast h.symm

theorem pow_mul_weightOf_le (hN : N ≠ 0) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {A : Occupation N M}
    (hA : number A ≠ 0) : q ^ number A * weightOf A ≤ q ^ N * weightOf A := by
  by_cases h : N ∣ number A
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hA) h)) (weightOf_nonneg A)
  · rw [weightOf_eq_zero hN A h]; simp

/-- Below the onset the integral `z₀` is `1` up to an exponentially small term. -/
theorem abs_z₀_sub_one_le (hN : N ≠ 0) (M : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    |(∑ A : Occupation N M, q ^ number A * weightOf A) - 1| ≤ q ^ N * (N + 1 : ℝ) ^ 2 ^ M := by
  classical
  have e : (∑ A : Occupation N M, q ^ number A * weightOf A) - 1 =
      ∑ A ∈ univ.erase (fun _ ↦ ∅ : Occupation N M), q ^ number A * weightOf A := by
    rw [← add_sum_erase univ _ (mem_univ (fun _ ↦ ∅ : Occupation N M)), weightOf_empty]
    simp [number]
  rw [e, abs_of_nonneg (sum_nonneg fun A _ ↦ mul_nonneg (pow_nonneg h0 _) (weightOf_nonneg A))]
  calc _ ≤ ∑ A ∈ univ.erase (fun _ ↦ ∅ : Occupation N M), q ^ N * weightOf A :=
        sum_le_sum fun A hA ↦ pow_mul_weightOf_le hN h0 h1 fun h ↦
          (mem_erase.mp hA).1 (number_eq_zero h)
    _ ≤ ∑ A : Occupation N M, q ^ N * weightOf A :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun A _ _ ↦
          mul_nonneg (pow_nonneg h0 _) (weightOf_nonneg A)
    _ ≤ _ := by rw [← mul_sum]; gcongr; exact sum_weightOf_le N M

/-- Below the onset the number of the fermions is exponentially small. -/
theorem abs_sum_number_le (hN : N ≠ 0) (M : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    |∑ A : Occupation N M, number A * q ^ number A * weightOf A| ≤
      M * N * (q ^ N * (N + 1 : ℝ) ^ 2 ^ M) := by
  have hpos (A : Occupation N M) : 0 ≤ number A * q ^ number A * weightOf A :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg h0 _)) (weightOf_nonneg A)
  rw [abs_of_nonneg (sum_nonneg fun A _ ↦ hpos A)]
  calc _ ≤ ∑ A : Occupation N M, (M * N : ℝ) * (q ^ N * weightOf A) := by
        refine sum_le_sum fun A _ ↦ ?_
        by_cases hA : number A = 0
        · rw [hA]
          have := weightOf_nonneg A
          simp only [Nat.cast_zero, zero_mul]; positivity
        · rw [mul_assoc]
          refine mul_le_mul (by exact_mod_cast number_le A) (pow_mul_weightOf_le hN h0 h1 hA)
            (mul_nonneg (pow_nonneg h0 _) (weightOf_nonneg A)) (by positivity)
    _ ≤ _ := by
        rw [← mul_sum, ← mul_sum]; gcongr; exact sum_weightOf_le N M

/-! ### Particle-hole symmetry -/

section ParticleHole

variable {h : ℝ} (hh : 1 < h)

include hh

theorem one_add_eq (W : SU N) : 1 + (h : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ) =
    ((h : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ)) *
      (1 + ((h⁻¹ : ℝ) : ℂ) • ((W⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ)) := by
  have hu : (W : Matrix (Fin N) (Fin N) ℂ) * ((W⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 :=
    mem_unitaryGroup_iff.mp W.2.1
  have hne : (h : ℂ) ≠ 0 := by exact_mod_cast (by linarith : h ≠ 0)
  rw [mul_add, mul_one, smul_mul_smul_comm, hu, add_comm]
  push_cast
  rw [mul_inv_cancel₀ hne, one_smul]

theorem det_one_add_eq (W : SU N) : (1 + (h : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ)).det =
    (h : ℂ) ^ N * (1 + ((h⁻¹ : ℝ) : ℂ) • ((W⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ)).det := by
  have hd : (W : Matrix (Fin N) (Fin N) ℂ).det = 1 := W.2.2
  rw [one_add_eq hh, det_mul, det_smul, Fintype.card_fin, hd, mul_one]

theorem inv_sq_ne_one : (h⁻¹) ^ 2 ≠ 1 := by
  have h1 : h⁻¹ < 1 := inv_lt_one_of_one_lt₀ hh
  have h0 : 0 < h⁻¹ := inv_pos.mpr (by linarith)
  nlinarith

theorem trace_eq (W : SU N) :
    ((h : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ) *
      (1 + (h : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace =
    N - (((h⁻¹ : ℝ) : ℂ) • ((W⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) *
      (1 + ((h⁻¹ : ℝ) : ℂ) • ((W⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace := by
  set X := (h : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ) with hX
  set Y := ((h⁻¹ : ℝ) : ℂ) • ((W⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) with hY
  have h1 : IsUnit (1 + X).det := (det_ne_zero (by nlinarith) W).isUnit
  have h2 : IsUnit (1 + Y).det := (det_ne_zero (inv_sq_ne_one hh) W⁻¹).isUnit
  have e : 1 + X = X * (1 + Y) := one_add_eq hh W
  have h3 : X * (1 + X)⁻¹ = (1 + Y)⁻¹ := by
    have h4 : X * (1 + Y) * (1 + X)⁻¹ = 1 := by rw [← e, mul_nonsing_inv _ h1]
    have h5 : X * (1 + Y) = (1 + Y) * X := by
      have : X * Y = Y * X := by
        have hu : (W : Matrix (Fin N) (Fin N) ℂ) * ((W⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) = 1 :=
          mem_unitaryGroup_iff.mp W.2.1
        have hu' : ((W⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ) * (W : Matrix (Fin N) (Fin N) ℂ) = 1 :=
          mem_unitaryGroup_iff'.mp W.2.1
        rw [hX, hY, smul_mul_smul_comm, smul_mul_smul_comm, hu, hu', mul_comm]
      rw [mul_add, add_mul, mul_one, one_mul, this]
    rw [h5, Matrix.mul_assoc] at h4
    exact (inv_eq_right_inv h4).symm
  have h6 : Y * (1 + Y)⁻¹ = 1 - (1 + Y)⁻¹ := by
    have : (1 + Y) * (1 + Y)⁻¹ = 1 := mul_nonsing_inv _ h2
    rw [add_mul, one_mul] at this
    exact eq_sub_of_add_eq' this
  rw [h3, h6, trace_sub, trace_one, Fintype.card_fin]
  ring

omit hh in
theorem continuous_z₁₁_integrand (N M : ℕ) {q : ℝ} (hq : q ^ 2 ≠ 1) :
    Continuous fun W : SU N ↦ (1 + (q : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ)).det ^ M *
      ((q : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ) *
        (1 + (q : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace := by
  have h0 : Continuous fun W : SU N ↦ (q : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ) :=
    continuous_subtype_val.const_smul (q : ℂ)
  have h1 : Continuous fun W : SU N ↦ 1 + (q : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ) :=
    continuous_const.add h0
  have h2 : Continuous fun W : SU N ↦ (1 + (q : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ))⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (h1.matrix_det.inv₀ fun W ↦ det_ne_zero hq W).smul h1.matrix_adjugate
  exact (h1.matrix_det.pow M).mul (h0.matrix_mul h2).matrix_trace

/-- Particles for `h` are holes for `1 / h`. -/
theorem z₀_inv (N M : ℕ) : z₀ N M h = (h : ℂ) ^ (N * M) * z₀ N M h⁻¹ := by
  have h1 := integral_inv_eq_self (μ := haar N)
    (fun W : SU N ↦ (1 + ((h⁻¹ : ℝ) : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ)).det ^ M)
  rw [z₀, z₀, ← h1, ← integral_const_mul]
  simp only [det_one_add_eq hh, mul_pow, pow_mul]

theorem z₁₁_inv (N M : ℕ) :
    z₁₁ N M h = (h : ℂ) ^ (N * M) * (N * z₀ N M h⁻¹ - z₁₁ N M h⁻¹) := by
  have h1 := integral_inv_eq_self (μ := haar N)
    (fun W : SU N ↦ (1 + ((h⁻¹ : ℝ) : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ)).det ^ M)
  have h2 := integral_inv_eq_self (μ := haar N)
    (fun W : SU N ↦ (1 + ((h⁻¹ : ℝ) : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ)).det ^ M *
      (((h⁻¹ : ℝ) : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ) *
        (1 + ((h⁻¹ : ℝ) : ℂ) • (W : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace)
  have c1 : Continuous fun W : SU N ↦
      (1 + ((h⁻¹ : ℝ) : ℂ) • ((W⁻¹ : SU N) : Matrix (Fin N) (Fin N) ℂ)).det ^ M :=
    ((continuous_const.add ((continuous_subtype_val.comp continuous_inv).const_smul
      ((h⁻¹ : ℝ) : ℂ))).matrix_det).pow M
  have c2 := (continuous_z₁₁_integrand N M (inv_sq_ne_one hh)).comp (continuous_inv (G := SU N))
  have h3 := integral_sub (DualWeights.integrable_of_continuous
    ((continuous_const (y := (N : ℂ))).mul c1))
    (DualWeights.integrable_of_continuous c2)
  simp only [Pi.mul_apply, Function.comp_apply] at h3
  rw [z₁₁, z₀, z₁₁, ← h1, ← h2, ← integral_const_mul, ← h3, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun W ↦ ?_)
  simp only [det_one_add_eq hh, trace_eq hh, mul_pow, pow_mul]
  ring

end ParticleHole

/-! ### The limit `N → ∞` -/

theorem tendsto_bound {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) (K : ℕ) :
    Tendsto (fun N : ℕ ↦ q ^ N * (N + 1 : ℝ) ^ K) atTop (𝓝 0) := by
  rcases h0.eq_or_lt with rfl | h0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with N hN
    rw [zero_pow hN, zero_mul]
  · have h := (tendsto_pow_const_mul_const_pow_of_abs_lt_one K (r := q)
      (by rwa [abs_of_pos h0])).comp (tendsto_add_atTop_nat 1)
    have h2 := h.const_mul q⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun N ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    rw [pow_succ]
    field_simp

/-- For `0 ≤ q < 1` the integral `z₀(q)` tends to `1`. -/
theorem tendsto_z₀_small (M : ℕ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Tendsto (fun N ↦ z₀ N M q) atTop (𝓝 1) := by
  have h : Tendsto (fun N ↦ ∑ A : Occupation N M, q ^ number A * weightOf A) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_bound h0 h1 (2 ^ M))
    filter_upwards [eventually_ne_atTop 0] with N hN
    exact abs_z₀_sub_one_le hN M h0 h1.le
  have h2 := (Complex.continuous_ofReal.tendsto 1).comp h
  rw [Complex.ofReal_one] at h2
  exact h2.congr fun N ↦ (z₀_eq N M q).symm

/-- For `0 ≤ q < 1` and `M ≥ 1` the integral `z₁₁(q) / N` tends to `0`. -/
theorem tendsto_z₁₁_small {M : ℕ} (hM : M ≠ 0) {q : ℝ} (h0 : 0 ≤ q) (h1 : q < 1) :
    Tendsto (fun N : ℕ ↦ z₁₁ N M q / N) atTop (𝓝 0) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (tendsto_bound h0 h1 (2 ^ M))
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have h2 := mul_z₁₁_eq N M (h := q) (by nlinarith)
  have h3 := congrArg norm h2
  rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs] at h3
  have h4 := abs_sum_number_le hN M h0 h1.le
  rw [← h3] at h4
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ hNpos]
  refine le_of_mul_le_mul_left (h4.trans (le_of_eq ?_)) hMpos
  ring

variable {h : ℝ} (hh : 1 < h)

include hh

/-- **Saturation at large `N_c`**: for `h > 1` and `M ≥ 1`, `z₁₁ / (N z₀) → 1`. -/
theorem tendsto_z₁₁_div {M : ℕ} (hM : M ≠ 0) :
    Tendsto (fun N : ℕ ↦ z₁₁ N M h / (N * z₀ N M h)) atTop (𝓝 1) := by
  have h0 : 0 ≤ h⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : h⁻¹ < 1 := inv_lt_one_of_one_lt₀ hh
  have a := tendsto_z₀_small M h0 h1
  have b := tendsto_z₁₁_small hM h0 h1
  have c := (a.sub b).div a one_ne_zero
  rw [sub_zero, div_one] at c
  refine c.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hne : (h : ℂ) ^ (N * M) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (by linarith : h ≠ 0))
  rw [Pi.div_apply, z₀_inv hh, z₁₁_inv hh, mul_left_comm (N : ℂ), mul_div_mul_left _ _ hne]
  by_cases hz : z₀ N M h⁻¹ = 0
  · simp [hz]
  · field_simp

/-- **The static pressure at large `N_c`**: `ln z₀ / N → M ln h`. -/
theorem tendsto_log_z₀ (M : ℕ) :
    Tendsto (fun N : ℕ ↦ Real.log (z₀ N M h).re / N) atTop (𝓝 (M * Real.log h)) := by
  have h0 : 0 ≤ h⁻¹ := inv_nonneg.mpr (by linarith)
  have h1 : h⁻¹ < 1 := inv_lt_one_of_one_lt₀ hh
  have a := (Complex.continuous_re.tendsto 1).comp (tendsto_z₀_small M h0 h1)
  rw [Complex.one_re] at a
  have b := (Real.continuousAt_log one_ne_zero).tendsto.comp a
  rw [Real.log_one] at b
  have c := (b.div_atTop tendsto_natCast_atTop_atTop).const_add (M * Real.log h)
  rw [add_zero] at c
  refine c.congr' ?_
  filter_upwards [eventually_ne_atTop 0, a.eventually_const_lt one_pos] with N hN hpos
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hp : 0 < h ^ (N * M) := pow_pos (by linarith) _
  have e : (z₀ N M h).re = h ^ (N * M) * (z₀ N M h⁻¹).re := by
    rw [z₀_inv hh, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  simp only [Function.comp_apply] at hpos ⊢
  rw [e, Real.log_mul hp.ne' hpos.ne', Real.log_pow]
  push_cast
  field_simp

/-! ### The free energy of the source to order `κ²` -/

/-- **The term of order `κ²` in the pressure** `a⁴ p`, from the free energy of arXiv:1908.03136,
equation `eq:free-energy`, second term: `-(6 N_f / N_c) (z₍₁₁₎ / z₀)²`. -/
noncomputable def pressureTwo (Nc Nf : ℕ) (h : ℝ) : ℂ :=
  -(6 * Nf / Nc) * (z₁₁ Nc (2 * Nf) h / z₀ Nc (2 * Nf) h) ^ 2

/-- **The limit of the source at order `κ²`**: for fixed `h₁ > 1` and `N_c → ∞` the coefficient of
`κ²` in the pressure, divided by `N_c`, tends to `-6 N_f`. For `N_f = 2` this is `-12`. -/
theorem tendsto_pressureTwo {Nf : ℕ} (hNf : Nf ≠ 0) :
    Tendsto (fun Nc : ℕ ↦ pressureTwo Nc Nf h / Nc) atTop (𝓝 (-(6 * Nf))) := by
  have a := ((tendsto_z₁₁_div hh (M := 2 * Nf) (by omega)).pow 2).const_mul (-(6 * (Nf : ℂ)))
  rw [one_pow, mul_one] at a
  refine a.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with N hN
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [pressureTwo]
  by_cases hz : z₀ N (2 * Nf) h = 0
  · simp [hz]
  · field_simp

/-- **The limit of the source at order `κ⁰`**: with `Nτ` time slices the static pressure
`ln z₀ / Nτ`, divided by `N_c`, tends to `2 N_f ln h₁ / Nτ`. -/
theorem tendsto_pressureZero (Nf Nt : ℕ) :
    Tendsto (fun Nc : ℕ ↦ Real.log (z₀ Nc (2 * Nf) h).re / Nt / Nc) atTop
      (𝓝 (2 * Nf * Real.log h / Nt)) := by
  have a := (tendsto_log_z₀ hh (2 * Nf)).div_const (Nt : ℝ)
  push_cast at a
  exact a.congr fun N ↦ div_right_comm _ _ _

end LGT.HeavyDense
