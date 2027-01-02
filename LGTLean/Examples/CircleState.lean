/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleLaw
import LGTLean.Examples.ClusteringGap
import LGTLean.Net.LevelCount
import LGTLean.Net.PottsTrace

/-!
# The ground state from the closed histories

Let `A = Σ_e a_e P_e + U` on the functions of finitely many variables, `P_e` the mean over the
variable `e`, `a_e > 0`, with the positive eigenvector `φ`.

* `LGT.CircleLaw.tendsto_sum_law`: for short steps the weight of the closed histories of the length
  `2 m` with a factor `F` of the configuration at the time zero tends to `Tr (F e^{2 m A})`.
* `LGT.CircleLaw.weight_le_of_circle`: **if the configuration of long closed histories at the time
  zero is in a set `S` with at most the part `ε` of the weight, then `S` has at most the part `ε` of
  the weight of `φ²`.** The largest eigenvalue is simple, since `φ` is positive.
-/

open Finset Function Filter Topology
open scoped Matrix Matrix.Norms.Operator

noncomputable section

namespace LGT.CircleLaw

open VariableRates

variable {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]

/-! ### The operator as a matrix -/

/-- The matrix of `Σ_e a_e P_e + U`. -/
def opMatrix (a : V → ℝ) (U : (V → X) → ℝ) : Matrix (V → X) (V → X) ℝ :=
  .of fun h h' ↦ op a U (Pi.single h' 1) h

theorem opMatrix_mulVec (a : V → ℝ) (U f : (V → X) → ℝ) : opMatrix a U *ᵥ f = op a U f := by
  funext h
  have h1 : ∀ h, f h = ∑ h', (Pi.single h' (1 : ℝ) : (V → X) → ℝ) h * f h' := fun h ↦ by
    simp [Pi.single_apply]
  have h2 : ∀ e, mean e f h = ∑ h', mean e (Pi.single h' (1 : ℝ)) h * f h' := fun e ↦ by
    simp only [mean, sum_mul, mul_assoc]
    rw [← mul_sum, sum_comm]
    congr 1
    exact sum_congr rfl fun g _ ↦ h1 _
  simp only [Matrix.mulVec, dotProduct, opMatrix, Matrix.of_apply, op, add_mul, sum_mul,
    sum_add_distrib, mul_assoc]
  rw [sum_comm, ← mul_sum, ← h1]
  congr 1
  exact sum_congr rfl fun e _ ↦ by rw [h2, mul_sum]

theorem opMatrix_isHermitian (a : V → ℝ) (U : (V → X) → ℝ) : (opMatrix a U).IsHermitian := by
  ext h h'
  rw [Matrix.conjTranspose_apply, star_trivial]
  have h1 := sum_mul_op a U (Pi.single h (1 : ℝ)) (Pi.single h' 1)
  simpa [Pi.single_apply, opMatrix] using h1.symm

theorem opMatrix_nonneg {a : V → ℝ} (ha : ∀ e, 0 ≤ a e) (U : (V → X) → ℝ) {h h' : V → X}
    (hne : h ≠ h') : 0 ≤ opMatrix a U h h' := by
  rw [opMatrix, Matrix.of_apply, op, Pi.single_eq_of_ne hne, mul_zero, add_zero]
  refine sum_nonneg fun e _ ↦ mul_nonneg (ha e) (mul_nonneg (by positivity)
    (sum_nonneg fun g _ ↦ ?_))
  rw [Pi.single_apply]
  split_ifs <;> norm_num

/-- **The largest eigenvalue is simple**, and its eigenfunction is a multiple of `φ`. -/
theorem exists_simple_top [Nonempty X] {a : V → ℝ} (ha : ∀ e, 0 < a e) {U φ : (V → X) → ℝ} {l : ℝ}
    (hφ : IsTop a U l φ) : ∃ i₀, (∀ i, i ≠ i₀ → (opMatrix_isHermitian a U).eigenvalues i <
      (opMatrix_isHermitian a U).eigenvalues i₀) ∧
        ∃ c : ℝ, ∀ h, (opMatrix_isHermitian a U).eigenfunction i₀ h = c * φ h := by
  set hM := opMatrix_isHermitian a U with hMd
  have hl : opMatrix a U *ᵥ φ = l • φ := by
    rw [opMatrix_mulVec]
    exact funext hφ.op_eq
  have h1 := LevelCount.eigenvalues_le_of_pos hM (fun h h' ↦ opMatrix_nonneg (fun e ↦ (ha e).le) U)
    hφ.pos hl
  -- an eigenfunction that is not orthogonal to `φ` has the eigenvalue `l`
  have h2 : ∃ i, ∑ h, hM.eigenfunction i h * φ h ≠ 0 := by
    by_contra! hno
    obtain ⟨h₀⟩ := (inferInstance : Nonempty (V → X))
    have h3 : φ h₀ = ∑ i, hM.eigenfunction i h₀ * ∑ h, hM.eigenfunction i h * φ h := by
      simp only [mul_sum]
      rw [sum_comm]
      simp only [← mul_assoc, ← sum_mul, hM.sum_eigenfunction_mul']
      simp
    simp only [hno, mul_zero, sum_const_zero] at h3
    exact (hφ.pos h₀).ne' h3
  have h3 : ∀ i, hM.eigenvalues i = l → ∃ c : ℝ, ∀ h, hM.eigenfunction i h = c * φ h :=
    fun i hi ↦ hφ.eq_mul ha fun h ↦ by
      have h4 := congrFun (hM.mulVec_eigenfunction i) h
      rwa [opMatrix_mulVec, hi] at h4
  obtain ⟨i₀, hi₀⟩ := h2
  have h4 : hM.eigenvalues i₀ = l := by
    have h5 := sum_mul_op a U φ (hM.eigenfunction i₀)
    have h6 := hM.mulVec_eigenfunction i₀
    rw [opMatrix_mulVec] at h6
    simp only [h6, hφ.op_eq, Pi.smul_apply, smul_eq_mul] at h5
    have h7 : hM.eigenvalues i₀ * ∑ h, hM.eigenfunction i₀ h * φ h =
        l * ∑ h, hM.eigenfunction i₀ h * φ h := by
      rw [mul_sum, mul_sum]
      refine (sum_congr rfl fun h _ ↦ ?_).trans (h5.trans (sum_congr rfl fun h _ ↦ ?_)) <;> ring
    exact mul_right_cancel₀ hi₀ h7
  refine ⟨i₀, fun i hi ↦ ?_, h3 i₀ h4⟩
  rw [h4]
  refine lt_of_le_of_ne (h1 i) fun h5 ↦ hi₀ ?_
  obtain ⟨c, hc⟩ := h3 i h5
  have h6 := hM.sum_eigenfunction_mul i i₀
  rw [ite_eq_right hi] at h6
  have h7 : c ≠ 0 := fun h0 ↦ by
    have h8 := hM.sum_eigenfunction_mul i i
    simp [hc, h0] at h8
  simp only [hc, mul_assoc, ← mul_sum] at h6
  rw [← (mul_eq_zero.1 h6).resolve_left h7]
  exact sum_congr rfl fun h _ ↦ mul_comm _ _

/-! ### Short steps -/

/-- The matrix of a short step. -/
def shortStep (a : V → ℝ) (U : (V → X) → ℝ) (s : ℝ) : Matrix (V → X) (V → X) ℝ :=
  stepMatrix (fun e ↦ s * (a e / Fintype.card X)) fun h ↦ Real.exp (s * U h)

theorem shortStep_apply (a : V → ℝ) (U : (V → X) → ℝ) (s : ℝ) (h h' : V → X) :
    shortStep a U s h h' = step a U s (Pi.single h' 1) h := by
  rw [shortStep, stepMatrix, Matrix.diagonal_mul, rateMatrix, Matrix.of_apply, step]
  simp [Pi.single_apply]

theorem hasDerivAt_shortStep (a : V → ℝ) (U : (V → X) → ℝ) :
    HasDerivAt (shortStep a U) (opMatrix a U) 0 := by
  refine hasDerivAt_pi.2 fun h ↦ hasDerivAt_pi.2 fun h' ↦ ?_
  simp only [shortStep_apply]
  exact hasDerivAt_step a U (Pi.single h' 1) h

theorem shortStep_zero (a : V → ℝ) (U : (V → X) → ℝ) : shortStep a U 0 = 1 := by
  ext h h'
  rw [shortStep_apply, step_zero, Matrix.one_apply, Pi.single_apply]

/-- The weight of the closed histories with a factor at the time zero. -/
theorem sum_law_mul {m r : ℕ} [NeZero m] [NeZero r] (a : V → ℝ) (U F : (V → X) → ℝ) (s : ℝ) :
    ∑ g : V × ZMod (2 * m * r) → X, law (fun e ↦ s * (a e / Fintype.card X))
      (fun h ↦ Real.exp (s * U h)) g * F (conf g 0) =
        ∑ h, F h * (shortStep a U s ^ (2 * m * r)) h h := by
  have hR : 1 < 2 * m * r := by
    have h1 := NeZero.pos m
    have h2 := NeZero.pos r
    nlinarith
  have hW : ∀ h : V → X, 0 < Real.exp (s * U h) := fun h ↦ Real.exp_pos _
  have h1 := sum_law_two (ℓ := m) (r := r) hW (fun e ↦ s * (a e / Fintype.card X)) F (fun _ ↦ 1)
    one_pos hR
  rw [← trace_stepMatrix_eq hW, show (Matrix.diagonal fun _ : V → X ↦ (1 : ℝ)) = 1 from
    Matrix.diagonal_one, Matrix.mul_one, Matrix.mul_assoc, ← pow_add, Nat.add_sub_cancel' hR.le]
    at h1
  simp only [mul_one] at h1
  rw [h1, Matrix.trace]
  exact sum_congr rfl fun h _ ↦ by rw [Matrix.diag_apply, Matrix.diagonal_mul]; rfl

/-- **The limit of short steps.** -/
theorem tendsto_sum_law [Nonempty X] (m : ℕ) (a : V → ℝ) (U F : (V → X) → ℝ) :
    Tendsto (fun n : ℕ ↦ ∑ h, F h * (shortStep a U (((n : ℝ) + 1)⁻¹) ^ (2 * m * (n + 1))) h h)
      atTop (𝓝 (∑ h, F h * NormedSpace.exp (((2 * m : ℕ) : ℝ) • opMatrix a U) h h)) := by
  have h1 := PottsTrace.tendsto_pow_exp (shortStep_zero a U) (hasDerivAt_shortStep a U) (2 * m)
  refine tendsto_finsetSum _ fun h _ ↦ Tendsto.const_mul _ ?_
  exact ((continuous_id.matrix_elem h h).tendsto _).comp h1

open scoped Classical in
/-- **The ground state and the closed histories.** -/
theorem weight_le_of_circle [Nonempty X] {a : V → ℝ} (ha : ∀ e, 0 < a e) {U φ : (V → X) → ℝ}
    {l ε : ℝ} (hφ : IsTop a U l φ) (S : (V → X) → Prop) {m₀ : ℕ}
    (H : ∀ m, m₀ ≤ m → ∀ [NeZero m], ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
      (∑ g : V × ZMod (2 * m * r) → X, if S (conf g 0) then
        law (fun e ↦ (r : ℝ)⁻¹ * (a e / Fintype.card X)) (fun h ↦ Real.exp ((r : ℝ)⁻¹ * U h)) g
          else 0) ≤
        ε * ∑ g : V × ZMod (2 * m * r) → X,
          law (fun e ↦ (r : ℝ)⁻¹ * (a e / Fintype.card X)) (fun h ↦ Real.exp ((r : ℝ)⁻¹ * U h)) g) :
    ∑ h with S h, φ h ^ 2 ≤ ε * ∑ h, φ h ^ 2 := by
  set hM := opMatrix_isHermitian a U with hMd
  set F : (V → X) → ℝ := fun h ↦ if S h then 1 else 0 with hF
  -- the traces
  have h1 : ∀ m, max m₀ 1 ≤ m → ∑ h, F h * NormedSpace.exp (((2 * m : ℕ) : ℝ) • opMatrix a U) h h ≤
      ε * ∑ h, 1 * NormedSpace.exp (((2 * m : ℕ) : ℝ) • opMatrix a U) h h := fun m hm ↦ by
    have : NeZero m := ⟨by have := (le_max_right _ _).trans hm; omega⟩
    refine le_of_tendsto_of_tendsto (tendsto_sum_law m a U F)
      ((tendsto_sum_law m a U fun _ ↦ 1).const_mul ε) ?_
    filter_upwards [(tendsto_add_atTop_nat 1).eventually (H m ((le_max_left _ _).trans hm))]
      with n hn
    have h2 := hn
    have h3 : (((n + 1 : ℕ) : ℝ))⁻¹ = ((n : ℝ) + 1)⁻¹ := by push_cast; rfl
    rw [h3] at h2
    rw [← sum_law_mul (m := m) (r := n + 1), ← sum_law_mul (m := m) (r := n + 1)]
    simp only [hF, mul_one, mul_ite, mul_zero]
    exact h2
  obtain ⟨i₀, h2, c, hc⟩ := exists_simple_top ha hφ
  have h3 : ∀ F : (V → X) → ℝ, Tendsto (fun m : ℕ ↦ ∑ h, F h *
      (Real.exp (-((2 * m : ℕ) * hM.eigenvalues i₀)) *
        NormedSpace.exp (((2 * m : ℕ) : ℝ) • opMatrix a U) h h)) atTop
          (𝓝 (∑ h, F h * (hM.eigenfunction i₀ h * hM.eigenfunction i₀ h))) := fun F ↦
    tendsto_finsetSum _ fun h _ ↦ ((tendsto_exp_mul_exp hM h2 h h).comp
      (tendsto_id.const_mul_atTop' two_pos)).const_mul _
  have h4 := le_of_tendsto_of_tendsto (h3 F) ((h3 fun _ ↦ 1).const_mul ε)
    (by
      filter_upwards [eventually_ge_atTop (max m₀ 1)] with m hm
      have h5 := mul_le_mul_of_nonneg_left (h1 m hm)
        (Real.exp_pos (-((2 * m : ℕ) * hM.eigenvalues i₀))).le
      refine le_trans (le_of_eq ?_) (h5.trans (le_of_eq ?_))
      · rw [mul_sum]
        exact sum_congr rfl fun h _ ↦ by ring
      · rw [mul_left_comm, mul_sum]
        congr 1
        exact sum_congr rfl fun h _ ↦ by ring)
  have hc0 : 0 < c ^ 2 := by
    have h5 : c ≠ 0 := fun h0 ↦ by
      have h8 := hM.sum_eigenfunction_mul i₀ i₀
      simp [hc, h0] at h8
    positivity
  have h5 : ∀ F : (V → X) → ℝ, ∑ h, F h * (hM.eigenfunction i₀ h * hM.eigenfunction i₀ h) =
      c ^ 2 * ∑ h, F h * φ h ^ 2 := fun F ↦ by
    rw [mul_sum]
    exact sum_congr rfl fun h _ ↦ by rw [hc]; ring
  rw [h5, h5, mul_left_comm] at h4
  have h6 := le_of_mul_le_mul_left h4 hc0
  simpa [hF, sum_filter] using h6

end LGT.CircleLaw

end
