/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Isometry
import LGTLean.Net.ProductFormula.DrivenUnbounded

/-!
# Symmetries of time-dependent Hamiltonians and of their product formulas

Let `H(s) = ω(s) + B(s)` with a time-dependent real function `ω(s)` of the configurations, bounded
or not, and bounded self-adjoint operators `B(s)`. A bounded operator `C` that connects only
configurations with equal `ω(s)`, and commutes with every `B(s)`, maps the solutions of the
Schrödinger equation to solutions (`ManyBody.IsDrivenSolution.map`). The kernel of `C` is therefore
preserved (`ManyBody.IsDrivenSolution.map_eq_zero`), without an assumption on the domains.

For `H(s) = ∑_i f_i(s) E_i + ∑_a β_a(s) T_a` let `A` be a bounded operator that commutes with every
`E_i` and `T_a`. It commutes with the product formulas of
`LGTLean/Net/ProductFormula/DrivenUnbounded.lean`
(`ManyBody.WeightedSteps.extendL2_drivenFormula_apply`), and the exact solution and the formula
preserve every eigenspace of `A` (`ManyBody.WeightedSteps.extendL2_drivenSolution_eq_smul`,
`ManyBody.WeightedSteps.extendL2_drivenFormula_eq_smul`). There is no error in the steps: a
symmetry of every term is a symmetry of the simulation, whatever the coefficients are.

These statements mention no gauge theory and belong in QICLean. They are not taken from a source.
-/

open LGT MeasureTheory ProductFormula
open scoped lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-! ### Solutions -/

section Solution

variable {ω : ℝ → κ → ℝ} {W : κ → ℝ} {B : ℝ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {x : ℓ²(κ, ℂ)}
  {ψ : ℝ → ℓ²(κ, ℂ)} {β : ℝ} (hω : ∀ k, AEStronglyMeasurable (fun s ↦ ω s k) volume)
  (hW : ∀ s k, |ω s k| ≤ W k)
  (hB : ∀ z : ℝ → ℓ²(κ, ℂ), Continuous z → AEStronglyMeasurable (fun s ↦ B s (z s)) volume)
  (hβ : ∀ s, ‖B s‖ ≤ β) {C : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  (hC : ∀ s k j, C (toL2 b (b k)) j ≠ 0 → ω s j = ω s k)

include hC in
/-- An operator that connects only configurations with equal energies commutes with the phases. -/
theorem map_drivenPhase_apply (t : ℝ) (y : ℓ²(κ, ℂ)) :
    C (drivenPhase ω t y) = drivenPhase ω t (C y) := by
  have h1 : C ∘L (drivenPhase ω t).toContinuousLinearMap =
      (drivenPhase ω t).toContinuousLinearMap ∘L C := clm_ext_basis b fun k ↦ by
    have h2 : drivenPhase ω t (toL2 b (b k)) =
        Complex.exp ((∫ s in (0 : ℝ)..t, ω s k : ℝ) * Complex.I) • toL2 b (b k) :=
      lp.ext (funext fun j ↦ by
        rw [drivenPhase_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, toL2_apply, b.repr_self]
        by_cases hj : k = j
        · rw [hj]
        · rw [Finsupp.single_eq_of_ne (Ne.symm hj), mul_zero, mul_zero])
    refine lp.ext (funext fun j ↦ ?_)
    change C (drivenPhase ω t (toL2 b (b k))) j = drivenPhase ω t (C (toL2 b (b k))) j
    rw [h2, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, drivenPhase_apply]
    by_cases hj : C (toL2 b (b k)) j = 0
    · rw [hj, mul_zero, mul_zero]
    · simp only [hC _ k j hj]
  exact DFunLike.congr_fun h1 y

include hω hW hB hβ hC

/-- **A symmetry maps solutions to solutions.** -/
theorem IsDrivenSolution.map (h : IsDrivenSolution ω B x ψ) (hCB : ∀ s, Commute C (B s)) :
    IsDrivenSolution ω B (C x) fun t ↦ C (ψ t) := by
  have hCc : Continuous fun t ↦ C (ψ t) := C.continuous.comp h.continuous
  have hu : Continuous fun s ↦ β * ‖C (ψ s)‖ := continuous_const.mul hCc.norm
  have hgu : ∀ s, ‖drivenPhase ω s (B s (C (ψ s)))‖ ≤ β * ‖C (ψ s)‖ := fun s ↦
    ((drivenPhase ω s).norm_map _).trans_le ((B s).le_of_opNorm_le (hβ s) _)
  have hgm : AEStronglyMeasurable (fun s ↦ drivenPhase ω s (B s (C (ψ s)))) volume :=
    aestronglyMeasurable_drivenPhase_comp hω hW (hB _ hCc)
  have hc : ∀ s, C (drivenPhase ω s (B s (ψ s))) = drivenPhase ω s (B s (C (ψ s))) := fun s ↦ by
    rw [map_drivenPhase_apply hC]
    exact congrArg _ (DFunLike.congr_fun (hCB s).eq (ψ s))
  -- the equation in the frame of the phases
  have h1 : ∀ t, drivenPhase ω t (C (ψ t)) =
      C x - Complex.I • ∫ s in (0 : ℝ)..t, drivenPhase ω s (B s (C (ψ s))) := fun t ↦ by
    have hi : IntervalIntegrable (fun s ↦ drivenPhase ω s (B s (ψ s))) volume 0 t :=
      intervalIntegrable_of_norm_le
        (aestronglyMeasurable_drivenPhase_comp hω hW (hB ψ h.continuous))
        (continuous_const.mul h.continuous.norm) (fun s ↦
          ((drivenPhase ω s).norm_map _).trans_le ((B s).le_of_opNorm_le (hβ s) _)) _ _
    rw [← map_drivenPhase_apply hC, h.phase_eq hω hW hB hβ, map_sub, map_smul,
      ← C.intervalIntegral_comp_comm hi]
    simp only [hc]
  refine ⟨hCc, fun k t ↦ ?_⟩
  have h2 := drivenPhase_apply_eq (ω := fun _ _ ↦ 0) (W := fun _ ↦ 0) (ω' := fun s k ↦ -ω s k)
    (W' := W) (x := C x) (fun _ ↦ aestronglyMeasurable_const) (fun _ _ ↦ by simp)
    (fun k ↦ (hω k).neg) (fun s k ↦ (abs_neg _).trans_le (hW s k))
    (continuous_drivenPhase_comp hω hW hCc) hgm hu hgu (fun k t ↦ by
      have hi : IntervalIntegrable (fun s ↦ drivenPhase ω s (B s (C (ψ s)))) volume 0 t :=
        intervalIntegrable_of_norm_le hgm hu hgu _ _
      have h3 := (lp.evalCLM ℂ (fun _ : κ ↦ ℂ) 2 k).intervalIntegral_comp_comm hi
      change ∫ s in (0 : ℝ)..t, drivenPhase ω s (B s (C (ψ s))) k =
        (∫ s in (0 : ℝ)..t, drivenPhase ω s (B s (C (ψ s)))) k at h3
      simp only [Complex.ofReal_zero, zero_mul, zero_add]
      rw [h3, h1]
      rfl) k t
  simpa only [drivenPhase_neg_apply, zero_sub, neg_neg] using h2

/-- **The kernel of a symmetry is preserved.** -/
theorem IsDrivenSolution.map_eq_zero (hs : ∀ s, IsSelfAdjoint (B s))
    (h : IsDrivenSolution ω B x ψ) (hCB : ∀ s, Commute C (B s)) (hx : C x = 0) (t : ℝ) :
    C (ψ t) = 0 := by
  rw [← norm_eq_zero, (h.map hω hW hB hβ hC hCB).norm_eq hω hW hB hβ hs, hx, norm_zero]

end Solution

/-! ### Product formulas -/

theorem UnitaryFlow.map_drivenFormula_apply {F K : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] {W : ℕ → K → UnitaryFlow F} {C : F →L[ℂ] F}
    (h : ∀ n k t x, C (W n k t x) = W n k t (C x)) (l : List (ℝ × K)) (τ : ℝ) (N : ℕ) (x : F) :
    C (UnitaryFlow.drivenFormula W l τ N x) = UnitaryFlow.drivenFormula W l τ N (C x) := by
  have h1 : ∀ n x, C (UnitaryFlow.formula (W n) l τ x) = UnitaryFlow.formula (W n) l τ (C x) := by
    intro n
    induction l with
    | nil => exact fun _ ↦ rfl
    | cons a l ih => exact fun x ↦ (ih _).trans (congrArg _ (h n a.2 (τ * a.1) x))
  induction N with
  | zero => rfl
  | succ N ih => exact (h1 N _).trans (congrArg _ ih)

namespace WeightedSteps

variable {I τ : Type*} {T : τ → Module.End ℂ M} {c : τ → ℝ} {E w : I → κ → ℝ} {η : I → ℝ}
  {r : I → Finset τ} {rel : τ → τ → Prop} (h : WeightedSteps b T c E w η r rel) [Fintype I]
  [Fintype τ] {D : I → Module.End ℂ M} (hD : ∀ i k, D i (b k) = (E i k : ℂ) • b k)
  {A : Module.End ℂ M} {C : ℝ} (hA : IsL2Bounded b A C) (hAD : ∀ i, Commute A (D i))
  (hAT : ∀ a, Commute A (T a))
include h hD hA hAD hAT

omit h [Fintype I] [Fintype τ] hAT in
private theorem energy_eq {i : I} {k j : κ} (hj : extendL2 b A (toL2 b (b k)) j ≠ 0) :
    E i j = E i k := by
  rw [extendL2_toL2 hA, toL2_apply] at hj
  have hDj : ∀ y : M, b.repr (D i y) j = E i j * b.repr y j := fun y ↦ by
    have h1 : D i = diagonalEnd b fun k ↦ (E i k : ℂ) :=
      b.ext fun k ↦ by rw [hD, diagonalEnd_basis]
    rw [h1, repr_diagonalEnd]
  have h2 := congrArg (fun y ↦ b.repr y j) (LinearMap.congr_fun (hAD i).eq (b k))
  simp only [mul_apply_eq_comp, hD, map_smul, Finsupp.smul_apply, smul_eq_mul, hDj] at h2
  exact Complex.ofReal_injective (mul_right_cancel₀ hj h2).symm

omit hA hAD hAT in
/-- **The unitary groups of the parts exist**, for all real coefficients. -/
theorem exists_isGeneratedBy_part {K : Type*} [DecidableEq K] (grpD : I → K) (grp : τ → K)
    (f : ℕ → I → ℝ) (β : ℕ → τ → ℝ) : ∃ W : ℕ → K → UnitaryFlow ℓ²(κ, ℂ), ∀ n k,
      IsGeneratedBy b (W n k) (∑ i with grpD i = k, (f n i : ℂ) • D i +
        ∑ a with grp a = k, (β n a : ℂ) • T a) := by
  refine ⟨_, fun n k ↦ (ManyBody.existsUnique_isGeneratedBy
    (ω := fun j ↦ ∑ i with grpD i = k, f n i * E i j) (fun j ↦ ?_)
    (IsL2Bounded.sum {a | grp a = k} fun a _ ↦ (h.bounded a).smul (β n a : ℂ))
    fun x y ↦ ?_).exists.choose_spec⟩
  · simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, hD, smul_smul,
      ← Finset.sum_smul, Complex.ofReal_sum, Complex.ofReal_mul]
  · simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, map_smulₛₗ,
      h.symm, Complex.conj_ofReal]

section Formula

variable {K : Type*} [DecidableEq K] (grpD : I → K) (grp : τ → K) {f : I → ℝ → ℝ} {β : τ → ℝ → ℝ}
  {σ : ℝ} {W : ℕ → K → UnitaryFlow ℓ²(κ, ℂ)}
  (hW : ∀ n k, IsGeneratedBy b (W n k)
    (∑ i with grpD i = k, ((stepMean (f i) σ n : ℝ) : ℂ) • D i +
      ∑ a with grp a = k, ((stepMean (β a) σ n : ℝ) : ℂ) • T a)) (l : List (ℝ × K)) (N : ℕ)
include hW

/-- **A symmetry of every term commutes with every step of the formula.** -/
theorem extendL2_drivenFormula_apply (x : ℓ²(κ, ℂ)) :
    extendL2 b A (UnitaryFlow.drivenFormula W l σ N x) =
      UnitaryFlow.drivenFormula W l σ N (extendL2 b A x) := by
  refine UnitaryFlow.map_drivenFormula_apply (fun n k t x ↦ ?_) l σ N x
  -- the unitary group of a part gives the solutions of its Schrödinger equation
  set T' : Module.End ℂ M := ∑ a with grp a = k, ((stepMean (β a) σ n : ℝ) : ℂ) • T a with hT'
  set ω : κ → ℝ := fun j ↦ ∑ i with grpD i = k, stepMean (f i) σ n * E i j with hω
  have hTb := IsL2Bounded.sum {a | grp a = k} fun a _ ↦
    (h.bounded a).smul ((stepMean (β a) σ n : ℝ) : ℂ)
  have hTs : ∀ x y, basisInner b (T' x) y = basisInner b x (T' y) := fun x y ↦ by
    simp only [hT', LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, map_smulₛₗ,
      h.symm, Complex.conj_ofReal]
  have hsol := (hW n k).isDrivenSolution (ω := ω) (A := T') (fun j ↦ by
    simp only [hω, hT', LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, hD,
      smul_smul, ← Finset.sum_smul, Complex.ofReal_sum, Complex.ofReal_mul]) hTb hTs
  have hm : ∀ k, AEStronglyMeasurable (fun _ : ℝ ↦ ω k) volume := fun _ ↦
    aestronglyMeasurable_const
  have hB : ∀ z : ℝ → ℓ²(κ, ℂ), Continuous z →
      AEStronglyMeasurable (fun s ↦ extendL2 b T' (z s)) volume := fun z hz ↦
    ((extendL2 b T').continuous.comp hz).aestronglyMeasurable
  exact congrFun (((hsol x).map (b := b) (W := fun k ↦ |ω k|) hm (fun _ _ ↦ le_rfl) hB
    (fun _ ↦ le_rfl) (fun _ k j hj ↦ Finset.sum_congr rfl fun i _ ↦ by
      rw [energy_eq hD hA hAD hj]) fun _ ↦ commute_extendL2 hA hTb
        (Commute.sum_right _ _ _ fun a _ ↦ (hAT a).smul_right _)).unique hm (fun _ _ ↦ le_rfl) hB
          (fun _ ↦ le_rfl) (fun _ ↦ isSelfAdjoint_extendL2 hTb hTs) (hsol _)) t

/-- **The formula preserves the eigenspaces of a symmetry.** -/
theorem extendL2_drivenFormula_eq_smul {x : ℓ²(κ, ℂ)} {z : ℂ} (hx : extendL2 b A x = z • x) :
    extendL2 b A (UnitaryFlow.drivenFormula W l σ N x) =
      z • UnitaryFlow.drivenFormula W l σ N x := by
  rw [h.extendL2_drivenFormula_apply hD hA hAD hAT grpD grp hW, hx, map_smul]

end Formula

section Solution

variable {f : I → ℝ → ℝ} {β : τ → ℝ → ℝ} (hfm : ∀ i, AEStronglyMeasurable (f i) volume)
  (hf : ∀ i s, |f i s| ≤ 1) (hβm : ∀ a, AEStronglyMeasurable (β a) volume)
  (hβ : ∀ a s, |β a s| ≤ 1)
include hfm hf hβm hβ

omit hD hA hAD hAT in
/-- The conditions of the general theorems on solutions. -/
private theorem regular : (∀ k, AEStronglyMeasurable (fun s ↦ ∑ i, f i s * E i k) volume) ∧
    (∀ s k, |∑ i, f i s * E i k| ≤ ∑ i, |E i k|) ∧
    (∀ z : ℝ → ℓ²(κ, ℂ), Continuous z →
      AEStronglyMeasurable (fun s ↦ (∑ a, β a s • extendL2 b (T a)) (z s)) volume) ∧
    (∀ s, ‖∑ a, β a s • extendL2 b (T a)‖ ≤ ∑ a, ‖extendL2 b (T a)‖) ∧
    ∀ s, IsSelfAdjoint (∑ a, β a s • extendL2 b (T a)) := by
  refine ⟨fun k ↦ Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ (hfm i).mul_const _,
    fun s k ↦ (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_),
    fun y hy ↦ ?_, fun s ↦ norm_sum_le_of_le _ fun a _ ↦
      (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (hβ a s)),
    fun s ↦ isSelfAdjoint_sum _ fun a _ ↦ isSelfAdjoint_real_smul (h.isSelfAdjoint_term a) _⟩
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hf i s)
  · simp only [_root_.sum_apply]
    exact Finset.aestronglyMeasurable_fun_sum _ fun a _ ↦ (hβm a).smul
      ((extendL2 b (T a)).continuous.comp hy).aestronglyMeasurable

variable {x : ℓ²(κ, ℂ)} {ψ : ℝ → ℓ²(κ, ℂ)} (hψ : IsDrivenSolution (fun s k ↦ ∑ i, f i s * E i k)
  (fun s ↦ ∑ a, β a s • extendL2 b (T a)) x ψ)
include hψ

omit hD hA hAD hAT in
/-- **Uniqueness of the solution** for measurable coefficients. -/
theorem isDrivenSolution_unique {ψ' : ℝ → ℓ²(κ, ℂ)} (hψ' : IsDrivenSolution
    (fun s k ↦ ∑ i, f i s * E i k) (fun s ↦ ∑ a, β a s • extendL2 b (T a)) x ψ') : ψ = ψ' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.regular hfm hf hβm hβ
  exact hψ.unique h1 h2 h3 h4 h5 hψ'

/-- **The solution preserves the eigenspaces of a symmetry**, for measurable coefficients. -/
theorem extendL2_drivenSolution_eq_smul {z : ℂ} (hx : extendL2 b A x = z • x) (t : ℝ) :
    extendL2 b A (ψ t) = z • ψ t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h.regular hfm hf hβm hβ
  have key := hψ.map_eq_zero (b := b) (C := extendL2 b A - z • 1) h1 h2 h3 h4 (fun s k j hj ↦ ?_) h5
    (fun s ↦ ?_) (by simp [hx]) t
  · simpa [sub_eq_zero] using key
  · by_cases hkj : j = k
    · rw [hkj]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [energy_eq hD hA hAD fun h0 ↦ hj ?_]
      have h1 : toL2 b (b k) j = 0 := by
        rw [toL2_apply, b.repr_self, Finsupp.single_eq_of_ne hkj]
      change extendL2 b A (toL2 b (b k)) j - z * toL2 b (b k) j = 0
      rw [h0, h1, mul_zero, sub_zero]
  · refine Commute.sum_right _ _ _ fun a _ ↦ Commute.smul_right ?_ _
    exact (commute_extendL2 hA (h.bounded a) (hAT a)).sub_left
      ((Commute.one_left _).smul_left _)

end Solution

end WeightedSteps

end ManyBody

end
