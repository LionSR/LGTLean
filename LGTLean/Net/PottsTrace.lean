/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PathTrace

/-!
# Traces of the quantum Potts model as limits of sums over spins in space and time

Spins `s x ∈ K`, `K` a finite abelian group with `q` elements, at the vertices `x ∈ X` of a finite
graph with the bonds `e ∈ F` from `src e` to `dst e`, and twists `c e ∈ K`. The matrices

* `LGT.PottsTrace.bondSum`: `Σ_e 1{s_{src e} c_e = s_{dst e}}`, a diagonal matrix, and
* `LGT.PottsTrace.siteSum`: `Σ_x E_x`, `E_x` the mean over the value of the spin `x`

are the two parts of the Potts model with twists, `-H = α · bondSum + β · siteSum` up to a constant.

* `LGT.PottsTrace.tendsto_pow_exp`: if `F(0) = 1` and `F'(0) = X`, then `F(1/n)^{k n} → e^{k X}`.
* `LGT.PottsTrace.tendsto_trace`: `tr(φ e^{k (α bondSum + β siteSum)})` is the limit for `n → ∞` of
  the sums over the spins `s_{i, x}`, `i ∈ ℤ/(k n)`, with the weight `φ(s_0)` times the product of
  `1 + (α/n) 1{s_{i, src e} c_e = s_{i, dst e}}` over the bonds in space and of
  `1{s_{i, x} = s_{i+1, x}} + β/(q n)` over those in time.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Filter Matrix
open scoped Topology Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.PottsTrace

/-! ### Small time steps -/

/-- **Products of many factors close to one.** -/
theorem tendsto_pow_exp {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
    [NormOneClass 𝔸] {F : ℝ → 𝔸} {X : 𝔸} (h0 : F 0 = 1) (hF : HasDerivAt F X 0) (k : ℕ) :
    Tendsto (fun m : ℕ ↦ F (((m : ℝ) + 1)⁻¹) ^ (k * (m + 1))) atTop
      (𝓝 (NormedSpace.exp ((k : ℝ) • X))) := by
  let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
  set R := ‖X‖ + 1 with hR
  have hR0 : 0 < R := by positivity
  have hE : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • X)) X 0 := by
    have := hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
    simpa using this
  have ht : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hpos : ∀ m : ℕ, (0 : ℝ) < ((m : ℝ) + 1)⁻¹ := fun m ↦ by positivity
  -- the difference is of higher order
  have h1 := (hF.sub hE).isLittleO
  simp only [h0, zero_smul, NormedSpace.exp_zero, sub_self, sub_zero, smul_zero, Pi.sub_apply]
    at h1
  have hbound : ∀ {f : ℝ → 𝔸}, f 0 = 1 → HasDerivAt f X 0 →
      ∀ᶠ t in 𝓝 (0 : ℝ), ‖f t‖ ≤ Real.exp (R * |t|) := fun {f} hf0 hf ↦ by
    have h2 := (hf.isLittleO.def one_pos)
    filter_upwards [h2] with t h2
    rw [hf0, sub_zero, one_mul, Real.norm_eq_abs] at h2
    have h3 : ‖f t‖ ≤ ‖f t - 1 - t • X‖ + ‖(1 : 𝔸)‖ + ‖t • X‖ := by
      calc ‖f t‖ = ‖(f t - 1 - t • X) + 1 + t • X‖ := by congr 1; abel
        _ ≤ _ := norm_add₃_le
    rw [norm_one, norm_smul, Real.norm_eq_abs] at h3
    refine (h3.trans ?_).trans (Real.add_one_le_exp _)
    rw [hR]
    nlinarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hexp : ∀ m : ℕ, NormedSpace.exp ((k : ℝ) • X) =
      NormedSpace.exp ((((m : ℝ) + 1)⁻¹) • X) ^ (k * (m + 1)) := fun m ↦ by
    rw [← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 2
    push_cast
    field_simp
  have hmain : ∀ ε > 0, ∀ᶠ m : ℕ in atTop,
      ‖F (((m : ℝ) + 1)⁻¹) ^ (k * (m + 1)) - NormedSpace.exp ((k : ℝ) • X)‖ ≤
        k * Real.exp (R * k) * ε := fun ε hε ↦ by
    filter_upwards [ht.eventually (h1.def hε), ht.eventually (hbound h0 hF),
      ht.eventually (hbound (by simp) hE)] with m h2 h3 h4
    set t := ((m : ℝ) + 1)⁻¹ with htdef
    rw [abs_of_pos (hpos m)] at h3 h4
    rw [Real.norm_of_nonneg (hpos m).le] at h2
    rw [hexp m]
    refine (ProductFormula.norm_pow_sub_pow_le h3 h4 _).trans ?_
    have h5 : ((k * (m + 1) : ℕ) : ℝ) * t = k := by
      rw [htdef]
      push_cast
      field_simp
    have h6 : Real.exp (R * t) ^ (k * (m + 1) - 1) ≤ Real.exp (R * k) := by
      rw [← Real.exp_natCast_mul, Real.exp_le_exp]
      calc ((k * (m + 1) - 1 : ℕ) : ℝ) * (R * t) ≤ ((k * (m + 1) : ℕ) : ℝ) * (R * t) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.sub_le _ _))
              (mul_nonneg hR0.le (hpos m).le)
        _ = R * (((k * (m + 1) : ℕ) : ℝ) * t) := by ring
        _ = R * k := by rw [h5]
    calc _ ≤ ((k * (m + 1) : ℕ) : ℝ) * Real.exp (R * k) * (ε * t) := by
          gcongr
      _ = (((k * (m + 1) : ℕ) : ℝ) * t) * Real.exp (R * k) * ε := by ring
      _ = _ := by rw [h5]
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hC : 0 < (k : ℝ) * Real.exp (R * k) + 1 := by positivity
  obtain ⟨m₀, h⟩ := eventually_atTop.1 (hmain (ε / (k * Real.exp (R * k) + 1)) (div_pos hε hC))
  refine ⟨m₀, fun m hm ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine (h m hm).trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ hC]
  nlinarith

/-- A matrix-valued function is differentiable if its elements are. -/
theorem hasDerivAt_matrix {Y : Type*} [Fintype Y] [DecidableEq Y] {F : ℝ → Matrix Y Y ℝ}
    {X : Matrix Y Y ℝ} {t : ℝ} (h : ∀ i j, HasDerivAt (fun t ↦ F t i j) (X i j) t) :
    HasDerivAt F X t := by
  have h1 : F = fun t ↦ ∑ i, ∑ j, F t i j • Matrix.single i j (1 : ℝ) := by
    funext t
    conv_lhs => rw [matrix_eq_sum_single (F t)]
    simp
  have h2 : X = ∑ i, ∑ j, X i j • Matrix.single i j (1 : ℝ) := by
    conv_lhs => rw [matrix_eq_sum_single X]
    simp
  rw [h1, h2]
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ (h i j).smul_const _

/-- **A trace as a sum over closed paths.** -/
theorem trace_diagonal_mul_pow {Y : Type*} [Fintype Y] [DecidableEq Y] (φ : Y → ℝ)
    (M : Matrix Y Y ℝ) {T : ℕ} [NeZero T] : (diagonal φ * M ^ T).trace =
      ∑ s : ZMod T → Y, φ (s 0) * ∏ i, M (s i) (s (i + 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne T)
  change _ = ∑ s : Fin (n + 1) → Y, φ (s 0) * ∏ i, M (s i) (s (i + 1))
  rw [trace]
  simp only [diag_apply, diagonal_mul, pow_succ_apply_eq_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [sum_eq_single (s 0) (fun y _ hy ↦ by rw [ite_eq_right hy.symm, mul_zero])
    fun h ↦ (h (mem_univ _)).elim, ite_eq_left rfl, Fin.prod_univ_castSucc]
  congr 2
  · exact prod_congr rfl fun i _ ↦ by rw [Fin.coeSucc_eq_succ]
  · rw [Fin.last_add_one]

/-! ### The matrices of the Potts model -/

variable {X F K : Type*} [Fintype X] [DecidableEq X] [Fintype F] [CommGroup K] [Fintype K]
  [DecidableEq K] (src dst : F → X) (c : F → K)

/-- The indicator function of `s_{src e} c_e = s_{dst e}`. -/
def bondInd (e : F) (s : X → K) : ℝ := if s (src e) * c e = s (dst e) then 1 else 0

/-- The part of the bonds. -/
def bondSum : Matrix (X → K) (X → K) ℝ := diagonal fun s ↦ ∑ e, bondInd src dst c e s

/-- The sum over the vertices of the means over one spin. -/
def siteSum (X K : Type*) [Fintype X] [DecidableEq X] [Fintype K] [DecidableEq K] :
    Matrix (X → K) (X → K) ℝ :=
  .of fun s s' ↦ ∑ v, (Fintype.card K : ℝ)⁻¹ * ∏ u ∈ univ.erase v, if s u = s' u then 1 else 0

/-- One step in time. -/
def stepMatrix (u w : ℝ) : Matrix (X → K) (X → K) ℝ :=
  .of fun s s' ↦ (∏ e, (1 + u * bondInd src dst c e s)) *
    ∏ v, ((if s v = s' v then 1 else 0) + w / Fintype.card K)

theorem stepMatrix_zero : stepMatrix src dst c 0 0 = 1 := by
  ext s s'
  simp only [stepMatrix, of_apply, zero_mul, add_zero, prod_const_one, one_mul, zero_div]
  by_cases h : s = s'
  · subst h
    simp
  · obtain ⟨v, hv⟩ := Function.ne_iff.1 h
    rw [one_apply_ne h, prod_eq_zero (mem_univ v) (ite_eq_right hv)]

theorem hasDerivAt_stepMatrix (α β : ℝ) :
    HasDerivAt (fun t ↦ stepMatrix src dst c (t * α) (t * β))
      (α • bondSum src dst c + β • siteSum X K) 0 := by
  classical
  refine hasDerivAt_matrix fun s s' ↦ ?_
  have h1 : HasDerivAt (fun t : ℝ ↦ ∏ e, (1 + t * α * bondInd src dst c e s))
      (∑ e, α * bondInd src dst c e s) 0 := by
    have := HasDerivAt.fun_finsetProd (u := univ) (x := (0 : ℝ))
      (f := fun e (t : ℝ) ↦ 1 + t * α * bondInd src dst c e s)
      (f' := fun e ↦ α * bondInd src dst c e s) fun e _ ↦ by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const α).mul_const _).const_add 1
    simpa using this
  have h2 : HasDerivAt (fun t : ℝ ↦ ∏ v, ((if s v = s' v then 1 else 0) +
      t * β / Fintype.card K)) (β * siteSum X K s s') 0 := by
    have := HasDerivAt.fun_finsetProd (u := univ) (x := (0 : ℝ))
      (f := fun v (t : ℝ) ↦ (if s v = s' v then (1 : ℝ) else 0) + t * β / Fintype.card K)
      (f' := fun _ ↦ β / Fintype.card K) fun v _ ↦ by
        simpa using (((hasDerivAt_id (0 : ℝ)).mul_const β).div_const _).const_add
          (if s v = s' v then (1 : ℝ) else 0)
    refine this.congr_deriv ?_
    rw [siteSum, of_apply, mul_sum]
    refine sum_congr rfl fun v _ ↦ ?_
    simp only [zero_mul, zero_div, add_zero, smul_eq_mul]
    ring
  have h3 := h1.mul h2
  refine h3.congr_deriv ?_
  have h4 : ∏ v, ((if s v = s' v then (1 : ℝ) else 0) + 0 * β / Fintype.card K) =
      if s = s' then 1 else 0 := by
    simp only [zero_mul, zero_div, add_zero]
    by_cases h : s = s'
    · subst h
      simp
    · obtain ⟨v, hv⟩ := Function.ne_iff.1 h
      rw [ite_eq_right h, prod_eq_zero (mem_univ v) (ite_eq_right hv)]
  rw [h4]
  simp only [zero_mul, add_zero, prod_const_one, one_mul, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, bondSum, diagonal_apply]
  split_ifs <;> simp [mul_sum]

/-- The sum over the spins in space and time. -/
def pathSum (T : ℕ) [NeZero T] (φ : (X → K) → ℝ) (u w : ℝ) : ℝ :=
  ∑ s : ZMod T → X → K, φ (s 0) * ∏ i, ((∏ e, (1 + u * bondInd src dst c e (s i))) *
    ∏ v, ((if s i v = s (i + 1) v then 1 else 0) + w / Fintype.card K))

/-- **Traces as limits of sums over spins in space and time.** -/
theorem tendsto_trace (φ : (X → K) → ℝ) (α β : ℝ) (k : ℕ) [NeZero k] :
    Tendsto (fun m : ℕ ↦ pathSum src dst c (k * (m + 1)) φ (α / ((m : ℝ) + 1))
      (β / ((m : ℝ) + 1))) atTop (𝓝 (diagonal φ *
        NormedSpace.exp ((k : ℝ) • (α • bondSum src dst c + β • siteSum X K))).trace) := by
  have h1 := tendsto_pow_exp (F := fun t ↦ stepMatrix src dst c (t * α) (t * β))
    (by simp only [zero_mul, stepMatrix_zero]) (hasDerivAt_stepMatrix src dst c α β) k
  have h2 : Continuous fun M : Matrix (X → K) (X → K) ℝ ↦ (diagonal φ * M).trace :=
    (continuous_const.matrix_mul continuous_id).matrix_trace
  refine ((h2.tendsto _).comp h1).congr fun m ↦ ?_
  change (diagonal φ * stepMatrix src dst c _ _ ^ (k * (m + 1))).trace = _
  rw [trace_diagonal_mul_pow, pathSum]
  simp only [stepMatrix, of_apply, div_eq_inv_mul]

end LGT.PottsTrace

end
