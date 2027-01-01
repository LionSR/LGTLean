/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.SplittingOrders
import LGTLean.Net.SchriefferWolff.SplittingUniqueness

/-!
# Comparison of two Schrieffer–Wolff transformations

Let `𝒟`, `L` be a reduced splitting (`ManyBody.BlockSplitting.IsReduced`) with `𝒟` linear over its
range. A transformation of `H₀ + V` need not have the generator `S` with `𝒟 S = 0` of
`LGTLean.Net.SchriefferWolff.Splitting`; the iterated transformations are products
`Y = e^{S_{n-1}} ⋯ e^{S_0}`, and leave a remainder `E`, `Y (H₀ + V) Y⁻¹ = H₀ + K' + E`. This file
compares two transformations.

* **They are equivalent by a block-diagonal element.** If `U (H₀ + K) = (H₀ + K' + E) U` with `K`,
  `K'` in the range of `𝒟`, then
  `𝒟(U) (H₀ + K) - (H₀ + K') 𝒟(U) = 𝒟(E U)`
  (`ManyBody.BlockSplitting.diag_mul_sub_mul_diag`), an identity without a condition of smallness.
* **The distance.** If the range of `𝒟` consists of the elements that commute with `H₀`, then
  `‖K - K'‖ ≤ ‖𝒟(U) - 1‖ (‖K‖ + ‖K'‖) + ‖𝒟(E U)‖`
  (`ManyBody.BlockSplitting.norm_effective_sub_le`).
* **Products of exponentials.** If `U = e^{X_1} ⋯ e^{X_m}` with `𝒟 X_i = 0`, then
  `‖𝒟(U) - 1‖ ≤ d (e^σ - 1 - σ)` with `σ = Σ_i ‖X_i‖`
  (`ManyBody.BlockSplitting.norm_diag_expProd_sub_one_le`): the block-diagonal part of the
  transformation is of second order. If `U = Y e^{-S}` with `Y = e^{S_{n-1}} ⋯ e^{S_0}` and `S`
  agrees with `S_0` in the first order, it is of third order
  (`ManyBody.BlockSplitting.norm_diag_expProd_append_sub_one_le`), so that `K` and `K'` agree
  including the third order.

The last statement cannot be improved to `𝒟(U) = 1`: the part of third order of `𝒟(U)` contains
`(1 / 2) 𝒟 [S_1, S_0]`, which is nonzero in general. Hence two normalizations of the transformation
have the same effective Hamiltonian up to a block-diagonal equivalence, and not the same generator.

If `𝒟 X` commutes with `H₀` for every `X`, the linearity over the range is a consequence of the
other hypotheses (`ManyBody.BlockSplitting.IsReduced.diag_diag_mul`,
`ManyBody.BlockSplitting.IsReduced.prim_diag_mul`).

The file states no gauge theory and belongs in QICLean. The statements are not taken from a source.

## Main definitions

* `ManyBody.expProd` — the product of the exponentials of a list.

## Main results

* `ManyBody.norm_expProd_sub_one_sub_sum_le`, `ManyBody.norm_expProd_sub_le_second`.
* `ManyBody.BlockSplitting.diag_mul_sub_mul_diag`,
  `ManyBody.BlockSplitting.norm_effective_sub_le`,
  `ManyBody.BlockSplitting.norm_diag_expProd_sub_one_le`,
  `ManyBody.BlockSplitting.norm_diag_expProd_append_sub_one_le`.
-/

open Finset
open scoped Nat

namespace ManyBody

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-! ### Products of exponentials -/

section ExpProd

/-- **The product of the exponentials** `e^{X_1} ⋯ e^{X_m}` of a list. -/
noncomputable def expProd (l : List A) : A := (l.map NormedSpace.exp).prod

omit [NormedAlgebra ℂ A] in
@[simp] theorem expProd_nil : expProd ([] : List A) = 1 := rfl

omit [NormedAlgebra ℂ A] in
@[simp] theorem expProd_cons (X : A) (l : List A) :
    expProd (X :: l) = NormedSpace.exp X * expProd l := by
  simp [expProd]

omit [NormedAlgebra ℂ A] in
theorem expProd_append (l m : List A) : expProd (l ++ m) = expProd l * expProd m := by
  simp [expProd]

/-- The terms of second order of `e^{X_1} ⋯ e^{X_m}`, `Σ_i X_i² / 2 + Σ_{i < j} X_i X_j`. -/
noncomputable def expProdSecond : List A → A
  | [] => 0
  | X :: l => (1 / 2 : ℂ) • (X * X) + X * l.sum + expProdSecond l

theorem expProdSecond_append (l m : List A) :
    expProdSecond (l ++ m) = expProdSecond l + l.sum * m.sum + expProdSecond m := by
  induction l with
  | nil => simp [expProdSecond]
  | cons X l ih =>
    simp only [List.cons_append, expProdSecond, ih, List.sum_append, List.sum_cons]
    noncomm_ring

/-- The sum of the norms of a list. -/
noncomputable def normSum (l : List A) : ℝ := (l.map norm).sum

omit [NormedAlgebra ℂ A] in
@[simp] theorem normSum_nil : normSum ([] : List A) = 0 := rfl

omit [NormedAlgebra ℂ A] in
@[simp] theorem normSum_cons (X : A) (l : List A) : normSum (X :: l) = ‖X‖ + normSum l := by
  simp [normSum]

omit [NormedAlgebra ℂ A] in
theorem normSum_append (l m : List A) : normSum (l ++ m) = normSum l + normSum m := by
  simp [normSum]

omit [NormedAlgebra ℂ A] in
theorem normSum_nonneg (l : List A) : 0 ≤ normSum l :=
  List.sum_nonneg fun _ h ↦ by
    obtain ⟨X, -, rfl⟩ := List.mem_map.mp h
    exact norm_nonneg X

omit [NormedAlgebra ℂ A] in
theorem norm_sum_le_normSum (l : List A) : ‖l.sum‖ ≤ normSum l := by
  induction l with
  | nil => simp
  | cons X l ih =>
    rw [List.sum_cons, normSum_cons]
    exact (norm_add_le _ _).trans (by gcongr)

theorem norm_expProdSecond_le (l : List A) : ‖expProdSecond l‖ ≤ normSum l ^ 2 / 2 := by
  induction l with
  | nil => simp [expProdSecond]
  | cons X l ih =>
    have h1 : ‖(1 / 2 : ℂ) • (X * X)‖ ≤ 1 / 2 * (‖X‖ * ‖X‖) := by
      rw [norm_smul]
      norm_num
      exact norm_mul_le _ _
    have h2 : ‖X * l.sum‖ ≤ ‖X‖ * normSum l :=
      (norm_mul_le _ _).trans (by gcongr; exact norm_sum_le_normSum l)
    rw [expProdSecond, normSum_cons]
    refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
    linarith

variable [CompleteSpace A]

/-- The remainder of the exponential series after a positive number of terms:
`‖e^X - Σ_{k < n} X^k / k!‖ ≤ e^{‖X‖} - Σ_{k < n} ‖X‖^k / k!`. -/
theorem norm_exp_sub_sum_range_le (X : A) {n : ℕ} (hn : 0 < n) :
    ‖NormedSpace.exp X - ∑ k ∈ range n, ((k ! : ℂ)⁻¹) • X ^ k‖ ≤
      Real.exp ‖X‖ - ∑ k ∈ range n, ‖X‖ ^ k / k ! := by
  have h1 := (hasSum_nat_add_iff' n).mpr (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X)
  have h2 : HasSum (fun k : ℕ ↦ ‖X‖ ^ k / k !) (Real.exp ‖X‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp ‖X‖
  have h3 := (hasSum_nat_add_iff' n).mpr h2
  rw [← h1.tsum_eq, ← h3.tsum_eq]
  refine tsum_of_norm_bounded h3.summable.hasSum fun k ↦ ?_
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
  gcongr
  exact norm_pow_le' X (by omega)

private theorem norm_exp_sub_one_le (X : A) : ‖NormedSpace.exp X - 1‖ ≤ Real.exp ‖X‖ - 1 := by
  simpa using norm_exp_sub_sum_range_le X one_pos

private theorem norm_exp_sub_one_sub_le (X : A) :
    ‖NormedSpace.exp X - 1 - X‖ ≤ Real.exp ‖X‖ - 1 - ‖X‖ := by
  simpa [sum_range_succ, sub_sub] using norm_exp_sub_sum_range_le (n := 2) X (by norm_num)

private theorem norm_exp_sub_second_le (X : A) :
    ‖NormedSpace.exp X - 1 - X - (1 / 2 : ℂ) • (X * X)‖ ≤
      Real.exp ‖X‖ - 1 - ‖X‖ - ‖X‖ ^ 2 / 2 := by
  simpa [sum_range_succ, sub_sub, Nat.factorial, sq, add_assoc] using
    norm_exp_sub_sum_range_le (n := 3) X (by norm_num)

/-- `‖e^{X_1} ⋯ e^{X_m} - 1‖ ≤ e^σ - 1` with `σ = Σ_i ‖X_i‖`. -/
theorem norm_expProd_sub_one_le (l : List A) : ‖expProd l - 1‖ ≤ Real.exp (normSum l) - 1 := by
  induction l with
  | nil => simp
  | cons X l ih =>
    have h1 := norm_exp_sub_one_le X
    have h : expProd (X :: l) - 1 = (NormedSpace.exp X - 1) + (expProd l - 1) +
        (NormedSpace.exp X - 1) * (expProd l - 1) := by
      rw [expProd_cons]
      noncomm_ring
    have h2 := mul_le_mul h1 ih (norm_nonneg _) ((norm_nonneg _).trans h1)
    rw [h, normSum_cons, Real.exp_add]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_mul_le _ _)).trans ?_)
    linarith

/-- **The remainder after the first order**: `‖e^{X_1} ⋯ e^{X_m} - 1 - Σ_i X_i‖ ≤ e^σ - 1 - σ` with
`σ = Σ_i ‖X_i‖`. -/
theorem norm_expProd_sub_one_sub_sum_le (l : List A) :
    ‖expProd l - 1 - l.sum‖ ≤ Real.exp (normSum l) - 1 - normSum l := by
  induction l with
  | nil => simp
  | cons X l ih =>
    have h1 := norm_exp_sub_one_le X
    have h2 := norm_expProd_sub_one_le l
    have h : expProd (X :: l) - 1 - (X :: l).sum = (NormedSpace.exp X - 1 - X) +
        (expProd l - 1 - l.sum) + (NormedSpace.exp X - 1) * (expProd l - 1) := by
      rw [expProd_cons, List.sum_cons]
      noncomm_ring
    have h3 := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    rw [h, normSum_cons, Real.exp_add]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_mul_le _ _)).trans ?_)
    linarith [norm_exp_sub_one_sub_le X]

/-- **The remainder after the second order**:
`‖e^{X_1} ⋯ e^{X_m} - 1 - Σ_i X_i - Q‖ ≤ e^σ - 1 - σ - σ² / 2`, with
`Q = Σ_i X_i² / 2 + Σ_{i < j} X_i X_j`. -/
theorem norm_expProd_sub_le_second (l : List A) :
    ‖expProd l - 1 - l.sum - expProdSecond l‖ ≤
      Real.exp (normSum l) - 1 - normSum l - normSum l ^ 2 / 2 := by
  induction l with
  | nil => simp [expProdSecond]
  | cons X l ih =>
    have h1 := norm_exp_sub_one_sub_le X
    have h2 := norm_expProd_sub_one_le l
    have h3 := norm_expProd_sub_one_sub_sum_le l
    have h : expProd (X :: l) - 1 - (X :: l).sum - expProdSecond (X :: l) =
        (NormedSpace.exp X - 1 - X - (1 / 2 : ℂ) • (X * X)) +
        (expProd l - 1 - l.sum - expProdSecond l) + (NormedSpace.exp X - 1 - X) * (expProd l - 1) +
        X * (expProd l - 1 - l.sum) := by
      rw [expProd_cons, List.sum_cons, expProdSecond]
      noncomm_ring
    have h4 := mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    have h5 := mul_le_mul_of_nonneg_left h3 (norm_nonneg X)
    rw [h, normSum_cons, Real.exp_add]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) (norm_mul_le _ _))) (norm_mul_le _ _)).trans ?_)
    linarith [norm_exp_sub_second_le X]

end ExpProd

namespace BlockSplitting

variable {δ : A →ₗ.[ℂ] A} {P : BlockSplitting δ}

/-! ### Linearity over the elements that commute with `H₀` -/

section Kernel

variable (hP : P.IsReduced) (hδ : IsClosedDerivation δ) (hker : ∀ X, (P.diag X, 0) ∈ δ.graph)
include hP

/-- The kernel of `δ` is fixed by `𝒟`. -/
theorem IsReduced.diag_of_mem_ker {X : A} (hX : (X, 0) ∈ δ.graph) : P.diag X = X := by
  have h := hP.prim_apply hX
  rw [map_zero] at h
  exact (sub_eq_zero.mp h.symm).symm

include hker in
/-- `𝒟 δ = 0`, if `δ 𝒟 = 0`. -/
theorem IsReduced.diag_eq_zero_of_mem {X Y : A} (h : (X, Y) ∈ δ.graph) : P.diag Y = 0 := by
  have h1 := δ.graph.sub_mem h (hker X)
  rw [Prod.mk_sub_mk, sub_zero] at h1
  exact hP.diag_eq_zero h1 (by rw [map_sub, hP.diag_diag, sub_self])

include hδ hker

/-- `𝒟` is linear over its range from the left if `δ 𝒟 = 0`. -/
theorem IsReduced.diag_diag_mul (X Y : A) : P.diag (P.diag Y * X) = P.diag Y * P.diag X := by
  have h1 := hδ.mul_mem (hker Y) (P.mem_graph X)
  rw [zero_mul, zero_add, mul_sub] at h1
  have h2 := hδ.mul_mem (hker Y) (hker X)
  rw [zero_mul, mul_zero, zero_add] at h2
  have h3 := hP.diag_eq_zero_of_mem hker h1
  rwa [map_sub, hP.diag_of_mem_ker h2, sub_eq_zero] at h3

/-- `𝒟` is linear over its range from the right if `δ 𝒟 = 0`. -/
theorem IsReduced.diag_mul_diag (X Y : A) : P.diag (X * P.diag Y) = P.diag X * P.diag Y := by
  have h1 := hδ.mul_mem (P.mem_graph X) (hker Y)
  rw [mul_zero, add_zero, sub_mul] at h1
  have h2 := hδ.mul_mem (hker X) (hker Y)
  rw [zero_mul, mul_zero, zero_add] at h2
  have h3 := hP.diag_eq_zero_of_mem hker h1
  rwa [map_sub, hP.diag_of_mem_ker h2, sub_eq_zero] at h3

/-- `L` is linear over the range of `𝒟` from the left if `δ 𝒟 = 0`. -/
theorem IsReduced.prim_diag_mul (X Y : A) : P.prim (P.diag Y * X) = P.diag Y * P.prim X := by
  have h1 := hδ.mul_mem (hker Y) (P.mem_graph X)
  rw [zero_mul, zero_add, mul_sub] at h1
  have h2 := hP.prim_apply h1
  rwa [hP.diag_diag_mul hδ hker, hP.diag_prim, mul_zero, sub_zero, map_sub,
    ← hP.diag_diag_mul hδ hker, hP.prim_diag, sub_zero] at h2

/-- `L` is linear over the range of `𝒟` from the right if `δ 𝒟 = 0`. -/
theorem IsReduced.prim_mul_diag (X Y : A) : P.prim (X * P.diag Y) = P.prim X * P.diag Y := by
  have h1 := hδ.mul_mem (P.mem_graph X) (hker Y)
  rw [mul_zero, add_zero, sub_mul] at h1
  have h2 := hP.prim_apply h1
  rwa [hP.diag_mul_diag hδ hker, hP.diag_prim, zero_mul, sub_zero, map_sub,
    ← hP.diag_mul_diag hδ hker, hP.prim_diag, sub_zero] at h2

end Kernel

/-! ### Two transformations -/

section Compare

variable (hP : P.IsReduced)
  (hl : ∀ X Y, P.diag (P.diag Y * X) = P.diag Y * P.diag X)
  (hr : ∀ X Y, P.diag (X * P.diag Y) = P.diag X * P.diag Y)
  {U K K' E : A} (hK : K ∈ Set.range P.diag) (hK' : K' ∈ Set.range P.diag)

section Graph

include hP hl hr hK hK'

/-- **The block-diagonal part of an intertwiner is an intertwiner.** If `δ(U) = U K - (K' + E) U`
with `K`, `K'` in the range of `𝒟`, then `δ(𝒟 U) = 𝒟(U) K - K' 𝒟(U) - 𝒟(E U)`. No norm occurs. -/
theorem diag_mem_graph (h : (U, U * K - (K' + E) * U) ∈ δ.graph) :
    (P.diag U, P.diag U * K - K' * P.diag U - P.diag (E * U)) ∈ δ.graph := by
  have h1 := δ.graph.sub_mem h (P.mem_graph (U * K - (K' + E) * U))
  rw [hP.prim_apply h, Prod.mk_sub_mk, sub_sub_cancel, sub_sub_cancel] at h1
  obtain ⟨X, rfl⟩ := hK
  obtain ⟨X', rfl⟩ := hK'
  rwa [add_mul, map_sub, map_add, hl, hr, ← sub_sub] at h1

/-- **The distance of two effective perturbations**: if the elements of the range of `𝒟` commute
with `H₀`, and `δ(U) = U K - (K' + E) U` with `K`, `K'` in this range, then
`‖K - K'‖ ≤ ‖𝒟(U) - 1‖ (‖K‖ + ‖K'‖) + ‖𝒟(E U)‖`. -/
theorem norm_effective_sub_le (hker : ∀ X, (P.diag X, 0) ∈ δ.graph)
    (h : (U, U * K - (K' + E) * U) ∈ δ.graph) :
    ‖K - K'‖ ≤ ‖P.diag U - 1‖ * (‖K‖ + ‖K'‖) + ‖P.diag (E * U)‖ := by
  have h1 := LinearPMap.mem_graph_snd_inj δ (diag_mem_graph hP hl hr hK hK' h) (hker U) rfl
  have h2 : K - K' = K' * (P.diag U - 1) - (P.diag U - 1) * K + P.diag (E * U) := by
    rw [← sub_eq_zero, ← h1]
    noncomm_ring
  calc ‖K - K'‖ ≤ ‖K' * (P.diag U - 1)‖ + ‖(P.diag U - 1) * K‖ + ‖P.diag (E * U)‖ :=
        (congrArg norm h2).le.trans ((norm_add_le _ _).trans (by gcongr; exact norm_sub_le _ _))
    _ ≤ ‖K'‖ * ‖P.diag U - 1‖ + ‖P.diag U - 1‖ * ‖K‖ + ‖P.diag (E * U)‖ := by
        gcongr <;> exact norm_mul_le _ _
    _ = _ := by ring

end Graph

/-- **Two block-diagonalizations are equivalent by a block-diagonal element**: if
`U (H₀ + K) = (H₀ + K' + E) U` with `K`, `K'` in the range of `𝒟`, then
`𝒟(U) (H₀ + K) - (H₀ + K') 𝒟(U) = 𝒟(E U)`. If `E = 0` and `𝒟(U)` is invertible, `H₀ + K` and
`H₀ + K'` are conjugate by a block-diagonal element. -/
theorem diag_mul_sub_mul_diag {H₀ : A} {P : BlockSplitting (innerDerivation H₀)}
    (hP : P.IsReduced) (hl : ∀ X Y, P.diag (P.diag Y * X) = P.diag Y * P.diag X)
    (hr : ∀ X Y, P.diag (X * P.diag Y) = P.diag X * P.diag Y)
    (hK : K ∈ Set.range P.diag) (hK' : K' ∈ Set.range P.diag)
    (h : U * (H₀ + K) = (H₀ + K' + E) * U) :
    P.diag U * (H₀ + K) - (H₀ + K') * P.diag U = P.diag (E * U) := by
  rw [add_assoc] at h
  have h1 := mem_graph_innerDerivation.mp
    (diag_mem_graph hP hl hr hK hK' (mem_graph_innerDerivation_iff.mpr h))
  rw [Ring.lie_def, sub_sub, sub_eq_sub_iff_add_eq_add] at h1
  rw [mul_add, add_mul, sub_eq_iff_eq_add, add_comm (P.diag U * H₀), ← h1]
  abel

end Compare

/-! ### Products of exponentials of off-diagonal elements -/

section Exponentials

variable [CompleteSpace A] {d : ℝ} (hd : ∀ X, ‖P.diag X‖ ≤ d * ‖X‖) (h1 : P.diag 1 = 1)
include hd h1

/-- **The block-diagonal part of a transformation is of second order**: if `𝒟 X_i = 0` for all
elements of the list, then `‖𝒟(e^{X_1} ⋯ e^{X_m}) - 1‖ ≤ d (e^σ - 1 - σ)`, `σ = Σ_i ‖X_i‖`. -/
theorem norm_diag_expProd_sub_one_le {l : List A} (hl : P.diag l.sum = 0) (hd0 : 0 ≤ d) :
    ‖P.diag (expProd l) - 1‖ ≤ d * (Real.exp (normSum l) - 1 - normSum l) := by
  have h : P.diag (expProd l) - 1 = P.diag (expProd l - 1 - l.sum) := by
    rw [map_sub, map_sub, h1, hl, sub_zero]
  rw [h]
  exact (hd _).trans (mul_le_mul_of_nonneg_left (norm_expProd_sub_one_sub_sum_le l) hd0)

/-- **The block-diagonal part of `e^{X_1} ⋯ e^{X_m} e^{S'} e^{-S}`**, with `𝒟` zero on the
`X_i`, on `S'` and on `S`: with `a = Σ_i ‖X_i‖`, `b = ‖S' - S‖` and `σ = a + ‖S'‖ + ‖S‖`,
`‖𝒟(U) - 1‖ ≤ d ((a + b)² / 2 + b ‖S'‖ + e^σ - 1 - σ - σ² / 2)`. If the `X_i` and `S' - S` are of
second order, this is of third order. -/
theorem norm_diag_expProd_append_sub_one_le {l : List A} {S S' : A} (hl : P.diag l.sum = 0)
    (hS' : P.diag S' = 0) (hS : P.diag S = 0) (hd0 : 0 ≤ d) :
    ‖P.diag (expProd (l ++ [S', -S])) - 1‖ ≤
      d * ((normSum l + ‖S' - S‖) ^ 2 / 2 + ‖S' - S‖ * ‖S'‖ +
        (Real.exp (normSum l + ‖S'‖ + ‖S‖) - 1 - (normSum l + ‖S'‖ + ‖S‖) -
          (normSum l + ‖S'‖ + ‖S‖) ^ 2 / 2)) := by
  set m : List A := l ++ [S', -S] with hm
  have hσ : normSum m = normSum l + ‖S'‖ + ‖S‖ := by
    simp [hm, normSum_append, add_assoc]
  have h0 : P.diag m.sum = 0 := by
    simp [hm, hl, hS', hS]
  have h : P.diag (expProd m) - 1 =
      P.diag (expProd m - 1 - m.sum - expProdSecond m) + P.diag (expProdSecond m) := by
    rw [map_sub, map_sub, map_sub, h1, h0, sub_zero, sub_add_cancel]
  have h2 : expProdSecond m = expProdSecond l + l.sum * (S' - S) +
      ((1 / 2 : ℂ) • ((S' - S) * (S' - S)) + (1 / 2 : ℂ) • (S' * (S' - S) - (S' - S) * S')) := by
    simp only [hm, expProdSecond_append, expProdSecond, List.sum_cons, List.sum_nil, add_zero,
      mul_zero, mul_add, mul_sub, sub_mul, smul_sub, neg_mul, mul_neg, neg_neg]
    module
  have h3 : ‖expProdSecond m‖ ≤ (normSum l + ‖S' - S‖) ^ 2 / 2 + ‖S' - S‖ * ‖S'‖ := by
    have e1 := norm_expProdSecond_le l
    have e2 : ‖l.sum * (S' - S)‖ ≤ normSum l * ‖S' - S‖ :=
      (norm_mul_le _ _).trans (by gcongr; exact norm_sum_le_normSum l)
    have e3 : ‖(1 / 2 : ℂ) • ((S' - S) * (S' - S))‖ ≤ 1 / 2 * (‖S' - S‖ * ‖S' - S‖) := by
      rw [norm_smul]
      norm_num
      exact norm_mul_le _ _
    have e4 : ‖(1 / 2 : ℂ) • (S' * (S' - S) - (S' - S) * S')‖ ≤ ‖S' - S‖ * ‖S'‖ := by
      rw [norm_smul]
      norm_num
      have := (norm_sub_le (S' * (S' - S)) ((S' - S) * S')).trans
        (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      linarith
    rw [h2]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    linarith
  rw [h, ← hσ]
  refine (norm_add_le _ _).trans ((add_le_add (hd _) (hd _)).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [norm_expProd_sub_le_second m]) hd0

end Exponentials

end BlockSplitting

end ManyBody
