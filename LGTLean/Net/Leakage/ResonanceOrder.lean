/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.SecondOrderResonance

/-!
# The order of a resonance and the time for which a charge is conserved

Let `H_V = A + V N` with a Hermitian matrix `A` and the diagonal matrix `N` of a real function `n`.
Formally in `1 / V` there are a transformation `Y = Σ_m V^{-m} X_m`, `X_0 = 1`, and an effective
generator `K = V N + Σ_m V^{-m} D_m`, with `D_m` commuting with `N`, such that `H_V Y = Y K`:
```
D_m = 𝒟(A X_m),    X_{m+1} = 𝒮(A X_m - Σ_{i=1}^{m} X_i D_{m-i}),
```
where `𝒟` keeps the matrix elements between equal values of `n` and `𝒮` divides the others by the
differences of `n` (`ManyBody.levelPart`, `ManyBody.levelPrimitive`). So `D_0 = 𝒟(A)`, and `D_1` is
the second order of perturbation theory. This is the expansion of Bloch: `Y` is not unitary and the
`D_m`, `m ≥ 2`, need not be Hermitian, which does not matter below.

Let `G` commute with `N`. If `G` commutes with `D_0, …, D_{k-1}`, so that the processes that change
`G` become resonant at the order `V^{-k}` at the earliest, then
```
‖τ_t(G) - G‖ ≤ C (1 / V + |t| / V^k)
```
for all times and all large `V` (`ManyBody.exists_norm_flow_sub_le_of_order`): `G` is conserved for
times that are small against `V^k`. For `k = 1` the example in
`LGTLean.Models.QuantumLinkRing.NoncompliantResonance` shows that the power is optimal. The constant `C`
depends on the size of the matrices; for `k = 1` and local terms
`LGTLean.Net.LocalSchriefferWolff.FirstOrderConservation` has a bound uniform in the volume.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.blochCoeff`, `ManyBody.effectiveOrder` — the matrices `X_m` and `D_m`.

## Main results

* `ManyBody.blochCoeff_recursion` — the equation `H_V Y = Y K` in every order.
* `ManyBody.exists_norm_flow_sub_le_of_order`.
-/

open Finset LGT.PeriodicAverage Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ι → ℝ) (A : Matrix ι ι ℂ)

/-- **The coefficients `X_m` of the transformation**: `X_0 = 1` and
`X_{m+1} = 𝒮(A X_m - Σ_{i < m} X_{i+1} D_{m-1-i})` with `D_j = 𝒟(A X_j)`. -/
def blochCoeff : ℕ → Matrix ι ι ℂ
  | 0 => 1
  | m + 1 => levelPrimitive n (A * blochCoeff m -
      ∑ i : Fin m, blochCoeff (i + 1) * levelPart n (A * blochCoeff (m - 1 - i)))
decreasing_by all_goals lia

/-- **The effective generator `D_m` of the order `V^{-m}`.** -/
def effectiveOrder (m : ℕ) : Matrix ι ι ℂ := levelPart n (A * blochCoeff n A m)

@[simp] theorem blochCoeff_zero : blochCoeff n A 0 = 1 := by rw [blochCoeff]

theorem blochCoeff_succ (m : ℕ) : blochCoeff n A (m + 1) = levelPrimitive n (A * blochCoeff n A m -
    ∑ i ∈ range m, blochCoeff n A (i + 1) * effectiveOrder n A (m - 1 - i)) := by
  rw [blochCoeff, ← Fin.sum_univ_eq_sum_range
    fun i ↦ blochCoeff n A (i + 1) * effectiveOrder n A (m - 1 - i)]
  rfl

/-- `D_0 = 𝒟(A)`. -/
theorem effectiveOrder_zero : effectiveOrder n A 0 = levelPart n A := by
  rw [effectiveOrder, blochCoeff_zero, mul_one]

/-- `D_1 = 𝒟(A 𝒮(A))`, the second order of perturbation theory. -/
theorem effectiveOrder_one : effectiveOrder n A 1 = levelPart n (A * levelPrimitive n A) := by
  rw [effectiveOrder, blochCoeff_succ, blochCoeff_zero, mul_one, sum_range_zero, sub_zero]

theorem commute_effectiveOrder (m : ℕ) : Commute (diagonalReal n) (effectiveOrder n A m) :=
  commute_levelPart n _

/-- **The equation `H_V Y = Y K` in the order `V^{-m}`**:
`[N, X_{m+1}] + A X_m = Σ_{i ≤ m} X_i D_{m-i}`. -/
theorem blochCoeff_recursion (m : ℕ) :
    diagonalReal n * blochCoeff n A (m + 1) - blochCoeff n A (m + 1) * diagonalReal n +
      A * blochCoeff n A m =
        ∑ i ∈ range (m + 1), blochCoeff n A i * effectiveOrder n A (m - i) := by
  have h1 : levelPart n (∑ i ∈ range m, blochCoeff n A (i + 1) * effectiveOrder n A (m - 1 - i)) =
      0 := by
    rw [levelPart_sum]
    refine sum_eq_zero fun i _ ↦ ?_
    rw [levelPart_mul_right (commute_effectiveOrder n A _), blochCoeff_succ,
      levelPart_levelPrimitive, zero_mul]
  rw [blochCoeff_succ, diagonalReal_mul_levelPrimitive, levelPart_sub, h1, sum_range_succ',
    blochCoeff_zero, one_mul, sub_zero, Nat.sub_zero, effectiveOrder]
  have h2 : ∑ i ∈ range m, blochCoeff n A (i + 1) * effectiveOrder n A (m - (i + 1)) =
      ∑ i ∈ range m, blochCoeff n A (i + 1) * effectiveOrder n A (m - 1 - i) :=
    sum_congr rfl fun i _ ↦ by rw [show m - (i + 1) = m - 1 - i by lia]
  rw [h2]
  abel

/-- The transformation up to the order `k`. -/
private def blochSum (k : ℕ) (v : ℝ) : Matrix ι ι ℂ := ∑ m ∈ range (k + 1), v ^ m • blochCoeff n A m

/-- The effective generator up to the order `k - 1`. -/
private def generatorSum (k : ℕ) (v : ℝ) : Matrix ι ι ℂ :=
  ∑ m ∈ range k, v ^ m • effectiveOrder n A m

/-- The terms of the order below `k` of a product of two polynomials in `v`. -/
private theorem sum_product_eq {M : Type*} [AddCommGroup M] [Module ℝ M] (F : ℕ → ℕ → M) (k : ℕ)
    (v : ℝ) : ∑ p ∈ range (k + 1) ×ˢ range k, v ^ (p.1 + p.2) • F p.1 p.2 =
      ∑ m ∈ range k, v ^ m • ∑ i ∈ range (m + 1), F i (m - i) +
        ∑ p ∈ range (k + 1) ×ˢ range k with ¬p.1 + p.2 < k, v ^ (p.1 + p.2) • F p.1 p.2 := by
  rw [← sum_filter_add_sum_filter_not _ fun p : ℕ × ℕ ↦ p.1 + p.2 < k]
  congr 1
  have e1 : ∀ p ∈ (range (k + 1) ×ˢ range k).filter (fun p ↦ p.1 + p.2 < k),
      p.1 + p.2 ∈ range k := fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2
  rw [← sum_fiberwise_of_maps_to e1]
  refine sum_congr rfl fun m hm ↦ ?_
  have e2 : (((range (k + 1) ×ˢ range k).filter fun p ↦ p.1 + p.2 < k).filter
      fun p ↦ p.1 + p.2 = m) = antidiagonal m := by
    ext p
    simp only [mem_filter, mem_product, mem_range, mem_antidiagonal] at hm ⊢
    lia
  rw [e2, ← Nat.succ_eq_add_one, ← Nat.sum_antidiagonal_eq_sum_range_succ F, smul_sum]
  exact sum_congr rfl fun p hp ↦ by rw [mem_antidiagonal.mp hp]

/-- **The intertwining relation up to the order `k`.** -/
private theorem intertwine_eq (k : ℕ) {V v : ℝ} (hVv : V * v = 1) :
    (A + V • diagonalReal n) * blochSum n A k v -
      blochSum n A k v * (V • diagonalReal n + generatorSum n A k v) =
        v ^ k • (A * blochCoeff n A k) -
          ∑ p ∈ range (k + 1) ×ˢ range k with ¬p.1 + p.2 < k,
            v ^ (p.1 + p.2) • (blochCoeff n A p.1 * effectiveOrder n A p.2) := by
  have h1 : V • (diagonalReal n * blochSum n A k v - blochSum n A k v * diagonalReal n) =
      ∑ m ∈ range k, v ^ m • (diagonalReal n * blochCoeff n A (m + 1) -
        blochCoeff n A (m + 1) * diagonalReal n) := by
    rw [blochSum, mul_sum, sum_mul, ← sum_sub_distrib, sum_range_succ', smul_add, smul_sum]
    have h2 : V • (diagonalReal n * v ^ 0 • blochCoeff n A 0 -
        v ^ 0 • blochCoeff n A 0 * diagonalReal n) = 0 := by simp
    rw [h2, add_zero]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_smul, pow_succ, mul_comm (v ^ m),
      ← mul_assoc, hVv, one_mul]
  have h2 : blochSum n A k v * generatorSum n A k v = ∑ p ∈ range (k + 1) ×ˢ range k,
      v ^ (p.1 + p.2) • (blochCoeff n A p.1 * effectiveOrder n A p.2) := by
    rw [blochSum, generatorSum, sum_mul_sum, sum_product]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    rw [smul_mul_smul_comm, pow_add]
  have h3 : (A + V • diagonalReal n) * blochSum n A k v -
      blochSum n A k v * (V • diagonalReal n + generatorSum n A k v) =
        A * blochSum n A k v +
          V • (diagonalReal n * blochSum n A k v - blochSum n A k v * diagonalReal n) -
          blochSum n A k v * generatorSum n A k v := by
    rw [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
    abel
  have h4 : A * blochSum n A k v =
      ∑ m ∈ range k, v ^ m • (A * blochCoeff n A m) + v ^ k • (A * blochCoeff n A k) := by
    rw [blochSum, sum_range_succ, mul_add, mul_sum, mul_smul_comm]
    simp only [mul_smul_comm]
  have h5 : ∑ m ∈ range k, v ^ m • (A * blochCoeff n A m) +
      ∑ m ∈ range k, v ^ m • (diagonalReal n * blochCoeff n A (m + 1) -
        blochCoeff n A (m + 1) * diagonalReal n) =
      ∑ m ∈ range k, v ^ m •
        ∑ i ∈ range (m + 1), blochCoeff n A i * effectiveOrder n A (m - i) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [← smul_add, ← blochCoeff_recursion, add_comm]
  rw [h3, h4, h1, h2, sum_product_eq (fun i j ↦ blochCoeff n A i * effectiveOrder n A j), ← h5]
  abel

private theorem norm_remainder_le {M : Type*} [SeminormedAddCommGroup M] [NormedSpace ℝ M] (W : M)
    (F : ℕ × ℕ → M) (k : ℕ) (S : Finset (ℕ × ℕ)) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ‖v ^ k • W - ∑ p ∈ S with ¬p.1 + p.2 < k, v ^ (p.1 + p.2) • F p‖ ≤
      (‖W‖ + ∑ p ∈ S, ‖F p‖) * v ^ k := by
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul, norm_smul, Real.norm_of_nonneg (pow_nonneg hv0 k), mul_comm (v ^ k), sum_mul]
  refine add_le_add le_rfl ((norm_sum_le _ _).trans ?_)
  refine (sum_le_sum (g := fun p ↦ ‖F p‖ * v ^ k) fun p hp ↦ ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity)
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hv0 _), mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hv0 hv1 (not_lt.mp (mem_filter.mp hp).2)) (norm_nonneg _)

/-- The remainder of the intertwining relation. -/
private theorem norm_intertwine_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℝ, 1 ≤ V →
    ‖(A + V • diagonalReal n) * blochSum n A k V⁻¹ -
      blochSum n A k V⁻¹ * (V • diagonalReal n + generatorSum n A k V⁻¹)‖ ≤ C * (V⁻¹) ^ k := by
  refine ⟨‖A * blochCoeff n A k‖ + ∑ p ∈ range (k + 1) ×ˢ range k,
    ‖blochCoeff n A p.1 * effectiveOrder n A p.2‖,
    add_nonneg (norm_nonneg _) (sum_nonneg fun _ _ ↦ norm_nonneg _), fun V hV ↦ ?_⟩
  have hV0 : 0 < V := one_pos.trans_le hV
  rw [intertwine_eq n A k (mul_inv_cancel₀ hV0.ne')]
  exact norm_remainder_le _ (fun p ↦ blochCoeff n A p.1 * effectiveOrder n A p.2) k _
    (inv_pos.mpr hV0).le (inv_le_one_of_one_le₀ hV)

/-- The transformation is `1 + O(1 / V)`. -/
private theorem norm_blochSum_sub_one_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ V : ℝ, 1 ≤ V →
    ‖blochSum n A k V⁻¹ - 1‖ ≤ C * V⁻¹ := by
  refine ⟨∑ m ∈ range k, ‖blochCoeff n A (m + 1)‖, by positivity, fun V hV ↦ ?_⟩
  have hv0 : 0 ≤ V⁻¹ := (inv_pos.mpr (one_pos.trans_le hV)).le
  have hv1 : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV
  rw [blochSum, sum_range_succ', blochCoeff_zero, pow_zero, one_smul, add_sub_cancel_right,
    sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hv0 _), mul_comm]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one hv0 hv1 (Nat.succ_ne_zero m)) (norm_nonneg _)

private theorem norm_one_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp

/-- **A charge is conserved up to the order of the first resonance.** Let `A` be Hermitian, and let
`G` commute with `N` and with the effective generators `D_m`, `m < k`, of `A + V N`. Then there are
`C` and `V₀` such that `‖τ_t(G) - G‖ ≤ C (1 / V + |t| / V^k)` under `A + V N` for all `V ≥ V₀` and
all `t`. -/
theorem exists_norm_flow_sub_le_of_order {n : ι → ℝ} {A G : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hGN : Commute (diagonalReal n) G) {k : ℕ}
    (hG : ∀ m < k, Commute (effectiveOrder n A m) G) :
    ∃ C V₀ : ℝ, 0 ≤ C ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V → ∀ t : ℝ,
      ‖flow (A + V • diagonalReal n) t G - G‖ ≤ C * (1 / V + |t| / V ^ k) := by
  obtain ⟨C₁, hC₁, h1⟩ := norm_intertwine_le n A k
  obtain ⟨C₂, hC₂, h2⟩ := norm_blochSum_sub_one_le n A k
  refine ⟨8 * ‖G‖ * (C₁ + C₂), max 1 (2 * C₂), by positivity, le_max_left _ _,
    fun V hV t ↦ ?_⟩
  have hV1 : 1 ≤ V := (le_max_left _ _).trans hV
  have hV0 : 0 < V := one_pos.trans_le hV1
  set v := V⁻¹ with hv
  have hv0 : 0 < v := inv_pos.mpr hV0
  set Y := blochSum n A k v
  set K := V • diagonalReal n + generatorSum n A k v with hK
  set H := A + V • diagonalReal n
  set R := H * Y - Y * K with hR
  have hRn : ‖R‖ ≤ C₁ * v ^ k := h1 V hV1
  have hYn : ‖Y - 1‖ ≤ C₂ * v := h2 V hV1
  have hhalf : ‖Y - 1‖ ≤ 1 / 2 := by
    refine hYn.trans ?_
    have : 2 * C₂ ≤ V := (le_max_right _ _).trans hV
    rw [hv, ← div_eq_mul_inv, div_le_iff₀ hV0]
    linarith
  have hH : IsSelfAdjoint H := hA.add (by
    rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_diagonalReal n).eq, star_trivial])
  -- the inverse of the transformation
  obtain ⟨y, hy⟩ : IsUnit Y := by
    have h3 := isUnit_one_sub_of_norm_lt_one (x := 1 - Y)
      (by rw [norm_sub_rev]; linarith)
    rwa [sub_sub_cancel] at h3
  set Y' : Matrix ι ι ℂ := ↑y⁻¹ with hY'
  have hYY' : Y * Y' = 1 := by rw [← hy, hY', Units.mul_inv]
  have hY'Y : Y' * Y = 1 := by rw [← hy, hY', Units.inv_mul]
  have hY'n : ‖Y'‖ ≤ 2 := by
    have h3 : Y' = 1 - (Y - 1) * Y' := by rw [sub_mul, hYY', one_mul]; abel
    have h4 : ‖Y'‖ ≤ 1 + 1 / 2 * ‖Y'‖ := by
      calc ‖Y'‖ = ‖1 - (Y - 1) * Y'‖ := by rw [← h3]
        _ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖(Y - 1) * Y'‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add norm_one_le ((norm_mul_le _ _).trans (by gcongr))
    linarith
  have hYn' : ‖Y‖ ≤ 3 / 2 := by
    calc ‖Y‖ = ‖1 + (Y - 1)‖ := by rw [add_sub_cancel]
      _ ≤ 1 + 1 / 2 := (norm_add_le _ _).trans (add_le_add norm_one_le hhalf)
      _ = _ := by norm_num
  -- the dressed charge
  set P := Y * G * Y' with hP
  have hKG : K * G = G * K := by
    refine ((hGN.smul_left V).add_left ?_).eq
    exact Commute.sum_left _ _ _ fun m hm ↦ (hG m (mem_range.mp hm)).smul_left _
  have h3 : ‖P - G‖ ≤ 4 * ‖G‖ * C₂ * v := by
    have e1 : P - G = ((Y - 1) * G - G * (Y - 1)) * Y' := by
      calc P - G = Y * G * Y' - G * (Y * Y') := by rw [hYY', mul_one]
        _ = _ := by noncomm_ring
    have e2 : ‖(Y - 1) * G - G * (Y - 1)‖ ≤ 2 * ‖G‖ * (C₂ * v) := by
      refine (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
      nlinarith [norm_nonneg G]
    rw [e1]
    calc _ ≤ 2 * ‖G‖ * (C₂ * v) * 2 := (norm_mul_le _ _).trans (by gcongr)
      _ = _ := by ring
  have h4 : ‖⁅H, P⁆‖ ≤ 8 * ‖G‖ * (C₁ * v ^ k) := by
    have e1 : H * Y = Y * K + R := by rw [hR]; abel
    have e2 : Y' * H = K * Y' + Y' * R * Y' := by
      calc Y' * H = Y' * (H * Y) * Y' := by rw [mul_assoc, mul_assoc, hYY', mul_one]
        _ = (Y' * Y) * K * Y' + Y' * R * Y' := by rw [e1]; noncomm_ring
        _ = _ := by rw [hY'Y, one_mul]
    have e3 : ⁅H, P⁆ = R * G * Y' - Y * G * Y' * R * Y' := by
      calc ⁅H, P⁆ = (H * Y) * G * Y' - Y * G * (Y' * H) := by
            rw [Ring.lie_def, hP]
            noncomm_ring
        _ = Y * (K * G - G * K) * Y' + (R * G * Y' - Y * G * Y' * R * Y') := by
            rw [e1, e2]
            noncomm_ring
        _ = _ := by rw [hKG, sub_self, mul_zero, zero_mul, zero_add]
    rw [e3]
    have e4 : ‖R * G * Y'‖ ≤ C₁ * v ^ k * ‖G‖ * 2 :=
      (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (by gcongr)) hY'n
        (norm_nonneg _) (by positivity))
    have e5 : ‖Y * G * Y' * R * Y'‖ ≤ 3 / 2 * ‖G‖ * 2 * (C₁ * v ^ k) * 2 := by
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ hY'n (norm_nonneg _) (by positivity))
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ hRn (norm_nonneg _) (by positivity))
      refine (norm_mul_le _ _).trans (mul_le_mul ?_ hY'n (norm_nonneg _) (by positivity))
      exact (norm_mul_le _ _).trans (by gcongr)
    refine (norm_sub_le _ _).trans ((add_le_add e4 e5).trans_eq ?_)
    ring
  have h5 : flow H t G - G = (flow H t P - P) + (P - G) - flow H t (P - G) := by
    have e1 : flow H t P = flow H t (P - G) + flow H t G := by rw [← flow_add, sub_add_cancel]
    rw [e1]
    abel
  have h6 := norm_flow_sub_le P t hH
  have h7 := norm_flow_le (P - G) t hH
  have h8 := norm_sub_le ((flow H t P - P) + (P - G)) (flow H t (P - G))
  have h9 := norm_add_le (flow H t P - P) (P - G)
  have h10 := mul_le_mul_of_nonneg_left h4 (abs_nonneg t)
  rw [h5]
  have h11 : ‖flow H t P - P + (P - G) - flow H t (P - G)‖ ≤
      |t| * (8 * ‖G‖ * (C₁ * v ^ k)) + 2 * (4 * ‖G‖ * C₂ * v) := by linarith
  refine h11.trans ?_
  have h12 : 0 ≤ 8 * ‖G‖ * C₁ * v := by positivity
  have h13 : 0 ≤ 8 * ‖G‖ * C₂ * (|t| * v ^ k) := by positivity
  calc _ ≤ 8 * ‖G‖ * (C₁ + C₂) * (v + |t| * v ^ k) := by nlinarith
    _ = _ := by rw [one_div, div_eq_mul_inv, hv, inv_pow]

end ManyBody

end
