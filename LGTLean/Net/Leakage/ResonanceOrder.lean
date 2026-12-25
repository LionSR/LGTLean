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
`LGTLean.Models.QuantumLink.NoncompliantResonance` shows that the power is optimal. The constant `C`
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
  have h2 : ∀ i, m - (i + 1) = m - 1 - i := fun i ↦ by lia
  simp only [h2]
  abel

/-- **A charge is conserved up to the order of the first resonance.** Let `A` be Hermitian, and let
`G` commute with `N` and with the effective generators `D_m`, `m < k`, of `A + V N`. Then there are
`C` and `V₀` such that `‖τ_t(G) - G‖ ≤ C (1 / V + |t| / V^k)` under `A + V N` for all `V ≥ V₀` and
all `t`. -/
theorem exists_norm_flow_sub_le_of_order {n : ι → ℝ} {A G : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hGN : Commute (diagonalReal n) G) {k : ℕ}
    (hG : ∀ m < k, Commute (effectiveOrder n A m) G) :
    ∃ C V₀ : ℝ, 0 ≤ C ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V → ∀ t : ℝ,
      ‖flow (A + V • diagonalReal n) t G - G‖ ≤ C * (1 / V + |t| / V ^ k) := by
  sorry

end ManyBody

end
