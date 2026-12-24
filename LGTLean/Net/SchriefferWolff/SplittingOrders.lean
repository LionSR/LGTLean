/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.Splitting

/-!
# The Schrieffer–Wolff transformation of a general splitting: orders one to four, and stars

Let `𝒟`, `L` be a splitting of a derivation (`ManyBody.BlockSplitting`) and `ε V` a perturbation,
with the coefficients `S_n = L Z_n` of the generator and `K_n = 𝒟 Z_n` of the block-diagonal
perturbation. Write `V_od = V - 𝒟 V`. Without further assumptions `Z_1 = V` and

* `Z_2 = (1 / 2) [S_1, V + K_1]`,
* `Z_3 = (1 / 2) ([S_2, V + K_1] + [S_1, K_2]) + (1 / 12) [S_1, [S_1, V - K_1]]`,
* `Z_4 = (1 / 2) ([S_3, V + K_1] + [S_2, K_2] + [S_1, K_3])
    + (1 / 12) ([S_1, [S_2, V - K_1]] + [S_2, [S_1, V - K_1]] - [S_1, [S_1, K_2]])`.

These are the orders two to four of the identity
`K + δ S = V + (1 / 2) [S, V + K] + (1 / 12) [S, [S, V - K]] - …`, whose coefficients are those of
`x / (e^x - 1)`. If `𝒟 [L X, 𝒟 Y] = 0`, which holds if `𝒟 L = 0` and `𝒟` is linear over its range,
then

* `K_1 = 𝒟 V`,
* `K_2 = (1 / 2) 𝒟 [S_1, V_od]`,
* `K_3 = (1 / 2) 𝒟 [S_2, V_od] + (1 / 12) 𝒟 [S_1, [S_1, V_od]]`,
* `K_4 = (1 / 2) 𝒟 [S_3, V_od]
    + (1 / 12) 𝒟 ([S_1, [S_2, V_od]] + [S_2, [S_1, V_od]] - [S_1, [S_1, K_2]])`.

For two blocks two commutators with `S` map block-off-diagonal elements to block-off-diagonal
ones; the terms with `1 / 12` in `K_3` and the first two of them in `K_4` vanish, and the last one
is `-(1 / 24) 𝒟 [S_1, [S_1, [S_1, V_od]]]`. These are `H1`, `H2`, `H3` (lines
1003–1005) of Bravyi, DiVincenzo and Loss, arXiv:1105.0675, `longSWpaper_v5.tex`. For more blocks
the third order has the additional term.

In a star algebra with `𝒟 (X*) = 𝒟(X)*` and `L (X*) = -(L X)*`, a self-adjoint `V` and real `ε`,
the generator is antihermitian, `e^S` is unitary and `K` is self-adjoint.

The file states no gauge theory and belongs in QICLean.

## Main results

* `ManyBody.BlockSplitting.coeff_two` to `ManyBody.BlockSplitting.coeff_four`,
  `ManyBody.BlockSplitting.effectiveCoeff_one` to `ManyBody.BlockSplitting.effectiveCoeff_four`.
* `ManyBody.BlockSplitting.star_generator`, `ManyBody.BlockSplitting.isSelfAdjoint_effective`,
  `ManyBody.BlockSplitting.exp_generator_mem_unitary`.
-/

open Finset
open scoped Nat

namespace ManyBody

namespace BlockSplitting

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {δ : A →ₗ.[ℂ] A} (P : BlockSplitting δ)

/-! ### The orders one to four -/

/-- The coefficient `S_n = L Z_n` of the generator for the perturbation `ε V`. -/
noncomputable def generatorCoeff (V : A) (n : ℕ) : A :=
  P.prim (P.coeff (Pi.single 1 V) n)

/-- The coefficient `K_n = 𝒟 Z_n` of the block-diagonal perturbation for the perturbation
`ε V`. -/
noncomputable def effectiveCoeff (V : A) (n : ℕ) : A :=
  P.diag (P.coeff (Pi.single 1 V) n)

theorem generatorCoeff_zero (V : A) : P.generatorCoeff V 0 = 0 := by
  rw [generatorCoeff, P.coeff_zero (Pi.single_eq_of_ne zero_ne_one _), map_zero]

/-- `S_1 = L V`. -/
theorem generatorCoeff_one (V : A) : P.generatorCoeff V 1 = P.prim V := by
  rw [generatorCoeff, P.coeff_one]

/-- **First order**, `K_1 = 𝒟 V`. -/
theorem effectiveCoeff_one (V : A) : P.effectiveCoeff V 1 = P.diag V := by
  rw [effectiveCoeff, P.coeff_one]

section Orders

variable {R : Type*} [Ring R]

private theorem ringLie_zero (x : R) : ⁅x, (0 : R)⁆ = 0 := by
  rw [Ring.lie_def, mul_zero, zero_mul, sub_zero]

private theorem ringLie_add (x y z : R) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

private theorem ringLie_sub (x y z : R) : ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

private theorem ringLie_smul [Algebra ℂ R] (c : ℂ) (x y : R) : ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  rw [Ring.lie_def, Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

variable {S X : ℕ → R} (hS : S 0 = 0) (hX : X 0 = 0)
include hS

private theorem nestedLie_succ' (k n : ℕ) :
    nestedLie S X (k + 1) n = ∑ i ∈ range n, ⁅S (i + 1), nestedLie S X k (n - (i + 1))⁆ := by
  rw [nestedLie, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ', hS]
  simp [Ring.lie_def]

include hX

private theorem nestedLie_self (k : ℕ) : nestedLie S X k k = 0 := by
  induction k with
  | zero => exact hX
  | succ k ih =>
    rw [nestedLie_succ' hS]
    refine sum_eq_zero fun i hi ↦ ?_
    rcases i with _ | i
    · rw [show k + 1 - (0 + 1) = k by omega, ih, Ring.lie_def, mul_zero, zero_mul, sub_zero]
    · rw [nestedLie_eq_zero hS X (by have := mem_range.mp hi; omega), Ring.lie_def, mul_zero,
        zero_mul, sub_zero]

private theorem nestedLie_pred (k : ℕ) :
    nestedLie S X (k + 1) (k + 2) = ⁅S 1, nestedLie S X k (k + 1)⁆ := by
  rw [nestedLie_succ' hS, sum_eq_single 0]
  · rfl
  · intro i hi h0
    rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr h0) with rfl | h
    · rw [show k + 2 - (1 + 1) = k by omega, nestedLie_self hS hX, Ring.lie_def, mul_zero, zero_mul,
        sub_zero]
    · rw [nestedLie_eq_zero hS X (by have := mem_range.mp hi; omega), Ring.lie_def, mul_zero,
        zero_mul, sub_zero]
  · simp

private theorem nestedLie_one_three : nestedLie S X 1 3 = ⁅S 1, X 2⁆ + ⁅S 2, X 1⁆ := by
  rw [nestedLie_succ' hS]
  simp [sum_range_succ, nestedLie_zero, hX, ringLie_zero]

private theorem nestedLie_one_four :
    nestedLie S X 1 4 = ⁅S 1, X 3⁆ + ⁅S 2, X 2⁆ + ⁅S 3, X 1⁆ := by
  rw [nestedLie_succ' hS]
  simp [sum_range_succ, nestedLie_zero, hX, ringLie_zero]

private theorem nestedLie_two_four :
    nestedLie S X 2 4 = ⁅S 1, ⁅S 1, X 2⁆ + ⁅S 2, X 1⁆⁆ + ⁅S 2, ⁅S 1, X 1⁆⁆ := by
  have h1 : nestedLie S X 1 1 = 0 := nestedLie_self hS hX 1
  have h0 : nestedLie S X 1 0 = 0 := nestedLie_eq_zero hS X one_pos
  have h2 : nestedLie S X 1 2 = ⁅S 1, X 1⁆ := nestedLie_pred hS hX 0
  rw [nestedLie_succ' hS]
  simp [sum_range_succ, nestedLie_one_three hS hX, h0, h1, h2, ringLie_zero]

end Orders

variable (V : A)

omit [NormedAlgebra ℂ A] in
private theorem single_zero : (Pi.single 1 V : ℕ → A) 0 = 0 := Pi.single_eq_of_ne zero_ne_one _

omit [NormedAlgebra ℂ A] in
private theorem single_two : (Pi.single 1 V : ℕ → A) 2 = 0 :=
  Pi.single_eq_of_ne (by norm_num) _

omit [NormedAlgebra ℂ A] in
private theorem single_three : (Pi.single 1 V : ℕ → A) 3 = 0 :=
  Pi.single_eq_of_ne (by norm_num) _

/-- The coefficient `Z_n - 𝒟 Z_n` of `δ S`. -/
private noncomputable def sourceCoeff (n : ℕ) : A :=
  P.coeff (Pi.single 1 V) n - P.effectiveCoeff V n

/-- The recursion, sorted by the number of commutators. -/
private theorem coeff_eq_range (n : ℕ) : P.coeff (Pi.single 1 V) n =
    ∑ k ∈ range (n + 1), (((k ! : ℝ)⁻¹ : ℝ) : ℂ) •
        nestedLie (P.generatorCoeff V) (Pi.single 1 V) k n -
      ∑ k ∈ range (n + 1), (expTailCoeff k : ℂ) • nestedLie (P.generatorCoeff V)
        (P.sourceCoeff V) k n :=
  P.coeff_eq (single_zero V) n

private theorem sourceCoeff_apply (n : ℕ) :
    P.sourceCoeff V n = P.coeff (Pi.single 1 V) n - P.effectiveCoeff V n := rfl

private theorem source_zero : P.sourceCoeff V 0 = 0 := by
  simp [sourceCoeff, effectiveCoeff, P.coeff_zero (single_zero V)]

/-- **The second order**, `Z_2 = (1 / 2) [S_1, V + K_1]`, for every splitting. -/
theorem coeff_two : P.coeff (Pi.single 1 V) 2 =
    (1 / 2 : ℂ) • ⁅P.generatorCoeff V 1, V + P.effectiveCoeff V 1⁆ := by
  have hS := P.generatorCoeff_zero V
  have hY := P.source_zero V
  rw [coeff_eq_range]
  simp only [sum_range_succ, sum_range_zero, nestedLie_self hS (single_zero V),
    nestedLie_self hS hY, nestedLie_pred hS (single_zero V), nestedLie_pred hS hY, nestedLie_zero,
    single_two, Pi.single_eq_same, P.sourceCoeff_apply, P.coeff_one, ringLie_sub, ringLie_add]
  norm_num [expTailCoeff, Nat.factorial]
  module

/-- **The third order**,
`Z_3 = (1 / 2) [S_2, V + K_1] + (1 / 2) [S_1, K_2] + (1 / 12) [S_1, [S_1, V - K_1]]`, for every
splitting. -/
theorem coeff_three : P.coeff (Pi.single 1 V) 3 =
    (1 / 2 : ℂ) • (⁅P.generatorCoeff V 2, V + P.effectiveCoeff V 1⁆ +
        ⁅P.generatorCoeff V 1, P.effectiveCoeff V 2⁆) +
      (1 / 12 : ℂ) • ⁅P.generatorCoeff V 1, ⁅P.generatorCoeff V 1,
        V - P.effectiveCoeff V 1⁆⁆ := by
  have hS := P.generatorCoeff_zero V
  have hY := P.source_zero V
  rw [coeff_eq_range]
  simp only [sum_range_succ, sum_range_zero, nestedLie_self hS (single_zero V),
    nestedLie_self hS hY, nestedLie_pred hS (single_zero V), nestedLie_pred hS hY, nestedLie_zero,
    nestedLie_one_three hS (single_zero V), nestedLie_one_three hS hY, single_two, single_three,
    Pi.single_eq_same, P.sourceCoeff_apply, P.coeff_one, P.coeff_two, ringLie_sub,
    ringLie_add, ringLie_smul, ringLie_zero]
  norm_num [expTailCoeff, Nat.factorial]
  module

/-- **The fourth order**,
`Z_4 = (1 / 2) ([S_3, V + K_1] + [S_2, K_2] + [S_1, K_3])
  + (1 / 12) ([S_1, [S_2, V - K_1]] + [S_2, [S_1, V - K_1]] - [S_1, [S_1, K_2]])`, for every
splitting. -/
theorem coeff_four : P.coeff (Pi.single 1 V) 4 =
    (1 / 2 : ℂ) • (⁅P.generatorCoeff V 3, V + P.effectiveCoeff V 1⁆ +
        ⁅P.generatorCoeff V 2, P.effectiveCoeff V 2⁆ +
        ⁅P.generatorCoeff V 1, P.effectiveCoeff V 3⁆) +
      (1 / 12 : ℂ) • (⁅P.generatorCoeff V 1, ⁅P.generatorCoeff V 2, V - P.effectiveCoeff V 1⁆⁆ +
        ⁅P.generatorCoeff V 2, ⁅P.generatorCoeff V 1, V - P.effectiveCoeff V 1⁆⁆ -
        ⁅P.generatorCoeff V 1, ⁅P.generatorCoeff V 1, P.effectiveCoeff V 2⁆⁆) := by
  have hS := P.generatorCoeff_zero V
  have hY := P.source_zero V
  have h4 : (Pi.single 1 V : ℕ → A) 4 = 0 := Pi.single_eq_of_ne (by norm_num) _
  rw [coeff_eq_range]
  simp only [sum_range_succ, sum_range_zero, nestedLie_self hS (single_zero V),
    nestedLie_self hS hY, nestedLie_pred hS (single_zero V), nestedLie_pred hS hY, nestedLie_zero,
    nestedLie_one_four hS (single_zero V), nestedLie_one_four hS hY,
    nestedLie_two_four hS (single_zero V), nestedLie_two_four hS hY, single_two, single_three, h4,
    Pi.single_eq_same, P.sourceCoeff_apply, P.coeff_one, P.coeff_two, P.coeff_three,
    ringLie_sub, ringLie_add, ringLie_smul, ringLie_zero]
  norm_num [expTailCoeff, Nat.factorial]
  module

/-- `𝒟 [L X, 𝒟 Y] = 0` if `𝒟 L = 0` and `𝒟` is linear over its range from both sides. -/
theorem diag_lie_prim_diag (hP : P.IsReduced)
    (hl : ∀ X Y, P.diag (P.diag Y * X) = P.diag Y * P.diag X)
    (hr : ∀ X Y, P.diag (X * P.diag Y) = P.diag X * P.diag Y) (X Y : A) :
    P.diag ⁅P.prim X, P.diag Y⁆ = 0 := by
  rw [Ring.lie_def, map_sub, hl, hr, hP.diag_prim, zero_mul, mul_zero, sub_zero]

variable {P} (h : ∀ X Y, P.diag ⁅P.prim X, P.diag Y⁆ = 0)
include h

private theorem diag_lie (n m : ℕ) : P.diag ⁅P.generatorCoeff V n, P.effectiveCoeff V m⁆ = 0 :=
  h _ _

/-- `𝒟 [S_n, V] = 𝒟 [S_n, V - 𝒟 V]`. -/
private theorem diag_lie_self (n : ℕ) :
    P.diag ⁅P.generatorCoeff V n, V⁆ = P.diag ⁅P.generatorCoeff V n, V - P.diag V⁆ := by
  rw [ringLie_sub, map_sub, generatorCoeff, h, sub_zero]

/-- **Second order**, `K_2 = (1 / 2) 𝒟 [S_1, V - 𝒟 V]`. For two blocks: arXiv:1105.0675, `H1`,
line 1003. -/
theorem effectiveCoeff_two : P.effectiveCoeff V 2 =
    (1 / 2 : ℂ) • P.diag ⁅P.generatorCoeff V 1, V - P.diag V⁆ := by
  rw [effectiveCoeff, coeff_two, map_smul, ringLie_add, map_add, diag_lie V h, add_zero,
    diag_lie_self V h]

/-- **Third order**,
`K_3 = (1 / 2) 𝒟 [S_2, V - 𝒟 V] + (1 / 12) 𝒟 [S_1, [S_1, V - 𝒟 V]]`. For two blocks the second
term is zero: arXiv:1105.0675, `H2`, line 1004. -/
theorem effectiveCoeff_three : P.effectiveCoeff V 3 =
    (1 / 2 : ℂ) • P.diag ⁅P.generatorCoeff V 2, V - P.diag V⁆ +
      (1 / 12 : ℂ) • P.diag ⁅P.generatorCoeff V 1, ⁅P.generatorCoeff V 1, V - P.diag V⁆⁆ := by
  rw [effectiveCoeff, coeff_three, effectiveCoeff_one, map_add, map_smul, map_smul, map_add,
    diag_lie V h, add_zero, ringLie_add, map_add, ← P.effectiveCoeff_one V, diag_lie V h, add_zero,
    diag_lie_self V h, P.effectiveCoeff_one V]

/-- **Fourth order**, `K_4 = (1 / 2) 𝒟 [S_3, V_od]
  + (1 / 12) 𝒟 ([S_1, [S_2, V_od]] + [S_2, [S_1, V_od]] - [S_1, [S_1, K_2]])` with
`V_od = V - 𝒟 V`. For two blocks the first two terms with `1 / 12` are zero and `K_2` is the
block-diagonal part of `(1 / 2) [S_1, V_od]`: arXiv:1105.0675, `H3`, line 1005. -/
theorem effectiveCoeff_four : P.effectiveCoeff V 4 =
    (1 / 2 : ℂ) • P.diag ⁅P.generatorCoeff V 3, V - P.diag V⁆ +
      (1 / 12 : ℂ) • P.diag (⁅P.generatorCoeff V 1, ⁅P.generatorCoeff V 2, V - P.diag V⁆⁆ +
        ⁅P.generatorCoeff V 2, ⁅P.generatorCoeff V 1, V - P.diag V⁆⁆ -
        ⁅P.generatorCoeff V 1, ⁅P.generatorCoeff V 1, P.effectiveCoeff V 2⁆⁆) := by
  rw [effectiveCoeff, coeff_four, map_add, map_smul, map_smul, map_add, map_add, diag_lie V h,
    diag_lie V h, add_zero, add_zero, ringLie_add, map_add, diag_lie V h, add_zero,
    diag_lie_self V h, P.effectiveCoeff_one V]

end BlockSplitting

/-! ### Star algebras -/

section Star

variable {R : Type*} [Ring R] [StarRing R]

/-- Nested commutators of self-adjoint elements with antihermitian ones are self-adjoint. -/
theorem star_nestedLie {S X : ℕ → R} {n : ℕ} (hS : ∀ i ≤ n, star (S i) = -S i)
    (hX : ∀ i ≤ n, star (X i) = X i) (k : ℕ) : star (nestedLie S X k n) = nestedLie S X k n := by
  induction k generalizing n with
  | zero => exact hX n le_rfl
  | succ k ih =>
    rw [nestedLie, star_sum]
    refine sum_congr rfl fun ij hij ↦ ?_
    have h1 := mem_antidiagonal.mp hij
    rw [Ring.lie_def, star_sub, star_mul, star_mul, hS _ (by omega),
      ih (fun i hi ↦ hS i (by omega)) fun i hi ↦ hX i (by omega)]
    noncomm_ring

end Star

namespace BlockSplitting

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [StarModule ℂ A]
  {δ : A →ₗ.[ℂ] A} {P : BlockSplitting δ} (hd : ∀ X, P.diag (star X) = star (P.diag X))
  (hp : ∀ X, P.prim (star X) = -star (P.prim X))
include hd hp

/-- If `𝒟` commutes with the star, `L` anticommutes with it and the `V_n` are self-adjoint, the
coefficients `Z_n` are self-adjoint. -/
theorem star_coeff {V : ℕ → A} (hV : ∀ n, star (V n) = V n) (n : ℕ) :
    star (P.coeff V n) = P.coeff V n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hS : ∀ i < n, star (P.prim (P.coeff V i)) = -P.prim (P.coeff V i) := fun i hi ↦ by
      rw [eq_neg_iff_add_eq_zero, ← neg_eq_iff_add_eq_zero, ← hp, ih i hi]
    have hY : ∀ i < n, star (P.coeff V i - P.diag (P.coeff V i)) =
        P.coeff V i - P.diag (P.coeff V i) := fun i hi ↦ by rw [star_sub, ← hd, ih i hi]
    rw [coeff, star_sub, star_sum, star_sum]
    have h1 : ∀ i ≤ n, star (if _h : i < n then P.prim (P.coeff V i) else 0) =
        -(if _h : i < n then P.prim (P.coeff V i) else 0) := fun i _ ↦ by
      split_ifs with h
      · exact hS i h
      · rw [star_zero, neg_zero]
    have h2 : ∀ i ≤ n, star (if _h : i < n then P.coeff V i - P.diag (P.coeff V i) else 0) =
        if _h : i < n then P.coeff V i - P.diag (P.coeff V i) else 0 := fun i _ ↦ by
      split_ifs with h
      · exact hY i h
      · exact star_zero A
    congr 1 <;> refine sum_congr rfl fun k _ ↦ ?_
    · rw [star_smul, star_nestedLie h1 (fun i _ ↦ hV i), Complex.star_def, Complex.conj_ofReal]
    · rw [star_smul, star_nestedLie h1 h2, Complex.star_def, Complex.conj_ofReal]

variable [ContinuousStar A]

/-- `Z(ε)` is self-adjoint for real `ε` and self-adjoint `V_n`. -/
theorem star_series {V : ℕ → A} (hV : ∀ n, star (V n) = V n) (ε : ℝ) :
    star (P.series V ε) = P.series V ε := by
  rw [series, tsum_star]
  refine tsum_congr fun n ↦ ?_
  rw [star_smul, star_coeff hd hp hV, star_pow, Complex.star_def, Complex.conj_ofReal]

/-- **The generator is antihermitian** for real `ε` and self-adjoint `V_n`. -/
theorem star_generator {V : ℕ → A} (hV : ∀ n, star (V n) = V n) (ε : ℝ) :
    star (P.generator V ε) = -P.generator V ε := by
  rw [generator, eq_neg_iff_add_eq_zero, ← neg_eq_iff_add_eq_zero, ← hp,
    star_series hd hp hV]

/-- **The block-diagonal perturbation is self-adjoint** for real `ε` and self-adjoint `V_n`. -/
theorem isSelfAdjoint_effective {V : ℕ → A} (hV : ∀ n, star (V n) = V n)
    (ε : ℝ) : IsSelfAdjoint (P.effective V ε) := by
  rw [isSelfAdjoint_iff, effective, ← hd, star_series hd hp hV]

/-- **`e^S` is unitary** for real `ε` and self-adjoint `V_n`. -/
theorem exp_generator_mem_unitary [CompleteSpace A] {V : ℕ → A} (hV : ∀ n, star (V n) = V n)
    (ε : ℝ) : NormedSpace.exp (P.generator V ε) ∈ unitary A := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h1 : ∀ S : A, NormedSpace.exp S * NormedSpace.exp (-S) = 1 := fun S ↦ by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
      NormedSpace.exp_zero]
  have h2 := h1 (-P.generator V ε)
  rw [neg_neg] at h2
  rw [Unitary.mem_iff, NormedSpace.star_exp, star_generator hd hp hV]
  exact ⟨h2, h1 _⟩

end BlockSplitting

end ManyBody
