/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.GapInverse
import LGTLean.Net.SchriefferWolff.NestedCommutators

/-!
# The Schrieffer–Wolff series, to every order, with its radius of convergence

Let `p₀` be a projection in a C*-algebra, `δ` a closed derivation, to be read as `[H₀, ·]` with a
bounded or an unbounded `H₀`, and `L` an inverse of `δ` on the elements block-off-diagonal with
respect to `p₀`, with `‖L X‖ ≤ κ ‖X‖` (`ManyBody.IsDerivationInverse`). Let `D` be block-diagonal
and `W` block-off-diagonal, both of norm at most `v`. The generator and the block-diagonalized
operator are constructed as power series,

`S(ε) = Σ_n εⁿ S_n`, `S_0 = 0`,
`S_{n+1} = L (-[D, S_n] + Σ_k a_k (ad S)^k (W)_n)`,

`e^{S(ε)} (H₀ + ε (D + W)) e^{-S(ε)} = H₀ + ε D + Σ_n εⁿ⁺¹ Σ_k b_k (ad S)^k (W)_n`,

which without `H₀` reads `δ(e^S) = e^S ε (D + W) - (ε D + Σ …) e^S`
(`ManyBody.exp_generatorSeries_mem_graph`),
where `a_k`, `b_k` are the Taylor coefficients of `x coth x` and `tanh (x / 2)` and
`(ad S)^k (W)_n` is the sum of `[S_{n_1}, … [S_{n_k}, W]]` over `n_1 + … + n_k = n`.

* **Radius.** The series converge absolutely for `5 κ v |ε| ≤ 1`, and `‖S(ε)‖ ≤ 1 / 2` there. For
  a gap `Δ` and `κ = 1 / Δ` the condition is `‖ε V‖ ≤ Δ / 5`.
* **Truncation.** With `q = 5 κ v |ε| ≤ 1`, the error of `S` after the order `N` is at most
  `q^{N+1} / 2`, and that of the block-diagonalized operator after the order `N + 1` is at most
  `(5 / 8) |ε| v q^{N+1}`.

The proof bounds the partial sums `σ_N = Σ_{n ≤ N} ‖S_n‖ ρⁿ` directly from the recursion:
`2 σ_N ≤ 1` implies `σ_{N+1} ≤ ρ κ v (2 σ_N + Σ_k |a_k| (2 σ_N)^k) ≤ (5 / 2) ρ κ v`.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, `Seq1`–`Heff` (lines 948–985), and the convergence lemma of the subsection
`subs:convergence` (lines 1227–1233). The source continues the spectral projection analytically and
obtains the radius `ε_c / (8 (1 + 2 |I₀| / (π Δ)))` with `ε_c = Δ / (2 ‖V‖)`, at most
`Δ / (16 ‖V‖)` and decreasing with the width `|I₀|` of the interval. The radius proved here,
`Δ / (5 ‖V‖)`, does not depend on the width. The source gives no truncation error in this
subsection.

## Main definitions

* `ManyBody.generatorCoeff` — `S_n`.
* `ManyBody.transformedCoeff` — the coefficients of the block-diagonalized operator.

## Main results

* `ManyBody.sum_norm_generatorCoeff_le` — the bound of the partial sums.
* `ManyBody.exp_generatorSeries_mem_graph` — the block-diagonalization, for a closed derivation.
* `ManyBody.exp_generatorSeries_conj` — the same for an element `H₀`.
* `ManyBody.norm_generatorSeries_sub_sum_le`, `ManyBody.norm_transformed_sub_sum_le` — the
  truncation errors.
-/

open PowerSeries Finset
open scoped Nat

namespace ManyBody

/-! ### The recursion -/

section Def

variable {R : Type*} [Ring R]

/-- An odd number of commutators with block-off-diagonal elements maps block-off-diagonal
elements to block-diagonal ones, and an even number to block-off-diagonal ones. -/
theorem nestedLie_parity {p : R} {S : ℕ → R} {X : R} (hS : ∀ n, IsOffDiag p (S n))
    (hX : IsOffDiag p X) (k m : ℕ) :
    (Even k → IsOffDiag p (nestedLie S (Pi.single 0 X) k m)) ∧
      (Odd k → Commute p (nestedLie S (Pi.single 0 X) k m)) := by
  induction k generalizing m with
  | zero =>
    refine ⟨fun _ ↦ ?_, fun h ↦ absurd h (by decide)⟩
    rcases m with _ | m
    · exact hX
    · exact isOffDiag_zero
  | succ k ih =>
    refine ⟨fun h ↦ isOffDiag_sum fun ij _ ↦ (hS _).lie ((ih _).2 ?_), fun h ↦
      Commute.sum_right _ _ _ fun ij _ ↦ (hS _).commute_lie ((ih _).1 ?_)⟩
    · rwa [Nat.even_add_one, Nat.not_even_iff_odd] at h
    · rwa [Nat.odd_add_one, Nat.not_odd_iff_even] at h

end Def

variable {A : Type*}

section Coeff

variable [NormedRing A] [NormedAlgebra ℂ A]

/-- **The coefficients `S_n` of the generator**: `S_0 = 0` and
`S_{n+1} = L (-[D, S_n] + Σ_k a_k (ad S)^k (W)_n)`. The right-hand side involves `S_0, …, S_n`
only, see `ManyBody.generatorCoeff_succ`. Source: arXiv:1105.0675, `Seq2`, line 970. -/
noncomputable def generatorCoeff (L : A →L[ℂ] A) (D W : A) : ℕ → A
  | 0 => 0
  | n + 1 => L (-⁅D, generatorCoeff L D W n⁆ + ∑ k ∈ range (n + 1), (cothCoeff k : ℂ) •
      nestedLie (fun i ↦ if _h : i < n + 1 then generatorCoeff L D W i else 0)
        (Pi.single 0 W) k n)

theorem generatorCoeff_zero (L : A →L[ℂ] A) (D W : A) : generatorCoeff L D W 0 = 0 := by
  rw [generatorCoeff]

theorem generatorCoeff_succ (L : A →L[ℂ] A) (D W : A) (n : ℕ) :
    generatorCoeff L D W (n + 1) = L (-⁅D, generatorCoeff L D W n⁆ +
      ∑ k ∈ range (n + 1), (cothCoeff k : ℂ) •
        nestedLie (generatorCoeff L D W) (Pi.single 0 W) k n) := by
  rw [generatorCoeff]
  congr 2
  refine sum_congr rfl fun k _ ↦ ?_
  rw [nestedLie_congr (fun i hi ↦ dite_eq_left (Nat.lt_succ_of_le hi)) fun _ _ ↦ rfl]

/-- **The coefficients of the block-diagonalized operator** in excess of `H₀ + ε D`: the
coefficient of `εⁿ⁺¹` is `Σ_k b_k (ad S)^k (W)_n`. Source: arXiv:1105.0675, `Heff`, line 981. -/
noncomputable def transformedCoeff (L : A →L[ℂ] A) (D W : A) (n : ℕ) : A :=
  ∑ k ∈ range (n + 1), (tanhCoeff k : ℂ) • nestedLie (generatorCoeff L D W) (Pi.single 0 W) k n

/-- The generator `S(ε) = Σ_n εⁿ S_n`. -/
noncomputable def generatorSeries (L : A →L[ℂ] A) (D W : A) (ε : ℂ) : A :=
  ∑' n, ε ^ n • generatorCoeff L D W n

end Coeff

/-! ### The bounds of the coefficients -/

section Majorant

variable [NormedRing A] [NormedAlgebra ℂ A] {ρ : ℝ} {L : A →L[ℂ] A} {D W : A} {κ v : ℝ}

/-- **The bound of the generator**: for `5 κ v ρ ≤ 1` the partial sums of `‖S_n‖ ρⁿ` are at most
`(5 / 2) κ v ρ ≤ 1 / 2`. -/
theorem sum_norm_generatorCoeff_le (hκ : 0 ≤ κ) (hL : ∀ X, ‖L X‖ ≤ κ * ‖X‖) (hD : ‖D‖ ≤ v)
    (hW : ‖W‖ ≤ v) (hρ : 0 ≤ ρ) (h : 5 * κ * v * ρ ≤ 1) (M : ℕ) :
    ∑ n ∈ range M, ‖generatorCoeff L D W n‖ * ρ ^ n ≤ 5 / 2 * κ * v * ρ := by
  have hv : 0 ≤ v := (norm_nonneg _).trans hD
  induction M with
  | zero =>
    rw [range_zero, sum_empty]
    positivity
  | succ M ih =>
    rw [sum_range_succ', generatorCoeff_zero, norm_zero, zero_mul, add_zero]
    have h1 := sum_norm_sum_smul_nestedLie_le hρ ih (sum_norm_single_le hρ W M)
      (sum_abs_mul_pow_le_tsum (by positivity) (by linarith) summable_abs_cothCoeff M)
    calc ∑ n ∈ range M, ‖generatorCoeff L D W (n + 1)‖ * ρ ^ (n + 1)
        ≤ ∑ n ∈ range M, κ * ρ * (2 * v * (‖generatorCoeff L D W n‖ * ρ ^ n) +
            ‖∑ k ∈ range (n + 1), (cothCoeff k : ℂ) •
              nestedLie (generatorCoeff L D W) (Pi.single 0 W) k n‖ * ρ ^ n) := by
          refine sum_le_sum fun n _ ↦ ?_
          have h2 : ‖generatorCoeff L D W (n + 1)‖ ≤ κ * (2 * v * ‖generatorCoeff L D W n‖ +
              ‖∑ k ∈ range (n + 1), (cothCoeff k : ℂ) •
                nestedLie (generatorCoeff L D W) (Pi.single 0 W) k n‖) := by
            rw [generatorCoeff_succ]
            refine (hL _).trans (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hκ)
            rw [norm_neg]
            gcongr
            refine (norm_lie_le _ _).trans ?_
            gcongr
          refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
          ring
      _ = κ * ρ * (2 * v * ∑ n ∈ range M, ‖generatorCoeff L D W n‖ * ρ ^ n +
            ∑ n ∈ range M, ‖∑ k ∈ range (n + 1), (cothCoeff k : ℂ) •
              nestedLie (generatorCoeff L D W) (Pi.single 0 W) k n‖ * ρ ^ n) := by
          rw [← mul_sum, sum_add_distrib, ← mul_sum]
      _ ≤ κ * ρ * (2 * v * (1 / 2) + 3 / 2 * v) := by
          have h3 : ∑ n ∈ range M, ‖generatorCoeff L D W n‖ * ρ ^ n ≤ 1 / 2 := by linarith
          have h4 := h1.trans (mul_le_mul tsum_abs_cothCoeff_le hW (norm_nonneg _) (by norm_num))
          gcongr
      _ = 5 / 2 * κ * v * ρ := by ring

/-- The bound of the coefficients of the block-diagonalized operator: for `5 κ v ρ ≤ 1` the
partial sums of their norms times `ρⁿ` are at most `(5 / 8) v`. -/
theorem sum_norm_transformedCoeff_le (hκ : 0 ≤ κ) (hL : ∀ X, ‖L X‖ ≤ κ * ‖X‖) (hD : ‖D‖ ≤ v)
    (hW : ‖W‖ ≤ v) (hρ : 0 ≤ ρ) (h : 5 * κ * v * ρ ≤ 1) (M : ℕ) :
    ∑ n ∈ range M, ‖transformedCoeff L D W n‖ * ρ ^ n ≤ 5 / 8 * v := by
  have hv : 0 ≤ v := (norm_nonneg _).trans hD
  exact (sum_norm_sum_smul_nestedLie_le hρ (sum_norm_generatorCoeff_le hκ hL hD hW hρ h M)
    (sum_norm_single_le hρ W M)
    (sum_abs_mul_pow_le_tsum (by positivity) (by linarith) summable_abs_tanhCoeff M)).trans
    (mul_le_mul tsum_abs_tanhCoeff_le hW (norm_nonneg _) (by norm_num))

end Majorant

/-! ### The block-diagonalization -/

section Main

variable [NormedRing A] [NormedAlgebra ℂ A] {p₀ H₀ D W : A} {δ : A →ₗ.[ℂ] A} {κ v : ℝ}
  {L : A →L[ℂ] A} {ε : ℂ}

/-- The coefficients of the generator are block-off-diagonal. -/
theorem isOffDiag_generatorCoeff (hL : IsDerivationInverse p₀ δ κ L) (n : ℕ) :
    IsOffDiag p₀ (generatorCoeff L D W n) := by
  cases n with
  | zero =>
    rw [generatorCoeff_zero]
    exact isOffDiag_zero
  | succ n =>
    rw [generatorCoeff_succ]
    exact hL.isOffDiag _

/-- The even series in the commutators of block-off-diagonal elements are block-off-diagonal. -/
private theorem isOffDiag_source (hL : IsDerivationInverse p₀ δ κ L) (hD : Commute p₀ D)
    (hW : IsOffDiag p₀ W) (n : ℕ) :
    IsOffDiag p₀ (-⁅D, generatorCoeff L D W n⁆ +
      ∑ k ∈ range (n + 1), (cothCoeff k : ℂ) •
        nestedLie (generatorCoeff L D W) (Pi.single 0 W) k n) := by
  refine ((isOffDiag_generatorCoeff hL n).lie_left hD).neg.add (isOffDiag_sum fun k _ ↦ ?_)
  by_cases hk : Even k
  · exact ((nestedLie_parity (isOffDiag_generatorCoeff hL) hW k n).1 hk).smul _
  · rw [cothCoeff, ite_eq_right hk, Complex.ofReal_zero, zero_smul]
    exact isOffDiag_zero

/-- The coefficients of the transformed operator are block-diagonal. -/
theorem commute_transformedCoeff (hL : IsDerivationInverse p₀ δ κ L) (hW : IsOffDiag p₀ W) (n : ℕ) :
    Commute p₀ (transformedCoeff L D W n) := by
  refine Commute.sum_right _ _ _ fun k _ ↦ ?_
  by_cases hk : Odd k
  · exact ((nestedLie_parity (isOffDiag_generatorCoeff hL) hW k n).2 hk).smul_right _
  · rw [tanhCoeff, ite_eq_right hk, Complex.ofReal_zero, zero_smul]
    exact Commute.zero_right _

/-- `δ(S_{n+1}) = -[D, S_n] + Σ_k a_k (ad S)^k (W)_n`. Source: arXiv:1105.0675, `Seq2`,
line 970. -/
theorem generatorCoeff_succ_mem_graph (hp : IsIdempotentElem p₀)
    (hL : IsDerivationInverse p₀ δ κ L) (hD : Commute p₀ D) (hW : IsOffDiag p₀ W) (n : ℕ) :
    (generatorCoeff L D W (n + 1), -⁅D, generatorCoeff L D W n⁆ +
      ∑ k ∈ range (n + 1), (cothCoeff k : ℂ) •
        nestedLie (generatorCoeff L D W) (Pi.single 0 W) k n) ∈
        δ.graph := by
  have h := hL.mem_graph (-⁅D, generatorCoeff L D W n⁆ +
      ∑ k ∈ range (n + 1), (cothCoeff k : ℂ) •
        nestedLie (generatorCoeff L D W) (Pi.single 0 W) k n)
  rwa [← generatorCoeff_succ, (isOffDiag_source hL hD hW n).offDiag_eq hp] at h

variable [CompleteSpace A] (hκ : 0 ≤ κ) (hL : IsDerivationInverse p₀ δ κ L)
  (hDn : ‖D‖ ≤ v) (hWn : ‖W‖ ≤ v)
  (hε : 5 * κ * v * ‖ε‖ ≤ 1)
include hκ hL hDn hWn hε

omit [CompleteSpace A] in
theorem summable_generatorSeries : Summable fun n ↦ ‖ε ^ n • generatorCoeff L D W n‖ :=
  summable_norm_smul_of_partial_sums
    (sum_norm_generatorCoeff_le hκ hL.norm_le hDn hWn (norm_nonneg ε) hε) le_rfl

/-- **The norm of the generator**, `‖S(ε)‖ ≤ (5 / 2) κ v |ε| ≤ 1 / 2`. -/
theorem norm_generatorSeries_le : ‖generatorSeries L D W ε‖ ≤ 5 / 2 * κ * v * ‖ε‖ := by
  have h := norm_tsum_sub_sum_le_of_partial_sums
    (sum_norm_generatorCoeff_le hκ hL.norm_le hDn hWn (norm_nonneg ε) hε) le_rfl 0
  rwa [range_zero, sum_empty, sub_zero, pow_zero, one_mul] at h

theorem isOffDiag_generatorSeries : IsOffDiag p₀ (generatorSeries L D W ε) := by
  have h := (summable_generatorSeries hκ hL hDn hWn hε).of_norm.hasSum
  exact ((h.mul_left p₀).add (h.mul_right p₀)).unique
    (h.congr_fun fun n ↦ (isOffDiag_generatorCoeff hL n).smul (ε ^ n))

/-- **The equation of the generator** in the form of a power series identity,
`δ(S) = ε (-[D, S] + (ad S) coth (ad S) (W))`. Source: arXiv:1105.0675, `Seq1`, line 950. -/
theorem generatorSeries_mem_graph (hδ : δ.IsClosed) (hp : IsIdempotentElem p₀)
    (hD : Commute p₀ D) (hW : IsOffDiag p₀ W) :
    (generatorSeries L D W ε, ε • (-⁅D, generatorSeries L D W ε⁆ +
      evalSeries cothSeries (adMap (generatorSeries L D W ε)) W)) ∈ δ.graph := by
  have hS := sum_norm_generatorCoeff_le hκ hL.norm_le hDn hWn (norm_nonneg ε) hε
  have h := (summable_generatorSeries hκ hL hDn hWn hε).of_norm.hasSum
  have h1 := ((adMap D).hasSum h).neg.add (hasSum_sum_smul_nestedLie
    (generatorCoeff_zero L D W) hS (by linarith) (sum_norm_single_le (norm_nonneg ε) W) le_rfl
    isAbsSummable_cothSeries)
  rw [tsum_smul_single] at h1
  have h2 := (hasSum_nat_add_iff' 1).mpr h
  rw [range_one, sum_singleton, generatorCoeff_zero, smul_zero, sub_zero] at h2
  refine hδ.hasSum_mem h2 (h1.const_smul ε) fun n ↦ ?_
  convert δ.graph.smul_mem (ε ^ (n + 1)) (generatorCoeff_succ_mem_graph hp hL hD hW n) using 1
  rw [Prod.smul_mk, map_smul, adMap_apply, pow_succ', mul_smul, mul_smul, smul_add (ε ^ n),
    smul_neg]
  simp only [cothSeries, coeff_mk]

/-- **The block-diagonalization for a closed derivation.** For `5 κ v |ε| ≤ 1` and `S = S(ε)`,
`δ(e^S) = e^S ε (D + W) - ε (D + tanh (ad S / 2) (W)) e^S`. If `δ = [H₀, ·]`, this is
`e^S (H₀ + ε (D + W)) = (H₀ + ε D + ε tanh (ad S / 2) (W)) e^S`. Source: arXiv:1105.0675,
`transformed1`, line 921. -/
theorem exp_generatorSeries_mem_graph (hδ : IsClosedDerivation δ) (hp : IsIdempotentElem p₀)
    (hD : Commute p₀ D) (hW : IsOffDiag p₀ W) :
    (NormedSpace.exp (generatorSeries L D W ε),
      NormedSpace.exp (generatorSeries L D W ε) * (ε • (D + W)) -
        (ε • D + ε • evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W) *
          NormedSpace.exp (generatorSeries L D W ε)) ∈ δ.graph := by
  have h := generatorSeries_mem_graph hκ hL hDn hWn hε hδ.isClosed hp hD hW
  have hn := norm_generatorSeries_le hκ hL hDn hWn hε
  rw [smul_add ε D W, ← map_smul]
  refine hδ.exp_mem_of_eq (by linarith) ?_
  convert h using 2
  rw [smul_add, smul_neg, map_smul]
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, smul_sub]

omit hL in
/-- **The block-diagonalization** for an element `H₀`: for `5 κ v |ε| ≤ 1`,
`e^S (H₀ + ε (D + W)) e^{-S} = H₀ + ε D + ε tanh (ad S / 2) (W)` with `S = S(ε)`. Source:
arXiv:1105.0675, `transformed1`, line 921. -/
theorem exp_generatorSeries_conj (hL : IsGapInverse p₀ H₀ κ L) (hp : IsIdempotentElem p₀)
    (hD : Commute p₀ D) (hW : IsOffDiag p₀ W) :
    NormedSpace.exp (generatorSeries L D W ε) * (H₀ + ε • (D + W)) *
        NormedSpace.exp (-generatorSeries L D W ε) =
      H₀ + ε • D + ε • evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W := by
  have h := mem_graph_innerDerivation.mp (exp_generatorSeries_mem_graph hκ hL hDn hWn hε
    (isClosedDerivation_inner H₀) hp hD hW)
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h1 : NormedSpace.exp (generatorSeries L D W ε) *
      NormedSpace.exp (-generatorSeries L D W ε) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
      NormedSpace.exp_zero]
  have h2 : NormedSpace.exp (generatorSeries L D W ε) * (H₀ + ε • (D + W)) =
      (H₀ + ε • D + ε • evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W) *
        NormedSpace.exp (generatorSeries L D W ε) := by
    rw [Ring.lie_def, sub_eq_sub_iff_add_eq_add] at h
    rw [mul_add, add_assoc H₀, add_mul H₀, h, add_comm]
  rw [h2, mul_assoc, h1, mul_one]

/-- The transformed operator as an absolutely convergent series of block-diagonal elements.
Source: arXiv:1105.0675, `Heff`, line 981. -/
theorem hasSum_transformedCoeff :
    HasSum (fun n ↦ ε ^ n • transformedCoeff L D W n)
      (evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W) := by
  have hS := sum_norm_generatorCoeff_le hκ hL.norm_le hDn hWn (norm_nonneg ε) hε
  have h1 := hasSum_sum_smul_nestedLie (generatorCoeff_zero L D W) hS (by linarith)
    (sum_norm_single_le (norm_nonneg ε) W) le_rfl isAbsSummable_tanhSeries
  rw [tsum_smul_single] at h1
  refine h1.congr_fun fun n ↦ ?_
  simp only [transformedCoeff, tanhSeries, coeff_mk]

/-- **Truncation of the generator**: with `q = 5 κ v |ε| ≤ 1`, the error after the order `N` is
at most `q^{N+1} / 2`. -/
theorem norm_generatorSeries_sub_sum_le (N : ℕ) :
    ‖generatorSeries L D W ε - ∑ n ∈ range (N + 1), ε ^ n • generatorCoeff L D W n‖ ≤
      (5 * κ * v * ‖ε‖) ^ (N + 1) / 2 := by
  have hv : 0 ≤ v := (norm_nonneg _).trans hDn
  refine (norm_tsum_sub_sum_le_mul_pow (c := 5 * κ * v) (C := 1 / 2) (by positivity)
    (fun ρ hρ h M ↦ ?_) hε (N + 1)).trans_eq (by ring)
  exact (sum_norm_generatorCoeff_le hκ hL.norm_le hDn hWn hρ h M).trans (by linarith)

/-- **Truncation of the transformed operator**: with `q = 5 κ v |ε| ≤ 1`, the error after the
order `N + 1` is at most `(5 / 8) |ε| v q^{N+1}`. -/
theorem norm_transformed_sub_sum_le (N : ℕ) :
    ‖ε • evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W -
        ∑ n ∈ range (N + 1), ε ^ (n + 1) • transformedCoeff L D W n‖ ≤
      5 / 8 * (‖ε‖ * v) * (5 * κ * v * ‖ε‖) ^ (N + 1) := by
  have hv : 0 ≤ v := (norm_nonneg _).trans hDn
  have h1 := norm_tsum_sub_sum_le_mul_pow (c := 5 * κ * v) (C := 5 / 8 * v)
    (x := transformedCoeff L D W) (by positivity)
    (fun ρ hρ h M ↦ sum_norm_transformedCoeff_le hκ hL.norm_le hDn hWn hρ h M) hε (N + 1)
  rw [(hasSum_transformedCoeff hκ hL hDn hWn hε).tsum_eq] at h1
  have h2 : ∑ n ∈ range (N + 1), ε ^ (n + 1) • transformedCoeff L D W n =
      ε • ∑ n ∈ range (N + 1), ε ^ n • transformedCoeff L D W n := by
    rw [smul_sum]
    exact sum_congr rfl fun n _ ↦ by rw [pow_succ', mul_smul]
  rw [h2, ← smul_sub, norm_smul]
  refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg ε)).trans_eq ?_
  ring

/-- The transformed operator differs from `H₀ + ε D` by at most `(5 / 8) |ε| v`. -/
theorem norm_transformed_le :
    ‖ε • evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W‖ ≤ 5 / 8 * (‖ε‖ * v) := by
  have hn := norm_generatorSeries_le hκ hL hDn hWn hε
  rw [norm_smul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((norm_evalSeries_adMap_le (by linarith)
    isAbsSummable_tanhSeries W).trans ?_) (norm_nonneg ε)
  simp only [tanhSeries, coeff_mk]
  exact mul_le_mul tsum_abs_tanhCoeff_le hWn (norm_nonneg _) (by norm_num)

/-- The transformed operator is block-diagonal. -/
theorem commute_transformed (hW : IsOffDiag p₀ W) :
    Commute p₀ (evalSeries tanhSeries (adMap (generatorSeries L D W ε)) W) := by
  have h := hasSum_transformedCoeff hκ hL hDn hWn hε
  exact (h.mul_left p₀).unique ((h.mul_right p₀).congr_fun fun n ↦
    ((commute_transformedCoeff hL hW n).smul_right (ε ^ n)).eq)

end Main

end ManyBody
