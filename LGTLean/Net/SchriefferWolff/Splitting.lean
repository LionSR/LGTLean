/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SchriefferWolff.ClosedDerivation
import LGTLean.Net.SchriefferWolff.NestedCommutators
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The Schrieffer–Wolff transformation for an arbitrary block-diagonal part

Let `A` be a complete normed algebra over `ℂ`, without a star, and `δ` a closed derivation of `A`,
for instance `δ = [H₀, ·]`. A *splitting* of `δ` (`ManyBody.BlockSplitting`) consists of a bounded
linear map `𝒟`, the block-diagonal part, and a bounded linear map `L` with `δ(L X) = X - 𝒟(X)`.
For a small perturbation `V` this file constructs `S` such that

`e^S (H₀ + V) e^{-S} = H₀ + K`, with `K` in the range of `𝒟`.

There may be any number of blocks, the algebra need not contain the blocks as elements, `H₀` may
be unbounded, and neither `H₀` nor `V` need be self-adjoint.

**The equation.** By Duhamel's formula, `δ(e^S) = Σ_k (ad S)^k (δ S) / (k + 1)! · e^S`, the
requirement is

`e^{ad S}(V) - Σ_k (ad S)^k (δ S) / (k + 1)! = K`.

With `Z = K + δ S` this reads `Z = e^{ad S}(V) - Σ_{k ≥ 1} (ad S)^k (δ S) / (k + 1)!`, and it is
solved by `S = L Z`, for which `δ S = Z - 𝒟 Z` and `K = 𝒟 Z`. For a perturbation given by a power
series `V(ε) = Σ_{n ≥ 1} εⁿ V_n` the coefficients `Z_n` are determined recursively
(`ManyBody.BlockSplitting.coeff_eq`), since the commutators at order `n` contain `S` and `δ S` at
lower orders only. No relation of the form `[off, off] ⊂ diag` is used; it holds for two blocks
only.

**Constants.** Let `‖X - 𝒟 X‖ ≤ q ‖X‖` with `q ≥ 1`, `‖𝒟 X‖ ≤ d ‖X‖`, `‖L X‖ ≤ ℓ ‖X‖` and
`θ = 5 (1 + q) ℓ ‖V‖ ≤ 1`. Then `‖S‖ ≤ 2 ℓ ‖V‖ ≤ 2 / (5 (1 + q))`, `‖K‖ ≤ 2 d ‖V‖`, and for the
perturbation `ε V`, with `θ = 5 (1 + q) ℓ ‖V‖ |ε|`, the errors after the order `N` are at most
`2 ℓ ‖ε V‖ θ^N` and `2 d ‖ε V‖ θ^N`. For a contraction `𝒟` one can take `q = 2`, and `q = 1` for
two blocks in a C*-algebra.

**Uniqueness and the choice of `S`.** Assume `𝒟 L = 0` and `L (δ X) = X - 𝒟 X`
(`ManyBody.BlockSplitting.IsReduced`); then `𝒟² = 𝒟`. The solution constructed above satisfies
`𝒟 S = 0`, and it is the only one with `𝒟 S = 0` and `‖S‖ ≤ 1 / (2 (1 + q))`
(`ManyBody.BlockSplitting.existsUnique`). The condition `𝒟 S = 0` selects one solution among many:
if `δ(u) = 0` and `u` is invertible with `u K u⁻¹ ∈ range 𝒟`, then `u e^S` block-diagonalizes as
well (`ManyBody.BlockSplitting.mul_mem_graph`), and conversely all block-diagonalizing elements
with small `K` are of this form (`ManyBody.BlockSplitting.mem_range_diag`). For two
blocks and a self-adjoint `H₀ + V` the polar decomposition singles out the same solution: the
exponential of a block-off-diagonal antihermitian `S` has the positive block-diagonal part
`cosh S`. For three or more blocks it does not, because
`𝒟(e^S) = 1 + 𝒟(S²) / 2 + 𝒟(S³) / 6 + …`, and `𝒟(S³)` is antihermitian and in general not zero. The
canonical choice `𝒟 S = 0` made here and the choice `𝒟(U) > 0` (the direct rotation, or des
Cloizeaux's choice) thus differ from the third order in `S` on.

The file states no gauge theory and belongs in QICLean.

Source: Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793, arXiv:1105.0675,
`longSWpaper_v5.tex`, lines 853–1015, for two blocks, a self-adjoint `H₀` and finite dimension. The
statement for a general splitting, its constants and the uniqueness are not in the source.

## Main definitions

* `ManyBody.BlockSplitting` — the maps `𝒟` and `L`.
* `ManyBody.BlockSplitting.IsReduced` — `𝒟 L = 0` and `L δ = 1 - 𝒟`.
* `ManyBody.BlockSplitting.coeff` — the coefficients `Z_n`; those of `S` and `K` are `L Z_n` and
  `𝒟 Z_n`.
* `ManyBody.BlockSplitting.generator`, `ManyBody.BlockSplitting.effective` — `S(ε)` and `K(ε)`.

## Main results

* `ManyBody.BlockSplitting.exp_generator_mem_graph`,
  `ManyBody.BlockSplitting.exp_generator_conj` — the block-diagonalization.
* `ManyBody.BlockSplitting.norm_generator_le`, `ManyBody.BlockSplitting.norm_effective_le`,
  `ManyBody.BlockSplitting.norm_generator_sub_sum_le`,
  `ManyBody.BlockSplitting.norm_effective_sub_sum_le` — norms and truncation errors.
* `ManyBody.BlockSplitting.existsUnique` — existence and uniqueness.
* `ManyBody.BlockSplitting.effectiveCoeff_two` to `effectiveCoeff_four` — closed forms.
-/

open Finset
open scoped Nat

namespace ManyBody

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-! ### The structure -/

section Structure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **A splitting of a derivation `δ`** with values in `E`: a bounded linear map `𝒟` of `E`, the
block-diagonal part, and a bounded linear map `L` with values in the domain of `δ` and
`δ(L X) = X - 𝒟(X)`. In this file `E = A`; for a bimodule `E` see
`LGTLean.Net.SchriefferWolff.Bimodule`. -/
structure BlockSplitting (δ : A →ₗ.[ℂ] E) where
  /-- The block-diagonal part `𝒟`. -/
  diag : E →L[ℂ] E
  /-- The solution `L` of `δ(L X) = X - 𝒟(X)`. -/
  prim : E →L[ℂ] A
  /-- `L X` is in the domain of `δ`, and `δ(L X) = X - 𝒟(X)`. -/
  mem_graph (X : E) : (prim X, X - diag X) ∈ δ.graph

/-- **The constants of a splitting**: `‖X - 𝒟 X‖ ≤ q ‖X‖` with `q ≥ 1`, and `‖L X‖ ≤ ℓ ‖X‖`. -/
structure BlockSplitting.HasBounds {δ : A →ₗ.[ℂ] E} (P : BlockSplitting δ) (q ℓ : ℝ) : Prop where
  /-- `q ≥ 1`. -/
  one_le : 1 ≤ q
  /-- `ℓ ≥ 0`. -/
  nonneg : 0 ≤ ℓ
  /-- `‖X - 𝒟 X‖ ≤ q ‖X‖`. -/
  norm_sub_diag_le (X : E) : ‖X - P.diag X‖ ≤ q * ‖X‖
  /-- `‖L X‖ ≤ ℓ ‖X‖`. -/
  norm_prim_le (X : E) : ‖P.prim X‖ ≤ ℓ * ‖X‖

end Structure

namespace BlockSplitting

variable {δ : A →ₗ.[ℂ] A}

/-- **A splitting is reduced** if `𝒟 L = 0` and `L (δ X) = X - 𝒟(X)`. Then `𝒟` is a projection
with `L 𝒟 = 0`, and `L` is the inverse of `δ` on the kernel of `𝒟`. -/
structure IsReduced (P : BlockSplitting δ) : Prop where
  /-- `𝒟 L = 0`. -/
  diag_prim (X : A) : P.diag (P.prim X) = 0
  /-- `L (δ X) = X - 𝒟(X)`. -/
  prim_apply {X Y : A} (h : (X, Y) ∈ δ.graph) : P.prim Y = X - P.diag X

/-- The constants of a splitting with a contraction `𝒟`. -/
theorem hasBounds_two {P : BlockSplitting δ} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hd : ∀ X, ‖P.diag X‖ ≤ ‖X‖) (hL : ∀ X, ‖P.prim X‖ ≤ ℓ * ‖X‖) : P.HasBounds 2 ℓ where
  one_le := one_le_two
  nonneg := hℓ
  norm_sub_diag_le X := (norm_sub_le _ _).trans (by linarith [hd X])
  norm_prim_le := hL

/-- Every splitting has bounds. -/
theorem hasBounds_opNorm (P : BlockSplitting δ) : P.HasBounds (1 + ‖P.diag‖) ‖P.prim‖ where
  one_le := le_add_of_nonneg_right (norm_nonneg _)
  nonneg := norm_nonneg _
  norm_sub_diag_le X := by
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, one_mul]
    gcongr
    exact P.diag.le_opNorm X
  norm_prim_le := P.prim.le_opNorm

namespace IsReduced

variable {P : BlockSplitting δ} (hP : P.IsReduced)
include hP

theorem prim_diag (X : A) : P.prim (P.diag X) = 0 := by
  have h := hP.prim_apply (P.mem_graph X)
  rwa [hP.diag_prim, sub_zero, map_sub, sub_eq_self] at h

theorem diag_diag (X : A) : P.diag (P.diag X) = P.diag X := by
  have h := P.mem_graph (P.diag X)
  rw [hP.prim_diag] at h
  have h1 := LinearPMap.graph_fst_eq_zero_snd δ h rfl
  exact (sub_eq_zero.mp h1).symm

/-- `𝒟 δ = 0` on the kernel of `𝒟`. -/
theorem diag_eq_zero {X Y : A} (h : (X, Y) ∈ δ.graph) (hX : P.diag X = 0) : P.diag Y = 0 := by
  have h1 := P.mem_graph Y
  rw [hP.prim_apply h, hX, sub_zero] at h1
  have h2 := δ.graph.sub_mem h h1
  rw [Prod.mk_sub_mk, sub_self, sub_sub_cancel] at h2
  exact LinearPMap.graph_fst_eq_zero_snd δ h2 rfl

end IsReduced

/-! ### The recursion -/

/-- The coefficients `1 / (k + 1)!` for `k ≥ 1` and `0` for `k = 0`, of `(e^x - 1) / x - 1`. -/
noncomputable def expTailCoeff (k : ℕ) : ℝ :=
  if k = 0 then 0 else ((k + 1)! : ℝ)⁻¹

variable (P : BlockSplitting δ)

/-- **The coefficients `Z_n`** of `Z = K + δ S`:
`Z_n = Σ_k (ad S)^k (V)_n / k! - Σ_{k ≥ 1} (ad S)^k (δ S)_n / (k + 1)!` with `S_i = L Z_i` and
`(δ S)_i = Z_i - 𝒟 Z_i` for `i < n`. The coefficients of the generator are `L Z_n`, those of the
block-diagonal perturbation `𝒟 Z_n`. See `ManyBody.BlockSplitting.coeff_eq`. -/
noncomputable def coeff (V : ℕ → A) (n : ℕ) : A :=
  ∑ k ∈ range (n + 1), (((k ! : ℝ)⁻¹ : ℝ) : ℂ) •
      nestedLie (fun i ↦ if _h : i < n then P.prim (coeff V i) else 0) V k n -
    ∑ k ∈ range (n + 1), (expTailCoeff k : ℂ) •
      nestedLie (fun i ↦ if _h : i < n then P.prim (coeff V i) else 0)
        (fun i ↦ if _h : i < n then coeff V i - P.diag (coeff V i) else 0) k n

variable {V : ℕ → A} (hV : V 0 = 0)
include hV

theorem coeff_zero : P.coeff V 0 = 0 := by
  rw [coeff]
  simp [nestedLie_zero, hV]

/-- The recursion, with arbitrary values of `S` and `δ S` at the orders `≥ n`. -/
private theorem coeff_eq_of_lt {n : ℕ} {S Y : ℕ → A} (hS : ∀ i < n, S i = P.prim (P.coeff V i))
    (hY : ∀ i < n, Y i = P.coeff V i - P.diag (P.coeff V i)) (hS0 : S 0 = 0) (hY0 : Y 0 = 0) :
    P.coeff V n = ∑ k ∈ range (n + 1), (((k ! : ℝ)⁻¹ : ℝ) : ℂ) • nestedLie S V k n -
      ∑ k ∈ range (n + 1), (expTailCoeff k : ℂ) • nestedLie S Y k n := by
  have h0 : (if _h : 0 < n then P.prim (P.coeff V 0) else 0) = 0 := by
    simp [P.coeff_zero hV]
  have h0' : (if _h : 0 < n then P.coeff V 0 - P.diag (P.coeff V 0) else 0) = 0 := by
    simp [P.coeff_zero hV]
  have h1 : ∀ i < n, (if _h : i < n then P.prim (P.coeff V i) else 0) = S i := fun i hi ↦ by
    rw [hS i hi]
    exact dite_eq_left hi
  have h2 : ∀ i < n, (if _h : i < n then P.coeff V i - P.diag (P.coeff V i) else 0) = Y i :=
    fun i hi ↦ by
      rw [hY i hi]
      exact dite_eq_left hi
  rw [coeff]
  congr 1
  · refine sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | k
    · rfl
    · rw [nestedLie_congr_of_lt h0 hS0 hV hV h1 fun _ _ ↦ rfl]
  · refine sum_congr rfl fun k _ ↦ ?_
    rcases k with _ | k
    · simp [expTailCoeff]
    · rw [nestedLie_congr_of_lt h0 hS0 h0' hY0 h1 h2]

/-- **The recursion**
`Z_n = Σ_k (ad S)^k (V)_n / k! - Σ_{k ≥ 1} (ad S)^k (Y)_n / (k + 1)!` with `S_i = L Z_i` and
`Y_i = Z_i - 𝒟 Z_i`. -/
theorem coeff_eq (n : ℕ) :
    P.coeff V n =
      ∑ k ∈ range (n + 1), (((k ! : ℝ)⁻¹ : ℝ) : ℂ) •
          nestedLie (fun i ↦ P.prim (P.coeff V i)) V k n -
        ∑ k ∈ range (n + 1), (expTailCoeff k : ℂ) • nestedLie (fun i ↦ P.prim (P.coeff V i))
          (fun i ↦ P.coeff V i - P.diag (P.coeff V i)) k n :=
  P.coeff_eq_of_lt hV (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by simp [P.coeff_zero hV])
    (by simp [P.coeff_zero hV])

omit hV

/-! ### The majorant -/

section Majorant

private theorem sum_inv_factorial_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 / 5) (M : ℕ) :
    ∑ k ∈ range M, |(k ! : ℝ)⁻¹| * t ^ k ≤ 1 + 5 / 4 * t := by
  have h2 := Real.exp_bound' h0 (by linarith : t ≤ 1) (n := 3) (by norm_num)
  have h3 := Real.sum_le_exp_of_nonneg h0 M
  have h4 : ∑ k ∈ range M, |(k ! : ℝ)⁻¹| * t ^ k = ∑ k ∈ range M, t ^ k / k ! :=
    sum_congr rfl fun k _ ↦ by rw [abs_of_nonneg (by positivity), div_eq_inv_mul]
  rw [h4]
  refine h3.trans (h2.trans ?_)
  norm_num [sum_range_succ, Nat.factorial]
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

theorem mul_sum_expTailCoeff_le {t : ℝ} (h0 : 0 ≤ t) (M : ℕ) :
    t * ∑ k ∈ range M, |expTailCoeff k| * t ^ k ≤ Real.exp t - 1 - t := by
  rcases M with _ | M
  · have := Real.add_one_le_exp t
    rw [range_zero, sum_empty, mul_zero]
    linarith
  have h1 := Real.sum_le_exp_of_nonneg h0 (M + 2)
  rw [sum_range_succ', sum_range_succ'] at h1
  rw [sum_range_succ', mul_add, mul_sum]
  have h2 : ∑ k ∈ range M, t * (|expTailCoeff (k + 1)| * t ^ (k + 1)) =
      ∑ k ∈ range M, t ^ (k + 1 + 1) / (k + 1 + 1)! := sum_congr rfl fun k _ ↦ by
    rw [expTailCoeff, ite_eq_right (Nat.succ_ne_zero k), abs_of_nonneg (by positivity)]
    ring
  rw [h2]
  simp only [expTailCoeff, ite_true, abs_zero, zero_mul, mul_zero, add_zero]
  norm_num at h1
  linarith

private theorem sum_expTailCoeff_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 2 / 5) (M : ℕ) :
    ∑ k ∈ range M, |expTailCoeff k| * t ^ k ≤ 5 / 8 * t := by
  rcases h0.eq_or_lt with rfl | ht
  · rw [mul_zero]
    refine (sum_eq_zero fun k _ ↦ ?_).le
    rcases k with _ | k
    · simp [expTailCoeff]
    · simp
  have h2 := mul_sum_expTailCoeff_le h0 M
  have h3 := Real.exp_bound' h0 (by linarith : t ≤ 1) (n := 3) (by norm_num)
  norm_num [sum_range_succ, Nat.factorial] at h3
  refine le_of_mul_le_mul_left (h2.trans ?_) ht
  nlinarith [mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.mpr h1)]

variable {q ℓ ρ v : ℝ}

/-- **The majorant**: if `Σ_n ‖V_n‖ ρⁿ ≤ v` and `5 (1 + q) ℓ v ≤ 1`, then `Σ_n ‖Z_n‖ ρⁿ ≤ 2 v`,
for all partial sums. -/
theorem sum_norm_coeff_le (hV : V 0 = 0) (hP : P.HasBounds q ℓ) (hρ : 0 ≤ ρ)
    (hv : ∀ M, ∑ n ∈ range M, ‖V n‖ * ρ ^ n ≤ v) (h : 5 * (1 + q) * ℓ * v ≤ 1) (M : ℕ) :
    ∑ n ∈ range M, ‖P.coeff V n‖ * ρ ^ n ≤ 2 * v := by
  obtain ⟨hq1, hℓ, hq, hL⟩ := hP
  have hv0 : 0 ≤ v := by simpa using hv 0
  induction M with
  | zero => simpa using hv0
  | succ M ih =>
    set S : ℕ → A := fun i ↦ if i < M then P.prim (P.coeff V i) else 0 with hS
    set Y : ℕ → A := fun i ↦ if i < M then P.coeff V i - P.diag (P.coeff V i) else 0 with hY
    have hS0 : S 0 = 0 := by simp [hS, P.coeff_zero hV]
    have hY0 : Y 0 = 0 := by simp [hY, P.coeff_zero hV]
    have h1 : ∑ n ∈ range (M + 1), ‖S n‖ * ρ ^ n ≤ ℓ * (2 * v) := by
      rw [sum_range_succ, show S M = 0 from ite_eq_right (lt_irrefl M), norm_zero, zero_mul,
        add_zero]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih hℓ)
      rw [mul_sum]
      refine sum_le_sum fun n hn ↦ ?_
      rw [show S n = _ from ite_eq_left (mem_range.mp hn), ← mul_assoc]
      gcongr
      exact hL _
    have h2 : ∑ n ∈ range (M + 1), ‖Y n‖ * ρ ^ n ≤ q * (2 * v) := by
      rw [sum_range_succ, show Y M = 0 from ite_eq_right (lt_irrefl M), norm_zero, zero_mul,
        add_zero]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by linarith))
      rw [mul_sum]
      refine sum_le_sum fun n hn ↦ ?_
      rw [show Y n = _ from ite_eq_left (mem_range.mp hn), ← mul_assoc]
      gcongr
      exact hq _
    set t : ℝ := 2 * (ℓ * (2 * v)) with ht
    have ht0 : 0 ≤ t := by positivity
    have htq : (1 + q) * t ≤ 4 / 5 := by rw [ht]; linarith
    have ht1 : t ≤ 2 / 5 := by nlinarith
    have h3 := sum_norm_sum_smul_nestedLie_le hρ h1 (hv (M + 1)) (sum_inv_factorial_le ht0 ht1 _)
    have h4 := sum_norm_sum_smul_nestedLie_le hρ h1 h2 (sum_expTailCoeff_le ht0 ht1 _)
    have h5 : ∑ n ∈ range (M + 1), ‖P.coeff V n‖ * ρ ^ n ≤
        ∑ n ∈ range (M + 1), (‖∑ k ∈ range (n + 1), (((k ! : ℝ)⁻¹ : ℝ) : ℂ) •
            nestedLie S V k n‖ * ρ ^ n +
          ‖∑ k ∈ range (n + 1), (expTailCoeff k : ℂ) • nestedLie S Y k n‖ * ρ ^ n) := by
      refine sum_le_sum fun n hn ↦ ?_
      have hn' : n ≤ M := Nat.lt_succ_iff.mp (mem_range.mp hn)
      rw [P.coeff_eq_of_lt hV (S := S) (Y := Y) (fun i hi ↦ ite_eq_left (hi.trans_le hn'))
        (fun i hi ↦ ite_eq_left (hi.trans_le hn')) hS0 hY0, ← add_mul]
      gcongr
      exact norm_sub_le _ _
    refine h5.trans ?_
    rw [sum_add_distrib]
    refine (add_le_add h3 h4).trans ?_
    have h6 : (1 + 5 / 4 * t) + 5 / 8 * t * (q * 2) ≤ 2 := by linarith
    calc (1 + 5 / 4 * t) * v + 5 / 8 * t * (q * (2 * v))
        = ((1 + 5 / 4 * t) + 5 / 8 * t * (q * 2)) * v := by ring
      _ ≤ 2 * v := by gcongr

end Majorant

/-! ### The transformation -/

/-- The sum `Z(ε) = Σ_n εⁿ Z_n = K(ε) + δ(S(ε))`. -/
noncomputable def series (V : ℕ → A) (ε : ℂ) : A :=
  ∑' n, ε ^ n • P.coeff V n

/-- **The generator** `S(ε) = L Z(ε) = Σ_n εⁿ L Z_n`. -/
noncomputable def generator (V : ℕ → A) (ε : ℂ) : A :=
  P.prim (P.series V ε)

/-- **The block-diagonal perturbation** `K(ε) = 𝒟 Z(ε) = Σ_n εⁿ 𝒟 Z_n`. -/
noncomputable def effective (V : ℕ → A) (ε : ℂ) : A :=
  P.diag (P.series V ε)

theorem coeff_exp_real (k : ℕ) : PowerSeries.coeff k (PowerSeries.exp ℝ) = (k ! : ℝ)⁻¹ := by
  simp [PowerSeries.coeff_exp]

theorem expDivSeries_eq : expDivSeries = PowerSeries.mk expTailCoeff + 1 := by
  ext k
  rcases k with _ | k
  · simp [expDivSeries, expTailCoeff]
  · simp [expDivSeries, expTailCoeff, PowerSeries.coeff_one]

theorem isAbsSummable_expTail : IsAbsSummable (PowerSeries.mk expTailCoeff) := by
  refine isAbsSummable_expDivSeries.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun k ↦ ?_
  rw [PowerSeries.coeff_mk, expDivSeries, PowerSeries.coeff_mk, expTailCoeff]
  split_ifs
  · rw [abs_zero]
    exact abs_nonneg _
  · exact le_rfl

variable [CompleteSpace A]

/-- For `δ(S) = Y` and `‖S‖ ≤ 1 / 2`,
`δ(e^S) = e^S V - K e^S` with `K = e^S V e^{-S} - Σ_k (ad S)^k (Y) / (k + 1)!`. -/
private theorem exp_mem_of_eq' (hδ : IsClosedDerivation δ) {S Y V K : A} (hn : ‖S‖ ≤ 1 / 2)
    (hS : (S, Y) ∈ δ.graph) (hK : NormedSpace.exp S * V * NormedSpace.exp (-S) -
      evalSeries expDivSeries (adMap S) Y = K) :
    (NormedSpace.exp S, NormedSpace.exp S * V - K * NormedSpace.exp S) ∈ δ.graph := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h4 : NormedSpace.exp (-S) * NormedSpace.exp S = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl S)), neg_add_cancel,
      NormedSpace.exp_zero]
  convert hδ.exp_mem hn hS using 2
  rw [← hK, sub_mul, mul_assoc _ (NormedSpace.exp (-S)), h4, mul_one, sub_sub_cancel]

section Transform

variable {q ℓ ρ v : ℝ} {ε : ℂ} (hV : V 0 = 0) (hP : P.HasBounds q ℓ)
  (hv : ∀ M, ∑ n ∈ range M, ‖V n‖ * ρ ^ n ≤ v) (h : 5 * (1 + q) * ℓ * v ≤ 1) (hε : ‖ε‖ ≤ ρ)
include hV hP hv h hε

theorem hasSum_series : HasSum (fun n ↦ ε ^ n • P.coeff V n) (P.series V ε) :=
  (summable_norm_smul_of_partial_sums
    (P.sum_norm_coeff_le hV hP ((norm_nonneg ε).trans hε) hv h) hε).of_norm.hasSum

theorem hasSum_generator :
    HasSum (fun n ↦ ε ^ n • P.prim (P.coeff V n)) (P.generator V ε) :=
  (P.prim.hasSum (P.hasSum_series hV hP hv h hε)).congr_fun fun _ ↦ (map_smul _ _ _).symm

theorem hasSum_effective :
    HasSum (fun n ↦ ε ^ n • P.diag (P.coeff V n)) (P.effective V ε) :=
  (P.diag.hasSum (P.hasSum_series hV hP hv h hε)).congr_fun fun _ ↦ (map_smul _ _ _).symm

/-- **Truncation**: the error after the terms of order less than `N` is at most
`2 v (|ε| / ρ)^N`. -/
theorem norm_series_sub_sum_le (N : ℕ) :
    ‖P.series V ε - ∑ n ∈ range N, ε ^ n • P.coeff V n‖ ≤ (‖ε‖ / ρ) ^ N * (2 * v) :=
  norm_tsum_sub_sum_le_of_partial_sums
    (P.sum_norm_coeff_le hV hP ((norm_nonneg ε).trans hε) hv h) hε N

theorem norm_series_le : ‖P.series V ε‖ ≤ 2 * v := by
  have h1 := P.norm_series_sub_sum_le hV hP hv h hε 0
  rwa [range_zero, sum_empty, sub_zero, pow_zero, one_mul] at h1

/-- `‖S‖ ≤ 2 ℓ v ≤ 2 / (5 (1 + q))`. -/
theorem norm_generator_le : ‖P.generator V ε‖ ≤ 2 * ℓ * v :=
  (hP.norm_prim_le _).trans ((mul_le_mul_of_nonneg_left (P.norm_series_le hV hP hv h hε)
    hP.nonneg).trans_eq (by ring))

private theorem norm_generator_le_fifth : ‖P.generator V ε‖ ≤ 1 / 5 := by
  have h1 := P.norm_generator_le hV hP hv h hε
  have h2 : 0 ≤ v := by simpa using hv 0
  have h3 := mul_nonneg (mul_nonneg hP.nonneg h2) (sub_nonneg.mpr hP.one_le)
  nlinarith

/-- **The equation of the generator**:
`Z = e^S V e^{-S} - Σ_{k ≥ 1} (ad S)^k (δ S) / (k + 1)!`, in the form
`e^S V e^{-S} - Σ_k (ad S)^k (δ S) / (k + 1)! = K` with `δ S = Z - 𝒟 Z`. -/
theorem conj_sub_eq_effective :
    NormedSpace.exp (P.generator V ε) * (∑' n, ε ^ n • V n) *
        NormedSpace.exp (-P.generator V ε) -
      evalSeries expDivSeries (adMap (P.generator V ε)) (P.series V ε - P.diag (P.series V ε)) =
      P.effective V ε := by
  have hρ := (norm_nonneg ε).trans hε
  have hv0 : 0 ≤ v := by simpa using hv 0
  have hZ := P.sum_norm_coeff_le hV hP hρ hv h
  have hSs : ∀ M, ∑ n ∈ range M, ‖P.prim (P.coeff V n)‖ * ρ ^ n ≤ 1 / 2 := fun M ↦ by
    calc ∑ n ∈ range M, ‖P.prim (P.coeff V n)‖ * ρ ^ n
        ≤ ∑ n ∈ range M, ℓ * (‖P.coeff V n‖ * ρ ^ n) := by
          refine sum_le_sum fun n _ ↦ ?_
          rw [← mul_assoc]
          gcongr
          exact hP.norm_prim_le _
      _ ≤ ℓ * (2 * v) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hZ M) hP.nonneg
      _ ≤ 1 / 2 := by
          nlinarith [mul_nonneg (mul_nonneg hP.nonneg hv0) (sub_nonneg.mpr hP.one_le)]
  have hYs : ∀ M, ∑ n ∈ range M, ‖P.coeff V n - P.diag (P.coeff V n)‖ * ρ ^ n ≤
      q * (2 * v) := fun M ↦ by
    calc ∑ n ∈ range M, ‖P.coeff V n - P.diag (P.coeff V n)‖ * ρ ^ n
        ≤ ∑ n ∈ range M, q * (‖P.coeff V n‖ * ρ ^ n) := by
          refine sum_le_sum fun n _ ↦ ?_
          rw [← mul_assoc]
          gcongr
          exact hP.norm_sub_diag_le _
      _ ≤ q * (2 * v) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hZ M) (zero_le_one.trans hP.one_le)
  have hS0 : P.prim (P.coeff V 0) = 0 := by rw [P.coeff_zero hV, map_zero]
  have h1 := hasSum_sum_smul_nestedLie hS0 hSs (by norm_num) hv hε isAbsSummable_exp
  have h2 := hasSum_sum_smul_nestedLie hS0 hSs (by norm_num) hYs hε isAbsSummable_expTail
  have hZs := P.hasSum_series hV hP hv h hε
  have h3 : ∑' n, ε ^ n • (P.coeff V n - P.diag (P.coeff V n)) =
      P.series V ε - P.diag (P.series V ε) :=
    ((hZs.sub (P.hasSum_effective hV hP hv h hε)).congr_fun fun n ↦ smul_sub _ _ _).tsum_eq
  rw [(P.hasSum_generator hV hP hv h hε).tsum_eq] at h1 h2
  rw [h3] at h2
  rw [evalSeries_exp, exp_adMap_apply] at h1
  have h4 := (h1.sub h2).unique (hZs.congr_fun fun n ↦ by
    rw [P.coeff_eq hV n, smul_sub]
    simp only [coeff_exp_real, PowerSeries.coeff_mk])
  have h5 := norm_adMap_pow_le ((P.norm_generator_le_fifth hV hP hv h hε).trans
    (by norm_num : (1 : ℝ) / 5 ≤ 1 / 2))
  rw [expDivSeries_eq, evalSeries_add h5 isAbsSummable_expTail isAbsSummable_one, evalSeries_one,
    add_apply, one_apply_eq_self, ← sub_sub, h4, sub_sub_cancel, effective]

/-- **The Schrieffer–Wolff transformation for a closed derivation.** Let `V(ε) = Σ_{n ≥ 1} εⁿ V_n`
with `Σ_n ‖V_n‖ ρⁿ ≤ v`, `|ε| ≤ ρ` and `5 (1 + q) ℓ v ≤ 1`. Then `S = L Z(ε)` and `K = 𝒟 Z(ε)`
satisfy `δ(e^S) = e^S V(ε) - K e^S`. If `δ = [H₀, ·]`, this is
`e^S (H₀ + V(ε)) = (H₀ + K) e^S`. -/
theorem exp_generator_mem_graph (hδ : IsClosedDerivation δ) :
    (NormedSpace.exp (P.generator V ε), NormedSpace.exp (P.generator V ε) * (∑' n, ε ^ n • V n) -
      P.effective V ε * NormedSpace.exp (P.generator V ε)) ∈ δ.graph :=
  exp_mem_of_eq' hδ ((P.norm_generator_le_fifth hV hP hv h hε).trans (by norm_num))
    (P.mem_graph _) (P.conj_sub_eq_effective hV hP hv h hε)

end Transform

/-! ### The transformation for a perturbation `ε V` -/

section Linear

theorem sum_norm_single_one_le {E : Type*} [NormedAddCommGroup E] (V : E) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (M : ℕ) :
    ∑ n ∈ range M, ‖(Pi.single 1 V : ℕ → E) n‖ * ρ ^ n ≤ ‖V‖ * ρ := by
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right M 2))
    fun _ _ _ ↦ by positivity).trans_eq ?_
  rw [sum_eq_single 1 (fun n _ hn ↦ by rw [Pi.single_eq_of_ne hn, norm_zero, zero_mul])
    fun h ↦ absurd (mem_range.mpr (by omega)) h, Pi.single_eq_same, pow_one]

omit [CompleteSpace A] in
private theorem tsum_smul_single_one (V : A) (ε : ℂ) :
    ∑' n, ε ^ n • (Pi.single 1 V : ℕ → A) n = ε • V := by
  rw [tsum_eq_single 1 fun n hn ↦ by rw [Pi.single_eq_of_ne hn, smul_zero], Pi.single_eq_same,
    pow_one]

omit [NormedAlgebra ℂ A] [CompleteSpace A] in
/-- A source of first order has no term of order zero. -/
theorem single_one_zero (V : A) : (Pi.single 1 V : ℕ → A) 0 = 0 :=
  Pi.single_eq_of_ne zero_ne_one _

omit [CompleteSpace A] in
/-- `Z_1 = V`. -/
theorem coeff_one (V : A) : P.coeff (Pi.single 1 V) 1 = V := by
  have h0 := P.coeff_zero (single_one_zero V)
  rw [P.coeff_eq (single_one_zero V)]
  simp [sum_range_succ, nestedLie, expTailCoeff, h0, Ring.lie_def,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]

omit [CompleteSpace A] in
private theorem map_sub_sum (V : A) (ε : ℂ) (F : A →L[ℂ] A) (N : ℕ) :
    F (P.series (Pi.single 1 V) ε) -
        ∑ n ∈ range (N + 1), ε ^ n • F (P.coeff (Pi.single 1 V) n) =
      F (P.series (Pi.single 1 V) ε -
        ∑ n ∈ range (N + 1), ε ^ n • P.coeff (Pi.single 1 V) n) := by
  rw [map_sub, map_sum]
  simp only [map_smul]

variable {q ℓ : ℝ} {ε : ℂ} {V : A} (hP : P.HasBounds q ℓ)
  (hε : 5 * (1 + q) * ℓ * ‖V‖ * ‖ε‖ ≤ 1)
include hP hε

/-- **The Schrieffer–Wolff transformation for a closed derivation**, with the perturbation `ε V`:
for `5 (1 + q) ℓ ‖V‖ |ε| ≤ 1`, `δ(e^S) = e^S (ε V) - K e^S`. -/
theorem exp_generator_smul_mem_graph (hδ : IsClosedDerivation δ) :
    (NormedSpace.exp (P.generator (Pi.single 1 V) ε),
      NormedSpace.exp (P.generator (Pi.single 1 V) ε) * (ε • V) -
        P.effective (Pi.single 1 V) ε * NormedSpace.exp (P.generator (Pi.single 1 V) ε)) ∈
      δ.graph := by
  have h1 := P.exp_generator_mem_graph (single_one_zero V) hP
    (sum_norm_single_one_le V (norm_nonneg ε)) (by linarith) le_rfl hδ
  rwa [tsum_smul_single_one] at h1

omit hP in
/-- **The Schrieffer–Wolff transformation** for an element `H₀`: for `5 (1 + q) ℓ ‖V‖ |ε| ≤ 1`,
`e^S (H₀ + ε V) e^{-S} = H₀ + K`, with `K` in the range of `𝒟`. -/
theorem exp_generator_conj {H₀ : A} (P : BlockSplitting (innerDerivation H₀))
    (hP : P.HasBounds q ℓ) :
    NormedSpace.exp (P.generator (Pi.single 1 V) ε) * (H₀ + ε • V) *
        NormedSpace.exp (-P.generator (Pi.single 1 V) ε) =
      H₀ + P.effective (Pi.single 1 V) ε := by
  have h := mem_graph_innerDerivation.mp
    (P.exp_generator_smul_mem_graph hP hε (isClosedDerivation_inner H₀))
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  set S := P.generator (Pi.single 1 V) ε
  have h1 : NormedSpace.exp S * NormedSpace.exp (-S) = 1 := by
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
      NormedSpace.exp_zero]
  have h2 : NormedSpace.exp S * (H₀ + ε • V) =
      (H₀ + P.effective (Pi.single 1 V) ε) * NormedSpace.exp S := by
    rw [Ring.lie_def, sub_eq_sub_iff_add_eq_add] at h
    rw [mul_add, add_mul, h, add_comm]
  rw [h2, mul_assoc, h1, mul_one]

/-- `‖S‖ ≤ 2 ℓ ‖ε V‖`. -/
theorem norm_generator_smul_le :
    ‖P.generator (Pi.single 1 V) ε‖ ≤ 2 * ℓ * (‖V‖ * ‖ε‖) :=
  P.norm_generator_le (single_one_zero V) hP (sum_norm_single_one_le V (norm_nonneg ε))
    (by linarith) le_rfl

/-- `‖K‖ ≤ 2 d ‖ε V‖`. -/
theorem norm_effective_smul_le {d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ X, ‖P.diag X‖ ≤ d * ‖X‖) :
    ‖P.effective (Pi.single 1 V) ε‖ ≤ 2 * d * (‖V‖ * ‖ε‖) :=
  (hd _).trans ((mul_le_mul_of_nonneg_left (P.norm_series_le (single_one_zero V) hP
    (sum_norm_single_one_le V (norm_nonneg ε)) (by linarith) le_rfl) hd0).trans_eq (by ring))

/-- **Truncation**: with `θ = 5 (1 + q) ℓ ‖V‖ |ε| ≤ 1`, the error of `Z` after the order `N` is at
most `2 ‖ε V‖ θ^N`. -/
theorem norm_series_smul_sub_sum_le (N : ℕ) :
    ‖P.series (Pi.single 1 V) ε -
        ∑ n ∈ range (N + 1), ε ^ n • P.coeff (Pi.single 1 V) n‖ ≤
      2 * (‖V‖ * ‖ε‖) * (5 * (1 + q) * ℓ * ‖V‖ * ‖ε‖) ^ N := by
  have hq := hP.one_le
  have hℓ := hP.nonneg
  have h0 := P.coeff_zero (single_one_zero V)
  have h1 := norm_tsum_sub_sum_le_mul_pow (c := 5 * (1 + q) * ℓ * ‖V‖) (C := 2 * ‖V‖)
    (x := fun n ↦ P.coeff (Pi.single 1 V) (n + 1)) (by positivity) (fun ρ hρ hc M ↦ ?_) hε N
  · have h2 := (hasSum_nat_add_iff' 1).mpr (P.hasSum_series (single_one_zero V) hP
      (sum_norm_single_one_le V (norm_nonneg ε)) (by linarith) le_rfl)
    rw [range_one, sum_singleton, h0, smul_zero, sub_zero] at h2
    have h3 : P.series (Pi.single 1 V) ε =
        ε • ∑' n, ε ^ n • P.coeff (Pi.single 1 V) (n + 1) := by
      rw [← tsum_const_smul'', ← h2.tsum_eq]
      exact tsum_congr fun n ↦ by rw [pow_succ', mul_smul]
    have h4 : ∑ n ∈ range (N + 1), ε ^ n • P.coeff (Pi.single 1 V) n =
        ε • ∑ n ∈ range N, ε ^ n • P.coeff (Pi.single 1 V) (n + 1) := by
      rw [sum_range_succ', h0, smul_zero, add_zero, smul_sum]
      exact sum_congr rfl fun n _ ↦ by rw [pow_succ', mul_smul]
    rw [h3, h4, ← smul_sub, norm_smul]
    refine (mul_le_mul_of_nonneg_left h1 (norm_nonneg ε)).trans_eq ?_
    ring
  · rcases hρ.eq_or_lt with rfl | hρ'
    · rcases M with _ | M
      · simp
      · rw [sum_range_succ', sum_eq_zero fun n _ ↦ by rw [zero_pow n.succ_ne_zero, mul_zero]]
        rw [P.coeff_one, pow_zero, mul_one, zero_add]
        linarith [norm_nonneg V]
    · have h5 := P.sum_norm_coeff_le (single_one_zero V) hP hρ
        (sum_norm_single_one_le V hρ) (by linarith) (M + 1)
      rw [sum_range_succ', h0, norm_zero, zero_mul, add_zero] at h5
      refine le_of_mul_le_mul_right
        (le_trans (le_of_eq ?_) (h5.trans_eq (mul_assoc _ _ _).symm)) hρ'
      rw [sum_mul]
      exact sum_congr rfl fun n _ ↦ by rw [pow_succ, mul_assoc]

/-- **Truncation of the generator**: with `θ = 5 (1 + q) ℓ ‖V‖ |ε| ≤ 1`, the error of `S` after the
order `N` is at most `2 ℓ ‖ε V‖ θ^N`. -/
theorem norm_generator_sub_sum_le (N : ℕ) :
    ‖P.generator (Pi.single 1 V) ε -
        ∑ n ∈ range (N + 1), ε ^ n • P.prim (P.coeff (Pi.single 1 V) n)‖ ≤
      2 * ℓ * (‖V‖ * ‖ε‖) * (5 * (1 + q) * ℓ * ‖V‖ * ‖ε‖) ^ N := by
  rw [generator, P.map_sub_sum]
  refine (hP.norm_prim_le _).trans ((mul_le_mul_of_nonneg_left
    (P.norm_series_smul_sub_sum_le hP hε N) hP.nonneg).trans_eq (by ring))

/-- **Truncation of the transformed operator**: with `θ = 5 (1 + q) ℓ ‖V‖ |ε| ≤ 1`, the error of
`K` after the order `N` is at most `2 d ‖ε V‖ θ^N`. -/
theorem norm_effective_sub_sum_le {d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ X, ‖P.diag X‖ ≤ d * ‖X‖) (N : ℕ) :
    ‖P.effective (Pi.single 1 V) ε -
        ∑ n ∈ range (N + 1), ε ^ n • P.diag (P.coeff (Pi.single 1 V) n)‖ ≤
      2 * d * (‖V‖ * ‖ε‖) * (5 * (1 + q) * ℓ * ‖V‖ * ‖ε‖) ^ N := by
  rw [effective, P.map_sub_sum]
  refine (hd _).trans ((mul_le_mul_of_nonneg_left
    (P.norm_series_smul_sub_sum_le hP hε N) hd0).trans_eq (by ring))

end Linear

end BlockSplitting

end ManyBody
