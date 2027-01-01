/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Steps of an evolution interlaced with symmetry transformations

A digital simulation repeats a step `𝒮`, which approximates a step `U` of the evolution to be
simulated. Unitaries `R_n` that commute with `U`, but not with `𝒮`, are inserted between the steps.
The product is
```
R_{N-1} 𝒮 ⋯ R_1 𝒮 R_0 𝒮 = C_N 𝒮_{N-1} ⋯ 𝒮_1 𝒮_0,   𝒮_n = C_n* 𝒮 C_n,   C_n = R_{n-1} ⋯ R_0
```
(`ManyBody.stepProd_mul_const`). The errors `D_n = C_n* (𝒮 - U) C_n` of the steps are rotated
against each other. This file bounds the total error by their partial sums `P_n = Σ_{k<n} D_k` in
place of `N ‖𝒮 - U‖`.

**Summation by parts** (`ManyBody.norm_stepProd_sub_le`). Let `S_n = U_n + D_n + Q_n` be any
elements of a ring that acts on a normed space, such that `S_n` and `U_n` do not increase norms.
Then
```
‖(S_N ⋯ S_0 - U_N ⋯ U_0) y‖ ≤ ‖P_{N+1} W_N y‖
  + Σ_{n<N} ‖(U_{n+1} P_{n+1} - P_{n+1} S_n) W_n y‖ + Σ_{n≤N} ‖Q_n W_n y‖,   W_n = S_{n-1} ⋯ S_0.
```
Neither the elements nor the space need to be of finite dimension, and the steps may depend on `n`.

**Rotated steps** (`ManyBody.norm_stepProd_apply_sub_pow_le`). Let `S_n = α_n(𝒮)` for homomorphisms
`α_n` of norm at most one with `α_n(U) = U`, for example `α_n(X) = C_n* X C_n`. If
`‖Σ_{k<n} α_k(D)‖ ≤ B` and `‖Σ_{k<n} α_k([U, D])‖ ≤ B'` for all `n ≤ N`, `D = 𝒮 - U`, then
```
‖S_{N-1} ⋯ S_0 - U^N‖ ≤ B + N (B' + B ‖D‖).
```
For a step of length `τ` the error `D` is of the order `τ` and `[U, D]` of the order `τ²`: for
bounded partial sums the total error is of the order `τ (1 + N τ)`, and not `N τ`.

**The partial sums.**

* If the rotations have the period `M` and the average of the rotated errors over a period vanishes,
  then `‖P_n(X)‖ ≤ (M / 2) ‖X‖` (`ManyBody.norm_sum_range_le_of_periodic`). For any step `𝒮`, the
  average `A` over a period can be taken for `U`:
  `‖S_{N-1} ⋯ S_0 - A^N‖ ≤ (M / 2) (d + N (‖[A, 𝒮]‖ + d²))`, `d = ‖𝒮 - A‖`
  (`ManyBody.norm_stepProd_apply_sub_average_pow_le`).
* If `α_n = T^n` and the error is a finite sum of parts with `T(X_q) = z_q X_q`, `z_q ≠ 1`, then
  `‖P_n(X)‖ ≤ Σ_q 2 ‖X_q‖ / |1 - z_q|` (`ManyBody.norm_sum_pow_apply_le_of_eigen`). For
  `R = e^{-iθG}` and a part that changes the integer charge `G` by `q`, `z_q = e^{±iθq}` and
  `2 / |1 - z_q| = 1 / |sin (θ q / 2)|`: the distance of the angle `θ q` from `2 π ℤ` takes the
  place of the strength of an energy penalty.
* In general, let weights `μ_m` with `Σ_m μ_m = 1` on the integers satisfy `Σ_m μ_m T^m(X) = 0`.
  Then `‖P_n(X)‖ ≤ 2 (Σ_m |m| |μ_m|) ‖X‖` (`ManyBody.norm_sum_pow_apply_le_of_weights`).

**Resonance.** If the rotations commute with `𝒮`, which is the case if every angle `θ q` is a
multiple of `2 π`, they do nothing (`ManyBody.stepProd_mul_const_of_commute`): the error is that of
`𝒮^N`.

**Comparison with the source** (Tran, Su, Carney and Taylor, arXiv:2006.16248, `main-arxiv.tex`).
The cancellation of the leading term is described in lines 282–315; it is made a theorem for the
powers `C_k = C_0^k` of one unitary with `m` distinct eigenvalues, a bounded Hamiltonian and
`𝒮 = e^{-iτ(H + V)}` (`lem:combine`, lines 446–459, and `thm:Zeno2`, lines 1284–1294): the error is
at most `2 ξ √m (‖H‖ + ‖V‖) ‖V‖ t² log r / r`, `ξ = max |sin ((φ_μ - φ_ν) / 2)|⁻¹`, beside the
average of `V`. The proof is an induction on halves of the product. Summation by parts replaces it
here: the logarithm and the factor `√m` are absent, `‖[H, V]‖` takes the place of `‖H‖ ‖V‖`, and no
generator of `𝒮` is needed. For arbitrary unitaries `C_k` the source has a bound for the first-order
product formula (lines 1357–1494), with a term `2 r² ‖𝒮 - U‖²` that is not small for an error of the
order `τ` in every step, and with an average of the error over the evolution. Lamm, Lawrence and
Yamauchi, arXiv:2005.12688, lines 128–143, give a random walk argument for random gauge
transformations, not a theorem.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.stepProd` — the ordered product `S_{n-1} ⋯ S_0`.
* `ManyBody.conjIsometry` — the isometry `X ↦ R* X R`.
-/

open Finset

namespace ManyBody

/-! ### Ordered products -/

section StepProd

variable {R : Type*} [Monoid R]

/-- The ordered product `S_{n-1} ⋯ S_1 S_0` of the first `n` steps. -/
def stepProd (S : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => S n * stepProd S n

@[simp] theorem stepProd_zero (S : ℕ → R) : stepProd S 0 = 1 := rfl

theorem stepProd_succ (S : ℕ → R) (n : ℕ) : stepProd S (n + 1) = S n * stepProd S n := rfl

/-- Only the first `n` steps enter. -/
theorem stepProd_congr {S S' : ℕ → R} {n : ℕ} (h : ∀ i < n, S i = S' i) :
    stepProd S n = stepProd S' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stepProd_succ, stepProd_succ, h n n.lt_succ_self,
      ih fun i hi ↦ h i (hi.trans n.lt_succ_self)]

/-- The first step split off. -/
theorem stepProd_succ_right (S : ℕ → R) (n : ℕ) :
    stepProd S (n + 1) = stepProd (fun i ↦ S (i + 1)) n * S 0 := by
  induction n with
  | zero => simp [stepProd_succ]
  | succ n ih => rw [stepProd_succ, ih, stepProd_succ, mul_assoc]

/-- The adjoint of a product of steps is the product of the adjoints in the opposite order. -/
theorem star_stepProd [StarMul R] (S : ℕ → R) (n : ℕ) :
    star (stepProd S n) = stepProd (fun i ↦ star (S (n - 1 - i))) n := by
  induction n generalizing S with
  | zero => simp
  | succ n ih =>
    rw [stepProd_succ_right S, star_mul, ih, stepProd_succ]
    refine congrArg₂ _ (by simp) (stepProd_congr fun i hi ↦ ?_)
    rw [show n - 1 - i + 1 = n + 1 - 1 - i by omega]

@[simp] theorem stepProd_const (a : R) (n : ℕ) : stepProd (fun _ ↦ a) n = a ^ n := by
  induction n with
  | zero => rw [stepProd_zero, pow_zero]
  | succ n ih => rw [stepProd_succ, ih, pow_succ']

/-- **Interlaced steps in the rotated frame**: `R_{N-1} 𝒮 ⋯ R_0 𝒮 = C_N 𝒮_{N-1} ⋯ 𝒮_0` with
`C_n = R_{n-1} ⋯ R_0` and `𝒮_n = C_n⁻¹ 𝒮 C_n`, for `R_n` in a group that acts by `f`. -/
theorem stepProd_mul_const {G : Type*} [Group G] (f : G →* R) (r : ℕ → G) (a : R) (N : ℕ) :
    stepProd (fun n ↦ f (r n) * a) N = f (stepProd r N) *
      stepProd (fun n ↦ f (stepProd r n)⁻¹ * a * f (stepProd r n)) N := by
  have h : ∀ (g : G) (x : R), f g * (f g⁻¹ * x) = x := fun g x ↦ by
    rw [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  induction N with
  | zero => simp
  | succ N ih =>
    rw [stepProd_succ, ih, stepProd_succ, stepProd_succ, map_mul]
    simp only [mul_assoc, h]

/-- **Resonance.** Transformations that commute with the step do nothing: if every `R_n` commutes
with `𝒮`, then `R_{N-1} 𝒮 ⋯ R_0 𝒮 = C_N 𝒮^N`, and the errors of the steps add up. -/
theorem stepProd_mul_const_of_commute {r : ℕ → R} {a : R} (h : ∀ n, Commute (r n) a) (N : ℕ) :
    stepProd (fun n ↦ r n * a) N = stepProd r N * a ^ N := by
  have hc : ∀ n, Commute (stepProd r n) a := fun n ↦ by
    induction n with
    | zero => exact Commute.one_left _
    | succ n ih => exact (h n).mul_left ih
  induction N with
  | zero => simp
  | succ N ih =>
    rw [stepProd_succ, ih, stepProd_succ, pow_succ', mul_assoc, ← mul_assoc a, ← (hc N).eq]
    simp only [mul_assoc]

end StepProd

/-! ### Summation by parts -/

section Parts

variable {𝔸 E : Type*} [Ring 𝔸] [NormedAddCommGroup E] [Module 𝔸 E]

theorem norm_stepProd_smul_le {S : ℕ → 𝔸} (hS : ∀ n (z : E), ‖S n • z‖ ≤ ‖z‖) (n : ℕ) (y : E) :
    ‖stepProd S n • y‖ ≤ ‖y‖ := by
  induction n with
  | zero => rw [stepProd_zero, one_smul]
  | succ n ih => rw [stepProd_succ, mul_smul]; exact (hS n _).trans ih

/-- **Summation by parts for the error of a product.** Let `S_n = U_n + D_n + Q_n`, where the `U_n`
do not increase norms, let `P_n = Σ_{k<n} D_k` and `W_n = S_{n-1} ⋯ S_0`. The error of the product
of `N + 1` steps is bounded by the partial sums `P_n` and by the remainders `Q_n`:
`‖(S_N ⋯ S_0 - U_N ⋯ U_0) y‖ ≤ ‖P_{N+1} W_N y‖ + Σ_{n<N} ‖(U_{n+1} P_{n+1} - P_{n+1} S_n) W_n y‖
  + Σ_{n≤N} ‖Q_n W_n y‖`. -/
theorem norm_stepProd_sub_le {S U D : ℕ → 𝔸} (hU : ∀ n (z : E), ‖U n • z‖ ≤ ‖z‖) (N : ℕ) (y : E) :
    ‖(stepProd S (N + 1) - stepProd U (N + 1)) • y‖ ≤
      ‖(∑ k ∈ range (N + 1), D k) • stepProd S N • y‖ +
        ∑ n ∈ range N, ‖(U (n + 1) * ∑ k ∈ range (n + 1), D k - (∑ k ∈ range (n + 1), D k) * S n) •
          stepProd S n • y‖ +
        ∑ n ∈ range (N + 1), ‖(S n - U n - D n) • stepProd S n • y‖ := by
  -- the error without the boundary term
  set F : ℕ → E := fun N ↦ (stepProd S (N + 1) - stepProd U (N + 1)) • y -
    (∑ k ∈ range (N + 1), D k) • stepProd S N • y with hF
  have hstep : ∀ N, F (N + 1) = U (N + 1) • F N +
      (U (N + 1) * ∑ k ∈ range (N + 1), D k - (∑ k ∈ range (N + 1), D k) * S N) •
        stepProd S N • y +
      (S (N + 1) - U (N + 1) - D (N + 1)) • stepProd S (N + 1) • y := fun N ↦ by
    simp only [hF, ← mul_smul, ← sub_smul, ← add_smul]
    congr 1
    rw [sum_range_succ _ (N + 1), stepProd_succ S (N + 1), stepProd_succ U (N + 1),
      stepProd_succ S N]
    noncomm_ring
  have hbound : ‖F N‖ ≤ ∑ n ∈ range N, ‖(U (n + 1) * ∑ k ∈ range (n + 1), D k -
      (∑ k ∈ range (n + 1), D k) * S n) • stepProd S n • y‖ +
        ∑ n ∈ range (N + 1), ‖(S n - U n - D n) • stepProd S n • y‖ := by
    induction N with
    | zero => simp [hF, stepProd_succ, ← sub_smul]
    | succ N ih =>
      rw [hstep, sum_range_succ (fun n ↦ ‖(U (n + 1) * ∑ k ∈ range (n + 1), D k -
        (∑ k ∈ range (n + 1), D k) * S n) • stepProd S n • y‖) N,
        sum_range_succ (fun n ↦ ‖(S n - U n - D n) • stepProd S n • y‖) (N + 1)]
      have h1 := norm_add₃_le (a := U (N + 1) • F N)
        (b := (U (N + 1) * ∑ k ∈ range (N + 1), D k - (∑ k ∈ range (N + 1), D k) * S N) •
          stepProd S N • y)
        (c := (S (N + 1) - U (N + 1) - D (N + 1)) • stepProd S (N + 1) • y)
      have h2 := hU (N + 1) (F N)
      linarith
  have h1 : (stepProd S (N + 1) - stepProd U (N + 1)) • y =
      (∑ k ∈ range (N + 1), D k) • stepProd S N • y + F N := by simp only [hF]; abel
  rw [h1, add_assoc]
  exact (norm_add_le _ _).trans (by gcongr)

/-- The errors of steps that do not increase norms add up at most:
`‖(S_{N-1} ⋯ S_0 - U_{N-1} ⋯ U_0) y‖ ≤ Σ_{n<N} ‖(S_n - U_n) W_n y‖` with `W_n = S_{n-1} ⋯ S_0`. -/
theorem norm_stepProd_sub_le_sum {S U : ℕ → 𝔸} (hU : ∀ n (z : E), ‖U n • z‖ ≤ ‖z‖) (N : ℕ) (y : E) :
    ‖(stepProd S N - stepProd U N) • y‖ ≤
      ∑ n ∈ range N, ‖(S n - U n) • stepProd S n • y‖ := by
  rcases N with _ | N
  · simp
  · simpa using norm_stepProd_sub_le (S := S) (D := 0) hU N y

end Parts

/-! ### Rotated steps -/

section Rotated

variable {𝔸 E : Type*} [NormedRing 𝔸] [NormedAddCommGroup E] [Module 𝔸 E] [IsBoundedSMul 𝔸 E]
  {α : ℕ → 𝔸 →+* 𝔸} {S U D : 𝔸}

/-- **Rotated steps with a remainder.** Let `α_n` be homomorphisms of norm at most one that fix `U`,
and let `𝒮` and `U` have norm at most one. If `‖Σ_{k<n} α_k(D)‖ ≤ B` and
`‖Σ_{k<n} α_k([U, D])‖ ≤ B'` for all `n ≤ N`, then
`‖(α_{N-1}(𝒮) ⋯ α_0(𝒮) - U^N) y‖ ≤ (B + N (B' + B ‖𝒮 - U‖ + ‖𝒮 - U - D‖)) ‖y‖`. -/
theorem norm_stepProd_apply_sub_pow_le_of_remainder (hα : ∀ n X, ‖α n X‖ ≤ ‖X‖)
    (hαU : ∀ n, α n U = U) (hS : ‖S‖ ≤ 1) (hU : ‖U‖ ≤ 1) {N : ℕ} {B B' : ℝ}
    (hB : ∀ n ≤ N, ‖∑ k ∈ range n, α k D‖ ≤ B)
    (hB' : ∀ n ≤ N, ‖∑ k ∈ range n, α k ⁅U, D⁆‖ ≤ B') (y : E) :
    ‖(stepProd (fun n ↦ α n S) N - U ^ N) • y‖ ≤
      (B + N * (B' + B * ‖S - U‖ + ‖S - U - D‖)) * ‖y‖ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hB0' : 0 ≤ B' := (norm_nonneg _).trans (hB' 0 (Nat.zero_le _))
  rcases N with _ | N
  · simpa using mul_nonneg hB0 (norm_nonneg y)
  have hc : ∀ {X : 𝔸}, ‖X‖ ≤ 1 → ∀ z : E, ‖X • z‖ ≤ ‖z‖ := fun {X} hX z ↦
    (norm_smul_le X z).trans (mul_le_of_le_one_left (norm_nonneg _) hX)
  have hW : ∀ n, ‖stepProd (fun n ↦ α n S) n • y‖ ≤ ‖y‖ := fun n ↦
    norm_stepProd_smul_le (fun n ↦ hc ((hα n S).trans hS)) n y
  have hle : ∀ (X : 𝔸) (n : ℕ), ‖X • stepProd (fun n ↦ α n S) n • y‖ ≤ ‖X‖ * ‖y‖ := fun X n ↦
    (norm_smul_le _ _).trans (by gcongr; exact hW n)
  have h1 := norm_stepProd_sub_le (S := fun n ↦ α n S) (U := fun _ ↦ U) (D := fun n ↦ α n D)
    (fun _ ↦ hc hU) N y
  rw [stepProd_const] at h1
  refine h1.trans ?_
  have h2 : ‖(∑ k ∈ range (N + 1), α k D) • stepProd (fun n ↦ α n S) N • y‖ ≤ B * ‖y‖ :=
    (hle _ _).trans (by gcongr; exact hB _ le_rfl)
  have h3 : ∀ n ∈ range N, ‖(U * ∑ k ∈ range (n + 1), α k D -
      (∑ k ∈ range (n + 1), α k D) * α n S) • stepProd (fun n ↦ α n S) n • y‖ ≤
        (B' + B * ‖S - U‖) * ‖y‖ := fun n hn ↦ by
    have hn' : n + 1 ≤ N + 1 := by have := mem_range.1 hn; lia
    refine (hle _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h4 : U * ∑ k ∈ range (n + 1), α k D - (∑ k ∈ range (n + 1), α k D) * α n S =
        ∑ k ∈ range (n + 1), α k ⁅U, D⁆ - (∑ k ∈ range (n + 1), α k D) * α n (S - U) := by
      simp only [Ring.lie_def, map_sub, map_mul, hαU, sum_sub_distrib, ← mul_sum, ← sum_mul]
      noncomm_ring
    rw [h4]
    refine (norm_sub_le _ _).trans (add_le_add (hB' _ hn') ((norm_mul_le _ _).trans ?_))
    exact mul_le_mul (hB _ hn') (hα _ _) (norm_nonneg _) hB0
  have h5 : ∀ n ∈ range (N + 1), ‖(α n S - U - α n D) • stepProd (fun n ↦ α n S) n • y‖ ≤
      ‖S - U - D‖ * ‖y‖ := fun n _ ↦ by
    refine (hle _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h6 : α n S - U - α n D = α n (S - U - D) := by rw [map_sub, map_sub, hαU]
    rw [h6]
    exact hα _ _
  have h7 := sum_le_sum h3
  have h8 := sum_le_sum h5
  rw [sum_const, card_range, nsmul_eq_mul] at h7 h8
  have h9 : 0 ≤ (B' + B * ‖S - U‖) * ‖y‖ := by positivity
  push_cast at h8 ⊢
  linarith

/-- **The error of rotated steps.** Let `α_n` be homomorphisms of norm at most one that fix `U`, for
example the conjugations with unitaries that commute with `U`, and let `𝒮` and `U` have norm at most
one. If the errors `D = 𝒮 - U` satisfy `‖Σ_{k<n} α_k(D)‖ ≤ B` and `‖Σ_{k<n} α_k([U, D])‖ ≤ B'` for
all `n ≤ N`, then `‖(α_{N-1}(𝒮) ⋯ α_0(𝒮) - U^N) y‖ ≤ (B + N (B' + B ‖D‖)) ‖y‖`. -/
theorem norm_stepProd_apply_sub_pow_le (hα : ∀ n X, ‖α n X‖ ≤ ‖X‖) (hαU : ∀ n, α n U = U)
    (hS : ‖S‖ ≤ 1) (hU : ‖U‖ ≤ 1) {N : ℕ} {B B' : ℝ}
    (hB : ∀ n ≤ N, ‖∑ k ∈ range n, α k (S - U)‖ ≤ B)
    (hB' : ∀ n ≤ N, ‖∑ k ∈ range n, α k ⁅U, S⁆‖ ≤ B') (y : E) :
    ‖(stepProd (fun n ↦ α n S) N - U ^ N) • y‖ ≤ (B + N * (B' + B * ‖S - U‖)) * ‖y‖ := by
  have h1 : ⁅U, S - U⁆ = ⁅U, S⁆ := by simp only [Ring.lie_def]; noncomm_ring
  simpa using norm_stepProd_apply_sub_pow_le_of_remainder (D := S - U) hα hαU hS hU hB
    (by rwa [h1]) y

end Rotated

/-! ### Partial sums of a periodic sequence -/

section Periodic

variable {E : Type*} [NormedAddCommGroup E]

/-- **The partial sums of a periodic sequence** `a` with vanishing sum over a period `M` are at most
`(M / 2) sup ‖a_k‖`. -/
theorem norm_sum_range_le_of_periodic {a : ℕ → E} {M : ℕ} (hM : 0 < M) (hper : ∀ k, a (k + M) = a k)
    (h0 : ∑ k ∈ range M, a k = 0) {c : ℝ} (hc : ∀ k, ‖a k‖ ≤ c) (n : ℕ) :
    ‖∑ k ∈ range n, a k‖ ≤ M / 2 * c := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n M with hn | hn
    · have h1 : ‖∑ k ∈ range n, a k‖ ≤ n * c := by
        simpa using norm_sum_le_of_le (range n) fun k _ ↦ hc k
      have h2 : ‖∑ k ∈ range n, a k‖ ≤ (M - n : ℕ) * c := by
        have h3 : ∑ k ∈ range n, a k = -∑ k ∈ range (M - n), a (n + k) := by
          rw [eq_neg_iff_add_eq_zero, ← sum_range_add, Nat.add_sub_cancel' hn.le, h0]
        rw [h3, norm_neg]
        simpa using norm_sum_le_of_le (range (M - n)) fun k _ ↦ hc (n + k)
      rw [Nat.cast_sub hn.le] at h2
      linarith
    · have h1 : ∑ k ∈ range n, a k = ∑ k ∈ range (n - M), a k := by
        conv_lhs => rw [← Nat.add_sub_cancel' hn, sum_range_add, h0, zero_add]
        exact sum_congr rfl fun k _ ↦ by rw [add_comm, hper]
      rw [h1]
      exact ih _ (by lia)

/-- **The average step.** Let `α_n` be homomorphisms of norm at most one with period `M` in `n`, and
let the average `A = M⁻¹ Σ_{k<M} α_k(𝒮)` of a step of norm at most one be fixed by all of them. With
`d = ‖𝒮 - A‖`, `N` rotated steps are `N` steps of the average up to an error that does not add up:
`‖(α_{N-1}(𝒮) ⋯ α_0(𝒮) - A^N) y‖ ≤ (M / 2) (d + N (‖[A, 𝒮]‖ + d²)) ‖y‖`. -/
theorem norm_stepProd_apply_sub_average_pow_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [Module 𝔸 E] [IsBoundedSMul 𝔸 E] {α : ℕ → 𝔸 →ₐ[ℝ] 𝔸} {S A : 𝔸} (hα : ∀ n X, ‖α n X‖ ≤ ‖X‖)
    {M : ℕ} (hM : 0 < M) (hper : ∀ n, α (n + M) = α n) (hS : ‖S‖ ≤ 1)
    (hA : A = (M : ℝ)⁻¹ • ∑ k ∈ range M, α k S) (hαA : ∀ n, α n A = A) (N : ℕ) (y : E) :
    ‖(stepProd (fun n ↦ α n S) N - A ^ N) • y‖ ≤
      M / 2 * (‖S - A‖ + N * (‖⁅A, S⁆‖ + ‖S - A‖ ^ 2)) * ‖y‖ := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hsum : ∑ k ∈ range M, α k S = (M : ℝ) • A := by rw [hA, smul_inv_smul₀ hM0]
  have hA1 : ‖A‖ ≤ 1 := by
    have h1 : ‖∑ k ∈ range M, α k S‖ ≤ M := by
      simpa using norm_sum_le_of_le (range M) fun k _ ↦ (hα k S).trans hS
    rw [hA, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ (by positivity), mul_one]
    exact h1
  have h0 : ∑ k ∈ range M, α k (S - A) = 0 := by
    simp only [map_sub, hαA, sum_sub_distrib, hsum, sum_const, card_range, Nat.cast_smul_eq_nsmul,
      sub_self]
  have h1 : ∑ k ∈ range M, α k ⁅A, S⁆ = 0 := by
    simp only [Ring.lie_def, map_sub, map_mul, hαA, sum_sub_distrib, ← mul_sum, ← sum_mul, hsum,
      mul_smul_comm, smul_mul_assoc, sub_self]
  refine (norm_stepProd_apply_sub_pow_le (α := fun n ↦ (α n : 𝔸 →+* 𝔸)) hα hαA hS hA1
    (fun n _ ↦ norm_sum_range_le_of_periodic hM (fun k ↦ by simp only [hper]) h0
      (fun k ↦ hα k _) n)
    (fun n _ ↦ norm_sum_range_le_of_periodic hM (fun k ↦ by simp only [hper]) h1
      (fun k ↦ hα k _) n) y).trans_eq ?_
  ring

end Periodic

/-! ### Partial sums of the powers of one transformation -/

section Powers

/-- **Coboundaries.** If the error is `X = T(Y) - Y` with `T` of norm at most one, then
`‖Σ_{k<n} T^k(X)‖ ≤ 2 ‖Y‖` for all `n`. -/
theorem norm_sum_pow_apply_sub_le {R E : Type*} [Semiring R] [NormedAddCommGroup E] [Module R E]
    (T : Module.End R E) (hT : ∀ X, ‖T X‖ ≤ ‖X‖) (Y : E) (n : ℕ) :
    ‖∑ k ∈ range n, (T ^ k) (T Y - Y)‖ ≤ 2 * ‖Y‖ := by
  have hTn : ∀ m : ℕ, ‖(T ^ m) Y‖ ≤ ‖Y‖ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact (hT _).trans ih
  have h1 : ∑ k ∈ range n, (T ^ k) (T Y - Y) = (T ^ n) Y - Y := by
    simp only [map_sub, ← mul_apply_eq_comp, ← pow_succ]
    rw [sum_range_sub (fun k ↦ (T ^ k) Y), pow_zero, one_apply_eq_self]
  rw [h1, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hTn n) le_rfl)

/-- **Weights that annihilate the error.** Let `T` be an isometry and `μ` weights on the integers
with `Σ_m μ_m = 1`, `Σ_m |m| |μ_m| = L` and `Σ_m μ_m T^m(X) = 0`. Then `‖Σ_{k<n} T^k(X)‖ ≤ 2 L ‖X‖`
for all `n`. The spectrum of `T` may be continuous: the condition holds if the Fourier transform of
`μ` is one at zero and vanishes on the spectrum of `T` in `X`. -/
theorem norm_sum_pow_apply_le_of_weights {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] (T : E ≃ₗᵢ[𝕜] E) {X : E} {μ : ℤ → 𝕜} {L : ℝ} (h1 : HasSum μ 1)
    (hL : HasSum (fun m : ℤ ↦ |(m : ℝ)| * ‖μ m‖) L) (h0 : HasSum (fun m ↦ μ m • (T ^ m) X) 0)
    (n : ℕ) : ‖∑ k ∈ range n, (T ^ k) X‖ ≤ 2 * L * ‖X‖ := by
  set P : E := ∑ k ∈ range n, (T ^ k) X with hP
  have hT1 : ‖P - T P‖ ≤ 2 * ‖X‖ := by
    have h2 : P - T P = X - (T ^ n) X := by
      have h3 : T P = ∑ k ∈ range n, (T ^ (k + 1)) X := by
        rw [hP, map_sum]
        exact sum_congr rfl fun k _ ↦ by rw [pow_succ']; rfl
      rw [h3, hP, ← sum_sub_distrib, sum_range_sub' (fun k ↦ (T ^ k) X), pow_zero]
      rfl
    rw [h2]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [LinearIsometryEquiv.norm_map, two_mul]
  have hTn : ∀ m : ℕ, ‖P - (T ^ m) P‖ ≤ m * (2 * ‖X‖) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h2 : P - (T ^ (m + 1)) P = (P - T P) + T (P - (T ^ m) P) := by
        rw [map_sub, pow_succ']
        change _ = _ + (T P - (T * T ^ m) P)
        abel
      rw [h2]
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      push_cast
      linarith
  have hTm : ∀ m : ℤ, ‖P - (T ^ m) P‖ ≤ |(m : ℝ)| * (2 * ‖X‖) := fun m ↦ by
    rcases m.eq_nat_or_neg with ⟨l, rfl | rfl⟩
    · simpa using hTn l
    · have h2 : P - (T ^ (-(l : ℤ))) P = (T ^ (-(l : ℤ))) ((T ^ l) P - P) := by
        rw [map_sub, zpow_neg, zpow_natCast]
        change _ = ((T ^ l)⁻¹ * T ^ l) P - _
        rw [inv_mul_cancel]
        rfl
      rw [h2, LinearIsometryEquiv.norm_map, norm_sub_rev]
      simpa using hTn l
  have h2 : HasSum (fun m ↦ μ m • (T ^ m) P) 0 := by
    have h3 := hasSum_sum (s := range n) fun k _ ↦
      h0.map (T ^ k : E ≃ₗᵢ[𝕜] E) (T ^ k : E ≃ₗᵢ[𝕜] E).continuous
    simp only [map_zero, sum_const_zero] at h3
    convert h3 using 2 with m
    simp only [hP, map_sum, smul_sum, Function.comp_apply, map_smul]
    refine sum_congr rfl fun k _ ↦ ?_
    have h4 : (T ^ m * T ^ k) X = (T ^ k * T ^ m) X := by
      rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
    exact congrArg (μ m • ·) h4
  have h3 : HasSum (fun m ↦ μ m • (P - (T ^ m) P)) P := by
    have h4 := (h1.smul_const P).sub h2
    rw [one_smul, sub_zero] at h4
    simpa only [smul_sub] using h4
  refine (h3.norm_le_of_bounded (hL.mul_right (2 * ‖X‖)) fun m ↦ ?_).trans_eq (by ring)
  rw [norm_smul]
  nlinarith [mul_le_mul_of_nonneg_left (hTm m) (norm_nonneg (μ m))]

/-- **The distance from resonance.** Let the error be a finite sum of parts with `T(X_q) = z_q X_q`,
`|z_q| = 1` and `z_q ≠ 1`. Then `‖Σ_{k<n} T^k(Σ_q X_q)‖ ≤ Σ_q 2 ‖X_q‖ / |1 - z_q|` for all `n`. -/
theorem norm_sum_pow_apply_le_of_eigen {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : Module.End ℂ E) (s : Finset ι) {X : ι → E} {z : ι → ℂ} (hz : ∀ q ∈ s, ‖z q‖ = 1)
    (hz1 : ∀ q ∈ s, z q ≠ 1) (hT : ∀ q ∈ s, T (X q) = z q • X q) (n : ℕ) :
    ‖∑ k ∈ range n, (T ^ k) (∑ q ∈ s, X q)‖ ≤ ∑ q ∈ s, 2 * ‖X q‖ / ‖1 - z q‖ := by
  have hpow : ∀ q ∈ s, ∀ k : ℕ, (T ^ k) (X q) = z q ^ k • X q := fun q hq k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hT q hq, smul_smul, pow_succ]
  simp only [map_sum]
  rw [sum_comm]
  refine norm_sum_le_of_le _ fun q hq ↦ ?_
  rw [sum_congr rfl fun k _ ↦ hpow q hq k, ← sum_smul, norm_smul]
  have h1 : 0 < ‖1 - z q‖ := norm_pos_iff.2 (sub_ne_zero.2 (hz1 q hq).symm)
  have h2 : ‖∑ k ∈ range n, z q ^ k‖ * ‖1 - z q‖ ≤ 2 := by
    rw [← norm_mul, geom_sum_mul_neg]
    refine (norm_sub_le _ _).trans_eq ?_
    rw [norm_pow, hz q hq, one_pow, norm_one]
    norm_num
  rw [le_div_iff₀ h1]
  nlinarith [mul_le_mul_of_nonneg_right h2 (norm_nonneg (X q))]

end Powers

/-! ### Steps interlaced with unitaries -/

section Unitary

variable {A : Type*} [CStarAlgebra A]

/-- The isometry `X ↦ R* X R` of a C*-algebra. -/
noncomputable def conjIsometry (R : unitary A) : A ≃ₗᵢ[ℂ] A where
  toLinearEquiv := (Unitary.conjStarAlgAut ℂ A (star R)).toAlgEquiv.toLinearEquiv
  norm_map' X := by
    change ‖(star R : A) * X * star (star R : A)‖ = ‖X‖
    rw [star_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem R.prop)]

theorem conjIsometry_apply (R : unitary A) (X : A) : conjIsometry R X = star (R : A) * X * R := by
  change (star R : A) * X * star (star R : A) = _
  rw [star_star]

theorem conjIsometry_pow_apply (R : unitary A) (n : ℕ) (X : A) :
    (conjIsometry R ^ n) X = star ((R ^ n : unitary A) : A) * X * (R ^ n : unitary A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change conjIsometry R ((conjIsometry R ^ n) X) = _
    rw [ih, conjIsometry_apply, pow_succ]
    simp only [Submonoid.coe_mul, star_mul, mul_assoc]

/-- The conjugation with a product: `X ↦ (R R')* X (R R')`. -/
theorem conjIsometry_mul_apply (R R' : unitary A) (X : A) :
    conjIsometry (R * R') X = conjIsometry R' (conjIsometry R X) := by
  simp only [conjIsometry_apply, Submonoid.coe_mul, star_mul, mul_assoc]

theorem conjIsometry_mul (R : unitary A) (X Y : A) :
    conjIsometry R (X * Y) = conjIsometry R X * conjIsometry R Y :=
  map_mul (Unitary.conjStarAlgAut ℂ A (star R)) X Y

theorem conjIsometry_lie (R : unitary A) (X Y : A) :
    conjIsometry R ⁅X, Y⁆ = ⁅conjIsometry R X, conjIsometry R Y⁆ := by
  simp only [Ring.lie_def, map_sub, conjIsometry_mul]

theorem conjIsometry_apply_of_commute {R : unitary A} {X : A} (h : Commute (R : A) X) :
    conjIsometry R X = X := by
  rw [conjIsometry_apply, mul_assoc, ← h.eq, ← mul_assoc, Unitary.coe_star_mul_self, one_mul]

/-- An element that is invariant under the conjugation with a unitary commutes with it. -/
theorem commute_of_conjIsometry_eq {R : unitary A} {X : A} (h : conjIsometry R X = X) :
    Commute (R : A) X := by
  have h2 : (R : A) * star (R : A) = 1 := (Unitary.mem_iff.1 R.prop).2
  rw [conjIsometry_apply] at h
  change (R : A) * X = X * R
  nth_rewrite 1 [← h]
  rw [← mul_assoc, ← mul_assoc, h2, one_mul]

theorem commute_stepProd {R : ℕ → unitary A} {X : A} (h : ∀ n, Commute (R n : A) X) (n : ℕ) :
    Commute ((stepProd R n : unitary A) : A) X := by
  induction n with
  | zero => exact Commute.one_left _
  | succ n ih => exact (h n).mul_left ih

theorem conjIsometry_stepProd_const_apply (R : unitary A) (n : ℕ) (X : A) :
    conjIsometry (stepProd (fun _ ↦ R) n) X = (conjIsometry R ^ n) X := by
  rw [stepProd_const, conjIsometry_apply, conjIsometry_pow_apply]

/-- **Steps interlaced with unitaries, with a remainder.** Let `𝒮` and `U` be elements of a
C*-algebra of norm at most one, let the unitaries `R_n` commute with `U`, and let
`C_n = R_{n-1} ⋯ R_0`. If `‖Σ_{k<n} C_k* D C_k‖ ≤ B` and `‖Σ_{k<n} C_k* [U, D] C_k‖ ≤ B'` for all
`n ≤ N`, then `‖R_{N-1} 𝒮 ⋯ R_0 𝒮 - C_N U^N‖ ≤ B + N (B' + B ‖𝒮 - U‖ + ‖𝒮 - U - D‖)`. -/
theorem norm_stepProd_unitary_mul_sub_le_of_remainder {S U D : A} (hS : ‖S‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    (R : ℕ → unitary A) (hR : ∀ n, Commute (R n : A) U) {N : ℕ} {B B' : ℝ}
    (hB : ∀ n ≤ N, ‖∑ k ∈ range n, conjIsometry (stepProd R k) D‖ ≤ B)
    (hB' : ∀ n ≤ N, ‖∑ k ∈ range n, conjIsometry (stepProd R k) ⁅U, D⁆‖ ≤ B') :
    ‖stepProd (fun n ↦ (R n : A) * S) N - (stepProd R N : unitary A) * U ^ N‖ ≤
      B + N * (B' + B * ‖S - U‖ + ‖S - U - D‖) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hB0' : 0 ≤ B' := (norm_nonneg _).trans (hB' 0 (Nat.zero_le _))
  have h1 := stepProd_mul_const (unitary A).subtype R S N
  simp only [Submonoid.subtype_apply] at h1
  rw [h1, ← mul_sub, CStarRing.norm_coe_unitary_mul]
  have h2 := norm_stepProd_apply_sub_pow_le_of_remainder (E := A) (N := N) (B := B) (B' := B')
    (α := fun n ↦ (Unitary.conjStarAlgAut ℂ A (star (stepProd R n)) : A →+* A))
    (fun n X ↦ ((conjIsometry (stepProd R n)).norm_map X).le)
    (fun n ↦ conjIsometry_apply_of_commute (commute_stepProd hR n)) hS hU hB hB' 1
  have h3 : ∀ n, (Unitary.conjStarAlgAut ℂ A (star (stepProd R n)) : A →+* A) S =
      ((stepProd R n)⁻¹ : unitary A) * S * (stepProd R n : unitary A) := fun n ↦
    conjIsometry_apply _ _
  simp only [h3, smul_eq_mul, mul_one] at h2
  refine h2.trans (mul_le_of_le_one_right (by positivity) ?_)
  rcases subsingleton_or_nontrivial A with h | h
  · rw [Subsingleton.elim (1 : A) 0, norm_zero]
    exact zero_le_one
  · exact CStarRing.norm_one.le

/-- **Steps interlaced with unitaries.** Let `𝒮` and `U` be elements of a C*-algebra of norm at most
one, let the unitaries `R_n` commute with `U`, and let `C_n = R_{n-1} ⋯ R_0`. If
`‖Σ_{k<n} C_k* (𝒮 - U) C_k‖ ≤ B` and `‖Σ_{k<n} C_k* [U, 𝒮] C_k‖ ≤ B'` for all `n ≤ N`, then
`‖R_{N-1} 𝒮 ⋯ R_0 𝒮 - C_N U^N‖ ≤ B + N (B' + B ‖𝒮 - U‖)`. -/
theorem norm_stepProd_unitary_mul_sub_le {S U : A} (hS : ‖S‖ ≤ 1) (hU : ‖U‖ ≤ 1)
    (R : ℕ → unitary A) (hR : ∀ n, Commute (R n : A) U) {N : ℕ} {B B' : ℝ}
    (hB : ∀ n ≤ N, ‖∑ k ∈ range n, conjIsometry (stepProd R k) (S - U)‖ ≤ B)
    (hB' : ∀ n ≤ N, ‖∑ k ∈ range n, conjIsometry (stepProd R k) ⁅U, S⁆‖ ≤ B') :
    ‖stepProd (fun n ↦ (R n : A) * S) N - (stepProd R N : unitary A) * U ^ N‖ ≤
      B + N * (B' + B * ‖S - U‖) := by
  have h1 : ⁅U, S - U⁆ = ⁅U, S⁆ := by simp only [Ring.lie_def]; noncomm_ring
  simpa using norm_stepProd_unitary_mul_sub_le_of_remainder (D := S - U) hS hU R hR hB
    (by rwa [h1])

end Unitary

end ManyBody
