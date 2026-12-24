/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.Order

/-!
# Trotter error with commutator scaling

In a complete normed real algebra let `𝒮(t) = ∏_j e^{t a_j A_{k_j}}` be a product formula of order
`p ≥ 1` for `H`, that is `𝒮(t) = e^{tH} + O(t^{p+1})`. If `‖e^{uA_k}‖ ≤ e^{|u| ω_k}` for every
real `u` and `∑_{j : k_j = k} |a_j| ≤ c` for every `k`, then

`‖𝒮(t) - e^{tH}‖ ≤ c^{p+1}/(p+1) |t|^{p+1} e^{|t| c ∑_k ω_k}
  ∑_{k_1, …, k_{p+1}} ‖[A_{k_{p+1}}, … [A_{k_2}, A_{k_1}]]‖`,

and `N` steps of length `t/N` have the same error divided by `N^p`. For skew-adjoint elements of a
C*-algebra, and whenever the exponentials are contractions, `ω = 0` and the exponential factor is
`1`. For a formula with `Υ` stages and coefficients of absolute value at most `M` one can take
`c = Υ M`; for Suzuki's `𝒮_{2k+2}` one can take `c = (7/3)^k`.

The proof follows the source. The product of exponentials `𝒮` satisfies
`𝒮' = (∑_j Ad_j(a_j A_{k_j})) 𝒮`, where `Ad_j` is the conjugation by the factors on the left of
the `j`-th one. Each conjugation is a polynomial of degree less than `p` in `t` up to a remainder
bounded by the nested commutators of length `p + 1` (`thm:comm_exp_conj`). Order `p` says that
the polynomials add up to `H`, so that `𝒮' - H 𝒮` is the sum of the remainders, and integrating
`d/ds (e^{(t-s)H} 𝒮(s))` gives the bound.

The estimates are carried out under a linear map `Λ` on the algebra, with an arbitrary seminorm on
the algebra that bounds an element between a part of the exact evolution and of the formula on its
left and a part of the formula on its right, measured by `Λ`. For `Λ(X) = X y`, the action of the
algebra on a vector of a normed space, this is a bound of the elements along the path of the vector.
The bound in norm is the case where the algebra acts on itself; the case where the generators act by
commutators gives local observables (`LGTLean.Net.ProductFormula.LocalObservable`), and for
`Λ(X) = ⟨y, X(B) y⟩` their expectation values in a given state
(`LGTLean.Net.ProductFormula.LocalOrder`).

Two points differ from the source.

* The remainder is estimated together with the factor `𝒮` that it multiplies. This gives the
  factor `e^{|t| ∑_j |a_j| ω_{k_j}}` instead of `e^{2|t| ∑_j |a_j| ω_{k_j}}`.
* Only the error operator `𝒮' 𝒮⁻¹ - H` is used, one family of conjugations. The constant
  `Υ^{p+1}/(p+1)` for `|a_j| ≤ 1` is half the one obtained in the source (`rep.tex`).

**Scope restriction (integral form of the remainder):** the remainder of the expansion of a
conjugation is bounded, as in `thm:comm_exp_conj`, but the source's formula for it as a sum of
integrals is not stated. Documented in `docs/paper-gaps/cstwz19_commutator_expansion.tex`.

These statements mention no gauge theory and belong in QICLean.

Source: Childs, Su, Tran, Wiebe and Zhu, "A Theory of Trotter Error", arXiv:1912.08854,
`theory.tex`: `thm:comm_exp_conj` (line 221), `thm:trotter_error_comm_scaling` (lines 268–282),
`cor:trotter_number_comm_scaling` (line 283); `rep.tex` for the proof.

## Main definitions

* `ProductFormula.alphaComm ν r p B` — `α_comm(A_s, …, A_1, B)` for the list `r = [A_1, …, A_s]`
  and a seminorm `ν`.
* `ProductFormula.conjCoeff r n B` — the coefficient `C_n` of the expansion of the conjugation.
* `ProductFormula.commutatorSum A p` — the sum `α̃_comm` of the norms of the nested commutators of
  length `p + 1`.
* `ProductFormula.PathBound` — a seminorm that bounds the elements of the algebra along the path of
  a vector under a product of exponentials.

## Main results

* `ProductFormula.norm_map_productFormula_sub_exp_le` — the error under a linear map.
* `ProductFormula.norm_productFormula_sub_exp_smul_le` — the error on one vector of a normed space
  on which the algebra acts, with the nested commutators measured by a seminorm adapted to the
  path of the vector. The norm bounds below are the case of the vector `1` of the algebra itself.
* `ProductFormula.norm_conj_sub_sum_le` — the commutator expansion `thm:comm_exp_conj`.
* `ProductFormula.isOrder_iff_genCoeff` — order `p` as algebraic equations.
* `ProductFormula.norm_expProd_sub_exp_le` — the error in terms of `alphaComm`.
* `ProductFormula.norm_productFormula_sub_exp_le` — Trotter error with commutator scaling.
* `ProductFormula.norm_exp_neg_mul_productFormula_sub_one_le` — the multiplicative error.
* `ProductFormula.norm_productFormula_pow_sub_exp_le` — the error of `N` steps.
* `ProductFormula.norm_productFormula_pow_sub_exp_le_of_trotterNumber` — the Trotter number.
-/

open NormedSpace Set Filter Asymptotics Finset
open scoped Topology Nat

namespace ProductFormula

variable {𝔸 : Type*} [NormedRing 𝔸]

/-! ### The expansion of a conjugation -/

section Expansion

variable [NormedAlgebra ℝ 𝔸]

/-- **`α_comm(A_s, …, A_1, B)`** for the list `[A_1, …, A_s]` and a seminorm `ν`:
`∑_{q_1 + ⋯ + q_s = p} (p choose q_1, …, q_s) ν(ad_{A_s}^{q_s} ⋯ ad_{A_1}^{q_1} B)`
(arXiv:1912.08854, `theory.tex`, lines 217–219, for the norm), by the recursion on `s` that splits
off `q_1`. -/
noncomputable def alphaComm (ν : Seminorm ℝ 𝔸) : List 𝔸 → ℕ → 𝔸 → ℝ
  | [], n, B => if n = 0 then ν B else 0
  | X :: r, n, B => ∑ i ∈ range (n + 1), n.choose i * alphaComm ν r (n - i) ((⁅X, ·⁆)^[i] B)

@[simp] theorem alphaComm_zero (ν : Seminorm ℝ 𝔸) (r : List 𝔸) (B : 𝔸) :
    alphaComm ν r 0 B = ν B := by
  induction r generalizing B with
  | nil => simp [alphaComm]
  | cons X r ih => simp [alphaComm, ih]

theorem alphaComm_nonneg (ν : Seminorm ℝ 𝔸) (r : List 𝔸) (n : ℕ) (B : 𝔸) :
    0 ≤ alphaComm ν r n B := by
  induction r generalizing n B with
  | nil => rw [alphaComm]; split_ifs; exacts [apply_nonneg ν B, le_rfl]
  | cons X r ih =>
    rw [alphaComm]
    exact sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (ih _ _)

/-- **The coefficient `C_n`** of `t^n` in the expansion of
`e^{tA_s} ⋯ e^{tA_1} B e^{-tA_1} ⋯ e^{-tA_s}`:
`∑_{q_1 + ⋯ + q_s = n} ad_{A_s}^{q_s} ⋯ ad_{A_1}^{q_1} B / (q_1! ⋯ q_s!)`. -/
noncomputable def conjCoeff : List 𝔸 → ℕ → 𝔸 → 𝔸
  | [], n, B => if n = 0 then B else 0
  | X :: r, n, B => ∑ i ∈ range (n + 1), ((i ! : ℝ)⁻¹) • conjCoeff r (n - i) ((⁅X, ·⁆)^[i] B)

@[simp] theorem conjCoeff_zero (r : List 𝔸) (B : 𝔸) : conjCoeff r 0 B = B := by
  induction r generalizing B with
  | nil => simp [conjCoeff]
  | cons X r ih => simp [conjCoeff, ih]

/-! ### Bounds along the path of a vector -/

section Path

variable {E : Type*} [NormedAddCommGroup E] [Module 𝔸 E]

/-- **Bounds along the path of a vector.** The product of exponentials `e^{tX_s} ⋯ e^{tX_1}` moves
the vector `y` along the path `e^{t u X_j} e^{tX_{j-1}} ⋯ e^{tX_1} y`, `0 ≤ u ≤ 1`. The seminorm `ν`
bounds the elements of the algebra along this path if `‖T z‖ ≤ M e^{τ} ν(T)` for every `T` and
every point `z` of it, where `τ` is the sum of the `|t| ω_i` over the part of the path before `z`.
For the norm this holds with `M = ‖y‖` if `‖e^{uX_j}‖ ≤ e^{|u| ω_j}`
(`ProductFormula.PathBound.of_norm_le`). A seminorm smaller than the norm, adapted to the path, is
what gives the error for one state or one local observable. -/
inductive PathBound (ν : Seminorm ℝ 𝔸) (t : ℝ) : List 𝔸 → List ℝ → E → ℝ → Prop
  | nil {y : E} {M : ℝ} (h : ∀ T : 𝔸, ‖T • y‖ ≤ M * ν T) : PathBound ν t [] [] y M
  | cons {X : 𝔸} {ω : ℝ} {r : List 𝔸} {ws : List ℝ} {y : E} {M : ℝ}
      (h : ∀ u ∈ Icc (0 : ℝ) 1, ∀ T : 𝔸,
        ‖T • exp ((t * u) • X) • y‖ ≤ M * Real.exp (|t| * u * ω) * ν T)
      (hr : PathBound ν t r ws (exp (t • X) • y) (M * Real.exp (|t| * ω))) :
      PathBound ν t (X :: r) (ω :: ws) y M

variable [IsBoundedSMul 𝔸 E]

/-- The norm bounds the elements of the algebra along every path. -/
theorem PathBound.of_norm_le {r : List 𝔸} {ws : List ℝ} (hr : List.Forall₂ ExpGrowth r ws)
    (t : ℝ) {y : E} {M : ℝ} (hy : ‖y‖ ≤ M) :
    PathBound (normSeminorm ℝ 𝔸) t r ws y M := by
  induction hr generalizing y M with
  | nil =>
    exact .nil fun T ↦ (norm_smul_le T y).trans (by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right hy (norm_nonneg T))
  | @cons X ω r ws hX hr ih =>
    have h : ∀ v : ℝ, ‖exp (v • X) • y‖ ≤ M * Real.exp (|v| * ω) := fun v ↦
      (norm_smul_le _ _).trans (by
        rw [mul_comm]
        exact mul_le_mul hy (hX v) (norm_nonneg _) ((norm_nonneg y).trans hy))
    refine .cons (fun u hu T ↦ (norm_smul_le _ _).trans ?_) (ih (h t))
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ((h (t * u)).trans_eq ?_) (norm_nonneg T)
    rw [abs_mul, abs_of_nonneg hu.1]

variable [NormedSpace ℝ E] [IsScalarTower ℝ 𝔸 E]

/-- The map `T ↦ T y`. -/
noncomputable def applyVector (y : E) : 𝔸 →L[ℝ] E :=
  ((LinearMap.toSpanSingleton 𝔸 E y).restrictScalars ℝ).mkContinuous ‖y‖ fun T ↦
    (norm_smul_le T y).trans_eq (mul_comm _ _)

@[simp] theorem applyVector_apply (y : E) (T : 𝔸) : applyVector y T = T • y := rfl

/-- A differentiable curve in the algebra moves a vector differentiably. -/
theorem hasDerivAt_smul_vector {f : ℝ → 𝔸} {f' : 𝔸} {u : ℝ} (h : HasDerivAt f f' u) (y : E) :
    HasDerivAt (fun u ↦ f u • y) (f' • y) u :=
  (applyVector (𝔸 := 𝔸) y).hasFDerivAt.comp_hasDerivAt u h

end Path

/-! ### The expansion under a linear map -/

section Splitting

/-- **The two parts of a product of exponentials.** `P Q = e^{tX_s} ⋯ e^{tX_1}`, cut inside or at
the end of one of the exponentials: `P = e^{tX_s} ⋯ e^{tX_{j+1}} e^{tuX_j}` and
`Q = e^{t(1-u)X_j} e^{tX_{j-1}} ⋯ e^{tX_1}` for some `j` and `0 ≤ u ≤ 1`. -/
inductive IsSplitting (t : ℝ) : List 𝔸 → 𝔸 → 𝔸 → Prop
  | nil : IsSplitting t [] 1 1
  | here {X : 𝔸} {r : List 𝔸} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
      IsSplitting t (X :: r) (expProd r t * exp ((t * u) • X)) (exp ((t * (1 - u)) • X))
  | later {X : 𝔸} {r : List 𝔸} {P Q : 𝔸} (h : IsSplitting t r P Q) :
      IsSplitting t (X :: r) P (Q * exp (t • X))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace 𝔸]

/-- The remainder of order `p` of one conjugation, multiplied by a later exponential, under a linear
map `Λ`: `‖Λ((e^{sX} B e^{-sX} - ∑_{i<p} s^i/i! ad_X^i B) e^{tX})‖ ≤ (|t| u)^p/p! ν(ad_X^p B) M` for
`s = t u`, `0 ≤ u ≤ 1`. -/
private theorem norm_map_conj_remainder_le (Λ : 𝔸 →L[ℝ] F) {X : 𝔸} (t : ℝ) {ν : Seminorm ℝ 𝔸}
    {M : ℝ} (hΛ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ T : 𝔸,
      ‖Λ (exp ((t * u) • X) * T * exp ((t * (1 - u)) • X))‖ ≤ M * ν T) :
    ∀ (p : ℕ) (B : 𝔸), ∀ u ∈ Icc (0 : ℝ) 1,
      ‖Λ ((exp ((t * u) • X) * B * exp ((-(t * u)) • X) -
          ∑ i ∈ range p, ((t * u) ^ i / i !) • (⁅X, ·⁆)^[i] B) * exp (t • X))‖ ≤
        |t| ^ p * ν ((⁅X, ·⁆)^[p] B) * M * (u ^ p / p !)
  | 0, B, u, hu => by
    have e : exp ((-(t * u)) • X) * exp (t • X) = exp ((t * (1 - u)) • X) := by
      let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
      rw [← exp_add_of_commute (((Commute.refl X).smul_left _).smul_right _), ← add_smul]
      congr 2
      ring
    simp only [range_zero, sum_empty, sub_zero, pow_zero, Function.iterate_zero, id_eq, one_mul,
      Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    rw [mul_assoc, e, mul_comm (ν B)]
    exact hΛ u hu B
  | p + 1, B, u, hu => by
    set K := |t| ^ (p + 1) * ν ((⁅X, ·⁆)^[p + 1] B) * M with hK
    let f : ℝ → 𝔸 := fun u ↦ (exp ((t * u) • X) * B * exp ((-(t * u)) • X) -
          ∑ i ∈ range (p + 1), ((t * u) ^ i / i !) • (⁅X, ·⁆)^[i] B) * exp (t • X)
    let f' : ℝ → 𝔸 := fun u ↦ t • ((exp ((t * u) • X) * ⁅X, B⁆ * exp ((-(t * u)) • X) -
          ∑ i ∈ range p, ((t * u) ^ i / i !) • (⁅X, ·⁆)^[i] ⁅X, B⁆) * exp (t • X))
    have hd : ∀ u : ℝ, HasDerivAt f (f' u) u := by
      intro u
      have hu : HasDerivAt (fun u : ℝ ↦ t * u) t u := by
        simpa using (hasDerivAt_id u).const_mul t
      have h1 : HasDerivAt (fun u : ℝ ↦ exp ((t * u) • X)) (t • (exp ((t * u) • X) * X)) u :=
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) X (t * u)).scomp u hu
      have h2 : HasDerivAt (fun u : ℝ ↦ exp ((-(t * u)) • X))
          ((-t) • (X * exp ((-(t * u)) • X))) u :=
        HasDerivAt.scomp (h := fun u : ℝ ↦ -(t * u)) u
          (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (-(t * u))) hu.fun_neg
      have h3 : HasDerivAt (fun u : ℝ ↦ ∑ i ∈ range (p + 1), ((t * u) ^ i / i !) •
          (⁅X, ·⁆)^[i] B) (∑ i ∈ range p, (t * ((t * u) ^ i / i !)) • (⁅X, ·⁆)^[i] ⁅X, B⁆) u := by
        have h4 : ∀ i ∈ range (p + 1), HasDerivAt (fun u : ℝ ↦ ((t * u) ^ i / i !) •
            (⁅X, ·⁆)^[i] B) ((i * (t * u) ^ (i - 1) * t / i !) • (⁅X, ·⁆)^[i] B) u :=
          fun i _ ↦ ((hu.fun_pow i).div_const _).smul_const _
        refine (HasDerivAt.fun_sum h4).congr_deriv ?_
        rw [sum_range_succ']
        simp only [Nat.cast_zero, zero_mul, zero_div, zero_smul, add_zero, Nat.add_sub_cancel,
          Function.iterate_succ_apply]
        refine sum_congr rfl fun i _ ↦ ?_
        congr 1
        rw [Nat.factorial_succ]
        push_cast
        field_simp
      refine (((h1.mul_const B).fun_mul h2).fun_sub h3).mul_const _ |>.congr_deriv ?_
      have h5 : ∑ i ∈ range p, (t * ((t * u) ^ i / i !)) • (⁅X, ·⁆)^[i] ⁅X, B⁆ =
          t • ∑ i ∈ range p, ((t * u) ^ i / i !) • (⁅X, ·⁆)^[i] ⁅X, B⁆ := by
        simp only [smul_sum, smul_smul]
      simp only [f']
      rw [h5]
      generalize ∑ i ∈ range p, ((t * u) ^ i / i !) • (⁅X, ·⁆)^[i] ⁅X, B⁆ = Z
      simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, neg_smul, sub_mul, mul_sub,
        add_mul, smul_sub, neg_mul, mul_neg, mul_assoc]
      abel
    have hdy := fun u ↦ Λ.hasFDerivAt.comp_hasDerivAt u (hd u)
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := fun u ↦ Λ (f u)) (f' := fun u ↦ Λ (f' u))
      (B := fun u ↦ K * (u ^ (p + 1) / (p + 1)!)) (B' := fun u ↦ K * (u ^ p / p !))
      (fun u _ ↦ (hdy u).continuousAt.continuousWithinAt) (fun u _ ↦ (hdy u).hasDerivWithinAt)
      (by simp [f, sum_range_succ']) (fun u ↦ by
        refine (((hasDerivAt_pow (p + 1) u).div_const _).const_mul K).congr_deriv ?_
        rw [Nat.factorial_succ]
        push_cast
        field_simp) (fun u hu ↦ by
        rw [map_smul, norm_smul, Real.norm_eq_abs]
        refine (mul_le_mul_of_nonneg_left (norm_map_conj_remainder_le Λ t hΛ p ⁅X, B⁆ u
          ⟨hu.1, hu.2.le⟩) (abs_nonneg t)).trans_eq ?_
        rw [hK, Function.iterate_succ_apply, pow_succ]
        ring) hu

/-- **The commutator expansion under a linear map.** For `P(t) = e^{tA_s} ⋯ e^{tA_1}`, the
coefficients `C_n` of the expansion of `P(t) B P(t)⁻¹`, and a continuous linear map `Λ` with
`‖Λ(P T Q)‖ ≤ M ν(T)` for all splittings `P Q` of the product and all `T`,
`‖Λ(P(t) B - (∑_{n<p} t^n C_n) P(t))‖ ≤ |t|^p/p! α_comm(A_s, …, A_1, B) M`. -/
theorem norm_map_expProd_mul_sub_le (Λ : 𝔸 →L[ℝ] F) {ν : Seminorm ℝ 𝔸} {t : ℝ} {M : ℝ}
    {r : List 𝔸} (hΛ : ∀ P Q, IsSplitting t r P Q → ∀ T, ‖Λ (P * T * Q)‖ ≤ M * ν T) (p : ℕ)
    (B : 𝔸) :
    ‖Λ (expProd r t * B - (∑ n ∈ range p, t ^ n • conjCoeff r n B) * expProd r t)‖ ≤
      |t| ^ p / p ! * alphaComm ν r p B * M := by
  induction r generalizing p B Λ with
  | nil =>
    rcases p with - | p
    · simpa [mul_comm] using hΛ 1 1 .nil B
    · simp [conjCoeff, alphaComm]
  | cons X r ih =>
    set P := expProd r t with hP
    set e := exp (t • X) with he
    -- the remainder of the first conjugation
    have hR := norm_map_conj_remainder_le (Λ ∘L ContinuousLinearMap.mul ℝ 𝔸 P) (X := X) t
      (ν := ν) (M := M) (fun u hu T ↦ by
        have := hΛ _ _ (.here hu) T
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply', mul_assoc]
          using this) p B 1 (right_mem_Icc.mpr zero_le_one)
    simp only [mul_one, one_pow, sub_mul, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.mul_apply'] at hR
    rw [mul_assoc, exp_neg_smul_mul_exp_smul, mul_one] at hR
    have key : expProd (X :: r) t * B -
        (∑ n ∈ range p, t ^ n • conjCoeff (X :: r) n B) * expProd (X :: r) t =
        P * (e * B - (∑ i ∈ range p, (t ^ i / i !) • (⁅X, ·⁆)^[i] B) * e) +
          ∑ i ∈ range p, (t ^ i / i !) • ((P * (⁅X, ·⁆)^[i] B -
            (∑ n ∈ range (p - i), t ^ n • conjCoeff r n ((⁅X, ·⁆)^[i] B)) * P) * e) := by
      have h1 : ∑ n ∈ range p, t ^ n • conjCoeff (X :: r) n B =
          ∑ i ∈ range p, (t ^ i / i !) •
            ∑ n ∈ range (p - i), t ^ n • conjCoeff r n ((⁅X, ·⁆)^[i] B) := by
        simp only [smul_sum, smul_smul]
        rw [← sum_range_diag_flip p fun i n ↦
          (t ^ i / i ! * t ^ n) • conjCoeff r n ((⁅X, ·⁆)^[i] B)]
        refine sum_congr rfl fun n _ ↦ ?_
        rw [conjCoeff, smul_sum]
        refine sum_congr rfl fun i hi ↦ ?_
        rw [smul_smul]
        congr 1
        rw [← pow_mul_pow_sub t (Nat.lt_succ_iff.mp (mem_range.mp hi))]
        ring
      rw [h1, expProd_cons]
      simp only [sub_mul, smul_sub, sum_sub_distrib, mul_sub, sum_mul, mul_sum, smul_mul_assoc,
        mul_smul_comm, mul_assoc, ← hP, ← he]
      abel
    rw [key, alphaComm, map_add, map_sum, sum_range_succ]
    have hB : ∀ i ∈ range p, ‖Λ ((t ^ i / i !) • ((P * (⁅X, ·⁆)^[i] B -
          (∑ n ∈ range (p - i), t ^ n • conjCoeff r n ((⁅X, ·⁆)^[i] B)) * P) * e))‖ ≤
        |t| ^ p / p ! * (p.choose i * alphaComm ν r (p - i) ((⁅X, ·⁆)^[i] B)) * M := by
      intro i hi
      have hip := (mem_range.mp hi).le
      rw [map_smul, norm_smul, norm_div, norm_pow, Real.norm_eq_abs, Real.norm_natCast]
      have h2 := ih (Λ ∘L (ContinuousLinearMap.mul ℝ 𝔸).flip e) (fun P Q hPQ T ↦ by
        have := hΛ _ _ (.later hPQ) T
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.mul_apply', mul_assoc] using this) (p - i) ((⁅X, ·⁆)^[i] B)
      refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_
      rw [Nat.cast_choose ℝ hip, ← pow_mul_pow_sub |t| hip]
      field_simp
    refine (norm_add_le _ _).trans ((add_le_add hR ((norm_sum_le _ _).trans
      (sum_le_sum hB))).trans_eq ?_)
    rw [Nat.sub_self, alphaComm_zero, Nat.choose_self, Nat.cast_one, one_mul,
      mul_add (|t| ^ p / (p ! : ℝ)), add_mul, mul_sum, sum_mul, add_comm]
    ring

omit [CompleteSpace 𝔸] in
/-- The bounds of a splitting in terms of the bounds along the path of a vector. -/
theorem PathBound.norm_splitting_le {E : Type*} [NormedAddCommGroup E] [Module 𝔸 E]
    [IsBoundedSMul 𝔸 E] {ν : Seminorm ℝ 𝔸} (h1 : ‖(1 : 𝔸)‖ ≤ 1) {r : List 𝔸} {ws : List ℝ}
    (hr : List.Forall₂ ExpGrowth r ws) {t : ℝ} {y : E} {M : ℝ} (hy : PathBound ν t r ws y M)
    {P Q : 𝔸} (hPQ : IsSplitting t r P Q) (T : 𝔸) :
    ‖(P * T * Q) • y‖ ≤ M * Real.exp (|t| * ws.sum) * ν T := by
  induction hr generalizing y M P Q with
  | nil =>
    obtain ⟨h⟩ := hy
    cases hPQ
    simpa using h T
  | @cons X ω r ws hX hr ih =>
    obtain - | ⟨h, hyr⟩ := hy
    rw [List.sum_cons]
    rcases hPQ with - | @⟨_, _, u, hu⟩ | @⟨_, _, _, Q, hPQ⟩
    · have h2 := h (1 - u) ⟨sub_nonneg.mpr hu.2, sub_le_self _ hu.1⟩ T
      have h3 := hX (t * u)
      rw [abs_mul, abs_of_nonneg hu.1] at h3
      rw [mul_smul, mul_smul, mul_smul]
      refine (norm_smul_le _ _).trans ((mul_le_mul (norm_expProd_le h1 hr t)
        ((norm_smul_le _ _).trans (mul_le_mul h3 h2 (norm_nonneg _) (Real.exp_pos _).le))
          (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_)
      rw [show |t| * (ω + ws.sum) = |t| * ws.sum + (|t| * u * ω + |t| * (1 - u) * ω) by ring,
        Real.exp_add, Real.exp_add]
      ring
    · rw [← mul_assoc, mul_smul]
      refine (ih hyr hPQ).trans_eq ?_
      rw [mul_add, Real.exp_add]
      ring

end Splitting

variable [CompleteSpace 𝔸]

/-- **The commutator expansion, one-sided form.** For `P(t) = e^{tA_s} ⋯ e^{tA_1}` and the
coefficients `C_n` of the expansion of `P(t) B P(t)⁻¹`,
`‖P(t) B - (∑_{n<p} t^n C_n) P(t)‖ ≤ α_comm(A_s, …, A_1, B) |t|^p/p! e^{|t| ∑ ω}`. -/
theorem norm_expProd_mul_sub_le {r : List 𝔸} {ws : List ℝ} (hr : List.Forall₂ ExpGrowth r ws)
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) (t : ℝ) (p : ℕ) (B : 𝔸) :
    ‖expProd r t * B - (∑ n ∈ range p, t ^ n • conjCoeff r n B) * expProd r t‖ ≤
      |t| ^ p / p ! * alphaComm (normSeminorm ℝ 𝔸) r p B * Real.exp (|t| * ws.sum) := by
  simpa using norm_map_expProd_mul_sub_le (.id ℝ 𝔸) (M := Real.exp (|t| * ws.sum))
    (fun P Q hPQ T ↦ by
      simpa using (PathBound.of_norm_le hr t h1).norm_splitting_le h1 hr hPQ T) p B

/-- **Commutator expansion of a conjugation of exponentials** (arXiv:1912.08854,
`thm:comm_exp_conj`, `theory.tex`, line 221). For `P(t) = e^{tA_s} ⋯ e^{tA_1}`,
`P(t) B P(t)⁻¹ = C_0 + C_1 t + ⋯ + C_{p-1} t^{p-1} + 𝒞(t)` with coefficients independent of `t` and
`‖𝒞(t)‖ ≤ α_comm(A_s, …, A_1, B) |t|^p/p! e^{2|t| ∑_k ω_k}`, where `‖e^{uA_k}‖ ≤ e^{|u| ω_k}`. In
general `ω_k = ‖A_k‖` (`ProductFormula.expGrowth_norm`), and `ω_k = 0` for skew-adjoint elements of
a C*-algebra: the two cases of the source. -/
theorem norm_conj_sub_sum_le {r : List 𝔸} {ws : List ℝ} (hr : List.Forall₂ ExpGrowth r ws)
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) (t : ℝ) (p : ℕ) (B : 𝔸) :
    ‖expProd r t * B * expProd r.reverse (-t) - ∑ n ∈ range p, t ^ n • conjCoeff r n B‖ ≤
      alphaComm (normSeminorm ℝ 𝔸) r p B * (|t| ^ p / p !) * Real.exp (2 * |t| * ws.sum) := by
  have hrev := norm_expProd_le h1 (List.forall₂_reverse_iff.mpr hr) (-t)
  rw [abs_neg, List.sum_reverse] at hrev
  have e : expProd r t * B * expProd r.reverse (-t) - ∑ n ∈ range p, t ^ n • conjCoeff r n B =
      (expProd r t * B - (∑ n ∈ range p, t ^ n • conjCoeff r n B) * expProd r t) *
        expProd r.reverse (-t) := by
    rw [sub_mul, mul_assoc _ (expProd r t), expProd_mul_reverse_neg, mul_one]
  rw [e]
  refine (norm_mul_le _ _).trans ((mul_le_mul (norm_expProd_mul_sub_le hr h1 t p B) hrev
    (norm_nonneg _) (mul_nonneg (mul_nonneg (by positivity) (alphaComm_nonneg _ _ _ _))
      (Real.exp_pos _).le)).trans_eq ?_)
  rw [mul_assoc, ← Real.exp_add]
  ring_nf

end Expansion

/-! ### The error operator and the order conditions -/

section Error

variable [NormedAlgebra ℝ 𝔸]

/-- `∑_j α_comm(X_s, …, X_{j+1}, X_j)` for the list `[X_1, …, X_s]` of the exponents of a product of
exponentials: the constant of the error of order `p`. -/
noncomputable def betaComm (ν : Seminorm ℝ 𝔸) : List 𝔸 → ℕ → ℝ
  | [], _ => 0
  | X :: r, p => betaComm ν r p + alphaComm ν r p X

theorem betaComm_nonneg (ν : Seminorm ℝ 𝔸) (r : List 𝔸) (p : ℕ) : 0 ≤ betaComm ν r p := by
  induction r with
  | nil => exact le_rfl
  | cons X r ih => exact add_nonneg ih (alphaComm_nonneg ν r p X)

/-- The coefficient of `t^n` in the expansion of `𝒮'(t) 𝒮(t)⁻¹` for the product of exponentials
`𝒮` of the list. -/
noncomputable def genCoeff : List 𝔸 → ℕ → 𝔸
  | [], _ => 0
  | X :: r, n => genCoeff r n + conjCoeff r n X

theorem genCoeff_zero (r : List 𝔸) : genCoeff r 0 = r.sum := by
  induction r with
  | nil => rfl
  | cons X r ih => rw [genCoeff, ih, conjCoeff_zero, List.sum_cons, add_comm]

variable [CompleteSpace 𝔸]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The logarithmic derivative of a product of exponentials up to order `p`, under a linear map. -/
theorem norm_map_expProdDeriv_sub_le (Λ : 𝔸 →L[ℝ] F) {ν : Seminorm ℝ 𝔸} {t : ℝ} {M : ℝ}
    {r : List 𝔸} (hΛ : ∀ P Q, IsSplitting t r P Q → ∀ T, ‖Λ (P * T * Q)‖ ≤ M * ν T) (p : ℕ) :
    ‖Λ (expProdDeriv r t - (∑ n ∈ range p, t ^ n • genCoeff r n) * expProd r t)‖ ≤
      |t| ^ p / p ! * betaComm ν r p * M := by
  induction r generalizing Λ with
  | nil => simp [expProdDeriv, genCoeff, betaComm]
  | cons X r ih =>
    have key : expProdDeriv (X :: r) t -
        (∑ n ∈ range p, t ^ n • genCoeff (X :: r) n) * expProd (X :: r) t =
        (expProdDeriv r t - (∑ n ∈ range p, t ^ n • genCoeff r n) * expProd r t) * exp (t • X) +
          (expProd r t * X - (∑ n ∈ range p, t ^ n • conjCoeff r n X) * expProd r t) *
            exp (t • X) := by
      simp only [expProdDeriv, genCoeff, expProd_cons, smul_add, sum_add_distrib]
      noncomm_ring
    have h1 : ∀ P Q, IsSplitting t r P Q → ∀ T,
        ‖(Λ ∘L (ContinuousLinearMap.mul ℝ 𝔸).flip (exp (t • X))) (P * T * Q)‖ ≤ M * ν T :=
      fun P Q hPQ T ↦ by
        have := hΛ _ _ (.later hPQ) T
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
          ContinuousLinearMap.mul_apply', mul_assoc] using this
    rw [key, betaComm, map_add]
    refine (norm_add_le _ _).trans ((add_le_add (ih _ h1)
      (norm_map_expProd_mul_sub_le _ h1 p X)).trans_eq ?_)
    ring

/-- The logarithmic derivative of a product of exponentials up to order `p`. -/
theorem norm_expProdDeriv_sub_le {r : List 𝔸} {ws : List ℝ} (hr : List.Forall₂ ExpGrowth r ws)
    (h1 : ‖(1 : 𝔸)‖ ≤ 1) (t : ℝ) (p : ℕ) :
    ‖expProdDeriv r t - (∑ n ∈ range p, t ^ n • genCoeff r n) * expProd r t‖ ≤
      |t| ^ p / p ! * betaComm (normSeminorm ℝ 𝔸) r p * Real.exp (|t| * ws.sum) := by
  simpa using norm_map_expProdDeriv_sub_le (.id ℝ 𝔸) (M := Real.exp (|t| * ws.sum))
    (fun P Q hPQ T ↦ by
      simpa using (PathBound.of_norm_le hr t h1).norm_splitting_le h1 hr hPQ T) p

/-- **The order conditions as equations.** A product of exponentials has order `p ≥ 1` for `H`
exactly when the coefficients `G_n` of `t^n`, `n < p`, in the expansion of `𝒮'(t) 𝒮(t)⁻¹` are
`G_0 = H` and `G_n = 0` for `0 < n < p`; these are linear combinations of nested commutators of
the exponents (arXiv:1912.08854, `theory.tex`, lines 254–266). -/
theorem isOrder_iff_genCoeff (h1 : ‖(1 : 𝔸)‖ ≤ 1) (r : List 𝔸) (H : 𝔸) {p : ℕ} (hp : 1 ≤ p) :
    IsOrder (expProd r) H p ↔ ∀ n < p, genCoeff r n = if n = 0 then H else 0 := by
  have hr : List.Forall₂ ExpGrowth r (r.map (‖·‖)) :=
    List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun X _ ↦ expGrowth_norm h1 X)
  set L := (r.map (‖·‖)).sum
  -- `𝒮' - (∑_{n<p} t^n G_n) 𝒮 = O(t^p)`
  have hD : (fun t ↦ expProdDeriv r t - (∑ n ∈ range p, t ^ n • genCoeff r n) * expProd r t)
      =O[𝓝 0] fun t : ℝ ↦ t ^ p := by
    refine IsBigO.of_bound (betaComm (normSeminorm ℝ 𝔸) r p / p ! * Real.exp |L|) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
    refine (norm_expProdDeriv_sub_le hr h1 t p).trans ?_
    have h2 : Real.exp (|t| * L) ≤ Real.exp |L| := Real.exp_le_exp.mpr <|
      (mul_le_mul_of_nonneg_left (le_abs_self L) (abs_nonneg t)).trans
        (mul_le_of_le_one_left (abs_nonneg L) ht.le)
    rw [norm_pow, Real.norm_eq_abs]
    calc _ ≤ |t| ^ p / p ! * betaComm (normSeminorm ℝ 𝔸) r p * Real.exp |L| :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (by positivity) (betaComm_nonneg _ _ _))
      _ = _ := by ring
  have hrev : ∀ t, expProd r.reverse (-t) * expProd r t = 1 := fun t ↦ by
    simpa using expProd_mul_reverse_neg r.reverse (-t)
  have hcrev : ContinuousAt (fun t ↦ expProd r.reverse (-t)) 0 :=
    ContinuousAt.comp (g := expProd r.reverse) (analyticAt_expProd _ _).continuousAt
      continuous_neg.continuousAt
  have h16 := (isOrder_tfae (p := p) (analyticAt_expProd r 0).contDiffAt (expProd_zero r) hcrev
    (expProd_mul_reverse_neg r) hrev H).out 1 6
  rw [h16]
  simp only [(hasDerivAt_expProd r _).deriv]
  -- the polynomial `(∑_{n<p} t^n G_n) - H`
  have hpoly : ∀ t : ℝ, ∑ n ∈ range p, t ^ n • (genCoeff r n - if n = 0 then H else 0) =
      (∑ n ∈ range p, t ^ n • genCoeff r n) - H := fun t ↦ by
    simp only [smul_sub, sum_sub_distrib, smul_ite, smul_zero]
    rw [sum_ite_eq' (range p) 0, ite_eq_left (mem_range.mpr hp), pow_zero, one_smul]
  constructor
  · intro h n hn
    have h2 := h.sub hD
    have h3 : (fun t ↦ ((∑ n ∈ range p, t ^ n • genCoeff r n) - H) * expProd r t) =O[𝓝 0]
        fun t : ℝ ↦ t ^ p := h2.congr_left fun t ↦ by noncomm_ring
    rw [isBigO_mul_right_iff (analyticAt_expProd r 0).continuousAt hcrev
      (expProd_mul_reverse_neg r)] at h3
    exact sub_eq_zero.mp (eq_zero_of_sum_pow_smul_isBigO
      (h3.congr_left fun t ↦ (hpoly t).symm) n hn)
  · intro h
    refine hD.congr_left fun t ↦ ?_
    have h2 := hpoly t
    rw [sum_eq_zero fun n hn ↦ by rw [h n (mem_range.mp hn), sub_self, smul_zero]] at h2
    rw [← sub_eq_zero.mp h2.symm]

/-- **Trotter error under a linear map, in terms of `α_comm`.** Let the product of exponentials
`𝒮(t) = ∏_j e^{tX_j}` have order `p ≥ 1` for `H`, and let `Λ` be a continuous linear map on the
algebra with `‖Λ(e^{t(1-u)H} P T Q)‖ ≤ M ν(T)` for all `T`, `0 ≤ u ≤ 1` and all splittings `P Q` of
`𝒮(t u)`. Then `‖Λ(𝒮(t) - e^{tH})‖ ≤ |t|^{p+1}/(p+1)! ∑_j α_comm(X_s, …, X_{j+1}, X_j) M`, with
`α_comm` formed with `ν`. The seminorm bounds an element of the algebra in the middle of a path from
the exact evolution to the product formula: for `Λ(X) = X y` this is the error on a vector, for
`Λ(X) = ⟨y, X(B) y⟩` and an algebra that acts by commutators that of an expectation value. -/
theorem norm_map_expProd_sub_exp_le (Λ : 𝔸 →L[ℝ] F) {ν : Seminorm ℝ 𝔸} (h1 : ‖(1 : 𝔸)‖ ≤ 1)
    {r : List 𝔸} {H : 𝔸} {p : ℕ} (hp : 1 ≤ p) (hS : IsOrder (expProd r) H p) {t : ℝ} {M : ℝ}
    (hΛ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ P Q, IsSplitting (t * u) r P Q → ∀ T,
      ‖Λ (exp ((t * (1 - u)) • H) * (P * T * Q))‖ ≤ M * ν T) :
    ‖Λ (expProd r t - exp (t • H))‖ ≤ |t| ^ (p + 1) / (p + 1)! * betaComm ν r p * M := by
  have hG := (isOrder_iff_genCoeff h1 r H hp).mp hS
  have hdefect : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖Λ (exp ((t * (1 - u)) • H) * (expProdDeriv r (t * u) - H * expProd r (t * u)))‖ ≤
        |t * u| ^ p / p ! * betaComm ν r p * M := fun u hu ↦ by
    have h := norm_map_expProdDeriv_sub_le
      (Λ ∘L ContinuousLinearMap.mul ℝ 𝔸 (exp ((t * (1 - u)) • H))) (hΛ u hu) p
    rwa [sum_congr rfl fun n hn ↦ by rw [hG n (mem_range.mp hn), smul_ite, smul_zero],
      sum_ite_eq' (range p) 0, ite_eq_left (mem_range.mpr hp), pow_zero, one_smul] at h
  set K := |t| ^ (p + 1) * betaComm ν r p * M with hK
  have hd : ∀ u : ℝ, HasDerivAt (fun u : ℝ ↦ exp ((t * (1 - u)) • H) * expProd r (t * u))
      (t • (exp ((t * (1 - u)) • H) *
        (expProdDeriv r (t * u) - H * expProd r (t * u)))) u := fun u ↦ by
    have h2 : HasDerivAt (fun u : ℝ ↦ t * (1 - u)) (-t) u := by
      simpa using ((hasDerivAt_id u).const_sub 1).const_mul t
    have h3 : HasDerivAt (fun u : ℝ ↦ t * u) t u := by
      simpa using (hasDerivAt_id u).const_mul t
    have h4 : HasDerivAt (fun u : ℝ ↦ exp ((t * (1 - u)) • H))
        ((-t) • (exp ((t * (1 - u)) • H) * H)) u :=
      HasDerivAt.scomp (h := fun u : ℝ ↦ t * (1 - u)) u
        (hasDerivAt_exp_smul_const (𝕂 := ℝ) H _) h2
    have h5 : HasDerivAt (fun u : ℝ ↦ expProd r (t * u)) (t • expProdDeriv r (t * u)) u :=
      HasDerivAt.scomp (h := fun u : ℝ ↦ t * u) u (hasDerivAt_expProd r _) h3
    refine (h4.fun_mul h5).congr_deriv ?_
    simp only [smul_mul_assoc, mul_smul_comm, neg_smul, mul_sub, smul_sub, neg_mul, mul_assoc]
    abel
  have hdy := fun u ↦ Λ.hasFDerivAt.comp_hasDerivAt u ((hd u).sub_const (exp (t • H)))
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun u : ℝ ↦ Λ (exp ((t * (1 - u)) • H) * expProd r (t * u) - exp (t • H)))
    (B := fun u ↦ K * (u ^ (p + 1) / (p + 1)!)) (B' := fun u ↦ K * (u ^ p / p !))
    (fun u _ ↦ (hdy u).continuousAt.continuousWithinAt)
    (fun u _ ↦ (hdy u).hasDerivWithinAt) (by simp [expProd_zero]) (fun u ↦ by
      refine (((hasDerivAt_pow (p + 1) u).div_const _).const_mul K).congr_deriv ?_
      rw [Nat.factorial_succ]
      push_cast
      field_simp) (fun u hu ↦ by
      have h7 := hdefect u ⟨hu.1, hu.2.le⟩
      rw [abs_mul, abs_of_nonneg hu.1] at h7
      rw [map_smul, norm_smul, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left h7 (abs_nonneg t)).trans_eq ?_
      rw [hK, mul_pow]
      ring) (right_mem_Icc.mpr zero_le_one)
  simp only [sub_self, mul_zero, zero_smul, exp_zero, one_mul, mul_one, one_pow] at h
  refine h.trans_eq ?_
  rw [hK]
  ring

/-- **Trotter error on a vector, in terms of `α_comm`.** If the product of exponentials
`𝒮(t) = ∏_j e^{tX_j}` has order `p ≥ 1` for `H`, `‖e^{uX_j}‖ ≤ e^{|u| ω_j}`, and the seminorm `ν`
bounds the elements of the algebra along the path of the vector `y` for the times between `0` and
`t`, then
`‖(𝒮(t) - e^{tH}) y‖ ≤ |t|^{p+1}/(p+1)! ∑_j α_comm(X_s, …, X_{j+1}, X_j) M e^{|t| ∑_j ω_j}`,
with `α_comm` formed with `ν`. -/
theorem norm_expProd_sub_exp_smul_le {E : Type*} [NormedAddCommGroup E] [Module 𝔸 E]
    [IsBoundedSMul 𝔸 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝔸 E]
    {ν : Seminorm ℝ 𝔸} (h1 : ‖(1 : 𝔸)‖ ≤ 1)
    {r : List 𝔸} {ws : List ℝ} (hr : List.Forall₂ ExpGrowth r ws) {H : 𝔸} {p : ℕ} (hp : 1 ≤ p)
    (hS : IsOrder (expProd r) H p) {t : ℝ} {y : E} {M : ℝ}
    (hy : ∀ u ∈ Icc (0 : ℝ) 1, PathBound ν (t * u) r ws y M) :
    ‖(expProd r t - exp (t • H)) • y‖ ≤
      |t| ^ (p + 1) / (p + 1)! * betaComm ν r p * (M * Real.exp (|t| * ws.sum)) := by
  have hH : ExpGrowth H ws.sum := (isOrder_one_iff r H).mp (hS.mono hp) ▸ expGrowth_sum h1 hr
  refine norm_map_expProd_sub_exp_le (applyVector y) h1 hp hS fun u hu P Q hPQ T ↦ ?_
  have h2 := (hy u hu).norm_splitting_le h1 hr hPQ T
  have h3 := hH (t * (1 - u))
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hu.2)] at h3
  rw [abs_mul, abs_of_nonneg hu.1] at h2
  rw [applyVector_apply, mul_smul]
  refine (norm_smul_le _ _).trans ((mul_le_mul h3 h2 (norm_nonneg _)
    (Real.exp_pos _).le).trans_eq ?_)
  rw [show |t| * ws.sum = |t| * (1 - u) * ws.sum + |t| * u * ws.sum by ring, Real.exp_add]
  ring

/-- **Trotter error in terms of `α_comm`.** If the product of exponentials `𝒮(t) = ∏_j e^{tX_j}`
has order `p ≥ 1` for `H` and `‖e^{uX_j}‖ ≤ e^{|u| ω_j}`, then
`‖𝒮(t) - e^{tH}‖ ≤ |t|^{p+1}/(p+1)! ∑_j α_comm(X_s, …, X_{j+1}, X_j) e^{|t| ∑_j ω_j}`. This is
the bound before the estimates of `rep.tex` that lead to `α̃_comm`, and the sharper one for a
given formula. -/
theorem norm_expProd_sub_exp_le {r : List 𝔸} {ws : List ℝ} (hr : List.Forall₂ ExpGrowth r ws)
    {H : 𝔸} {p : ℕ} (hp : 1 ≤ p) (hS : IsOrder (expProd r) H p) (t : ℝ) :
    ‖expProd r t - exp (t • H)‖ ≤
      |t| ^ (p + 1) / (p + 1)! * betaComm (normSeminorm ℝ 𝔸) r p * Real.exp (|t| * ws.sum) := by
  have hsum : r.sum = H := (isOrder_one_iff r H).mp (hS.mono hp)
  rcases hr with - | ⟨hX, hr⟩
  · rw [← hsum]
    simp [betaComm]
  have h1 := hX.norm_one_le
  simpa using norm_expProd_sub_exp_smul_le h1 (.cons hX hr) hp hS (y := (1 : 𝔸))
    fun u _ ↦ PathBound.of_norm_le (.cons hX hr) (t * u) h1

end Error

/-! ### Sums of nested commutators -/

section Words

variable {κ : Type*} [Fintype κ] [NormedAlgebra ℝ 𝔸] (ν : Seminorm ℝ 𝔸) (A : κ → 𝔸)

/-- `∑_{k_1, …, k_n} c_{k_1} ⋯ c_{k_n} ν([A_{k_n}, … [A_{k_1}, X]])` for a seminorm `ν`,
by recursion on `n`. -/
noncomputable def nestedNorm (c : κ → ℝ) : ℕ → 𝔸 → ℝ
  | 0, X => ν X
  | n + 1, X => ∑ k, c k * nestedNorm c n ⁅A k, X⁆

omit [NormedAlgebra ℝ 𝔸] in
/-- **`α̃_comm`**: the sum `∑_{k_1, …, k_{p+1}} ‖[A_{k_{p+1}}, … [A_{k_2}, A_{k_1}]]‖` over all
words of length `p + 1` (arXiv:1912.08854, `theory.tex`, line 272). -/
noncomputable def commutatorSum (p : ℕ) : ℝ :=
  ∑ k : Fin (p + 1) → κ,
    ‖(List.ofFn (Fin.tail k)).foldl (fun X j ↦ ⁅A j, X⁆) (A (k 0))‖

/-- Nested norms with weight `1` as sums over words. -/
theorem sum_foldl_lie (n : ℕ) (X : 𝔸) :
    ∑ k : Fin n → κ, ν ((List.ofFn k).foldl (fun X j ↦ ⁅A j, X⁆) X) =
      nestedNorm ν A (fun _ ↦ 1) n X := by
  induction n generalizing X with
  | zero => simp [nestedNorm]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) ↦ κ).sum_comp, Fintype.sum_prod_type]
    simp only [nestedNorm, one_mul, ← ih]
    refine sum_congr rfl fun k _ ↦ sum_congr rfl fun w _ ↦ ?_
    simp [Fin.consEquiv, List.ofFn_succ]

omit ν in
/-- `α̃_comm = ∑_k ∑_{k_2, …, k_{p+1}} ‖[A_{k_{p+1}}, … [A_{k_2}, A_k]]‖`. -/
theorem commutatorSum_eq (p : ℕ) :
    commutatorSum A p = ∑ k, nestedNorm (normSeminorm ℝ 𝔸) A (fun _ ↦ 1) p (A k) := by
  rw [commutatorSum, ← (Fin.consEquiv fun _ : Fin (p + 1) ↦ κ).sum_comp, Fintype.sum_prod_type]
  simp only [← sum_foldl_lie, coe_normSeminorm]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun w _ ↦ ?_
  simp [Fin.consEquiv]

omit [NormedAlgebra ℝ 𝔸] in
theorem commutatorSum_nonneg (p : ℕ) : 0 ≤ commutatorSum A p :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

variable {ν A} {c c' : κ → ℝ}

theorem nestedNorm_nonneg (hc : ∀ k, 0 ≤ c k) (n : ℕ) (X : 𝔸) : 0 ≤ nestedNorm ν A c n X := by
  induction n generalizing X with
  | zero => exact apply_nonneg ν X
  | succ n ih => exact sum_nonneg fun k _ ↦ mul_nonneg (hc k) (ih _)

theorem nestedNorm_mono (hc : ∀ k, 0 ≤ c k) (hcc' : ∀ k, c k ≤ c' k) (n : ℕ) (X : 𝔸) :
    nestedNorm ν A c n X ≤ nestedNorm ν A c' n X := by
  induction n generalizing X with
  | zero => exact le_rfl
  | succ n ih =>
    exact sum_le_sum fun k _ ↦
      mul_le_mul (hcc' k) (ih _) (nestedNorm_nonneg hc _ _) ((hc k).trans (hcc' k))

/-- Constant weights factor out. -/
theorem nestedNorm_const (C : ℝ) (n : ℕ) (X : 𝔸) :
    nestedNorm ν A (fun _ ↦ C) n X = C ^ n * nestedNorm ν A (fun _ ↦ 1) n X := by
  induction n generalizing X with
  | zero => simp [nestedNorm]
  | succ n ih =>
    simp only [nestedNorm, ih, one_mul, mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring

theorem nestedNorm_zero (n : ℕ) : nestedNorm ν A c n 0 = 0 := by
  induction n with
  | zero => exact map_zero ν
  | succ n ih => simp [nestedNorm, Ring.lie_def, ih]

theorem nestedNorm_add_le (hc : ∀ k, 0 ≤ c k) (n : ℕ) (X Y : 𝔸) :
    nestedNorm ν A c n (X + Y) ≤ nestedNorm ν A c n X + nestedNorm ν A c n Y := by
  induction n generalizing X Y with
  | zero => exact map_add_le_add ν X Y
  | succ n ih =>
    rw [nestedNorm, nestedNorm, nestedNorm, ← sum_add_distrib]
    refine sum_le_sum fun k _ ↦ ?_
    rw [← mul_add, show ⁅A k, X + Y⁆ = ⁅A k, X⁆ + ⁅A k, Y⁆ by
      simp only [Ring.lie_def]; noncomm_ring]
    exact mul_le_mul_of_nonneg_left (ih _ _) (hc k)

theorem nestedNorm_sum_le (hc : ∀ k, 0 ≤ c k) (n : ℕ) {ι : Type*} (s : Finset ι) (f : ι → 𝔸) :
    nestedNorm ν A c n (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nestedNorm ν A c n (f i) :=
  le_sum_of_subadditive _ (nestedNorm_zero n).le (nestedNorm_add_le hc n) s f

theorem nestedNorm_smul (a : ℝ) (n : ℕ) (X : 𝔸) :
    nestedNorm ν A c n (a • X) = |a| * nestedNorm ν A c n X := by
  induction n generalizing X with
  | zero => exact map_smul_eq_mul ν a X
  | succ n ih =>
    simp only [nestedNorm, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [show ⁅A k, a • X⁆ = a • ⁅A k, X⁆ by
      simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub], ih]
    ring

variable [DecidableEq κ]

private theorem sum_nestedNorm_iterate_le (hc : ∀ k, 0 ≤ c k) (a : ℝ) (j : κ)
    (hc' : ∀ k, c' k = (if j = k then |a| else 0) + c k) (n : ℕ) (B : 𝔸) :
    ∑ i ∈ range (n + 1), nestedNorm ν A c (n - i) ((⁅a • A j, ·⁆)^[i] B) ≤
      nestedNorm ν A c' n B := by
  have hcc' : ∀ k, c k ≤ c' k := fun k ↦ by
    rw [hc' k]; split_ifs <;> simp
  induction n generalizing B with
  | zero => simp [nestedNorm]
  | succ n ih =>
    rw [sum_range_succ']
    simp only [Nat.add_sub_add_right, Function.iterate_succ_apply, Function.iterate_zero, id_eq,
      Nat.sub_zero]
    refine (add_le_add (ih ⁅a • A j, B⁆) (sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
      (nestedNorm_mono hc hcc' n ⁅A k, B⁆) (hc k))).trans_eq ?_
    rw [show ⁅a • A j, B⁆ = a • ⁅A j, B⁆ by
      simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub], nestedNorm_smul]
    simp only [nestedNorm, hc', add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq,
      Finset.mem_univ, ite_true]

/-- `α_comm` of the exponents of a product formula in terms of words of indices. -/
theorem alphaComm_exponents_le (l : List (ℝ × κ)) (n : ℕ) (B : 𝔸) :
    alphaComm ν (exponents A l) n B ≤ n ! * nestedNorm ν A (weight l) n B := by
  induction l generalizing n B with
  | nil =>
    rw [exponents_nil, alphaComm]
    split_ifs with h
    · subst h; simp [nestedNorm]
    · exact mul_nonneg (Nat.cast_nonneg _) (nestedNorm_nonneg (weight_nonneg _) n B)
  | cons x l ih =>
    rw [exponents_cons, alphaComm]
    calc _ ≤ ∑ i ∈ range (n + 1), (n ! : ℝ) *
          nestedNorm ν A (weight l) (n - i) ((⁅x.1 • A x.2, ·⁆)^[i] B) := by
          refine sum_le_sum fun i hi ↦ ?_
          have hin := Nat.lt_succ_iff.mp (mem_range.mp hi)
          have h0 := nestedNorm_nonneg (ν := ν) (A := A) (weight_nonneg l) (n - i)
            ((⁅x.1 • A x.2, ·⁆)^[i] B)
          refine (mul_le_mul_of_nonneg_left (ih (n - i) _) (Nat.cast_nonneg _)).trans ?_
          rw [← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ h0
          rw [← Nat.cast_mul, Nat.cast_le, ← Nat.choose_mul_factorial_mul_factorial hin]
          exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.factorial_pos i))
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_nestedNorm_iterate_le (weight_nonneg l) x.1 x.2
          (weight_cons x l) n B) (Nat.cast_nonneg _)

/-- The constant of the error of order `p` in terms of words of indices. -/
theorem betaComm_exponents_le (l : List (ℝ × κ)) (p : ℕ) :
    betaComm ν (exponents A l) p ≤ p ! * ∑ k, weight l k * nestedNorm ν A (weight l) p (A k) := by
  induction l with
  | nil => simp [betaComm]
  | cons x l ih =>
    have hcc' : ∀ k, weight l k ≤ weight (x :: l) k := fun k ↦ by
      rw [weight_cons]; split_ifs <;> simp
    have h1 := alphaComm_exponents_le (ν := ν) (A := A) l p (x.1 • A x.2)
    rw [nestedNorm_smul] at h1
    rw [exponents_cons, betaComm]
    calc _ ≤ (p ! : ℝ) * (∑ k, weight l k * nestedNorm ν A (weight l) p (A k) +
          |x.1| * nestedNorm ν A (weight l) p (A x.2)) := by linarith
      _ ≤ (p ! : ℝ) * (∑ k, weight l k * nestedNorm ν A (weight (x :: l)) p (A k) +
          |x.1| * nestedNorm ν A (weight (x :: l)) p (A x.2)) := by
        have hm := nestedNorm_mono (ν := ν) (A := A) (weight_nonneg l) hcc' p
        refine mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (hm _) (weight_nonneg l k))
          (mul_le_mul_of_nonneg_left (hm _) (abs_nonneg _))) (Nat.cast_nonneg _)
      _ = _ := by
        congr 1
        conv_rhs => enter [2, k]; rw [weight_cons]
        simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq, Finset.mem_univ,
          ite_true]
        ring

/-- The constant of the error of order `p` in terms of the nested commutators of the elements. -/
theorem betaComm_exponents_le_nestedNorm (l : List (ℝ × κ)) {c : ℝ}
    (hl : ∀ k, weight l k ≤ c) (p : ℕ) :
    betaComm ν (exponents A l) p ≤
      p ! * (c ^ (p + 1) * ∑ k, nestedNorm ν A (fun _ ↦ 1) p (A k)) := by
  refine (betaComm_exponents_le l p).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [mul_sum]
  refine sum_le_sum fun k _ ↦ ?_
  have hc := (weight_nonneg l k).trans (hl k)
  refine (mul_le_mul (hl k) (nestedNorm_mono (weight_nonneg l) hl p (A k))
    (nestedNorm_nonneg (weight_nonneg l) p _) hc).trans_eq ?_
  rw [nestedNorm_const]
  ring

end Words

/-! ### Trotter error with commutator scaling -/

section Final

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]
  {A : κ → 𝔸} {ω : κ → ℝ} (hA : ∀ k, ExpGrowth (A k) (ω k)) {l : List (ℝ × κ)} {c : ℝ}
  (hl : ∀ k, weight l k ≤ c) {H : 𝔸} {p : ℕ} (hp : 1 ≤ p) (hS : IsOrder (productFormula A l) H p)

omit [Fintype κ] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
theorem sum_map_abs_mul_eq [Fintype κ] (l : List (ℝ × κ)) (ω : κ → ℝ) :
    (l.map fun x ↦ |x.1| * ω x.2).sum = ∑ k, weight l k * ω k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [weight_cons, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq,
      Finset.mem_univ, ite_true]

omit hA [Fintype κ] in
/-- **Trotter error under a linear map, with commutator scaling.** Let
`𝒮(t) = ∏_j e^{t a_j A_{k_j}}` be a product formula of order `p ≥ 1` for `H` with
`∑_{j : k_j = k} |a_j| ≤ c`, and let the seminorm `ν` bound the elements of the algebra on the paths
from the exact evolution to the formula, as in `ProductFormula.norm_map_expProd_sub_exp_le`. Then
`‖Λ(𝒮(t) - e^{tH})‖ ≤ c^{p+1}/(p+1) |t|^{p+1} M ∑_{k_1, …, k_{p+1}} ν([A_{k_{p+1}}, … A_{k_1}])`. -/
theorem norm_map_productFormula_sub_exp_le [Fintype κ] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (Λ : 𝔸 →L[ℝ] F) {ν : Seminorm ℝ 𝔸} (h1 : ‖(1 : 𝔸)‖ ≤ 1)
    (hl : ∀ k, weight l k ≤ c) (hp : 1 ≤ p) (hS : IsOrder (productFormula A l) H p) {t : ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hΛ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ P Q,
      IsSplitting (t * u) (exponents A l) P Q → ∀ T,
        ‖Λ (exp ((t * (1 - u)) • H) * (P * T * Q))‖ ≤ M * ν T) :
    ‖Λ (productFormula A l t - exp (t • H))‖ ≤
      c ^ (p + 1) / (p + 1) * |t| ^ (p + 1) * (∑ k, nestedNorm ν A (fun _ ↦ 1) p (A k)) * M := by
  refine (norm_map_expProd_sub_exp_le Λ h1 hp hS hΛ).trans (mul_le_mul_of_nonneg_right ?_ hM)
  refine (mul_le_mul_of_nonneg_left (betaComm_exponents_le_nestedNorm l hl p)
    (by positivity)).trans_eq ?_
  rw [Nat.factorial_succ]
  push_cast
  field_simp

include hA hl hp hS

/-- **Trotter error on a vector, with commutator scaling.** Let `𝒮(t) = ∏_j e^{t a_j A_{k_j}}` be a
product formula of order `p ≥ 1` for `H`, as in `norm_productFormula_sub_exp_le`, let the algebra
act on a normed space, and let the seminorm `ν` bound the elements of the algebra along the path of
the vector `y` (`ProductFormula.PathBound`) for the times between `0` and `t`. Then
`‖(𝒮(t) - e^{tH}) y‖ ≤ c^{p+1}/(p+1) |t|^{p+1} M e^{|t| ∑_k c_k ω_k}
∑_{k_1, …, k_{p+1}} ν([A_{k_{p+1}}, … [A_{k_2}, A_{k_1}]])`. The action of the algebra on itself,
with `y = 1` and the norm for `ν`, is the bound of the source; the action of an algebra by
commutators gives the error of a local observable
(`LGTLean.Net.ProductFormula.LocalObservable`). -/
theorem norm_productFormula_sub_exp_smul_le {E : Type*} [NormedAddCommGroup E] [Module 𝔸 E]
    [IsBoundedSMul 𝔸 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝔸 E]
    {ν : Seminorm ℝ 𝔸} (h1 : ‖(1 : 𝔸)‖ ≤ 1)
    {t : ℝ} {y : E} {M : ℝ} (hM : 0 ≤ M) (hy : ∀ u ∈ Icc (0 : ℝ) 1,
      PathBound ν (t * u) (exponents A l) (l.map fun x ↦ |x.1| * ω x.2) y M) :
    ‖(productFormula A l t - exp (t • H)) • y‖ ≤
      c ^ (p + 1) / (p + 1) * |t| ^ (p + 1) * (∑ k, nestedNorm ν A (fun _ ↦ 1) p (A k)) *
        (M * Real.exp (|t| * ∑ k, weight l k * ω k)) := by
  have h := norm_expProd_sub_exp_smul_le h1 (expGrowth_exponents hA l) hp hS hy
  rw [sum_map_abs_mul_eq] at h
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM (Real.exp_pos _).le))
  refine (mul_le_mul_of_nonneg_left (betaComm_exponents_le_nestedNorm l hl p)
    (by positivity)).trans_eq ?_
  rw [Nat.factorial_succ]
  push_cast
  field_simp

/-- **Trotter error with commutator scaling** (arXiv:1912.08854, `theory.tex`,
`thm:trotter_error_comm_scaling`, lines 268–282), with an explicit constant. Let
`𝒮(t) = ∏_j e^{t a_j A_{k_j}}` be a product formula of order `p ≥ 1` for `H`, let
`‖e^{uA_k}‖ ≤ e^{|u| ω_k}` and `∑_{j : k_j = k} |a_j| ≤ c` for every `k`. Then for every real `t`
`‖𝒮(t) - e^{tH}‖ ≤ c^{p+1}/(p+1) |t|^{p+1} α̃_comm e^{|t| ∑_k c_k ω_k}`, where
`c_k = ∑_{j : k_j = k} |a_j|`. For general elements `ω_k = ‖A_k‖`
(`ProductFormula.expGrowth_norm`); for contractive exponentials `ω = 0`. For the formula with `Υ`
stages and `|a| ≤ M` one has `c = Υ M` (`ProductFormula.weight_stages_le`). -/
theorem norm_productFormula_sub_exp_le (t : ℝ) :
    ‖productFormula A l t - exp (t • H)‖ ≤
      c ^ (p + 1) / (p + 1) * |t| ^ (p + 1) * commutatorSum A p *
        Real.exp (|t| * ∑ k, weight l k * ω k) := by
  have hsum : (exponents A l).sum = H := (isOrder_one_iff _ H).mp (hS.mono hp)
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
  · obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun x _ ↦ hκ.elim x.2
    rw [← hsum]
    simp [commutatorSum_eq]
  have h1 := (hA k).norm_one_le
  simpa [commutatorSum_eq] using norm_productFormula_sub_exp_smul_le hA hl hp hS h1 (y := (1 : 𝔸))
    zero_le_one fun u _ ↦ PathBound.of_norm_le (expGrowth_exponents hA l) (t * u) h1

/-- **The multiplicative error** `ℳ(t) = e^{-tH} 𝒮(t) - 1` (arXiv:1912.08854, `theory.tex`,
`thm:trotter_error_comm_scaling`): the bound of `norm_productFormula_sub_exp_le` with one more
factor `e^{|t| ∑_k c_k ω_k}`, the same bound for contractive exponentials. -/
theorem norm_exp_neg_mul_productFormula_sub_one_le (t : ℝ) :
    ‖exp ((-t) • H) * productFormula A l t - 1‖ ≤
      c ^ (p + 1) / (p + 1) * |t| ^ (p + 1) * commutatorSum A p *
        Real.exp (2 * |t| * ∑ k, weight l k * ω k) := by
  have hsum : (exponents A l).sum = H := (isOrder_one_iff _ H).mp (hS.mono hp)
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
  · obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun x _ ↦ hκ.elim x.2
    rw [← hsum]
    simp [commutatorSum_eq]
  have hb : ‖exp ((-t) • H)‖ ≤ Real.exp (|t| * ∑ k, weight l k * ω k) := by
    rw [← sum_map_abs_mul_eq, ← hsum, ← abs_neg]
    exact expGrowth_sum (hA k).norm_one_le (expGrowth_exponents hA l) _
  rw [← exp_neg_smul_mul_exp_smul H t, ← mul_sub]
  refine (norm_mul_le _ _).trans ((mul_le_mul hb (norm_productFormula_sub_exp_le hA hl hp hS t)
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq ?_)
  rw [mul_assoc 2, two_mul, Real.exp_add]
  ring

/-- **The error of `N` steps of a formula of order `p`**: the error at time `t` divided by `N^p`
(arXiv:1912.08854, `theory.tex`, `cor:trotter_number_comm_scaling`, line 283). -/
theorem norm_productFormula_pow_sub_exp_le (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖productFormula A l (t / N) ^ N - exp (t • H)‖ ≤
      c ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) * commutatorSum A p *
        Real.exp (|t| * ∑ k, weight l k * ω k) := by
  have hsum : (exponents A l).sum = H := (isOrder_one_iff _ H).mp (hS.mono hp)
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
  · obtain rfl : l = [] := List.eq_nil_iff_forall_not_mem.mpr fun x _ ↦ hκ.elim x.2
    rw [← hsum]
    simp [commutatorSum_eq]
  have h1 := (hA k).norm_one_le
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set L := ∑ k, weight l k * ω k with hL
  have hgr := expGrowth_exponents hA l
  have ha : ‖productFormula A l (t / N)‖ ≤ Real.exp (|t / N| * L) := by
    rw [hL, ← sum_map_abs_mul_eq]
    exact norm_expProd_le h1 hgr _
  have hb : ‖exp ((t / N) • H)‖ ≤ Real.exp (|t / N| * L) := by
    rw [hL, ← sum_map_abs_mul_eq, ← hsum]
    exact expGrowth_sum h1 hgr _
  have hpow : exp ((t / N) • H) ^ N = exp (t • H) := by
    let _ : NormedAlgebra ℚ 𝔸 := NormedAlgebra.restrictScalars ℚ ℝ 𝔸
    rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_div_cancel₀ _ hN'.ne']
  have h := ProductFormula.norm_pow_sub_pow_le ha hb N
  rw [hpow] at h
  have h2 := norm_productFormula_sub_exp_le hA hl hp hS (t / N)
  rw [← hL] at h2
  refine h.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq ?_)
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have he : Real.exp (|t| * L) =
      Real.exp (|t / (m + 1 : ℕ)| * L) ^ m * Real.exp (|t / (m + 1 : ℕ)| * L) := by
    rw [← pow_succ, ← Real.exp_natCast_mul, abs_div, Nat.abs_cast, ← mul_assoc,
      mul_div_cancel₀ _ hN'.ne']
  rw [he, Nat.add_sub_cancel, abs_div, Nat.abs_cast, div_pow, pow_succ ((m + 1 : ℕ) : ℝ) p]
  field_simp

/-- **Trotter number with commutator scaling** (arXiv:1912.08854, `theory.tex`,
`cor:trotter_number_comm_scaling`, line 283): the error of `N` steps is at most `ε` if
`N ≥ (c^{p+1}/(p+1) α̃_comm e^{|t| ∑ c_k ω_k} |t|^{p+1}/ε)^{1/p}`, which is
`O(α̃_comm^{1/p} |t|^{1+1/p}/ε^{1/p})` for contractive exponentials. -/
theorem norm_productFormula_pow_sub_exp_le_of_trotterNumber (hc : 0 ≤ c) (t : ℝ) {ε : ℝ}
    (hε : 0 < ε) {N : ℕ} (hN : 0 < N)
    (hNε : (c ^ (p + 1) / (p + 1) * |t| ^ (p + 1) * commutatorSum A p *
      Real.exp (|t| * ∑ k, weight l k * ω k) / ε) ^ (1 / (p : ℝ)) ≤ N) :
    ‖productFormula A l (t / N) ^ N - exp (t • H)‖ ≤ ε := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp' : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have h0 : 0 ≤ c ^ (p + 1) / (p + 1) * |t| ^ (p + 1) * commutatorSum A p *
      Real.exp (|t| * ∑ k, weight l k * ω k) := by
    have := commutatorSum_nonneg A p
    positivity
  rw [one_div, Real.rpow_inv_le_iff_of_pos (div_nonneg h0 hε.le) hN'.le hp', Real.rpow_natCast,
    div_le_iff₀ hε] at hNε
  refine (norm_productFormula_pow_sub_exp_le hA hl hp hS t hN).trans ?_
  rw [show c ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) * commutatorSum A p *
      Real.exp (|t| * ∑ k, weight l k * ω k) = c ^ (p + 1) / (p + 1) * |t| ^ (p + 1) *
        commutatorSum A p * Real.exp (|t| * ∑ k, weight l k * ω k) / N ^ p by ring,
    div_le_iff₀ (by positivity), mul_comm ε]
  exact hNε

end Final

end ProductFormula
