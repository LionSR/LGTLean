/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.InterlacedSteps
import LGTLean.Net.ProductFormula.PowerMoments

/-!
# The errors of many steps on states and observables with bounds that grow slowly

Let `S_n` be the steps of a simulation and `V_n` the exact evolutions over the same intervals of
time, for example `S_n = 𝒮(τ)` and `V_n = e^{-iτH}` for a time-independent Hamiltonian; for a
time-dependent one both change from step to step. The error after `N` steps is at most the sum of
the errors of the steps, each taken on the state that the earlier steps have produced
(`ManyBody.norm_stepProd_apply_sub_le_of_growth`), and, for an expectation value, on the observable
that the later exact evolutions have produced (`ManyBody.norm_inner_stepProd_sub_le_of_growth`).

If the errors of the steps are bounded by means of moments of the state, or of influences of the
observable, it suffices to know how these grow: here `Φ_j z C` is an arbitrary family of bounds of
vectors that grow at most by the factors `e^{λ_j}` in one step, and `Ψ X c` a bound of operators
that grows at most by `e^v`.

These statements mention no gauge theory and belong in QICLean. They are not taken from a source.
-/

open NormedSpace ProductFormula Set
open scoped InnerProductSpace

noncomputable section

namespace ProductFormula

/-- **Growth along the path of a product formula**, with `∑_{j : k_j = k} |a_j| ≤ γ`: a bound that
grows at most by `e^{|s| β_k}` under `e^{s A_k}` grows at most by `e^{|s| γ ∑_k β_k}`. -/
theorem OnPath.growth_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {E : Type*}
    [NormedAddCommGroup E] [Module 𝔸 E] {K : Type*} [Fintype K] [DecidableEq K] {A : K → 𝔸}
    {l : List (ℝ × K)} {γ : ℝ} (hl : ∀ k, weight l k ≤ γ) {Φ : E → ℝ → Prop} {β : K → ℝ}
    (hβ : ∀ k, 0 ≤ β k) (hmono : ∀ z C C', C ≤ C' → Φ z C → Φ z C')
    (hstep : ∀ k (s : ℝ) z C, Φ z C → Φ (exp (s • A k) • z) (C * Real.exp (|s| * β k)))
    {s : ℝ} {y z : E} (hz : OnPath s (exponents A l) y z) {C : ℝ} (hC : 0 ≤ C) (hy : Φ y C) :
    Φ z (C * Real.exp (|s| * (γ * ∑ k, β k))) := by
  refine hmono _ _ _ ?_ (OnPath.of_step (Φ := Φ) hβ hmono hstep l s hz hC hy)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left ?_ (abs_nonneg s))) hC
  rw [sum_map_abs_mul_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_right (hl k) (hβ k)

end ProductFormula

namespace ManyBody

/-! ### The evolution over one step -/

section Constant

variable {A : Type*} [CStarAlgebra A] {G : A}

/-- `N` steps of the evolution of a time-independent generator. -/
theorem exp_neg_I_mul_smul_pow (G : A) (t : ℝ) {N : ℕ} (hN : 0 < N) :
    exp ((-Complex.I * (t / N : ℝ)) • G) ^ N = exp ((-Complex.I * t) • G) := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have h7 : (N : ℂ) * (-Complex.I * (t / N : ℝ)) = -Complex.I * t := by
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    push_cast; field_simp
  rw [← exp_nsmul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, h7]

theorem exp_neg_I_mul_smul_mem_unitary (hG : IsSelfAdjoint G) (t : ℝ) :
    exp ((-Complex.I * t) • G) ∈ unitary A := by
  let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  refine exp_mem_unitary_of_mem_skewAdjoint (skewAdjoint.mem_iff.2 ?_)
  rw [star_smul, hG.star_eq, ← neg_smul]
  simp

/-- The Heisenberg evolution with the exponential of `-itG`. -/
theorem flow_eq_star_mul_mul (hG : IsSelfAdjoint G) (t : ℝ) (X : A) :
    LGT.PeriodicAverage.flow G t X =
      star (exp ((-Complex.I * t) • G)) * X * exp ((-Complex.I * t) • G) := by
  have h6 : (-Complex.I * t : ℂ) • G = -(t • Complex.I • G) := by
    rw [← Complex.coe_smul, smul_smul, neg_mul, neg_smul, mul_comm (t : ℂ)]
  have h7 : star (-(t • Complex.I • G)) = t • Complex.I • G := by
    rw [star_neg, star_smul, star_smul, hG.star_eq, star_trivial]
    simp
  rw [star_exp, h6, h7, LGT.PeriodicAverage.flow, neg_smul]

end Constant

/-- The exact evolution as the product of the evolutions over the steps. -/
theorem stepProd_mul_star {A : Type*} [Monoid A] [StarMul A] {U : ℕ → A} (h0 : U 0 = 1)
    (hU : ∀ n, U n ∈ unitary A) (N : ℕ) : stepProd (fun n ↦ U (n + 1) * star (U n)) N = U N := by
  induction N with
  | zero => exact h0.symm
  | succ N ih =>
    change U (N + 1) * star (U N) * stepProd _ N = _
    rw [ih, mul_assoc, (Unitary.mem_iff.1 (hU N)).1, mul_one]

/-! ### The errors of many steps -/

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsBoundedSMul (E →L[ℂ] E) E :=
  .of_norm_smul_le fun T y ↦ T.le_opNorm y

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsScalarTower ℝ (E →L[ℂ] E) E :=
  ⟨fun _ _ _ ↦ rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {J : Type*}
  {Φ : J → E → ℝ → Prop} {S V : ℕ → E →L[ℂ] E} {Λ C : J → ℝ} {x : E}

/-- The states that the steps produce. -/
theorem stepProd_apply_of_growth (hS : ∀ n z, ‖S n z‖ ≤ ‖z‖)
    (hgrow : ∀ j n z C, 0 ≤ C → Φ j z C → Φ j (S n z) (C * Real.exp (Λ j)))
    (hC : ∀ j, 0 ≤ C j) (hx : ∀ j, Φ j x (C j)) (m : ℕ) :
    ‖stepProd S m x‖ ≤ ‖x‖ ∧ ∀ j, Φ j (stepProd S m x) (C j * Real.exp (m * Λ j)) := by
  induction m with
  | zero => exact ⟨le_rfl, fun j ↦ by simpa using hx j⟩
  | succ m ih =>
    refine ⟨(hS m _).trans ih.1, fun j ↦ ?_⟩
    have h1 := hgrow j m _ _ (mul_nonneg (hC j) (Real.exp_pos _).le) (ih.2 j)
    rw [mul_assoc, ← Real.exp_add, ← add_one_mul] at h1
    exact_mod_cast h1

/-- **The error of `N` steps on a state.** If the error of the step `n < N` is at most `ε` on every
vector `y` with `‖y‖ ≤ ‖x‖` and the bounds `Φ_j y (C_j e^{n Λ_j})`, then the error of `N` steps on
`x` is at most `N ε`. -/
theorem norm_stepProd_apply_sub_le_of_growth (hS : ∀ n z, ‖S n z‖ ≤ ‖z‖)
    (hV : ∀ n z, ‖V n z‖ ≤ ‖z‖)
    (hgrow : ∀ j n z C, 0 ≤ C → Φ j z C → Φ j (S n z) (C * Real.exp (Λ j)))
    (hC : ∀ j, 0 ≤ C j) (hx : ∀ j, Φ j x (C j)) {N : ℕ} {ε : ℝ}
    (hε : ∀ n < N, ∀ y, ‖y‖ ≤ ‖x‖ → (∀ j, Φ j y (C j * Real.exp (n * Λ j))) →
      ‖S n y - V n y‖ ≤ ε) : ‖stepProd S N x - stepProd V N x‖ ≤ N * ε := by
  induction N with
  | zero => simp
  | succ N ih =>
    obtain ⟨h1, h2⟩ := stepProd_apply_of_growth hS hgrow hC hx N
    have h3 := ih fun n hn ↦ hε n (hn.trans N.lt_succ_self)
    have h4 := hε N N.lt_succ_self _ h1 h2
    have h5 := hV N (stepProd S N x - stepProd V N x)
    rw [map_sub] at h5
    change ‖S N (stepProd S N x) - V N (stepProd V N x)‖ ≤ _
    calc _ ≤ ‖S N (stepProd S N x) - V N (stepProd S N x)‖ +
          ‖V N (stepProd S N x) - V N (stepProd V N x)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε + N * ε := add_le_add h4 (h5.trans h3)
      _ = _ := by push_cast; ring

variable [CompleteSpace E]

/-- A product formula of skew-adjoint operators does not increase norms. -/
theorem norm_productFormula_apply_le {K : Type*} {H : K → E →L[ℂ] E}
    (hH : ∀ k, IsSelfAdjoint (H k)) (l : List (ℝ × K)) (τ : ℝ)
    (y : E) : ‖productFormula (fun k ↦ (-Complex.I) • H k) l τ y‖ ≤ ‖y‖ :=
  (onPath_end τ (exponents (fun k ↦ (-Complex.I) • H k) l) y).norm_le fun X hX ↦ by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hX
    simpa using (expGrowth_neg_I_smul (hH y.2)).smul y.1

/-- `e^{-iτH}` does not increase norms. -/
theorem norm_exp_neg_I_mul_smul_apply_le {G : E →L[ℂ] E} (hG : IsSelfAdjoint G) (τ : ℝ) (y : E) :
    ‖exp ((-Complex.I * τ) • G) y‖ ≤ ‖y‖ := by
  have h1 := expGrowth_neg_I_smul hG τ
  rw [mul_zero, Real.exp_zero, ← Complex.coe_smul, smul_smul, mul_comm (τ : ℂ)] at h1
  exact (ContinuousLinearMap.le_of_opNorm_le _ h1 _).trans_eq (one_mul _)

/-- The expectation value after a step as one of the evolved observable. -/
theorem inner_apply_apply_eq (Q X : E →L[ℂ] E) (y z : E) :
    ⟪Q y, X (Q z)⟫_ℂ = ⟪y, (star Q * X * Q) z⟫_ℂ := by
  rw [mul_assoc, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- **The error of `N` steps in an expectation value.** Let the `V_n` be unitary, let the bounds
`Ψ X c` of operators grow at most by `e^v` under `X ↦ V_n* X V_n`, and let `Ψ O c₀`. If the
difference of the expectation values of `X` after the step `n < N` and after `V_n` is at most `ε`
for every vector `y` with `‖y‖ ≤ ‖x‖` and `Φ_j y (C_j e^{n Λ_j})` and every operator `X` with
`‖X‖ ≤ ‖O‖` and `Ψ X (c₀ e^{(N - n - 1) v})`, then the difference of the expectation values of `O`
after `N` steps is at most `N ε`. -/
theorem norm_inner_stepProd_sub_le_of_growth (hS : ∀ n z, ‖S n z‖ ≤ ‖z‖)
    (hV : ∀ n, V n ∈ unitary (E →L[ℂ] E))
    (hgrow : ∀ j n z C, 0 ≤ C → Φ j z C → Φ j (S n z) (C * Real.exp (Λ j)))
    (hC : ∀ j, 0 ≤ C j) (hx : ∀ j, Φ j x (C j)) {Ψ : (E →L[ℂ] E) → ℝ → Prop} {v : ℝ}
    (hΨ : ∀ n X c, 0 ≤ c → Ψ X c → Ψ (star (V n) * X * V n) (c * Real.exp v)) {N : ℕ}
    {O : E →L[ℂ] E} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hO : Ψ O c₀) {ε : ℝ}
    (hε : ∀ n < N, ∀ y, ‖y‖ ≤ ‖x‖ → (∀ j, Φ j y (C j * Real.exp (n * Λ j))) → ∀ X, ‖X‖ ≤ ‖O‖ →
      Ψ X (c₀ * Real.exp ((N - n - 1 : ℕ) * v)) →
        ‖⟪S n y, X (S n y)⟫_ℂ - ⟪V n y, X (V n y)⟫_ℂ‖ ≤ ε) :
    ‖⟪stepProd S N x, O (stepProd S N x)⟫_ℂ - ⟪stepProd V N x, O (stepProd V N x)⟫_ℂ‖ ≤ N * ε := by
  induction N generalizing O c₀ with
  | zero => simp
  | succ N ih =>
    obtain ⟨h1, h2⟩ := stepProd_apply_of_growth hS hgrow hC hx N
    set y := stepProd S N x with hy
    set O' := star (V N) * O * V N with hO'
    have hn : ‖O'‖ = ‖O‖ := by
      rw [hO', CStarRing.norm_mul_mem_unitary _ (hV N),
        CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (hV N))]
    have h3 := ih (O := O') (c₀ := c₀ * Real.exp v) (by positivity) (hΨ N O c₀ hc₀ hO)
      fun n hn' z hz hzΦ X hX hXΨ ↦ hε n (hn'.trans N.lt_succ_self) z hz hzΦ X (hX.trans_eq hn) (by
        rw [mul_assoc, ← Real.exp_add, ← one_add_mul] at hXΨ
        rwa [show N + 1 - n - 1 = 1 + (N - n - 1) by omega, Nat.cast_add, Nat.cast_one])
    have h4 := hε N N.lt_succ_self y h1 h2 O le_rfl (by simpa using hO)
    rw [inner_apply_apply_eq (V N)] at h4
    change ‖⟪S N y, O (S N y)⟫_ℂ - ⟪V N (stepProd V N x), O (V N (stepProd V N x))⟫_ℂ‖ ≤ _
    rw [inner_apply_apply_eq (V N)]
    calc _ ≤ ‖⟪S N y, O (S N y)⟫_ℂ - ⟪y, O' y⟫_ℂ‖ +
          ‖⟪y, O' y⟫_ℂ - ⟪stepProd V N x, O' (stepProd V N x)⟫_ℂ‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ε + N * ε := add_le_add h4 h3
      _ = _ := by push_cast; ring

end ManyBody

end
