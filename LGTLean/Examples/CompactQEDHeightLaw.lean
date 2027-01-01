/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactQEDHeightGap

/-!
# The two-time height law

On an open rectangle let `Ω` be the positive ground state. The law of
the heights at times zero and `t` assigns mass
`Ω(x) ⟨x, exp(-t(H-E₀)) y⟩ Ω(y)` to `(x,y)`. We check the normalization,
the two marginals and the formula for a pair of height observations.
The double sums for the latter converge absolutely.

Source: [compact QED, Section 2](../../docs/conjectures/compact_qed_gap.md),
the stationary process in Theorem 2.
-/

open ProbabilityTheory
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.CompactQED.RectangleSystem

variable {m n : ℕ} {g : ℝ} (A : RectangleSystem m n g)

local notation "X" => (Fin m × Fin n → ℤ)
local notation "B" => (rectangleBasis m n)
local notation "E" => ℓ²(RectangleFlux m n, ℝ)

/-- The joint mass at the two times. -/
def heightLaw (t : ℝ) (z : X × X) : ℝ :=
  (B).repr A.w z.1 * ((B).repr A.w z.2 * ⟪B z.1, A.S t (B z.2)⟫_ℝ)

/-- The two-time law satisfies the FKG lattice condition, including
the factors coming from the vacuum at the endpoints. -/
theorem heightLaw_isMTP2 {t : ℝ} (ht : 0 ≤ t) : IsMTP2 (A.heightLaw t) :=
  (A.spec.flow.isMTP2 ht).endpoints A.spec.flow.invariant.2 A.spec.flow.invariant.2

private theorem row (t : ℝ) (u v : E) (x : X) :
    HasSum (fun y : X ↦ (B).repr u x * ((B).repr v y * ⟪B x, A.S t (B y)⟫_ℝ))
      ((B).repr u x * (B).repr (A.S t v) x) := by
  apply HasSum.mul_left
  simpa only [map_smul, innerSL_apply_apply, smul_eq_mul, (B).repr_apply_apply] using
    ((((B).hasSum_repr v).mapL (A.S t)).mapL (innerSL ℝ (B x)))

/-- The first marginal is the square of the ground state. -/
theorem heightLaw_left {t : ℝ} (ht : 0 ≤ t) (x : X) :
    HasSum (fun y ↦ A.heightLaw t (x, y)) ((B).repr A.w x ^ 2) := by
  have H := A.row t A.w A.w x
  rw [A.spec.flow.stationary _ ht, ← sq] at H
  exact H

/-- Reversibility at every time. -/
theorem heightLaw_swap {t : ℝ} (ht : 0 ≤ t) (x y : X) :
    A.heightLaw t (x, y) = A.heightLaw t (y, x) := by
  unfold heightLaw
  rw [← (A.spec.flow.symmetric _ ht).apply_clm, real_inner_comm (A.S t (B x)), mul_left_comm]

/-- The second marginal is also the square of the ground state. -/
theorem heightLaw_right {t : ℝ} (ht : 0 ≤ t) (y : X) :
    HasSum (fun x ↦ A.heightLaw t (x, y)) ((B).repr A.w y ^ 2) :=
  (A.heightLaw_left ht y).congr_fun fun x ↦ A.heightLaw_swap ht x y

/-- The sum of the joint masses is one. -/
theorem heightLaw_hasSum {t : ℝ} (ht : 0 ≤ t) : HasSum (A.heightLaw t) 1 := by
  have H : HasSum (fun x ↦ (B).repr A.w x ^ 2) 1 := by
    simpa only [sq, real_inner_self_eq_norm_sq, A.spec.flow.unit, one_mul] using
      (B).hasSum_repr_mul_repr A.w A.w
  have he (x : X) := (A.heightLaw_left ht x).tsum_eq
  have h : Summable (A.heightLaw t) := (summable_prod_of_nonneg (A.heightLaw_isMTP2 ht).1).mpr
    ⟨fun x ↦ (A.heightLaw_left ht x).summable, by simpa only [he] using H.summable⟩
  rw [← H.tsum_eq, ← tsum_congr he, ← h.tsum_prod]
  exact h.hasSum

private theorem abs_state (u : E) :
    ∃ a : E, ∀ x, (B).repr a x = |(B).repr u x| := by
  have h : Memℓp (fun x ↦ |(B).repr u x|) 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using (lp.hasSum_norm (p := 2) (by norm_num) ((B).repr u)).summable
  refine ⟨(B).repr.symm ⟨_, h⟩, fun x ↦ ?_⟩
  rw [LinearIsometryEquiv.apply_symm_apply]
  rfl

private theorem weighted {t : ℝ} (ht : 0 ≤ t) (u v : E) :
    HasSum (fun z : X × X ↦
      (B).repr u z.1 * ((B).repr v z.2 * ⟪B z.1, A.S t (B z.2)⟫_ℝ)) ⟪u, A.S t v⟫_ℝ := by
  let F (u v : E) (z : X × X) :=
    (B).repr u z.1 * ((B).repr v z.2 * ⟪B z.1, A.S t (B z.2)⟫_ℝ)
  have he (a b : E) :
      HasSum (fun x ↦ ∑' y, F a b (x, y)) ⟪a, A.S t b⟫_ℝ := by
    refine ((B).hasSum_repr_mul_repr a (A.S t b)).congr_fun fun x ↦ ?_
    exact (A.row t a b x).tsum_eq
  have H : Summable (F u v) := by
    obtain ⟨a, ha⟩ := abs_state u
    obtain ⟨b, hb⟩ := abs_state v
    have hab (z : X × X) : |F u v z| = F a b z := by
      have hk : 0 ≤ ⟪B z.1, A.S t (B z.2)⟫_ℝ := (A.spec.flow.isMTP2 ht).1 z
      simp only [F, abs_mul, ha, hb, abs_of_nonneg hk]
    apply Summable.of_abs
    simp only [hab]
    exact (summable_prod_of_nonneg (fun z ↦ (hab z) ▸ abs_nonneg _)).mpr
      ⟨fun x ↦ (A.row t a b x).summable, (he a b).summable⟩
  exact (H.tsum_prod.trans (he u v).tsum_eq) ▸ H.hasSum

/-- The two-time height expectation is the matrix element used in
`RectangleSystem.height_gap`. The double series converges absolutely. -/
theorem heightLaw_correlation {t : ℝ} (ht : 0 ≤ t) (i j : Fin m × Fin n) :
    HasSum (fun z : X × X ↦ (z.1 i : ℝ) * (z.2 j : ℝ) * A.heightLaw t z)
      ⟪A.u i, A.S t (A.u j)⟫_ℝ := by
  refine (A.weighted ht (A.u i) (A.u j)).congr_fun fun z ↦ ?_
  rw [A.heights, A.heights, heightLaw]
  ring

/-- The probability formula for the sum in the gap criterion. -/
theorem heightLaw_sum {t : ℝ} (ht : 0 ≤ t) :
    heightCorrelationSum A.S A.u t =
      ∑ i, ∑ j, ∑' z : X × X, (z.1 i : ℝ) * (z.2 j : ℝ) * A.heightLaw t z := by
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact (A.heightLaw_correlation ht i j).tsum_eq.symm

end LGT.CompactQED.RectangleSystem
