/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.LayerCycle

/-!
# An estimate on the spatial gradient of all correlations with a fixed spin

Test the single-bond estimate with weights equal to the difference of the
two correlation profiles. The resulting bound is independent of the number
of spins in a layer and of all the interactions internal to a layer.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (signEquiv)

private theorem spin_kernel {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1) :
    ∃ (κ : ℤˣ → (Unit → Multiplicative (ZMod 2)) → ℝ)
      (ζ : (Unit → Multiplicative (ZMod 2)) → ℝ),
      IsLinearKernel (fun x y : ℤˣ ↦ 1 + τ * (((x : ℤ) : ℝ) * ((y : ℤ) : ℝ))) κ
        (fun x ↦ ((x : ℤ) : ℝ)) ζ ((1 + τ) ^ 2 / τ) := by
  let e (x : ℤˣ) (_ : Unit) := signEquiv.symm x
  have he (x : ℤˣ) (i) : sgn (e x i) = ((x : ℤ) : ℝ) := by simp [e, sgn]
  have h := isLinearKernel_column (ι := Unit) hτ hτ'
  let K (x : ℤˣ) (u : Unit → Multiplicative (ZMod 2)) :=
    ∏ i, (1 + Real.sqrt τ * (sgn (e x i) * sgn (u i))) / Real.sqrt 2
  refine ⟨K, fun u ↦ ∑ i, 1 * ((1 + τ) / Real.sqrt τ * sgn (u i)), ?_⟩
  constructor <;> intro x y
  · simpa only [he, Fintype.prod_unique] using h.nonneg (e x) (e y)
  · simpa only [K, he, Fintype.prod_unique] using h.factor (e x) (e y)
  · simpa only [K, he, Fintype.prod_unique, Fintype.sum_unique] using h.mean (e x) (e y)
  · simpa only [K, he, Fintype.prod_unique, Fintype.sum_unique, Fintype.card_unit, Nat.cast_one,
      one_mul]
      using h.second (e x) (e y)

variable {I : Type*} [Fintype I] [DecidableEq I] {L : ℕ} [NeZero L]

local notation "𝕊" => I → ℤˣ

/-- A layer can have an arbitrary nonnegative weight d. -/
theorem gradient_correlation {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1)
    {d : 𝕊 → ℝ} (hd : ∀ x, 0 ≤ d x)
    {W P : (ZMod L → 𝕊) → ℝ} (hw : ∀ u, W u = ∏ j, d (u j) *
      ∏ i, (1 + τ * (((u j i : ℤ) : ℝ) * ((u (j + 1) i : ℤ) : ℝ))))
    (hp : ∀ u, P u ^ 2 = 1) (hz : 0 < ∑ u, W u)
    {g : ZMod L → I → ℝ}
    (hg : ∀ j i, g j i * ∑ u, W u = ∑ u, P u * ((u j i : ℤ) : ℝ) * W u)
    (j : ZMod L) :
    ∑ i, (g j i - g (j + 1) i) ^ 2 ≤ (1 + τ) ^ 2 / τ := by
  obtain ⟨κ, ζ, hk⟩ := spin_kernel hτ hτ'
  let β (i) := g j i - g (j + 1) i
  let C := ∑ i, β i ^ 2
  let r (u : ZMod L → 𝕊) :=
    (∑ i, β i * ((u j i : ℤ) : ℝ)) - ∑ i, β i * ((u (j + 1) i : ℤ) : ℝ)
  let Z := ∑ u, W u
  have hc : ∑ u, r u ^ 2 * W u ≤ C * ((1 + τ) ^ 2 / τ) * Z := by
    unfold Z
    simp only [hw]
    exact (hk.weighted_product β).cycle_bound hd j
  have hn (u) : 0 ≤ W u := by
    rw [hw]
    exact prod_nonneg fun _ _ ↦ mul_nonneg (hd _) (prod_nonneg fun _ _ ↦ hk.nonneg _ _)
  have he : ∑ u, P u * r u * W u = C * Z := by
    have hu (u) : P u * r u * W u =
        ∑ i, β i * (P u * ((u j i : ℤ) : ℝ) * W u -
          P u * ((u (j + 1) i : ℤ) : ℝ) * W u) := by
      unfold r
      rw [← sum_sub_distrib, mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ ↦ by ring
    simp only [hu]
    rw [sum_comm]
    unfold C
    rw [sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← mul_sum, sum_sub_distrib, ← hg, ← hg]
    unfold β Z
    ring
  have hl : 0 ≤ ∑ u, (r u - C * P u) ^ 2 * W u :=
    sum_nonneg fun u _ ↦ mul_nonneg (sq_nonneg _) (hn u)
  have hv (u) : (r u - C * P u) ^ 2 * W u = r u ^ 2 * W u -
      2 * C * (P u * r u * W u) + C ^ 2 * W u := by
    rw [sub_sq, mul_pow, hp]
    ring
  simp only [hv, sum_add_distrib, sum_sub_distrib, ← mul_sum, he] at hl
  change C ≤ _
  by_contra! h
  have hq : 0 < C := lt_trans (by positivity) h
  change 0 < Z at hz
  linarith only [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h hq) hz, hl, hc]

end LGT.Ising.Boundary
