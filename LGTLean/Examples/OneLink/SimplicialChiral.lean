/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Order.Field

/-!
# The critical coupling of the simplicial chiral models

The principal chiral model on a simplex with `d` vertices, every pair of the `d` unitary matrices
coupled with strength `β`, reduces at large `N` to `N` eigenvalues `x_i = z_i²`. In the
weak-coupling phase they satisfy the saddle-point equation (`simpl-SP` of hep-lat/9609003 at `r =
0`)

`z_i / (2 β) - d = (1/N) Σ_{j ≠ i} ((4 - d) z_i + d z_j) / (z_i² - z_j²)`,

and the phase ends where the constraint `(1/N) Σ_i 1 / z_i ≤ 1` becomes an equality. Brower,
Campostrini, Orginos, Rossi, Tan and Vicari (hep-th/9508015, Introduction) state "a conjecture
about the location of the critical surface", `β_c = 1 / d` for all `d`, from numerical solutions;
for `d > 4` there is no closed solution.

With `J = (1/N) Σ_i 1 / z_i` every solution satisfies the exact identity `1 / (β d) = 2 J - J² +
N⁻² Σ_i 1 / z_i²` (`LGT.OneLink.simplicial_identity`): divide the equation by `z_i`, sum, and
exchange `i` and `j`. In the limit `N → ∞`, for real `d > 0`, `1 / (β d) = 1 - (1 - J)²`
(`LGT.OneLink.simplicial_limit`). So `β d ≥ 1` in the weak-coupling phase, and `β d = 1` exactly
where `J = 1` (`LGT.OneLink.simplicial_critical_iff`).

The reduction of the model to this equation is the source's and is not proved here.
-/

open Finset Filter

open scoped Topology

namespace LGT.OneLink

/-- The saddle-point equation of the simplicial chiral model with `d` vertices in the weak-coupling
phase, equation `simpl-SP` of hep-lat/9609003 with `r = 0` and `z_i = √x_i`. -/
structure IsSimplicialSaddle (N : ℕ) (d β : ℝ) (z : Fin N → ℝ) : Prop where
  pos : ∀ i, 0 < z i
  injective : Function.Injective z
  eq : ∀ i, z i / (2 * β) - d =
    1 / N * ∑ j ∈ univ.erase i, ((4 - d) * z i + d * z j) / (z i ^ 2 - z j ^ 2)

variable {N : ℕ} {d β : ℝ} {z : Fin N → ℝ}

/-- `J = (1/N) Σ_i 1 / z_i`. -/
noncomputable def simplicialJ (z : Fin N → ℝ) : ℝ := (∑ i, (z i)⁻¹) / N

/-- **The exact identity** for every solution of the saddle-point equation. -/
theorem simplicial_identity (hN : 0 < N) (hβ : β ≠ 0) (S : IsSimplicialSaddle N d β z) :
    1 / β = d * (2 * simplicialJ z - simplicialJ z ^ 2 + (∑ i, (z i)⁻¹ ^ 2) / (N : ℝ) ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  let a : Fin N → Fin N → ℝ := fun i j ↦
    (z i)⁻¹ * (((4 - d) * z i + d * z j) / (z i ^ 2 - z j ^ 2))
  -- exchange of `i` and `j`
  have hsym (i j : Fin N) (hij : i ≠ j) : a i j + a j i = -d * ((z i)⁻¹ * (z j)⁻¹) := by
    have h1 := (S.pos i).ne'
    have h2 := (S.pos j).ne'
    have h3 : z i - z j ≠ 0 := sub_ne_zero.mpr fun h ↦ hij (S.injective h)
    have h4 : z i + z j ≠ 0 := (add_pos (S.pos i) (S.pos j)).ne'
    have h5 : z i ^ 2 - z j ^ 2 = (z i - z j) * (z i + z j) := by ring
    have h6 : z j ^ 2 - z i ^ 2 = -((z i - z j) * (z i + z j)) := by ring
    simp only [a, h5, h6]
    field_simp
    ring
  have hoff (F : Fin N → Fin N → ℝ) :
      ∑ i, ∑ j ∈ univ.erase i, F i j = ∑ i, ∑ j, F i j - ∑ i, F i i := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun i _ ↦ by rw [← add_sum_erase univ _ (mem_univ i)]; ring
  have h1 : 2 * ∑ i, ∑ j ∈ univ.erase i, a i j =
      -d * ((∑ i, (z i)⁻¹) ^ 2 - ∑ i, (z i)⁻¹ ^ 2) := by
    have h2 : ∑ i, ∑ j ∈ univ.erase i, a i j = ∑ i, ∑ j ∈ univ.erase i, a j i := by
      rw [hoff, hoff fun i j ↦ a j i, sum_comm]
    calc 2 * ∑ i, ∑ j ∈ univ.erase i, a i j
        = ∑ i, ∑ j ∈ univ.erase i, (a i j + a j i) := by
          simp only [sum_add_distrib]; rw [← h2]; ring
      _ = ∑ i, ∑ j ∈ univ.erase i, -d * ((z i)⁻¹ * (z j)⁻¹) :=
          sum_congr rfl fun i _ ↦ sum_congr rfl fun j hj ↦ hsym i j (ne_of_mem_erase hj).symm
      _ = _ := by
          rw [hoff, sq (∑ i, (z i)⁻¹), sum_mul_sum]
          simp only [← mul_sum, sq]
          ring
  -- the equation divided by `z_i`, summed
  have h3 : N / (2 * β) - d * ∑ i, (z i)⁻¹ = 1 / N * ∑ i, ∑ j ∈ univ.erase i, a i j := by
    have h4 (i : Fin N) : 1 / (2 * β) - d * (z i)⁻¹ = 1 / N * ∑ j ∈ univ.erase i, a i j := by
      have h5 := congrArg ((z i)⁻¹ * ·) (S.eq i)
      have h6 := (S.pos i).ne'
      simp only [a, ← mul_sum]
      rw [mul_left_comm, ← h5]
      field_simp
    have h7 := sum_congr rfl fun i (_ : i ∈ univ) ↦ h4 i
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h7
    linear_combination h7
  rw [simplicialJ]
  have h8 : 1 / β = 2 / N * (N / (2 * β)) := by field_simp
  have h9 : (N : ℝ) / (2 * β) = d * ∑ i, (z i)⁻¹ + 1 / N *
      (-d * ((∑ i, (z i)⁻¹) ^ 2 - ∑ i, (z i)⁻¹ ^ 2) / 2) := by linear_combination h3 + h1 / (2 * N)
  rw [h8, h9]
  field_simp
  ring

/-- **The large-`N` limit**: along solutions with `J → J∞` and `N⁻² Σ_i 1 / z_i² → 0`, the
coupling satisfies `1 / (β d) = 1 - (1 - J∞)²`. The second condition holds if the `z_i` stay away
from zero. -/
theorem simplicial_limit (hd : 0 < d) (hβ : 0 < β) {b : ℕ → ℝ} (hb0 : ∀ N, b N ≠ 0)
    (hb : Tendsto b atTop (𝓝 β)) {z : ∀ N, Fin N → ℝ}
    (S : ∀ᶠ N in atTop, IsSimplicialSaddle N d (b N) (z N)) {J : ℝ}
    (hJ : Tendsto (fun N ↦ simplicialJ (z N)) atTop (𝓝 J))
    (hS : Tendsto (fun N : ℕ ↦ (∑ i, (z N i)⁻¹ ^ 2) / (N : ℝ) ^ 2) atTop (𝓝 0)) :
    1 / (β * d) = 1 - (1 - J) ^ 2 := by
  have h1 : Tendsto (fun N ↦ 1 / b N) atTop (𝓝 (1 / β)) := tendsto_const_nhds.div hb hβ.ne'
  have h2 : Tendsto (fun N : ℕ ↦ d * (2 * simplicialJ (z N) - simplicialJ (z N) ^ 2 +
      (∑ i, (z N i)⁻¹ ^ 2) / (N : ℝ) ^ 2)) atTop (𝓝 (d * (2 * J - J ^ 2 + 0))) :=
    (((hJ.const_mul 2).sub (hJ.pow 2)).add hS).const_mul d
  have h3 := tendsto_nhds_unique (h1.congr' (by
    filter_upwards [S, eventually_gt_atTop 0] with N hN h0
    exact simplicial_identity h0 (hb0 N) hN)) h2
  have h4 : 1 / (β * d) = 1 / β / d := by field_simp
  rw [h4, h3]
  field_simp
  ring

/-- **The critical surface** `β_c d = 1`: in the weak-coupling phase, `J ≤ 1`, one has `β d ≥ 1`,
with equality exactly where the constraint is saturated, `J = 1`. -/
theorem simplicial_critical_iff (hd : 0 < d) (hβ : 0 < β) {J : ℝ}
    (h : 1 / (β * d) = 1 - (1 - J) ^ 2) : 1 ≤ β * d ∧ (β * d = 1 ↔ J = 1) := by
  have h0 : 0 < β * d := mul_pos hβ hd
  have h1 : 1 / (β * d) ≤ 1 := by rw [h]; linarith [sq_nonneg (1 - J)]
  refine ⟨(div_le_one h0).mp h1, fun h2 ↦ ?_, fun h2 ↦ ?_⟩
  · rw [h2, div_one] at h
    have : (1 - J) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff two_ne_zero |>.mp this]
  · rw [h2] at h
    have h3 : 1 / (β * d) = 1 := by rw [h]; ring
    rwa [div_eq_one_iff_eq h0.ne', eq_comm] at h3

end LGT.OneLink
