/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FlowComparison
import LGTLean.Net.SpectralFlow.Geometry

/-!
# Cutting off a Hamiltonian outside a ball

`g : Geometry V D m` is a pseudodistance `g.dist` with natural values on the finite set `V` of
sites, such that every closed ball of radius `r` has at most `D (1 + r) ^ m` points. Let `T x`, for
`x ∈ V`, be self-adjoint elements of a C*-algebra with a net `𝔄` of local algebras, with `T x` in
the algebra of the ball of radius one about `x` and `‖T x‖ ≤ M` (`IsLocal 𝔄 g M T`). The cut off
Hamiltonian `H_r = cutoff g T x r` is the sum of the `T y` with `y` in the ball of radius `r` about
`x`.

For `B` in the algebra of the ball of radius one about `x`, the evolutions
`τ_r(B) = exp (i t H_r) B exp (-i t H_r)` for consecutive radii satisfy

    ‖τ_{r+1}(B) - τ_r(B)‖ ≤ ‖B‖ min 2 (C exp (v |t| - (r + 1) / 2)),

with `C = shellConst D m M` and `v = speed D m M` independent of the number of sites. Hence the full
evolution of `B` is a telescoping sum over the radii whose terms decay exponentially outside the
light cone `r = 2 v |t|`.

For the proof, Duhamel's formula bounds the difference by the integral of the commutators of
`τ_r(B)` with the terms in the added shell. These are controlled by the propagation bound
`ManyBody.SpectralFlow.HasTail.flow` for the weight `exp (-ρ)`.

## Main definitions

* `ManyBody.SpectralFlow.IsLocal`: a family of terms of range one.
* `ManyBody.SpectralFlow.cutoff`: the sum of the terms with centre in a ball.
* `ManyBody.SpectralFlow.speed`, `ManyBody.SpectralFlow.shellConst`: the constants.

## Main results

* `ManyBody.SpectralFlow.IsLocal.flow_cutoff_sub_le`: the estimate above.
-/

open Finset ProductFormula LGT.PeriodicAverage

noncomputable section

namespace ManyBody.SpectralFlow

/-- The speed `2 strength D m M 1 1 1 + 1` in the comparison of two consecutive cutoffs. -/
def speed (D : ℝ) (m : ℕ) (M : ℝ) : ℝ := 2 * strength D m M 1 1 1 + 1

theorem speed_pos (D : ℝ) (m : ℕ) {M : ℝ} (hM : 0 ≤ M) : 0 < speed D m M := by
  unfold speed
  have := strength_nonneg D m hM 1 1 1
  positivity

/-- The prefactor in the comparison of two consecutive cutoffs. It depends only on the growth
constants `D`, `m` and on the bound `M` on the terms. -/
def shellConst (D : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  2 * M * volumeBound D m 1 * Real.exp 2 * D * Real.stretchedPolynomialBound (1 / 2) 1 m

theorem shellConst_nonneg {D M : ℝ} (hD : 0 ≤ D) (m : ℕ) (hM : 0 ≤ M) :
    0 ≤ shellConst D m M := by
  unfold shellConst
  have := volumeBound_nonneg hD m 1
  have := Real.stretchedPolynomialBound_nonneg (1 / 2) 1 m
  positivity

private theorem combine_shell {D M b t : ℝ} (hD : 0 ≤ D) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (m k : ℕ) :
    |t| * (volumeBound D m k * (Real.exp (2 * strength D m M 1 1 1 * |t|) *
      (2 * b) * M * (volumeBound D m 1 * Real.exp (2 - k)))) ≤
      b * (shellConst D m M * Real.exp (speed D m M * |t| - 1 / 2 * k)) := by
  have h1 := Real.one_add_pow_mul_exp_neg_rpow_le (by norm_num : (0 : ℝ) < 1 / 2)
    zero_lt_one m (Nat.cast_nonneg k)
  rw [Real.rpow_one, add_comm] at h1
  have h2 : |t| ≤ Real.exp |t| := (le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)
  let u := 2 * strength D m M 1 1 1 * |t| - 1 / 2 * k
  have hv := volumeBound_nonneg hD m 1
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul h2 h1 (by positivity) (Real.exp_pos _).le)
    (show 0 ≤ b * (2 * M * volumeBound D m 1 * Real.exp 2 * D) * Real.exp u by positivity)
  unfold u at h3
  unfold shellConst speed volumeBound at *
  refine (le_of_eq ?_).trans (h3.trans_eq ?_)
  · rw [show (2 : ℝ) - k = 2 + (-(1 / 2 * k) + -(1 / 2 * k)) by ring,
      Real.exp_add, Real.exp_add, sub_eq_add_neg, Real.exp_add]
    ring
  · rw [show (2 * strength D m M 1 1 1 + 1) * |t| - 1 / 2 * k =
      2 * strength D m M 1 1 1 * |t| - 1 / 2 * k + |t| by ring, Real.exp_add]
    ring

variable {V A : Type*} [Fintype V] [CStarAlgebra A]
  {𝔄 : LocalNet ℂ V A} {D M : ℝ} {m : ℕ} {g : Geometry V D m} {T : V → A} {B : A}

/-- One term `T x` for each site `x`: self-adjoint, in the algebra of the ball of radius one about
`x`, and of norm at most `M`. -/
structure IsLocal (𝔄 : LocalNet ℂ V A) (g : Geometry V D m) (M : ℝ) (T : V → A) : Prop where
  /-- Every term is self-adjoint. -/
  selfAdjoint : ∀ x, IsSelfAdjoint (T x)
  /-- The term at `x` lies in the algebra of the ball of radius one about `x`. -/
  mem : ∀ x, T x ∈ 𝔄.region (g.ball x 1)
  /-- Every term has norm at most `M`. -/
  norm_le : ∀ x, ‖T x‖ ≤ M

/-- The sum of the terms `T y` with `y` in the ball of radius `r` about `x`. -/
def cutoff (g : Geometry V D m) (T : V → A) (x : V) (r : ℕ) : A := ∑ y ∈ g.ball x r, T y

namespace IsLocal

theorem sum_selfAdjoint (h : IsLocal 𝔄 g M T) : IsSelfAdjoint (∑ y, T y) :=
  isSelfAdjoint_sum _ (fun y _ ↦ h.selfAdjoint y)

theorem cutoff_selfAdjoint (h : IsLocal 𝔄 g M T) (x : V) (r : ℕ) :
    IsSelfAdjoint (cutoff g T x r) :=
  isSelfAdjoint_sum _ (fun y _ ↦ h.selfAdjoint y)

/-- The Hamiltonian cut off at radius `r` lies in the algebra of the ball of radius `r + 1`. -/
theorem cutoff_mem (h : IsLocal 𝔄 g M T) (x : V) (r : ℕ) :
    cutoff g T x r ∈ 𝔄.region (g.ball x (r + 1)) :=
  sum_mem fun y hy ↦ 𝔄.mem_region_of_subset (g.ball_subset hy 1) (h.mem y)

/-- Let `B` lie in the algebra of the ball of radius one about `x`. Its evolution for the time `t`
under a cut off Hamiltonian has the tail `2 ‖B‖ exp (2 strength D m M 1 1 1 |t|) ω`, where
`ω y = exp (-(dist x y - 1))`, the distance being cut off at zero. -/
theorem cutoff_hasTail (h : IsLocal 𝔄 g M T) (hD : 0 ≤ D) (hM : 0 ≤ M)
    {x : V} (hB : B ∈ 𝔄.region (g.ball x 1)) (r : ℕ) (t : ℝ) :
    HasTail 𝔄 (weight (fun y ↦ g.dist x y - 1) 1 1)
      (Real.exp (2 * strength D m M 1 1 1 * |t|) * (2 * ‖B‖)) (flow (cutoff g T x r) t B) := by
  classical
  let F := fun y ↦ if y ∈ g.ball x r then T y else 0
  have h1 : ∀ y, ‖F y‖ ≤ M := by
    intro y
    unfold F
    split
    · exact h.norm_le _
    · rwa [norm_zero]
  have h2 : ∀ y, IsSelfAdjoint (F y) := by
    intro y
    unfold F
    split
    exacts [h.selfAdjoint _, IsSelfAdjoint.zero _]
  have h3 : ∀ y, F y ∈ 𝔄.region (g.ball y 1) := by
    intro y
    unfold F
    split
    exacts [h.mem _, zero_mem _]
  have h4 : cutoff g T x r = ∑ y, F y := by
    simp [cutoff, F, ← sum_filter, Geometry.ball]
  rw [h4]
  exact (hasTail_of_mem (weight_nonneg (fun y ↦ g.dist x y - 1) 1 1) (fun y hy ↦ by
    simp [weight, Nat.sub_eq_zero_of_le (g.mem_ball.1 hy)]) hB).flow (by positivity)
    (weight_nonneg _ _ _) ((g.isDistance_sub x 1).hasStrength hD zero_le_one zero_le_one
      le_rfl hM 1 h1) h2 h3 t


private theorem commutator_shell (h : IsLocal 𝔄 g M T) (hD : 0 ≤ D) (hM : 0 ≤ M)
    {x : V} (hB : B ∈ 𝔄.region (g.ball x 1)) (r : ℕ) {s t : ℝ} (hst : |s| ≤ |t|) :
    ‖⁅cutoff g T x (r + 1) - cutoff g T x r, flow (cutoff g T x r) s B⁆‖ ≤
      volumeBound D m (r + 1) * (Real.exp (2 * strength D m M 1 1 1 * |t|) *
        (2 * ‖B‖) * M * (volumeBound D m 1 * Real.exp (2 - ((r + 1 : ℕ) : ℝ)))) := by
  classical
  let S := g.ball x (r + 1) \ g.ball x r
  have hs : (S.card : ℝ) ≤ volumeBound D m (r + 1) :=
    (Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (g.card_ball _ _)
  have he : cutoff g T x (r + 1) - cutoff g T x r = ∑ y ∈ S, T y :=
    (sum_sdiff_eq_sub (g.ball_mono x (Nat.le_succ r))).symm
  rw [he, Ring.lie_def, sum_mul, mul_sum, ← sum_sub_distrib]
  have hv := volumeBound_nonneg hD m 1
  refine (norm_sum_le _ _).trans (sum_le_of_card_le hs (by positivity) fun y hy ↦ ?_)
  have hy' := (mem_sdiff.1 hy).2
  rw [g.mem_ball] at hy'
  let ω := weight (fun z ↦ g.dist x z - 1) 1 1
  have hω : ∑ z ∈ g.ball y 1, ω z ≤
      volumeBound D m 1 * Real.exp (2 - ((r + 1 : ℕ) : ℝ)) := by
    refine sum_le_of_card_le (g.card_ball _ _) (Real.exp_pos _).le fun z hz ↦ ?_
    have hzy := g.mem_ball.1 hz
    have h1 := g.triangle x z y
    rw [g.symm z y] at h1
    have h2 : ((r + 1 : ℕ) : ℝ) ≤ (g.dist x z - 1 : ℕ) + (2 : ℝ) := by
      exact_mod_cast (show r + 1 ≤ g.dist x z - 1 + 2 by omega)
    simp only [ω, weight, Real.rpow_one, Real.exp_le_exp]
    linarith
  have hn : 0 ≤ ∑ z ∈ g.ball y 1, ω z := sum_nonneg fun z _ ↦ weight_nonneg ..
  have h3 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hst
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (strength_nonneg D m hM 1 1 1)))
  exact (h.cutoff_hasTail hD hM hB r s _ _ (h.mem y)).trans (mul_le_mul
    (mul_le_mul (mul_le_mul_of_nonneg_right h3 (by positivity)) (h.norm_le y)
      (norm_nonneg _) (by positivity)) hω hn (by positivity))

/-- **Exponentially small effect of one shell.** For `B` in the algebra of the ball of radius one
about `x` and every real `t`, the evolutions of `B` under the Hamiltonians cut off at the radii
`r + 1` and `r` differ in norm by at most
`‖B‖ min 2 (shellConst D m M * exp (speed D m M * |t| - (r + 1) / 2))`. -/
theorem flow_cutoff_sub_le (h : IsLocal 𝔄 g M T) (hD : 0 ≤ D) (hM : 0 ≤ M)
    {x : V} (hB : B ∈ 𝔄.region (g.ball x 1)) (r : ℕ) (t : ℝ) :
    ‖flow (cutoff g T x (r + 1)) t B - flow (cutoff g T x r) t B‖ ≤
      ‖B‖ * min 2 (shellConst D m M *
        Real.exp (speed D m M * |t| - 1 / 2 * ((r + 1 : ℕ) : ℝ))) := by
  rw [mul_min_of_nonneg _ _ (norm_nonneg _)]
  refine le_min ((norm_sub_le _ _).trans ?_) ?_
  · rw [mul_two]
    exact add_le_add (norm_flow_le B t (h.cutoff_selfAdjoint ..))
      (norm_flow_le B t (h.cutoff_selfAdjoint ..))
  refine (norm_flow_sub_flow_le (h.cutoff_selfAdjoint ..) (h.cutoff_selfAdjoint ..)
    B fun s hs ↦ h.commutator_shell hD hM hB r (s := s) (t := t) ?_).trans
    (combine_shell hD hM (norm_nonneg B) m _)
  rcases le_total 0 t with ht | ht
  · rw [Set.uIcc_of_le ht] at hs
    rw [abs_of_nonneg hs.1, abs_of_nonneg ht]
    exact hs.2
  · rw [Set.uIcc_of_ge ht] at hs
    rw [abs_of_nonpos hs.2, abs_of_nonpos ht]
    exact neg_le_neg hs.1

end IsLocal

end ManyBody.SpectralFlow

end
