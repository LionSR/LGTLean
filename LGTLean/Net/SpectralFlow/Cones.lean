/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.ForwardTail

/-!
# Localization in two transverse cones

Near the crossing keep a whole ball. Further away the allowed width
grows linearly with distance from the intersection. Summing the error
now costs one fixed weight mass, irrespective of the lengths of the
operators.

This belongs with spectral flow in QICLean once the local net interface settles.
-/

open Finset Matrix SpectralFilter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody.SpectralFlow

variable {V : Type*} [Fintype V] [DecidableEq V] {X : V → Type*}
  [∀ v, Fintype (X v)] [∀ v, DecidableEq (X v)]
  {p m : ℕ} {D s M C a α : ℝ} {g : Geometry V D m} {S K : Finset V} {ρ : V → ℕ}
  {W : Finset V → Matrix (Config X) (Config X) ℂ} {A O : Matrix (Config X) (Config X) ℂ}
  {r : ℕ}

namespace Geometry

/-- A cone around the zero set of `ρ`, with a full ball at its tip. -/
def cone (g : Geometry V D m) (o : V) (ρ : V → ℕ) (r : ℕ) : Finset V :=
  g.ball o r ∪ univ.filter fun x ↦ 2 * ρ x < g.dist o x

theorem cone_inter_subset (g : Geometry V D m) {o : V} {σ : V → ℕ}
    (h : ∀ x, g.dist o x ≤ ρ x + σ x) (r : ℕ) :
    g.cone o ρ r ∩ g.cone o σ r ⊆ g.ball o r := by
  intro x hx
  by_contra he
  have h1 := (mem_filter.1 ((mem_union.1 (mem_inter.1 hx).1).resolve_left he)).2
  have h2 := (mem_filter.1 ((mem_union.1 (mem_inter.1 hx).2).resolve_left he)).2
  have := h x
  omega

theorem sum_outside_cone (g : Geometry V D m) (hD : 0 ≤ D) (ha : 0 < a)
    (hα : 0 < α) (hα' : α ≤ 1) (o : V) (ρ : V → ℕ) (r : ℕ) :
    ∑ y ∈ (g.cone o ρ r)ᶜ, weight ρ a α y ≤
      weightMass D m (a / 2 / 2) α * Real.exp (-(a / 2 / 2 * (r : ℝ) ^ α)) := by
  have he (x : V) (hx : x ∈ (g.cone o ρ r)ᶜ) :
      r ≤ g.dist o x ∧ g.dist o x ≤ ρ x + ρ x := by
    have h := mem_compl.1 hx
    simp only [cone, mem_union, g.mem_ball, mem_filter, mem_univ, true_and, not_or] at h
    omega
  have ht := g.sum_weight_tail_le hD (half_pos ha) hα (Nat.cast_nonneg r)
    {o} (g.cone o ρ r)ᶜ (by
      intro x hx y hy
      rw [mem_singleton.1 hx]
      exact Nat.cast_le.2 (he y hy).1)
  simp only [card_singleton, Nat.cast_one, one_mul, sum_singleton] at ht
  refine le_trans (sum_le_sum fun y hy ↦ ?_) ht
  have h : (g.dist o y : ℝ) ^ α ≤ (ρ y : ℝ) ^ α + (ρ y : ℝ) ^ α :=
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (he y hy).2) hα.le).trans
      (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hα.le hα')
  rw [weight, weight, g.symm y o, Real.exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left h ha.le]

end Geometry

/-- Constants depending only on the geometry, spectral gap and coupling bound. -/
def coneAmplitude (s D : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  Real.exp (2 * coarseStrength s D m M) * 2 *
    weightMass D m (rateBase s D m M / 8) (kernelExponent 1)

theorem coneAmplitude_nonneg (s : ℝ) (hD : 0 ≤ D) (m : ℕ) (M : ℝ) :
    0 ≤ coneAmplitude s D m M :=
  mul_nonneg (by positivity) (mul_nonneg hD (tsum_nonneg fun _ ↦ by positivity))

theorem HasTwoTails.cone (h : HasTwoTails X ρ p s D m M A)
    (g : Geometry V D m) (hs : 0 < s) (hD : 0 ≤ D) (hM : 0 ≤ M) (o : V) (r : ℕ) :
    ∃ Y ∈ supportedOperators X (g.cone o ρ r), ‖Y‖ ≤ 1 ∧
      ‖A - Y‖ ≤ coneAmplitude s D m M *
        Real.exp (-(rateBase s D m M / 8 * (r : ℝ) ^ kernelExponent 1)) := by
  obtain ⟨Y, hY, hn, he⟩ := h.uniform.approximate (by positivity) (weight_nonneg _ _ _)
    (g.cone o ρ r)
  have ht := g.sum_outside_cone hD (half_pos (rateBase_pos hs D m hM))
    (kernelExponent_pos le_rfl) (kernelExponent_le_one _) o ρ r
  rw [show rateBase s D m M / 2 / 2 / 2 = rateBase s D m M / 8 by ring] at ht
  refine ⟨Y, hY, hn.trans h.contract, he.trans ?_⟩
  rw [coneAmplitude, mul_assoc (_ * 2)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

end ManyBody.SpectralFlow

end
