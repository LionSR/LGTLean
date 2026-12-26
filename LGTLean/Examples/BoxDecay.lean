/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.BoundaryDecay

/-!
# The decay of the effect of the boundary of a box

The Ising model on the torus `Π_i ℤ/L_i` with couplings that are at most those of a model with
the finite criterion (`LGTLean/Examples/AnisotropicIsing.lean`). If all spins outside a box are
`+1`, the mean of a spin inside is at most `2^{-n}` if its distance to the boundary of the box is at
least `n (M_i + 1)` in every direction `i` (`LGT.Ising.plusMean_box_le`). For a hyperplane in place
of the outside of the box this is `LGT.Ising.plusMean_slice_le`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset LGT.RandomCluster

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M L : ι → ℕ} [∀ i, NeZero (M i)]
  [∀ i, NeZero (L i)]

/-- The points outside the box with the centre `c` and the radii `ρ_i`. -/
def outside (L : ι → ℕ) [∀ i, NeZero (L i)] (c : Box L) (ρ : ι → ℕ) : Finset (Box L) :=
  univ.filter fun v ↦ ∃ i, ρ i < torusDist (v i) (c i)

/-- **The effect of the boundary of a box decays exponentially.** -/
theorem plusMean_box_le {t : ι → ℝ} (ht1 : ∀ i, t i < 1) {t' : Box L × ι → ℝ}
    (ht' : ∀ e, 0 ≤ t' e) (htt : ∀ e, t' e ≤ t e.2)
    (hML : ∀ i, M i ≤ L i) {S : Finset (Box M)} (hS : Disjoint S (walls M)) {x₀ : Box M}
    (hx₀ : x₀ ∈ S) (h : exitWeight M t S x₀ ≤ 1 / 2) (c : Box L) (ρ : ι → ℕ) {b₀ : Box L}
    (hb₀ : b₀ ∈ outside L c ρ) (n : ℕ) (x : Box L)
    (hx : ∀ i, torusDist (x i) (c i) + n * (M i + 1) ≤ ρ i) :
    plusMean (bsrc L) (bdst L) t' (outside L c ρ) x ≤ (1 / 2) ^ n := by
  have ht1' : ∀ e, t' e ≤ 1 := fun e ↦ (htt e).trans (ht1 e.2).le
  induction n generalizing x with
  | zero =>
    rw [pow_zero]
    exact (plusMean_mem_Icc ht' ht1' hb₀ x).2
  | succ n ih =>
    set w : Box L := fun i ↦ x i - ((x₀ i).val : ZMod (L i)) with hw
    have hwx : boxTo M L w x₀ = x := funext fun i ↦ by rw [boxTo, hw]; ring
    set S' := S.image (boxTo M L w) with hS'
    have hxS : x ∈ S' := by rw [← hwx]; exact mem_image_of_mem _ hx₀
    have hdiam : ∀ v ∈ S', ∀ i, torusDist (x i) (v i) ≤ M i := fun v hv i ↦ by
      obtain ⟨u, -, rfl⟩ := mem_image.1 hv
      rw [← hwx]
      exact torusDist_boxTo_le w x₀ u i
    have h7 : ∀ i, (n + 1) * (M i + 1) = n * (M i + 1) + (M i + 1) := fun i ↦ by ring
    have hsymm : ∀ i (a b : ZMod (L i)), torusDist a b = torusDist b a := fun i a b ↦ by
      unfold torusDist
      rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
    have hdis : Disjoint S' (outside L c ρ) := disjoint_left.2 fun v hv hv0 ↦ by
      obtain ⟨i, hi⟩ := (mem_filter.1 hv0).2
      have h1 := hdiam v hv i
      have h2 := hx i
      have h3 := torusDist_triangle (v i) (x i) (c i)
      rw [hsymm i (v i) (x i)] at h3
      have := h7 i
      omega
    refine (plusMean_le_sum_leaving ht' hdis hb₀ hxS).trans ?_
    have hin : ∀ e, 0 ≤ Ising.inner (bsrc L) (bdst L) S' t' e ∧
        Ising.inner (bsrc L) (bdst L) S' t' e ≤
          Ising.inner (bsrc L) (bdst L) S' (dirCoupling L t) e := fun e ↦ by
      unfold Ising.inner
      split_ifs
      · exact ⟨ht' e, htt e⟩
      · exact ⟨le_rfl, le_rfl⟩
    have ht0 : ∀ e : Box L × ι, 0 ≤ t e.2 := fun e ↦ (ht' e).trans (htt e)
    have hin1 : ∀ e, Ising.inner (bsrc L) (bdst L) S' (dirCoupling L t) e < 1 := fun e ↦ by
      unfold Ising.inner
      split_ifs
      · exact ht1 e.2
      · exact zero_lt_one
    have h3 : ∀ e ∈ leaving (bsrc L) (bdst L) S', t' e *
        (mean (bsrc L) (bdst L) (Ising.inner (bsrc L) (bdst L) S' t')
            (fun σ ↦ spin {x} σ * spin {inEnd (bsrc L) (bdst L) S' e} σ) *
          plusMean (bsrc L) (bdst L) t' (outside L c ρ) (outEnd (bsrc L) (bdst L) S' e)) ≤
        t e.2 * mean (bsrc L) (bdst L) (Ising.inner (bsrc L) (bdst L) S' (dirCoupling L t))
            (fun σ ↦ spin {x} σ * spin {inEnd (bsrc L) (bdst L) S' e} σ) * (1 / 2) ^ n := by
      intro e he
      have hpos := (isPositive_spin (V := Box L) {x}).mul
        (isPositive_spin {inEnd (bsrc L) (bdst L) S' e})
      have h8 := mean_mono (src := bsrc L) (dst := bdst L) (fun e ↦ (hin e).1) (fun e ↦ (hin e).2)
        hin1 hpos
      have h9 := mean_nonneg (src := bsrc L) (dst := bdst L) (fun e ↦ (hin e).1)
        (fun e ↦ ((hin e).2.trans_lt (hin1 e)).le) hpos
      have h10 : plusMean (bsrc L) (bdst L) t' (outside L c ρ) (outEnd (bsrc L) (bdst L) S' e) ≤
          (1 / 2) ^ n := by
        refine ih _ fun i ↦ ?_
        have h4 := hdiam _ (mem_of_mem_leaving he) i
        have h5 := torusDist_outEnd_le S' x i e
        have h6 := torusDist_triangle (outEnd (bsrc L) (bdst L) S' e i) (x i) (c i)
        rw [hsymm i _ (x i)] at h6
        have h11 := hx i
        have := h7 i
        omega
      rw [← mul_assoc]
      refine mul_le_mul (mul_le_mul (htt e) h8 h9 (ht0 e)) h10
        (plusMean_mem_Icc ht' ht1' hb₀ _).1 (mul_nonneg (ht0 e) (h9.trans h8))
    refine (sum_le_sum h3).trans ?_
    rw [← sum_mul, pow_succ, mul_comm ((1 / 2 : ℝ) ^ n)]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h8 := exitWeight_copy hML w hS t hx₀
    rw [hwx] at h8
    change exitWeight L t S' x ≤ 1 / 2
    rw [h8]
    exact h

end LGT.Ising

end
