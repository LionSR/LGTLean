/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingSusceptibility

/-!
# An exit weight strictly below one

The finite criterion for dual Ising spins in two space dimensions uses the cutoff `1/2`.
For the proof any fixed cutoff strictly below one suffices. A witness bounds the
susceptibility divided by the number of time steps per unit time, uniformly on all larger
tori. Failure of the original criterion forces this quantity to grow with the spatial side.

The argument adapts the finite-set criterion of Duminil-Copin and Tassion,
arXiv:1502.03050, Section 2 and Lemma 2.7, to the time discretizations in
`LGT.GroupElement.HasFiniteCriterion`. Here the aspect ratio of the witness may be arbitrary,
but its spatial and physical time dimensions must be bounded along the sequence of meshes.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising

open GroupElement

/-- Summing the Simon–Lieb inequality (arXiv:1502.03050, Lemma 2.7) on the finite torus
bounds the susceptibility in terms of any single exit weight. -/
theorem susceptibility_mul_one_sub_exitWeight_le {l N : ℕ} [NeZero l] [NeZero N]
    {w K : ℝ} (hw : 0 ≤ w) (hw₁ : w < 1) (hK : 0 ≤ K)
    {S : Finset (Box (sides l N))} {x : Box (sides l N)} (hx : x ∈ S) :
    susceptibility l N w K x *
      (1 - exitWeight (sides l N) (spaceTime (Real.tanh K) w) S x) ≤ S.card := by
  let M := sides l N
  let t := spaceTime (Real.tanh K) w
  let d := dirCoupling M t
  let f (u z : Box M) := mean (bsrc M) (bdst M) d fun σ ↦ spin {u} σ * spin {z} σ
  let b (e : Box M × Option (Fin 2)) := d e *
    mean (bsrc M) (bdst M) (Ising.inner (bsrc M) (bdst M) S d)
      fun σ ↦ spin {x} σ * spin {inEnd (bsrc M) (bdst M) S e} σ
  let y := outEnd (bsrc M) (bdst M) S
  let E := leaving (bsrc M) (bdst M) S
  have hd : ∀ e, 0 ≤ d e := fun e ↦ (spaceTime_mem hw hw₁ hK e.2).1
  have hd₁ : ∀ e, d e ≤ 1 := fun e ↦ (spaceTime_mem hw hw₁ hK e.2).2.le
  have hf : ∀ u z, 0 ≤ f u z := fun u z ↦
    mean_nonneg hd hd₁ ((isPositive_spin _).mul (isPositive_spin _))
  have hi : ∀ e, Ising.inner (bsrc M) (bdst M) S d e ∈ Set.Icc (0 : ℝ) 1 := by
    intro e
    unfold Ising.inner
    split_ifs
    · exact ⟨hd e, hd₁ e⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hb : ∀ e, 0 ≤ b e := fun e ↦ mul_nonneg (hd e)
    (mean_nonneg (fun e ↦ (hi e).1) (fun e ↦ (hi e).2)
      ((isPositive_spin _).mul (isPositive_spin _)))
  have h : ∀ z, f x z ≤ (if z ∈ S then 1 else 0) + ∑ e ∈ E, b e * f (y e) z := by
    intro z
    split_ifs with hz
    · exact (mean_pair_le_one hd hd₁ x z).trans (le_add_of_nonneg_right
        (sum_nonneg fun e _ ↦ mul_nonneg (hb e) (hf _ _)))
    · rw [zero_add]
      refine (simon_lieb (src := bsrc M) (dst := bdst M) hd hx hz).trans_eq ?_
      exact sum_congr rfl fun e _ ↦ (mul_assoc _ _ _).symm
  have hsum := sum_le_sum (s := univ) (fun z _ ↦ h z)
  rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one,
    sum_comm (s := univ) (t := E)] at hsum
  have he : ∀ e, ∑ z, b e * f (y e) z = b e * susceptibility l N w K x := by
    intro e
    rw [← mul_sum, susceptibility_eq w K x (y e)]
    rfl
  simp_rw [he] at hsum
  rw [← sum_mul] at hsum
  change susceptibility l N w K x ≤ (S.card : ℝ) +
    exitWeight (sides l N) t S x * susceptibility l N w K x at hsum
  rw [mul_sub, mul_one, sub_le_iff_le_add, mul_comm _ (exitWeight ..)]
  exact hsum

end LGT.Ising

namespace LGT.GroupElement

open Ising

/-- An exit weight bounded uniformly below one along arbitrarily fine time
discretizations implies the gauge-theory finite criterion. This uses the cutoff of
arXiv:1502.03050, Section 2, on finite space-time tori. -/
theorem hasFiniteCriterion_of_exitWeight_le {a β q : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (hq : q < 1) {l T : ℕ} [NeZero l] [NeZero T]
    (h : ∃ᶠ m : ℕ in atTop, ∃ U : Finset (Box (sides l (T * (m + 1)))),
      Disjoint U (walls _) ∧ ∃ x ∈ U, exitWeight _ (stepPlane a β m) U x ≤ q) :
    HasFiniteCriterion a β := by
  by_contra hno
  obtain ⟨k, hk⟩ := exists_nat_gt ((l : ℝ) ^ 2 * T * (8 * a + 4) / (1 - q))
  let L := 2 * (k + l + 1)
  let R := L + T
  have : NeZero L := ⟨by unfold L; omega⟩
  have : NeZero R := ⟨by unfold R; omega⟩
  obtain ⟨m, ⟨U, hU, x, hx, hex⟩, u, hu⟩ :=
    (h.and_eventually (exists_le_susceptibility ha hβ hno L R (by unfold R; omega))).exists
  have hM : ∀ i, sides l (T * (m + 1)) i ≤ sides L (R * (m + 1)) i := by
    rintro (_ | i)
    · exact Nat.mul_le_mul_right _ (by unfold R; omega)
    · change l ≤ L
      unfold L
      omega
  let f := boxTo (sides l (T * (m + 1))) (sides L (R * (m + 1))) 0
  have hc : ((U.image f).card : ℝ) ≤ (l : ℝ) ^ 2 * T * (m + 1) := by
    have h₁ := (card_image_le (s := U) (f := f)).trans (card_le_univ U)
    rw [card_box_sides, ← mul_assoc] at h₁
    exact_mod_cast h₁
  have hb : 0 < -(2 * β) := by linarith
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have hs := susceptibility_mul_one_sub_exitWeight_le (stepTime_pos _ m).le
    (stepTime_lt_one hb m) (div_nonneg ha hm.le) (mem_image_of_mem f hx)
  rw [← stepPlane_eq, exitWeight_copy hM _ hU _ hx,
    susceptibility_eq _ _ (f x) u] at hs
  have hlow := (mul_le_mul hu (sub_le_sub_left hex 1) (by linarith)
    ((by positivity : 0 ≤ ((m : ℝ) + 1) * ((L / 2 : ℕ) / (8 * a + 4))).trans hu)).trans
      (hs.trans hc)
  have hratio : ((L / 2 : ℕ) : ℝ) / (8 * a + 4) * (1 - q) ≤ (l : ℝ) ^ 2 * T := by
    apply le_of_mul_le_mul_left _ hm
    rw [← mul_assoc, mul_comm ((m : ℝ) + 1) ((l : ℝ) ^ 2 * T)]
    exact hlow
  have hk' : (k : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ L / 2 by unfold L; omega)
  rw [div_lt_iff₀ (by linarith)] at hk
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at hratio
  exact (hk.trans_le ((mul_le_mul_of_nonneg_right hk' (by linarith)).trans hratio)).false

end LGT.GroupElement
