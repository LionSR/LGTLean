/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.JointBounds
import LGTLean.Examples.IsingBoundary.MomentAction

/-!
# Acting on the even and odd columns of the same graph

An operation confined to the original sites acts identically on the
two columns. We renormalize them separately to keep a nonzero odd
column in the limit.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {J : Type} [Fintype J] [DecidableEq J]
  {h g : (J → ZMod 2) → ℝ} {H : (Option J → ZMod 2) → ℝ} {s : ℝ}

local notation "𝕁" => J → ZMod 2

private theorem normalize (hr : Realized H) (hc : 0 < ∑ u, H (mark 1 u)) :
    Joint (fun u ↦ H (mark 0 u)) (fun u ↦ H (mark 1 u) / (∑ v, H (mark 1 v))) := by
  refine ⟨?_, H, _, hr, hc, fun _ ↦ rfl, fun _ ↦ (mul_div_cancel₀ _ hc.ne').symm⟩
  rw [← sum_div, div_self hc.ne']

theorem Joint.nonempty [Nonempty J] :
    {z : (𝕁 → ℝ) × (𝕁 → ℝ) | Joint z.1 z.2}.Nonempty := by
  let x : J := Classical.arbitrary _
  obtain ⟨H, hr⟩ := Realized.nonempty (J := Option J)
  obtain ⟨H', r, hr', he⟩ := Realized.add_pair hr none (some x) (s := 1) zero_le_one le_rfl
  let p := pairCharge none (some x)
  have hc : 0 < H p + 1 := by linarith only [(Realized.bounds hr).1.1 p]
  have h₀ := he 0
  rw [hr.1, hr'.1, mul_one, one_mul, zero_add, add_comm] at h₀
  have hp := he p
  change H p + 1 * H (p + p) = r * H' p at hp
  rw [twice, hr.1, one_mul] at hp
  have hh : 0 < H' (mark 1 (Pi.single x 1)) := by
    rw [mark_source]
    exact pos_of_mul_pos_right (hp ▸ hc) (h₀ ▸ hc.le)
  have hs := sum_pos' (fun u _ ↦ hr'.bounds.1.1 (mark 1 u))
    ⟨_, mem_univ _, hh⟩
  exact ⟨(_, _), normalize hr' hs⟩

private theorem Joint.step (hj : Joint h g) (G : Module.End ℝ (𝕁 → ℝ))
    (hpos : 0 < ∑ u, (g + s • G g) u)
    (hG : ∀ F : (Option J → ZMod 2) → ℝ, Realized F →
       ∃ F' r, Realized F' ∧ 0 < r ∧ ∀ z u,
         F (mark z u) + s * G (fun v ↦ F (mark z v)) u = r * F' (mark z u)) :
    ∃ h' g', Joint h' g' ∧ ∃ c d : ℝ, h + s • G h = c • h' ∧ g + s • G g = d • g' := by
  obtain ⟨_, F, c, hr, hc, h₀, h₁⟩ := hj
  obtain ⟨F', r, hr', hrp, he⟩ := hG F hr
  let h' := fun u ↦ F' (mark 0 u)
  let d := ∑ u, (g + s • G g) u
  let g' := fun u ↦ (g + s • G g) u / d
  have hgp : g + s • G g = d • g' := funext fun _ ↦ (mul_div_cancel₀ _ hpos.ne').symm
  have hhp : h + s • G h = r • h' := by
    funext u
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h', h₀] using he 0 u
  refine ⟨h', g', ⟨?_, F', c * d / r, hr', div_pos (mul_pos hc hpos) hrp, fun _ ↦
    rfl, ?_⟩, r, d, hhp, hgp⟩
  · unfold g'
    rw [← sum_div]
    exact div_self hpos.ne'
  intro u
  have hw : (fun v ↦ F (mark 1 v)) = c • g := funext h₁
  have ht := he 1 u
  rw [h₁, hw, map_smul, Pi.smul_apply, smul_eq_mul] at ht
  have hd : g u + s * G g u = d * g' u := congrFun hgp u
  rw [div_mul_eq_mul_div, eq_div_iff hrp.ne']
  linarith only [ht, congrArg (c * ·) hd]

theorem Joint.shift (hj : Joint h g) (x y : J) (hs : 0 < s) (hs' : s < 1) :
    let G := shiftStep (pairCharge x y)
    ∃ h' g', Joint h' g' ∧ ∃ c d : ℝ, h + s • G h = c • h' ∧ g + s • G g = d • g' := by
  let p := pairCharge x y
  refine hj.step (shiftStep p) ?_ ?_
  · change 0 < ∑ u, (g u + s * g (u + p))
    rw [sum_add_distrib, ← mul_sum, sum_shift, hj.1]
    positivity
  intro F hF
  obtain ⟨F', r, hr, he⟩ := hF.add_pair (some x) (some y) hs.le hs'.le
  have hrp : 0 < r := by
    have h₀ := he 0
    rw [hF.1, hr.1, mul_one] at h₀
    rw [← h₀]
    exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hs.le (hF.bounds.1.1 _))
  refine ⟨F', r, hr, hrp, fun z u ↦ ?_⟩
  have ht := he (mark z u)
  rw [← mark_pair, mark_add, add_zero] at ht
  exact ht

theorem Joint.sign (hj : Joint h g) (x : J) (hs : 0 < s) (hs' : s < 1) :
    let G := signStep x
    ∃ h' g', Joint h' g' ∧ ∃ c d : ℝ, h + s • G h = c • h' ∧ g + s • G g = d • g' := by
  refine hj.step (signStep x) ?_ ?_
  · have hs₀ : 0 < ∑ u, (1 - s) * g u := by
      rw [← mul_sum, hj.1, mul_one]
      exact sub_pos.mpr hs'
    refine hs₀.trans_le (sum_le_sum fun u _ ↦ ?_)
    change (1 - s) * g u ≤ g u + s * ((if u x = 0 then 1 else -1) * g u)
    split_ifs <;> linarith only [mul_nonneg hs.le (hj.ratios.1 u)]
  intro F hF
  obtain ⟨F', r, hr, he⟩ := hF.move (some x) hs.le hs'.le
  have hrp : 0 < r := by
    have h₀ := he 0
    simp only [Pi.zero_apply, ite_true, hF.1, hr.1, mul_one] at h₀
    rw [← h₀]
    positivity
  exact ⟨F', r, hr, hrp, fun z u ↦ he (mark z u)⟩

end LGT.Ising.Boundary
