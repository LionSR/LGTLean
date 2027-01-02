/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.JointBounds
import LGTLean.Examples.IsingBoundary.MomentAction

/-!
# Small steps of the Ising evolution acting on both columns

Let `J` be a finite set and add to it one auxiliary vertex `∗`. In a finite zero-field ferromagnetic
Ising model that contains `J` and `∗`, let `h(u) = ⟨∏_{x ∈ u} σ_x⟩` and let `g(u)` be the multiple
of `⟨σ_∗ ∏_{x ∈ u} σ_x⟩` with `∑_u g(u) = 1`, for subsets `u` of `J`, written as functions
`J → ZMod 2`. Then `h` vanishes at sets with an odd number of elements and `g` at sets with an even
number; they are called the even and the odd column. `Joint h g` says that `h` and `g` arise in this
way, which requires the unnormalized `g` to be nonzero.

Minus the transverse-field Ising Hamiltonian is, in the basis of spin products, a combination of the
translations `(shiftStep p f) u = f (u + p)` by pairs `p = {x, y}` and of the multiplications
`(signStep x f) u = (−1)^{u x} f u`. For `0 < s < 1` and `G` one of these operators, `1 + s G` is
realized by adding a bond to the graph. This changes `h` and `g` in the same graph, so the pair
`(h + s G h, g + s G g)` consists of multiples of the two columns of a new pair. This is the
hypothesis of the theorem that gives a simultaneous pair of eigenvectors.

## Main results

* `LGT.Ising.Boundary.Joint.nonempty`: there are pairs of columns if `J` is nonempty.
* `LGT.Ising.Boundary.Joint.shift`, `LGT.Ising.Boundary.Joint.sign`: stability under the two kinds
  of steps.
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

/-- For a nonempty set `J` there is a pair of an even and an odd column. -/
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

/-- For `0 < s < 1` and a pair `p = {x, y}`, the functions `u ↦ h(u) + s h(u + p)` and
`u ↦ g(u) + s g(u + p)` are multiples of the two columns of one Ising graph. -/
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

/-- For `0 < s < 1` and `x ∈ J`, the functions `u ↦ (1 + s (−1)^{u x}) h(u)` and
`u ↦ (1 + s (−1)^{u x}) g(u)` are multiples of the two columns of one Ising graph. -/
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
