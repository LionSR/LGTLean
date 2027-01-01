/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryGauss

/-!
# A uniform energy cost for a violation of the Gauss law

On the square torus every eigenstate of the *unpenalized* projection Hamiltonian
within the stated interval above the ground energy is physical. The estimate
holds for every finite group and in particular at the large-order corner. A
non-invariant real eigenfunction gives a difference of two translates that takes
both signs on a vertex orbit. Use `IsTop.gap_of_local_sign` on its four links.
-/

open Finset Function

noncomputable section

namespace LGT.GroupElement

open LinkPotential TorusDensity HistoryCells

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

local notation "V" => ZMod L × ZMod L
local notation "Link" => V × Bool
local notation "State" => PureState ℂ G V Link
local notation "T" => gaugeAct (Λ := squareTorus L)

/-- A positive threshold independent of the side length. At fixed `a/q`, this
decays like `b⁻³` at large magnetic coupling. -/
def chargeCost (q : ℕ) (a b : ℝ) : ℝ :=
  (a / q + 2 * b) * (a / q / (2 * (a / q + 2 * b))) ^ 4 / 2

variable {a b μ l : ℝ}

theorem chargeCost_pos {q : ℕ} (hq : 0 < q) (ha : 0 < a) (hb : 0 ≤ b) :
    0 < chargeCost q a b := by unfold chargeCost; positivity

omit [DecidableEq G] in
private theorem eq_of_lt_chargeCost {u f : (Link → G) → ℝ}
    (hu : IsTop a (fun x ↦ b * flatNumber L x) l u)
    (hL : 2 ≤ L) (ha : 0 < a) (hb : 0 ≤ b)
    (hf : ∀ x, op a (fun y ↦ b * flatNumber L y) f x = μ * f x)
    (hgap : l - μ < chargeCost (Fintype.card G) a b)
    (k : V → G) (x : Link → G) : f (T k x) = f x := by
  classical
  let U := fun z : Link → G ↦ b * flatNumber L z
  have hU (z i y) : U (update z i y) - U z ≤ 2 * b := by
    have h := flatNumber_update hL z i y
    unfold U
    rw [← mul_sub, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hb
  have hfixed (g : V → G) (z) : u (T g z) = u z := by
    let σ : Equiv.Perm (Link → G) := {
      toFun := T g
      invFun := T g⁻¹
      left_inv := fun _ ↦ by simp [gaugeAct_gaugeAct, gaugeAct_one]
      right_inv := fun _ ↦ by simp [gaugeAct_gaugeAct, gaugeAct_one] }
    exact congrFun (hu.perm_eq ha σ fun t ↦ funext (op_gaugeAct a b t g)) z
  have hlocal (v : V) (g : G) (w : Link → G) : f (T (Pi.mulSingle v g) w) ≤ f w := by
    by_contra! h
    let t := fun j : G ↦ T (Pi.mulSingle v j)
    let d := fun z ↦ f (t g z) - f z
    have hd (z) : op a U d z = μ * d z := by
      have h1 : op a U d z = op a U (fun y ↦ f (t g y)) z - op a U f z := by
        simp only [op, VariableRates.op, d, mean, sum_sub_distrib, mul_sub]
        ring
      rw [h1]
      unfold U t
      rw [op_gaugeAct, hf, hf, ← mul_sub]
    have hs (z) : ∃ y, u y = u z ∧ d y ≤ 0 ∧ ∃ s : Finset Link, #s ≤ 4 ∧
        ∀ i ∉ s, z i = y i := by
      obtain ⟨j, hj⟩ := Finite.exists_max fun j ↦ f (t j z)
      refine ⟨t j z, hfixed _ _, sub_nonpos.mpr ?_, star_support v j z⟩
      simpa only [t, gaugeAct_gaugeAct, Pi.mulSingle_mul] using hj (g * j)
    let c := a / Fintype.card G + 2 * b
    have hc : 0 < c := by unfold c; positivity
    apply hgap.not_ge
    apply hu.gap_of_local_sign ha (by positivity) hU hd ⟨w, sub_pos.mpr h⟩ hs hc
    · positivity
    · rw [div_le_iff₀ (by positivity)]
      linarith [show 0 < a / Fintype.card G by positivity]
    · change a / Fintype.card G / (2 * c) * (c + c) ≤ a / Fintype.card G
      rw [← two_mul, div_mul_cancel₀ _ (by positivity)]
  have he (v : V) (g : G) (z) : f (T (Pi.mulSingle v g) z) = f z := by
    refine le_antisymm (hlocal _ _ _) ?_
    simpa [gaugeAct_gaugeAct, ← Pi.mulSingle_mul, gaugeAct_one] using
      hlocal v g⁻¹ (T (Pi.mulSingle v g) z)
  let Z := fun j : V → G ↦ f (T j x)
  have hz (j v g) : Z j - Z (update j v g) ≤ 0 := by
    have h : Pi.mulSingle v (g * (j v)⁻¹) * j = update j v g := by
      funext i
      by_cases hi : i = v
      · subst i; simp
      · simp [hi]
    rw [← h]
    unfold Z
    rw [← gaugeAct_gaugeAct, he, sub_self]
  have hw (j j') : Z j ≤ Z j' := sub_nonpos.mp (by
    simpa only [mul_zero] using TransferMixing.sub_le_card_mul hz j j')
  simpa only [Z, gaugeAct_one] using le_antisymm (hw k 1) (hw 1 k)


/-- **Uniform charge gap without a penalty.** At any coupling, also on the
transition ray, every eigenstate below this threshold satisfies the Gauss law.
There is no commutativity or large-order hypothesis. -/
theorem IsGroundState.physical_of_lt_chargeCost {φ ψ : State} {E₀ E : ℝ}
    (h : IsGroundState a b E₀ φ) (hL : 2 ≤ L) (ha : 0 < a) (hb : 0 ≤ b)
    (hψ : torusProjectionHamiltonian G L a b ψ = (E : ℂ) • ψ)
    (hE : E - E₀ < chargeCost (Fintype.card G) a b) : ψ ∈ torusPhysical G L := by
  obtain ⟨u, hu⟩ := h.isTop ha
  obtain ⟨hr, hi⟩ := waveEigen_re_im hψ
  rw [mem_torusPhysical_iff]
  intro k x
  exact Complex.ext (eq_of_lt_chargeCost hu hL ha hb hr (by linarith only [hE]) k x)
    (eq_of_lt_chargeCost hu hL ha hb hi (by linarith only [hE]) k x)

end LGT.GroupElement

end
