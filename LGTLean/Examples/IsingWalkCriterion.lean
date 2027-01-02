/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingSusceptibility
import LGTLean.Net.AnisotropicWalk
import LGTLean.Net.IsingSelfAvoidance

/-!
# An interval of the square-lattice Ising criterion from self-avoidance

A path which comes back to the column it has just left cannot use the part
of that column already traversed. Applying `anisotropicWalk_le` to the
high-temperature expansion bounds the susceptibility divided by the number
of time steps per unit time. Failure of the finite criterion would force
this quotient to grow at least linearly with the spatial side.

The normalization is that of `docs/conjectures/z2_phase_diagram.md`,
Section 1, with `b = 2 |β|`. We have `u/(1-w) → a/(2b)`, where `u` and `w`
are the weights of a single step in space and time, respectively.
-/

open Filter Finset

noncomputable section

namespace LGT.Ising

open GroupElement

/-- On a torus, the only links leaving a singleton are among its forward and
backward links. The inequality allows sides of length one. -/
theorem sum_leaving_singleton_le {ι : Type*} [DecidableEq ι] [Fintype ι]
    {M : ι → ℕ} [∀ i, NeZero (M i)] (x : Box M)
    {t : ι → ℝ} (ht : ∀ i, 0 ≤ t i) {G : Box M → ℝ} (hG : ∀ y, 0 ≤ G y) :
    ∑ e ∈ leaving (bsrc M) (bdst M) {x}, t e.2 * G (outEnd (bsrc M) (bdst M) {x} e) ≤
      ∑ i, t i * (G (x + Pi.single i 1) + G (x - Pi.single i 1)) := by
  classical
  rw [leaving, sum_filter, Fintype.sum_prod_type_right]
  refine sum_le_sum fun i _ ↦ ?_
  let d : Box M := Pi.single i 1
  have hh : ∀ y : Box M,
      (if ¬(y ∈ ({x} : Finset (Box M)) ↔ y + d ∈ ({x} : Finset (Box M))) then
        t i * G (if y ∈ ({x} : Finset (Box M)) then y + d else y) else 0) ≤
      (if y = x then t i * G (x + d) else 0) +
        if y = x - d then t i * G (x - d) else 0 := by
    intro y
    simp only [mem_singleton, eq_sub_iff_add_eq]
    by_cases h : y = x
    · subst y
      by_cases h' : x + d = x
      · simp [h', add_nonneg (mul_nonneg (ht _) (hG _)) (mul_nonneg (ht _) (hG _))]
      · simp [h']
    · by_cases h' : y + d = x
      · have hy : y = x - d := eq_sub_iff_add_eq.mpr h'
        simp [h, h', ← hy]
      · simp [h, h']
  refine (sum_le_sum (s := univ) (fun y _ ↦ hh y)).trans_eq ?_
  rw [sum_add_distrib, sum_ite_eq', sum_ite_eq', ite_eq_left (mem_univ _),
    ite_eq_left (mem_univ _), mul_add]

/-- A bound on the torus, uniform in all three side lengths. The gain over
summing freely along one column comes from the prohibition of returns recorded in
`anisotropicWalk_le`. -/
theorem susceptibility_walk_le {l N : ℕ} [NeZero l] [NeZero N] {w K : ℝ}
    (hw : 999 / 1000 ≤ w) (h1 : w < 1) (hK : 0 ≤ K)
    (hu : Real.tanh K ≤ 86 / 625 * (1 - w)) (x : Box (sides l N)) :
    (1 - w) * susceptibility l N w K x ≤ 2100 := by
  let M := sides l N
  let t := spaceTime (Real.tanh K) w
  let W := restrictedSusceptibility (bsrc M) (bdst M) (dirCoupling M t)
  let s : Fin 2 × Bool → Box M := fun i ↦
    if i.2 then Pi.single (some i.1) 1 else -Pi.single (some i.1) 1
  have hs : ∀ i, ∃ j, s j = -s i := by
    rintro ⟨i, b⟩
    exact ⟨(i, !b), by cases b <;> simp [s]⟩
  have ht : ∀ i, 0 ≤ t i := fun i ↦ (spaceTime_mem (by linarith) h1 hK i).1
  have hd : ∀ e, 0 ≤ dirCoupling M t e := fun e ↦ ht e.2
  have hW : ∀ A y, 0 ≤ W A y := restrictedSusceptibility_nonneg hd
  rw [susceptibility, ← restrictedSusceptibility_univ]
  refine anisotropicWalk_le (t := Pi.single none 1) hw h1.le hu (by decide) hs hW
    (fun _ _ h ↦ restrictedSusceptibility_eq_zero h) (fun A y ↦ ?_) _ x
  refine (restrictedSusceptibility_le hd A y).trans ?_
  refine (add_le_add le_rfl (sum_leaving_singleton_le y ht (hW (A.erase y)))).trans_eq ?_
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool, s, t, spaceTime,
    Bool.false_eq_true, ite_false, ite_true, ← sub_eq_add_neg, ← mul_sum, add_assoc]

theorem tendsto_stepTime (b : ℝ) :
    Tendsto (stepTime b) atTop (nhds 1) := by
  have ht : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  change Tendsto (fun m : ℕ ↦ Real.exp (-(2 * (b / (m + 1))))) atTop (nhds 1)
  simpa only [Function.comp_def, mul_zero, neg_zero, Real.exp_zero] using
    (Real.continuous_exp.tendsto _).comp (((ht.const_div_atTop b).const_mul 2).neg)

/-- The time weight lost per unit time is at least `2b` times the time weight. -/
theorem stepTime_mul_le (b : ℝ) (m : ℕ) :
    2 * b * stepTime b m ≤ (1 - stepTime b m) * (m + 1) := by
  let r := 2 * (b / (m + 1))
  have h : (r + 1) * Real.exp (-r) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp r)
      (Real.exp_pos (-r)).le).trans_eq ?_
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hr : r * ((m : ℝ) + 1) = 2 * b := by unfold r; field_simp
  change 2 * b * Real.exp (-r) ≤ (1 - Real.exp (-r)) * _
  rw [← hr]
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (m : ℝ) + 1)]

/-- The susceptibility bound is linear in the number of time steps per unit time,
with no dependence on the lengths of any of the three circles. -/
theorem eventually_susceptibility_walk_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a < 172 / 625 * b) :
    ∀ᶠ m : ℕ in atTop, ∀ {l N : ℕ} [NeZero l] [NeZero N] (x : Box (sides l N)),
      b * susceptibility l N (stepTime b m) (a / (m + 1)) x ≤ 2100 * (m + 1) := by
  have ha' : a < 172 / 625 * b * 1 := by simpa
  filter_upwards [(tendsto_stepTime b).eventually_const_lt (by norm_num : (999 : ℝ) / 1000 < 1),
    ((tendsto_stepTime b).const_mul _).eventually_const_lt ha'] with m hm hma
  intro l N _ _ x
  have hm0 : 0 < (m : ℝ) + 1 := by positivity
  have hk : 0 ≤ a / (m + 1) := by positivity
  have h1 := stepTime_lt_one hb m
  have hr := stepTime_mul_le b m
  have hu : Real.tanh (a / (m + 1)) ≤ 86 / 625 * (1 - stepTime b m) := by
    refine (tanh_le_self hk).trans ((div_le_iff₀ hm0).mpr ?_)
    linarith
  have h := susceptibility_walk_le hm.le h1 hk hu x
  have hmul : b ≤ (1 - stepTime b m) * (m + 1) := by nlinarith
  by_cases hs : 0 ≤ susceptibility l N (stepTime b m) (a / (m + 1)) x
  · exact (mul_le_mul_of_nonneg_right hmul hs).trans
      ((mul_right_comm _ _ _).le.trans (mul_le_mul_of_nonneg_right h hm0.le))
  · exact (mul_nonpos_of_nonneg_of_nonpos hb.le (le_of_not_ge hs)).trans (by positivity)

end LGT.Ising

namespace LGT.GroupElement

open Ising

/-- The finite criterion of `docs/conjectures/z2_phase_diagram.md`, Section 1,
holds throughout `a < (344/625)|β|`. -/
theorem hasFiniteCriterion_of_walk {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (hab : a < 344 / 625 * |β|) : HasFiniteCriterion a β := by
  let b := -(2 * β)
  have hb : 0 < b := by unfold b; linarith
  have hab' : a < 172 / 625 * b := by
    rw [abs_of_neg hβ] at hab
    unfold b
    linarith
  by_contra hno
  obtain ⟨k, hk⟩ := exists_nat_gt (2100 * (8 * a + 4) / b)
  let L := 2 * (k + 1)
  have : NeZero L := ⟨by unfold L; omega⟩
  obtain ⟨m, hm, x, hx⟩ := ((eventually_susceptibility_walk_le ha hb hab').and
    (exists_le_susceptibility ha hβ hno L L (by omega))).exists
  have ht := (mul_le_mul_of_nonneg_left hx hb.le).trans (hm x)
  rw [← mul_assoc, mul_comm b, mul_assoc, mul_comm (2100 : ℝ)] at ht
  have h := le_of_mul_le_mul_left ht (by positivity : 0 < (m : ℝ) + 1)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
  rw [div_lt_iff₀ hb] at hk
  have hk' : (k : ℝ) ≤ ((L / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show k ≤ L / 2 by unfold L; omega)
  nlinarith

end LGT.GroupElement
