/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Ordered

/-!
# Phase slips for convex costs on lifted angles

Assume only that the cost of a real angle is convex and even. Folding to
the principal branch makes a periodic cost. For `n` angles of total phase
`Φ`, the cheapest competing winding has absolute total `2π - |Φ|`.

A slip on `m` angles moves a total of `2π` at once. Below the critical
height every group of `m` angles has a sum strictly between `-π` and `π`.
Conversely one can slip at that height by placing `π` on the group. The
excess over the energy of the winding only decreases for larger twists.
The proof compares slopes of secants, including for nonsmooth costs.
-/

noncomputable section

open Finset Real Filter Topology

namespace LGT.AngleModel

/-- A cost on real lifts. Only its restriction to the principal interval
matters to the model. No strict convexity or normalization is imposed. -/
structure ConvexPhase (f : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ Set.univ f
  even : ∀ x, f (-x) = f x

/-- Cost of a uniform real lift of total `s` on `n` coordinates. -/
def uniformCost (f : ℝ → ℝ) (n s : ℝ) : ℝ := n * f (s / n)

/-- Energy of the first exit, when `m` coordinates carry a total of `π`. -/
def slipHeight (f : ℝ → ℝ) (n m Φ : ℝ) : ℝ :=
  uniformCost f m π + uniformCost f (n - m) (π - |Φ|)

/-- Excess over the least costly competing uniform winding. -/
def slipDepth (f : ℝ → ℝ) (n m Φ : ℝ) : ℝ :=
  slipHeight f n m Φ - uniformCost f n (2 * π - |Φ|)

/-- The periodic cost formed by taking the absolute principal angle. -/
def phaseCost (f : ℝ → ℝ) (z : Circle) : ℝ := f (arccos (z : ℂ).re)

theorem principal_angle (z : Circle) : arccos (z : ℂ).re = |(z : ℂ).arg| := by
  rw [← arccos_cos (abs_nonneg _) (Complex.abs_arg_le_pi z), cos_abs,
    Complex.cos_arg (Circle.coe_ne_zero _), Circle.norm_coe, div_one]

theorem principal_exp (t : ℝ) (ht : |t| ≤ π) :
    arccos (↑(Circle.exp t) : ℂ).re = |t| := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, ← cos_abs t, arccos_cos (abs_nonneg _) ht]

/-- A different representative of the total phase has absolute value
at least `2π - |Φ|`. -/
theorem winding_alternative {t Φ : ℝ} (h : Circle.exp t = Circle.exp Φ) :
    t = Φ ∨ 2 * π - |Φ| ≤ |t| := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h
  by_cases h₀ : k = 0
  · left
    simpa [h₀] using hk
  have h₁ : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs h₀
  have he : t - Φ = (k : ℝ) * (2 * π) := by linarith
  have hu := abs_sub t Φ
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at hu
  right
  linarith only [hu, le_mul_of_one_le_left (by positivity : 0 ≤ 2 * π) h₁]

/-- Amount placed on the slipping coordinates. If they already carry
at least half a turn in the uniform state, a direct slip suffices. -/
def slipShare (n m t : ℝ) : ℝ := max π (m * (t / n))

/-- Distribute prescribed partial sums uniformly on both halves of a cut. -/
def sharedLift {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) (s t : ℝ)
    (v : V) : ℝ :=
  if v ∈ S then s / #S else t / (Fintype.card V - (#S : ℝ))

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)

theorem sharedLift_cost (f : ℝ → ℝ) (s t : ℝ) :
    ∑ v, f (sharedLift S s t v) =
      uniformCost f #S s + uniformCost f (Fintype.card V - (#S : ℝ)) t := by
  rw [← sum_add_sum_compl S]
  rw [sum_congr rfl (fun i hi ↦ show f (sharedLift S s t i) = f (s / #S) by
      rw [sharedLift, ite_eq_left hi]),
    sum_congr (s₁ := Sᶜ) rfl (fun i hi ↦ show f (sharedLift S s t i) =
      f (t / (Fintype.card V - (#S : ℝ))) by rw [sharedLift, ite_eq_right (mem_compl.mp hi)])]
  simp only [sum_const, nsmul_eq_mul, card_compl, Nat.cast_sub (card_le_univ S), uniformCost]

theorem sum_sharedLift (hs : 0 < #S) (hn : #S < Fintype.card V) (s t : ℝ) :
    ∑ v, sharedLift S s t v = s + t := by
  have h₁ : (0 : ℝ) < #S := by exact_mod_cast hs
  have h₂ : (0 : ℝ) < Fintype.card V - (#S : ℝ) := sub_pos.mpr (by exact_mod_cast hn)
  have hh := sharedLift_cost S id s t
  simpa only [id, uniformCost, mul_div_cancel₀ _ h₁.ne', mul_div_cancel₀ _ h₂.ne'] using hh

end Finite

/-- Limiting slip cost after subtracting the one-sided linear part at
the origin. The correction is relevant for a cusp in the interaction. -/
def limitingDepth (f : ℝ → ℝ) (m : ℝ) : ℝ :=
  m * (f (π / m) - f 0) - π * derivWithin f (Set.Ioi 0) 0

namespace ConvexPhase

variable {f : ℝ → ℝ} {a b s t u v n m Φ : ℝ}

theorem continuous (h : ConvexPhase f) : Continuous f :=
  continuousOn_univ.mp (h.convex.continuousOn isOpen_univ)

theorem map_abs (h : ConvexPhase f) (a : ℝ) : f |a| = f a := by
  rcases le_total 0 a with ha | ha
  · rw [abs_of_nonneg ha]
  · rw [abs_of_nonpos ha, h.even]

theorem mono (h : ConvexPhase f) (hab : |a| ≤ |b|) : f a ≤ f b := by
  have hx : a ∈ Set.Icc (-|b|) |b| := abs_le.mp hab
  simpa only [h.even, h.map_abs, max_self] using
    h.convex.le_max_of_mem_Icc (Set.mem_univ _) (Set.mem_univ _) hx

theorem phaseCost_arg (h : ConvexPhase f) (z : Circle) : phaseCost f z = f (z : ℂ).arg := by
  rw [phaseCost, principal_angle, h.map_abs]

theorem phaseCost_exp (h : ConvexPhase f) (ht : |t| ≤ π) :
    phaseCost f (Circle.exp t) = f t := by
  rw [phaseCost, principal_exp _ ht, h.map_abs]

/-- The periodic action on the circle. -/
def action (hf : ConvexPhase f) : C(Circle, ℝ) :=
  ⟨phaseCost f, hf.continuous.comp
    (continuous_arccos.comp (Complex.continuous_re.comp continuous_subtypeVal))⟩

theorem action_one (hf : ConvexPhase f) : hf.action 1 = f 0 := by
  change phaseCost f 1 = f 0
  simp [phaseCost]

theorem action_neg_one (hf : ConvexPhase f) : hf.action (-1) = f π := by
  change phaseCost f (-1) = f π
  simp [phaseCost]

theorem action_nonneg (hf : ConvexPhase f) (h₀ : f 0 = 0) : 0 ≤ hf.action := fun z ↦
  h₀.symm.le.trans (hf.mono (by rw [abs_zero]; exact abs_nonneg _))

theorem action_deriv (hf : ConvexPhase f) (hd : HasDerivAt f 0 0) :
    HasDerivAt (fun t ↦ hf.action (Circle.exp t)) 0 0 := by
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr pi_pos) pi_pos] with t ht
  exact hf.phaseCost_exp (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)

theorem phaseCost_exp_le (h : ConvexPhase f) (t : ℝ) : phaseCost f (Circle.exp t) ≤ f t := by
  rcases le_total |t| π with ht | ht
  · exact (h.phaseCost_exp ht).le
  · rw [h.phaseCost_arg]
    exact h.mono ((Complex.abs_arg_le_pi _).trans ht)

theorem uniformCost_abs (h : ConvexPhase f) (n t : ℝ) :
    uniformCost f n |t| = uniformCost f n t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
  · rw [uniformCost, uniformCost, abs_of_nonpos ht, neg_div, h.even]

theorem uniformCost_mono (h : ConvexPhase f) (hn : 0 ≤ n) (hst : |s| ≤ |t|) :
    uniformCost f n s ≤ uniformCost f n t := by
  exact mul_le_mul_of_nonneg_left (h.mono (by
    rw [abs_div, abs_div]
    exact div_le_div_of_nonneg_right hst (abs_nonneg _))) hn

theorem uniformCost_le_sum (h : ConvexPhase f) {V : Type*} (I : Finset V) (θ : V → ℝ) :
    uniformCost f #I (∑ v ∈ I, θ v) ≤ ∑ v ∈ I, f (θ v) := by
  rcases I.eq_empty_or_nonempty with hI | hI
  · simp [uniformCost, hI]
  have hn : 0 < (#I : ℝ) := by exact_mod_cast card_pos.mpr hI
  have hj := h.convex.map_sum_le (t := I) (w := fun _ ↦ (#I : ℝ)⁻¹) (p := θ)
    (fun _ _ ↦ by positivity) (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn.ne'])
    (fun _ _ ↦ Set.mem_univ _)
  simp only [smul_eq_mul, inv_mul_eq_div, ← sum_div] at hj
  rw [uniformCost, mul_comm]
  exact (le_div_iff₀ hn).mp hj

theorem uniformCost_add (h : ConvexPhase f) (hm : 0 < m) (hn : m < n) (s t : ℝ) :
    uniformCost f n (s + t) ≤ uniformCost f m s + uniformCost f (n - m) t := by
  have hn' := hm.trans hn
  have hp := sub_pos.mpr hn
  have hj := h.convex.2 (Set.mem_univ (s / m)) (Set.mem_univ (t / (n - m)))
    (div_nonneg hm.le hn'.le) (div_nonneg hp.le hn'.le)
    (by rw [← add_div, add_sub_cancel, div_self hn'.ne'])
  simp only [smul_eq_mul] at hj
  rw [show m / n * (s / m) + (n - m) / n * (t / (n - m)) = (s + t) / n by
    field_simp] at hj
  refine (mul_le_mul_of_nonneg_left hj hn'.le).trans_eq ?_
  unfold uniformCost
  field_simp

theorem slipDepth_nonneg (h : ConvexPhase f) (hm : 0 < m) (hn : m < n) (Φ : ℝ) :
    0 ≤ slipDepth f n m Φ := by
  rw [slipDepth, sub_nonneg, slipHeight, show 2 * π - |Φ| = π + (π - |Φ|) by ring]
  exact h.uniformCost_add hm hn _ _

private theorem ordered_secants (h : ConvexPhase f) (hab : a < b) (hst : s < t)
    (has : a ≤ s) (hbt : b ≤ t) :
    (f b - f a) / (b - a) ≤ (f t - f s) / (t - s) := by
  have hat := hab.trans_le hbt
  refine (h.convex.secant_mono (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
    hab.ne' hat.ne' hbt).trans ?_
  have flip (x : ℝ) : (f x - f t) / (x - t) = (f t - f x) / (t - x) := by
    rw [← neg_div_neg_eq, neg_sub, neg_sub]
  simpa only [flip] using
    (h.convex.secant_mono (Set.mem_univ _) (Set.mem_univ _) (Set.mem_univ _)
      hat.ne hst.ne has)

private theorem increment (f : ℝ → ℝ) (hm : 0 < m) (hst : s < t) :
    uniformCost f m t - uniformCost f m s =
      (f (t / m) - f (s / m)) / (t / m - s / m) * (t - s) := by
  have hts := sub_pos.mpr hst
  rw [← sub_div]
  unfold uniformCost
  field_simp

/-- An equal increment of total angle costs more on the higher pair
of secant endpoints, even if the two group sizes are different. -/
theorem increment_le (h : ConvexPhase f) (hm : 0 < m) (hn : 0 < n)
    (hst : s ≤ t) (hd : t - s = v - u)
    (hs : s / m ≤ u / n) (ht : t / m ≤ v / n) :
    uniformCost f m t - uniformCost f m s ≤ uniformCost f n v - uniformCost f n u := by
  rcases hst.eq_or_lt with he | he
  · rw [he, show u = v by linarith only [he, hd]]
    simp
  have huv : u < v := by linarith only [hd, he]
  rw [increment f hm he, increment f hn huv, hd]
  exact mul_le_mul_of_nonneg_right
    (h.ordered_secants (div_lt_div_of_pos_right he hm)
      (div_lt_div_of_pos_right huv hn) hs ht) (sub_nonneg.mpr huv.le)

theorem uniformCost_min (h : ConvexPhase f) (hn : 0 ≤ n) (hΦ : |Φ| ≤ π)
    (he : Circle.exp t = Circle.exp Φ) : uniformCost f n Φ ≤ uniformCost f n t := by
  apply h.uniformCost_mono hn
  rcases winding_alternative he with rfl | hh
  · exact le_rfl
  · linarith

private theorem residual_le (hm : 0 < m) (hn : m < n) (ht : m * (t / n) ≤ π) :
    (t - π) / (n - m) ≤ t / n := by
  rw [div_le_div_iff₀ (sub_pos.mpr hn) (hm.trans hn)]
  rw [← mul_div_assoc, div_le_iff₀ (hm.trans hn)] at ht
  linarith only [ht]

private theorem first_le (hm : 0 < m) (hn : 2 * m ≤ n) (Φ : ℝ) :
    (2 * π - |Φ|) / n ≤ π / m := by
  rw [div_le_div_iff₀ (by linarith : 0 < n) hm]
  linarith only [mul_le_mul_of_nonneg_right hn pi_pos.le, mul_nonneg (abs_nonneg Φ) hm.le]

/-- A volume-independent upper bound on the excess for every background
phase. It also applies to tied ground states at `|Φ| = π`. -/
theorem slipDepth_le (h : ConvexPhase f) (hm : 0 < m) (hn : 2 * m ≤ n)
    (hΦ : |Φ| ≤ π) : slipDepth f n m Φ ≤ m * (f (π / m) - f 0) := by
  have hp : m < n := by linarith
  have hr := residual_le hm hp (t := 2 * π - |Φ|) (by
    rw [mul_comm, ← le_div_iff₀ hm]
    exact first_le hm hn _)
  rw [show 2 * π - |Φ| - π = π - |Φ| by ring] at hr
  have h₁ := h.mono (show |(π - |Φ|) / (n - m)| ≤ |(2 * π - |Φ|) / n| by
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr hΦ) (sub_nonneg.mpr hp.le))]
    exact hr.trans (le_abs_self _))
  have h₂ := h.mono (show |(0 : ℝ)| ≤ |(2 * π - |Φ|) / n| by
    rw [abs_zero]; exact abs_nonneg _)
  unfold slipDepth slipHeight uniformCost
  linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hp.le),
    mul_le_mul_of_nonneg_left h₂ hm.le]

/-- Jensen's inequality on each side of a cut forces this height as
soon as one side reaches a half turn. -/
theorem slipHeight_le (h : ConvexPhase f) (hm : 0 < m) (hn : 2 * m ≤ n)
    (hΦ : |Φ| ≤ π) (he : Circle.exp (s + t) = Circle.exp Φ) (hs : π ≤ |s|) :
    slipHeight f n m Φ ≤ uniformCost f m s + uniformCost f (n - m) t := by
  have hl : 0 < n - m := by linarith
  have hu : 2 * π - |Φ| ≤ |s| + |t| := by
    rcases winding_alternative he with he' | he'
    · have hh := abs_sub (s + t) t
      rw [add_sub_cancel_right, he'] at hh
      linarith
    · exact he'.trans (abs_add_le _ _)
  rw [slipHeight, ← h.uniformCost_abs m s, ← h.uniformCost_abs (n - m) t]
  rcases le_total (π - |Φ|) |t| with ht | ht
  · exact add_le_add (h.uniformCost_mono hm.le (by simpa [abs_of_pos pi_pos] using hs))
      (h.uniformCost_mono hl.le (by simpa [abs_of_nonneg (sub_nonneg.mpr hΦ)] using ht))
  let v := 2 * π - |Φ| - |t|
  have hv : π ≤ v := by unfold v; linarith
  have ha : (π - |Φ|) / (n - m) ≤ π / m := by
    rw [div_le_div_iff₀ hl hm]
    linarith only [mul_le_mul_of_nonneg_right hn pi_pos.le, mul_nonneg (abs_nonneg Φ) hm.le]
  have hi := h.increment_le hl hm ht
    (show π - |Φ| - |t| = v - π by unfold v; ring)
    ((div_le_div_of_nonneg_right ht hl.le).trans ha)
    (ha.trans (div_le_div_of_nonneg_right hv hm.le))
  have hh := h.uniformCost_mono hm.le (show |v| ≤ |(|s|)| by
    rw [abs_of_nonneg (pi_pos.le.trans hv), abs_abs]
    unfold v
    linarith only [hu])
  linarith only [hi, hh]

/-- The excess height of the proposed slip is largest at the first
competing winding. -/
theorem slipCost_le (h : ConvexPhase f) (hm : 0 < m) (hn : 2 * m ≤ n)
    (ht : 2 * π - |Φ| ≤ t) :
    uniformCost f m (slipShare n m t) + uniformCost f (n - m) (t - slipShare n m t) ≤
      uniformCost f n t + slipDepth f n m Φ := by
  have hp : m < n := by linarith
  have hl := sub_pos.mpr hp
  have hn' := hm.trans hp
  rcases le_total (m * (t / n)) π with hm' | hm'
  · rw [slipShare, max_eq_left hm']
    have hi := h.increment_le hl hn'
      (show 2 * π - |Φ| - π ≤ t - π by linarith)
      (show t - π - (2 * π - |Φ| - π) = t - (2 * π - |Φ|) by ring)
      (residual_le hm hp ((mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right ht hn'.le) hm.le).trans hm'))
      (residual_le hm hp hm')
    rw [show 2 * π - |Φ| - π = π - |Φ| by ring] at hi
    unfold slipDepth slipHeight
    linarith only [hi]
  · rw [slipShare, max_eq_right hm']
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (h.slipDepth_nonneg hm hp _))
    have hu : (t - m * (t / n)) / (n - m) = t / n := by field_simp
    unfold uniformCost
    rw [hu, mul_div_cancel_left₀ _ hm.ne']
    ring

section Finite

variable {V : Type*} [Fintype V] [DecidableEq V] {S : Finset V}

omit [DecidableEq V] in
/-- Below the critical height every subset of the prescribed size
carries a total strictly inside the principal interval. -/
theorem sum_lt_pi (h : ConvexPhase f) (hm : 0 < #S) (hn : 2 * #S ≤ Fintype.card V)
    (hΦ : |Φ| ≤ π) {θ : V → ℝ} (he : Circle.exp (∑ v, θ v) = Circle.exp Φ)
    (hθ : ∑ v, f (θ v) < slipHeight f (Fintype.card V) #S Φ) : |∑ v ∈ S, θ v| < π := by
  classical
  by_contra! hs
  rw [← sum_add_sum_compl S θ] at he
  have hh := h.slipHeight_le (m := #S) (n := Fintype.card V)
    (by exact_mod_cast hm) (by exact_mod_cast hn) hΦ he hs
  have hu := h.uniformCost_le_sum Sᶜ θ
  rw [card_compl, Nat.cast_sub (card_le_univ S)] at hu
  apply hθ.not_ge
  rw [← sum_add_sum_compl S]
  exact hh.trans (add_le_add (h.uniformCost_le_sum S θ) hu)

/-- Real lifts immediately before and after a slip, with an exact
relation on every coordinate. -/
theorem exists_slip (h : ConvexPhase f) (hm : 0 < #S) (hn : 2 * #S ≤ Fintype.card V)
    (ht : 2 * π - |Φ| ≤ t) :
    ∃ u v : V → ℝ, (∑ i, u i) = t ∧ (∑ i, v i) = t - 2 * π ∧
      (∀ i, v i = u i - if i ∈ S then 2 * π / #S else 0) ∧
      (∑ i, f (v i)) ≤ ∑ i, f (u i) ∧
      (∑ i, f (u i)) ≤ uniformCost f (Fintype.card V) t + slipDepth f (Fintype.card V) #S Φ := by
  have hp : #S < Fintype.card V := by omega
  let s := slipShare (Fintype.card V) #S t
  refine ⟨sharedLift S s (t - s), sharedLift S (s - 2 * π) (t - s), ?_, ?_, ?_, ?_, ?_⟩
  · rw [sum_sharedLift _ hm hp, add_sub_cancel]
  · rw [sum_sharedLift _ hm hp]
    ring
  · intro i
    by_cases hi : i ∈ S <;> simp [sharedLift, hi, sub_div]
  · rw [sharedLift_cost, sharedLift_cost]
    have hs : π ≤ s := le_max_left _ _
    have hu : |s - 2 * π| ≤ |s| := by
      rw [abs_of_nonneg (pi_pos.le.trans hs), abs_le]
      constructor <;> linarith [pi_pos]
    exact add_le_add (h.uniformCost_mono (by positivity) hu) le_rfl
  · rw [sharedLift_cost]
    exact h.slipCost_le (by exact_mod_cast hm) (by exact_mod_cast hn) ht

end Finite

/-- The zero background minimizes the depth, and a half turn maximizes it. -/
theorem slipDepth_mono (h : ConvexPhase f) (hm : 0 < m) (hn : 2 * m ≤ n)
    (hst : |s| ≤ |t|) : slipDepth f n m s ≤ slipDepth f n m t := by
  have hp : m < n := by linarith
  have hr (Φ : ℝ) : (π - |Φ|) / (n - m) ≤ (2 * π - |Φ|) / n := by
    have hu := residual_le hm hp (t := 2 * π - |Φ|) (by
      rw [mul_comm, ← le_div_iff₀ hm]
      exact first_le hm hn _)
    rwa [show 2 * π - |Φ| - π = π - |Φ| by ring] at hu
  have hi := h.increment_le (sub_pos.mpr hp) (hm.trans hp)
    (sub_le_sub_left hst π)
    (show π - |s| - (π - |t|) = 2 * π - |s| - (2 * π - |t|) by ring)
    (hr t) (hr s)
  unfold slipDepth slipHeight
  linarith only [hi]

/-- Adding the same capacity to two groups saves more energy in the
group with both larger total and larger average angle. -/
theorem capacity_increment_le (h : ConvexPhase f) (ha : 0 < a) (hb : 0 < b)
    {d : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s) (hst : s ≤ t) (hab : s / a ≤ t / b) :
    uniformCost f (b + d) t - uniformCost f b t ≤
      uniformCost f (a + d) s - uniformCost f a s := by
  rcases hd.eq_or_lt with he | he
  · subst d
    simp
  let r := s / (a + d)
  have hr : 0 ≤ r := div_nonneg hs (by positivity)
  have h₁ : r * (a + d) = s := div_mul_cancel₀ s (by positivity)
  have h₂ : r * (b + d) ≤ t := by
    rw [← le_div_iff₀ (by positivity : 0 < b + d)]
    unfold r
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_div_iff₀ ha hb] at hab
    linarith only [hab, mul_le_mul_of_nonneg_right hst hd]
  have h₃ : (s - d * r) / a = r := (div_eq_iff ha.ne').mpr (by linarith only [h₁])
  have h₄ : (s - d * r) / a ≤ (t - d * r) / b := by
    rw [h₃, le_div_iff₀ hb]
    linarith only [h₂]
  have hi := h.increment_le ha hb (sub_le_self s (mul_nonneg hd hr))
    (show s - (s - d * r) = t - (t - d * r) by ring) h₄ hab
  have hu := h.uniformCost_add he (show d < b + d by linarith) (d * r) (t - d * r)
  rw [add_sub_cancel, add_sub_cancel_right] at hu
  have heq : uniformCost f (a + d) s =
      uniformCost f d (d * r) + uniformCost f a (s - d * r) := by
    unfold uniformCost
    rw [mul_div_cancel_left₀ _ he.ne', h₃, add_mul, add_comm]
  linarith only [hi, hu, heq]

/-- At fixed background and slip size, the barrier increases with volume. -/
theorem slipDepth_mono_volume (h : ConvexPhase f) (hm : 0 < m) (hn : 2 * m ≤ n)
    (hΦ : |Φ| ≤ π) (hna : n ≤ a) : slipDepth f n m Φ ≤ slipDepth f a m Φ := by
  have ht : 0 < n - m := by linarith
  have hp : 0 < n := by linarith
  have hr : (π - |Φ|) / (n - m) ≤ (2 * π - |Φ|) / n := by
    rw [div_le_div_iff₀ ht hp]
    linarith only [mul_nonneg (abs_nonneg Φ) hm.le,
      mul_le_mul_of_nonneg_right hn pi_pos.le]
  have hg := h.capacity_increment_le ht hp (sub_nonneg.mpr hna) (sub_nonneg.mpr hΦ)
    (show π - |Φ| ≤ 2 * π - |Φ| by linarith [pi_pos]) hr
  rw [add_sub_cancel, show n - m + (a - n) = a - m by ring] at hg
  unfold slipDepth slipHeight
  linarith only [hg]

/-- The maximal barrier up to the volume cap occurs at the cap and
total phase `π`. Both parameters are allowed to vary simultaneously. -/
theorem slipDepth_le_cap (h : ConvexPhase f) (hm : 0 < m) (hn : 2 * m ≤ n)
    (hΦ : |Φ| ≤ π) (hna : n ≤ a) : slipDepth f n m Φ ≤ slipDepth f a m π :=
  (h.slipDepth_mono_volume hm hn hΦ hna).trans
    (h.slipDepth_mono hm (hn.trans hna) (by simpa [abs_of_pos pi_pos] using hΦ))

/-- Sharp volume- and background-independent bounds on the difference
of barriers for two slip sizes. The lower endpoint occurs at `n = 2b`
and total phase zero. Every volume attains the upper endpoint at `π`. -/
theorem slipDepth_separation (h : ConvexPhase f) (hm : 0 < m) (hb : m ≤ b)
    (hn : 2 * b ≤ n) (hΦ : |Φ| ≤ π) :
    uniformCost f m π + uniformCost f (2 * b - m) π - 2 * uniformCost f b π ≤
        slipDepth f n m Φ - slipDepth f n b Φ ∧
      slipDepth f n m Φ - slipDepth f n b Φ ≤ limitingDepth f m - limitingDepth f b := by
  have hp : 0 < b := hm.trans_le hb
  have h₁ : 0 < n - b := by linarith
  have h₂ : 0 < n - m := by linarith
  have hs := sub_nonneg.mpr hΦ
  have he : (π - |Φ|) / (n - m) ≤ (π - |Φ|) / (n - b) :=
    div_le_div_of_nonneg_left hs h₁ (sub_le_sub_left hb _)
  have hi := h.increment_le h₂ h₁ hs
    (show π - |Φ| - 0 = π - |Φ| - 0 from rfl) (by simp) he
  have hj := h.increment_le h₂ h₁ (sub_le_self π (abs_nonneg Φ))
    (show π - (π - |Φ|) = π - (π - |Φ|) from rfl)
    he (div_le_div_of_nonneg_left pi_pos.le h₁ (sub_le_sub_left hb _))
  have hk := h.capacity_increment_le h₁ hp (sub_nonneg.mpr hb) pi_pos.le le_rfl
    (div_le_div_of_nonneg_left pi_pos.le hp (by linarith))
  rw [show b + (b - m) = 2 * b - m by ring, show n - b + (b - m) = n - m by ring] at hk
  unfold slipDepth slipHeight
  constructor
  · linarith only [hj, hk]
  · simp only [uniformCost, zero_div] at hi
    unfold limitingDepth uniformCost
    linarith only [hi]

/-- Moving a larger set of phases at once lowers the depth. -/
theorem slipDepth_anti_size (h : ConvexPhase f) (hm : 0 < m) (hb : m ≤ b)
    (hn : 2 * b ≤ n) (hΦ : |Φ| ≤ π) : slipDepth f n b Φ ≤ slipDepth f n m Φ := by
  have hp := hm.trans_le hb
  have h' := h.uniformCost_add hm (show m < 2 * b by linarith) π π
  rw [show uniformCost f (2 * b) (π + π) = 2 * uniformCost f b π by
    unfold uniformCost
    rw [← two_mul, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc]] at h'
  linarith only [h', (h.slipDepth_separation hm hb hn hΦ).1]

/-- A strict Jensen gap implies a uniform separation between the two
dynamics. Only the interval containing the two endpoint averages needs
strict convexity. -/
theorem slipDepth_strict (h : ConvexPhase f) (hm : 0 < m) (hb : m < b)
    (hn : 2 * b ≤ n) (hΦ : |Φ| ≤ π)
    (hc : StrictConvexOn ℝ (Set.Icc (π / (2 * b - m)) (π / m)) f) :
    0 < uniformCost f m π + uniformCost f (2 * b - m) π - 2 * uniformCost f b π ∧
      slipDepth f n b Φ < slipDepth f n m Φ := by
  have hp := hm.trans hb
  have ht : 0 < 2 * b - m := by linarith
  have hl : π / (2 * b - m) < π / m :=
    div_lt_div_of_pos_left pi_pos hm (by linarith)
  have hj := hc.2 (Set.right_mem_Icc.mpr hl.le) (Set.left_mem_Icc.mpr hl.le) hl.ne'
    (show 0 < m / (2 * b) by positivity) (show 0 < (2 * b - m) / (2 * b) by positivity)
    (by rw [← add_div, add_sub_cancel, div_self (by positivity)])
  simp only [smul_eq_mul] at hj
  rw [show m / (2 * b) * (π / m) + (2 * b - m) / (2 * b) * (π / (2 * b - m)) = π / b by
    field_simp; ring] at hj
  have hpos : 0 < uniformCost f m π + uniformCost f (2 * b - m) π -
      2 * uniformCost f b π := by
    have := mul_lt_mul_of_pos_left hj (show 0 < 2 * b by positivity)
    unfold uniformCost
    field_simp at this
    linarith
  exact ⟨hpos, sub_pos.mp (hpos.trans_le (h.slipDepth_separation hm hb.le hn hΦ).1)⟩

theorem slipDepth_separation_endpoints (f : ℝ → ℝ) (m b n : ℝ) :
    slipDepth f (2 * b) m 0 - slipDepth f (2 * b) b 0 =
        uniformCost f m π + uniformCost f (2 * b - m) π - 2 * uniformCost f b π ∧
      slipDepth f n m π - slipDepth f n b π = limitingDepth f m - limitingDepth f b := by
  unfold slipDepth slipHeight
  constructor
  · rw [abs_zero, sub_zero, show 2 * b - b = b by ring]
    ring
  · rw [abs_of_pos pi_pos, sub_self]
    simp only [limitingDepth, uniformCost, zero_div]
    ring

private theorem slope_cost (f : ℝ → ℝ) (hn : 0 < n) (ht : 0 < t) :
    uniformCost f n t = n * f 0 + t * slope f 0 (t / n) := by
  rw [uniformCost, slope_def_field, sub_zero]
  field_simp
  ring

private theorem tangent_le (h : ConvexPhase f) (hn : 0 < n) (ht : 0 < t) :
    n * f 0 + t * derivWithin f (Set.Ioi 0) 0 ≤ uniformCost f n t := by
  rw [slope_cost _ hn ht]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (h.convex.rightDeriv_le_slope_of_mem_interior (by simp)
      (Set.mem_univ _) (div_pos ht hn)) ht.le)

/-- A uniform error bound, independent of the total phase. -/
theorem slipDepth_bounds (h : ConvexPhase f) (hm : 0 < m) (hn : 2 * m ≤ n)
    (hΦ : |Φ| ≤ π) :
    limitingDepth f m - 2 * π * (slope f 0 (2 * π / n) - derivWithin f (Set.Ioi 0) 0) ≤
      slipDepth f n m Φ ∧ slipDepth f n m Φ ≤ limitingDepth f m := by
  have hn' : 0 < n := by linarith
  constructor
  · refine le_trans ?_ (h.slipDepth_mono hm hn (s := 0) (by simp))
    rw [slipDepth, slipHeight, abs_zero, sub_zero, sub_zero,
      slope_cost f hn' (by positivity : 0 < 2 * π)]
    unfold limitingDepth
    rw [uniformCost]
    linarith only [h.tangent_le (show 0 < n - m by linarith) pi_pos]
  · refine (h.slipDepth_mono hm hn (t := π) (by simpa [abs_of_pos pi_pos] using hΦ)).trans ?_
    rw [slipDepth, slipHeight, abs_of_pos pi_pos, sub_self, show 2 * π - π = π by ring,
      uniformCost, uniformCost, zero_div, limitingDepth]
    linarith only [h.tangent_le hn' pi_pos]

/-- Thermodynamic limit of the *geometric depth*, uniformly in the
background phase. The temperature limit needed for the rates at fixed
size is a separate statement. -/
theorem tendsto_slipDepth (h : ConvexPhase f) (hm : 0 < m)
    {ι : Type*} {l : Filter ι} {N φ : ι → ℝ}
    (hn : Tendsto N l atTop) (hΦ : ∀ᶠ i in l, |φ i| ≤ π) :
    Tendsto (fun i ↦ slipDepth f (N i) m (φ i)) l (𝓝 (limitingDepth f m)) := by
  have ht : Tendsto (fun i ↦ 2 * π / N i) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hn.const_div_atTop _, ?_⟩
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    exact div_pos (by positivity : 0 < 2 * π) hi
  have hs := (hasDerivWithinAt_iff_tendsto_slope' (Set.self_notMem_Ioi (a := (0 : ℝ)))).mp
    (h.convex.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))
  have hl := (((hs.comp ht).sub_const (derivWithin f (Set.Ioi 0) 0)).const_mul
    (2 * π)).const_sub (limitingDepth f m)
  rw [sub_self, mul_zero, sub_zero] at hl
  have he := (hn.eventually (eventually_ge_atTop (2 * m))).and hΦ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
    (he.mono fun _ hh ↦ (h.slipDepth_bounds hm hh.1 hh.2).1)
    (he.mono fun _ hh ↦ (h.slipDepth_bounds hm hh.1 hh.2).2)

end ConvexPhase

end LGT.AngleModel
