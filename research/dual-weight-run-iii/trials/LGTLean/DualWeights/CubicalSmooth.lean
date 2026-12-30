/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.DualWeights.CubicalCounts

/-!
# Independent smoothings at the ends of a link

To study the large-rank exponent, temporarily allow the states at the
two ends of a link to differ. The contraction is still nonnegative since
it is a product of the same nonnegative vertex tensors.

Summing over all subsets of a fixed set of marked ends replaces `X` and
`N Y - X` by their sum `N Y` on those ends. The cumulative sum is thus
one power of `N`, computable by tracing disjoint color loops.
-/

open Finset LGT.LoopPolynomial
open scoped ComplexOrder

noncomputable section

namespace LGT.DualWeights.Cubical

variable {L N : ℕ}

/-- Two bits per link for its row and column ends. -/
abbrev Ends (L : ℕ) := Link 3 L → Bool × Bool

/-- One common bit at both ends. -/
def both (s : Link 3 L → Bool) : Ends L := fun e ↦ (s e, s e)

/-- The state of an individual half-link. -/
def localEnds (q : Ends L) (v : Site 3 L) (a : Arm) : Bool :=
  if a.2 then (q (v - step a.1, a.1)).2 else (q (v, a.1)).1

/-- Interchange the two smoothings at a four-strand link. -/
def reverse : Pattern → Pattern
  | .four b => .four (!b)
  | p => p

/-- The smoothing around the other cube color when selected. -/
def smooth (p : Pattern) (s : Bool) := if s then reverse p else p

/-- Number of color loops at a vertex in a chosen smoothing, with the
same padding as `firstLoops`. -/
def smoothLoops (x : Star) (s : Arm → Bool) : ℕ :=
  nullity (firstEdges (arms.map fun a ↦
    choices (cornerSlot a) (smooth (pattern (sectors x a)) (s a))))

def linkPattern (h : Region L) (e : Link 3 L) := pattern (ringColors h e)

variable [NeZero L]

/-- Sum of the loop counts after making the chosen pairings. -/
def loopPower (h : Region L) (q : Ends L) : ℕ :=
  ∑ v, smoothLoops (atSite h v) (localEnds q v)

/-- Count the ends that switch at links with four strands. -/
def released (p : Pattern) (b : Bool × Bool) : ℕ :=
  singular p * (b.1.toNat + b.2.toNat)

/-- Exponent of the cumulative sum, including one factor per switched end. -/
def endPower (h : Region L) (q : Ends L) : ℕ :=
  loopPower h q + ∑ e, released (linkPattern h e) (q e)

/-- Unlike `endTensor`, put the zero for the unused state directly on the end. -/
def channel (p : Pattern) (b : Bool) (x : Fin 4 → Fin N) : ℂ :=
  if b && singular p == 0 then 0 else endTensor p b x

/-- Product of the two end tensors at fixed colors. -/
def endsValue (p : Pattern) (x y : Fin 4 → Fin N) (b : Bool × Bool) : ℂ :=
  channel p b.1 x * channel p b.2 y

/-- Contraction at arbitrary states of the ends, without link coefficients. -/
def endSum (N : ℕ) (h : Region L) (q : Ends L) : ℂ :=
  ∑ c : Colors L N, ∏ e,
    endsValue (linkPattern h e) (endColors c e false) (endColors c e true) (q e)

theorem endSum_nonneg (hN : 2 ≤ N) (h : Region L) (q : Ends L) :
    0 ≤ endSum N h q := by
  by_cases hq : ∀ e, ((q e).1 && singular (linkPattern h e) == 0) = false ∧
      ((q e).2 && singular (linkPattern h e) == 0) = false
  · have he : endSum N h q = ∏ v, vertex N (atSite h v) (localEnds q v) := by
      unfold vertex endSum
      rw [prod_univ_sum, Fintype.piFinset_univ]
      refine sum_congr rfl fun c _ ↦ ?_
      rw [← prod_ends]
      refine prod_congr rfl fun e _ ↦ ?_
      have hen := hq e
      simp only [endsValue, channel, hen.1, hen.2, Bool.false_eq_true, ite_false]
      obtain ⟨v, a⟩ := e
      simp only [linkPattern, endColors, ite_true, Bool.false_eq_true, ite_false, endTensor_comp,
        localEnds, add_sub_cancel_right, starChoices, ← ringColors_column]
      rfl
    rw [he]
    exact prod_nonneg fun _ _ ↦ vertex_nonneg hN _ _
  · obtain ⟨e, he⟩ := not_forall.mp hq
    have hz : endSum N h q = 0 := by
      refine sum_eq_zero fun c _ ↦ prod_eq_zero (mem_univ e) ?_
      rcases not_and_or.mp he with he | he <;>
        simp only [Bool.not_eq_false] at he <;> simp [endsValue, channel, he]
    exact hz.ge

/-- Trace the color loops of a smoothing, including unused corner slots. -/
theorem sum_smooth (hN : 2 ≤ N) (h : Region L) (q : Ends L) :
    (∑ c : Colors L N, ∏ e,
      endTensor (smooth (linkPattern h e) (q e).1) false (endColors c e false) *
      endTensor (smooth (linkPattern h e) (q e).2) false (endColors c e true)) =
        (N : ℂ) ^ loopPower h q := by
  have hv (x : Star) (s : Arm → Bool) :
      (N : ℂ) ^ smoothLoops x s = ∑ c : Slot → Fin N, ∏ a : Arm,
        endTensor (smooth (pattern (sectors x a)) (s a)) false (c ∘ cornerSlot a) := by
    have hv' := sum_first hN (arms.map fun a ↦
      choices (cornerSlot a) (smooth (pattern (sectors x a)) (s a)))
      (by rw [List.length_map]; decide)
    simpa only [endTensor_comp, smoothLoops, arms, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one, Fintype.prod_prod_type, Fin.prod_univ_three, Fintype.prod_bool,
      mul_assoc] using hv'.symm
  rw [loopPower, ← prod_pow_eq_pow_sum]
  simp_rw [hv]
  rw [prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← prod_ends]
  refine prod_congr rfl fun e _ ↦ ?_
  obtain ⟨v, a⟩ := e
  simp only [linkPattern, endColors, ite_true, Bool.false_eq_true, ite_false, localEnds,
    add_sub_cancel_right, ← ringColors_column]
  rfl

omit [NeZero L] in
private theorem sum_choices (N : ℕ) (p : Pattern) (x y : Fin 4 → Fin N) (b : Bool × Bool) :
    (∑ a : Bool × Bool, if a ≤ b then endsValue p x y a else 0) =
      (N : ℂ) ^ released p b *
        (endTensor (smooth p b.1) false x * endTensor (smooth p b.2) false y) := by
  rcases b with ⟨a, b⟩
  cases p with
  | four i =>
    have h : ¬true ≤ false := by decide
    cases a <;> cases b <;> cases i <;>
      simp [h, Fintype.sum_prod_type, endsValue, channel, singular, pairs, released, smooth,
        reverse, endTensor, choices, Choices.choose, LoopPolynomial.value] <;> ring
  | _ => cases a <;> cases b <;>
      simp [Fintype.sum_prod_type, endsValue, channel, singular, pairs, released, smooth, reverse]

/-- Summing all subassignments leaves just the smoothed loops and one
power of the rank per selected singular end. -/
theorem endSum_cumulative (hN : 2 ≤ N) (h : Region L) (q : Ends L) :
    ∑ b with b ≤ q, endSum N h b = (N : ℂ) ^ endPower h q := by
  unfold endSum
  rw [sum_comm, endPower, pow_add, mul_comm, ← prod_pow_eq_pow_sum, ← sum_smooth hN,
    mul_sum]
  refine sum_congr rfl fun c _ ↦ ?_
  rw [← prod_mul_distrib]
  simp_rw [← sum_choices]
  rw [prod_univ_sum, Fintype.piFinset_univ, sum_filter]
  simp only [prod_ite_zero, mem_univ, forall_true_left, Pi.le_def]

end LGT.DualWeights.Cubical
