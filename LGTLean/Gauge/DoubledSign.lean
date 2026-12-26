/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.ContractionSign

/-!
# The sign of a fermionic contraction for density matrices

For a density matrix every link `e` of a finite lattice has two parities, `p_e` for the ket and
`p'_e` for the bra, and every vertex the parities `n_v = Σ_{e ∋ v} p_e` and `n'_v = Σ_{e ∋ v} p'_e`.
A contraction of fermionic modes with both parities at every link has the sign `W(p + p')` of
`LGTLean/Gauge/ContractionSign.lean`. The signs of the ket and of the bra are `W(p)` and `W(p')`.

**The difference is a reordering sign** (`LGT.Lattice.pairSignValue_mul_pairSignValue`):

`W(p) W(p') ∏_{v < w} (-1)^{n'_v n_w} = W(p + p') ∏_v (local sign at v)`,

where `∏_{v < w} (-1)^{n'_v n_w}` is the sign between the order "all modes of the ket, then all of
the bra" and the order "vertex by vertex". The local sign depends on the parities of the links at
the vertex only.

*Proof.* `W` is, up to local signs, `(-1)^{q(p)}` with a quadratic form `q`, and the sign of the
reordering is `(-1)^{b(p', p)}` with the bilinear form
`b(p', p) = Σ_{e, f} p'_e p_f #{(end of e) < (end of f)}`. For links without a common vertex the
number of these pairs is odd if and only if the links interlace, as for the polarization of `q`.
-/

noncomputable section

namespace LGT

namespace Lattice

variable {V E : Type*} (Λ : Lattice V E) [LinearOrder V]

/-- The parity at a vertex of the links there. -/
def endParity [Fintype E] (p : E → ZMod 2) (v : V) : ZMod 2 :=
  ∑ a : E × Bool, if Λ.endVertex a = v then p a.1 else 0

/-- The number modulo two of the pairs of an end of `e` below an end of `f`. -/
def belowCount (e f : E) : ZMod 2 :=
  ∑ b : Bool, ∑ c : Bool, if Λ.endVertex (e, b) < Λ.endVertex (f, c) then 1 else 0

/-- **The parity of the reordering** from "ket, then bra" to "vertex by vertex". -/
def crossParity [Fintype V] (n' n : V → ZMod 2) : ZMod 2 :=
  ∑ v, ∑ w, if v < w then n' v * n w else 0

theorem crossParity_endParity [Fintype V] [Fintype E] (p' p : E → ZMod 2) :
    crossParity (Λ.endParity p') (Λ.endParity p) =
      ∑ e, ∑ f, Λ.belowCount e f * (p' e * p f) := by
  have h1 : crossParity (Λ.endParity p') (Λ.endParity p) =
      ∑ a : E × Bool, ∑ b : E × Bool,
        if Λ.endVertex a < Λ.endVertex b then p' a.1 * p b.1 else 0 := by
    have h2 : ∀ v w, (if v < w then Λ.endParity p' v * Λ.endParity p w else 0) =
        ∑ a : E × Bool, ∑ b : E × Bool, if Λ.endVertex a = v then
          (if Λ.endVertex b = w then (if v < w then p' a.1 * p b.1 else 0) else 0) else 0 :=
      fun v w ↦ by
        split_ifs with h
        · rw [endParity, endParity, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          split_ifs <;> simp
        · simp
    unfold crossParity
    simp_rw [h2]
    calc _ = ∑ v, ∑ a : E × Bool, ∑ b : E × Bool, ∑ w, _ :=
          Finset.sum_congr rfl fun v _ ↦ by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = ∑ a : E × Bool, ∑ b : E × Bool, ∑ v, ∑ w, _ := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by simp
  rw [h1]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp_rw [belowCount, Finset.sum_mul, ite_mul, one_mul, zero_mul]

variable [LinearOrder E]

variable {Λ} in
/-- **Two links without a common vertex interlace if and only if the number of the pairs of an end
of `e` below an end of `f` is odd.** -/
theorem belowCount_eq [Fintype V] [Fintype E] {e f : E} (h : ¬Λ.Touches e f) :
    Λ.belowCount e f = if f ∈ Λ.interlaced e then 1 else 0 := by
  have h' := h
  simp only [mem_interlaced, mem_interval]
  unfold Touches at h
  push Not at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp only [belowCount, Fintype.sum_bool, endVertex, ite_true, Bool.false_eq_true, ite_false, h',
    not_false_eq_true, and_true]
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h3 with h3 | h3 <;> rcases lt_or_gt_of_ne h4 with h4 | h4 <;>
    simp only [min_le_iff, lt_max_iff, h1, h2, h3, h4, h1.le, h2.le, h3.le, h4.le, h1.not_ge,
      h2.not_ge, h3.not_ge, h4.not_ge, h1.not_gt, h2.not_gt, h3.not_gt, h4.not_gt, or_true,
      or_false, ite_true, ite_false, not_true] <;> decide

/-- **The local parity at a vertex** for the two parities of the links there. -/
def doubledParity [Fintype E] (p p' : E → ZMod 2) (v : V) : ZMod 2 :=
  Λ.meetParity p v + Λ.meetParity p' v + Λ.meetParity (p + p') v +
    ∑ e, ∑ f, if Λ.Touches e f ∧ Λ.meet e f = v then
      (Λ.belowCount e f + Λ.orderCount e f + Λ.orderCount f e) * (p' e * p f) else 0

variable {Λ} in
/-- The local parity depends on the parities of the links at the vertex only. -/
theorem doubledParity_congr [Fintype E] {p₁ p₂ p₁' p₂' : E → ZMod 2} {v : V}
    (h : ∀ e, Λ.src e = v ∨ Λ.dst e = v → p₁ e = p₂ e)
    (h' : ∀ e, Λ.src e = v ∨ Λ.dst e = v → p₁' e = p₂' e) :
    Λ.doubledParity p₁ p₁' v = Λ.doubledParity p₂ p₂' v := by
  unfold doubledParity
  rw [Λ.meetParity_congr h, Λ.meetParity_congr h',
    Λ.meetParity_congr (p := p₁ + p₁') (p' := p₂ + p₂') fun e he ↦
      congrArg₂ (· + ·) (h e he) (h' e he)]
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
  split_ifs with h1
  · obtain ⟨h2, h3⟩ := meet_spec h1.1
    rw [h1.2] at h2 h3
    rw [h' e h2, h f h3]
  · rfl

/-- **The sign `W` of ket and bra and the sign of a contraction** differ by the sign of the
reordering from "ket, then bra" to "vertex by vertex", and by local signs. -/
theorem pairSignValue_mul_pairSignValue [Fintype V] [Fintype E] (p p' : E → ZMod 2) :
    ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (p e)) *
        ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (p' e)) =
      paritySign (crossParity (Λ.endParity p') (Λ.endParity p)) *
        (ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign ((p + p') e)) *
          ∏ v, paritySign (Λ.doubledParity p p' v)) := by
  -- the sign `W` in terms of the quadratic form
  have hW : ∀ p : E → ZMod 2,
      ManyBody.pairSignValue Λ.interlacedPairs (fun e ↦ paritySign (p e)) =
        paritySign (∑ e, ∑ f, Λ.orderCount e f * (p e * p f) + ∑ v, Λ.meetParity p v) :=
    fun p ↦ by
      rw [paritySign_add, ← reorderParity_eq_sum, paritySign_reorderParity_eq, paritySign_sum,
        mul_assoc, ← Finset.prod_mul_distrib,
        Finset.prod_eq_one fun v _ ↦ paritySign_mul_self _, mul_one]
  rw [hW, hW, hW, ← paritySign_sum, ← paritySign_add, ← paritySign_add, ← paritySign_add,
    crossParity_endParity]
  congr 1
  have h1 : ∑ v, (∑ e, ∑ f, if Λ.Touches e f ∧ Λ.meet e f = v then
      (Λ.belowCount e f + Λ.orderCount e f + Λ.orderCount f e) * (p' e * p f) else 0) =
        ∑ e, ∑ f, (Λ.belowCount e f + Λ.orderCount e f + Λ.orderCount f e) * (p' e * p f) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [Finset.sum_eq_single (Λ.meet e f) (fun v _ hv ↦ by simp [Ne.symm hv]) (by simp)]
    by_cases h : Λ.Touches e f
    · simp [h]
    · simp only [h, false_and, ite_false]
      rw [add_assoc, belowCount_eq h, orderCount_add_orderCount h, CharTwo.add_self_eq_zero,
        zero_mul]
  have h2 : ∑ e, ∑ f, Λ.orderCount e f * ((p + p') e * (p + p') f) =
      ∑ e, ∑ f, Λ.orderCount e f * (p e * p f) + ∑ e, ∑ f, Λ.orderCount e f * (p' e * p' f) +
        (∑ e, ∑ f, Λ.orderCount e f * (p' e * p f) +
          ∑ e, ∑ f, Λ.orderCount f e * (p' e * p f)) := by
    rw [Finset.sum_comm (f := fun e f ↦ Λ.orderCount f e * (p' e * p f))]
    simp only [← Finset.sum_add_distrib, Pi.add_apply]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ by ring
  have h3 : ∑ e, ∑ f, (Λ.belowCount e f + Λ.orderCount e f + Λ.orderCount f e) * (p' e * p f) =
      ∑ e, ∑ f, Λ.belowCount e f * (p' e * p f) + (∑ e, ∑ f, Λ.orderCount e f * (p' e * p f) +
        ∑ e, ∑ f, Λ.orderCount f e * (p' e * p f)) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ by ring
  unfold doubledParity
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2, h3]
  linear_combination
    -CharTwo.add_self_eq_zero (∑ e, ∑ f, Λ.belowCount e f * (p' e * p f)) -
      CharTwo.add_self_eq_zero (∑ e, ∑ f, Λ.orderCount e f * (p' e * p f) +
        ∑ e, ∑ f, Λ.orderCount f e * (p' e * p f)) -
          CharTwo.add_self_eq_zero (∑ v, Λ.meetParity (p + p') v)

omit [LinearOrder E] in
/-- The parities of the ends of the links add up to zero. -/
theorem sum_endParity [Fintype V] [Fintype E] (p : E → ZMod 2) : ∑ v, Λ.endParity p v = 0 := by
  unfold endParity
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_zero fun e _ ↦ by
    rw [Fintype.sum_bool]
    exact CharTwo.add_self_eq_zero _

/-- **The parity of the reordering, if the parity at the last vertex `x₀` is not that of the
links.** The difference is local at `x₀`. -/
theorem crossParity_eq_of_top [Fintype V] [Fintype E] {n n' : V → ZMod 2} {p p' : E → ZMod 2}
    {x₀ : V} (hx₀ : ∀ v, v ≤ x₀) (h : ∀ v ≠ x₀, n v = Λ.endParity p v)
    (h' : ∀ v ≠ x₀, n' v = Λ.endParity p' v) :
    crossParity n' n = crossParity (Λ.endParity p') (Λ.endParity p) +
      (n x₀ + Λ.endParity p x₀) * Λ.endParity p' x₀ := by
  have h1 : ∀ v w, (if v < w then n' v * n w else 0) =
      (if v < w then Λ.endParity p' v * Λ.endParity p w else 0) +
        if w = x₀ then (if v ≠ x₀ then (n x₀ + Λ.endParity p x₀) * Λ.endParity p' v else 0)
          else 0 := fun v w ↦ by
    by_cases hvw : v < w
    · have hv : v ≠ x₀ := fun h0 ↦ absurd (hx₀ w) (not_le.2 (h0 ▸ hvw))
      rw [ite_eq_left hvw, ite_eq_left hvw, h' v hv]
      by_cases hw : w = x₀
      · subst hw
        rw [ite_eq_left rfl, ite_eq_left hv]
        linear_combination -Λ.endParity p' v * CharTwo.add_self_eq_zero (Λ.endParity p w)
      · rw [ite_eq_right hw, h w hw, add_zero]
    · rw [ite_eq_right hvw, ite_eq_right hvw, zero_add]
      by_cases hw : w = x₀
      · subst hw
        rw [ite_eq_left rfl, ite_eq_right]
        exact fun h0 ↦ hvw (lt_of_le_of_ne (hx₀ v) h0)
      · rw [ite_eq_right hw]
  unfold crossParity
  simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ x₀, Finset.mem_univ,
    ite_true]
  congr 1
  have h2 := Λ.sum_endParity p'
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)] at h2
  rw [← Finset.sum_filter, Finset.filter_ne', ← Finset.mul_sum]
  have h3 : ∑ v ∈ Finset.univ.erase x₀, Λ.endParity p' v = Λ.endParity p' x₀ := by
    linear_combination h2 - CharTwo.add_self_eq_zero (Λ.endParity p' x₀)
  rw [h3]

end Lattice

end LGT

end
