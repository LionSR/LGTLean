/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The number of lattice points in a spherical shell

A spherical shell of width `w ≥ 1` and outer radius `L ≥ 1` in `ℝ^d`, `d ≥ 1`, with any centre,
contains at most `6 d^{3/2} w (3 L)^{d-1}` points of `ℤ^d`
(`ManyBody.card_latticeShell_le`). The count is used for the terms of a Hamiltonian on `ℤ^d` that
cross the boundary of a ball.

*Proof.* For a point of the shell let `i` be the coordinate for which `u_i`, the difference from the
centre, is largest in absolute value, so that `d u_i^2 ≥ |u|^2`. There are `2 d` possible values of
`i` and of the sign of `u_i`, and at most `(2 L + 1)^{d-1}` possible values of the other
coordinates. When these are fixed, two values `a ≥ b ≥ 0` of `|u_i|` satisfy `a^2 - b^2 ≤ 2 L w`
and, for `L ≥ 2 w`, `a + b ≥ L / √d`; hence `a - b ≤ 2 √d w`, which holds for `L ≤ 2 w` as well.

The statement mentions no gauge theory and belongs in QICLean.
-/

open Finset

noncomputable section

namespace ManyBody

/-- The point of `ℤ^d` as a point of the Euclidean space. -/
def latticePoint {d : ℕ} (v : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ (v i : ℝ)

@[simp] theorem latticePoint_apply {d : ℕ} (v : Fin d → ℤ) (i : Fin d) :
    latticePoint v i = v i := rfl

/-- A finite set of integers of diameter at most `D` has at most `D + 1` elements. -/
private theorem card_int_le {s : Finset ℤ} {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ a ∈ s, ∀ b ∈ s, (a : ℝ) - b ≤ D) : (#s : ℝ) ≤ D + 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using by linarith
  have h1 : s ⊆ Icc (s.min' hs) (s.max' hs) := fun a ha ↦
    mem_Icc.2 ⟨s.min'_le a ha, s.le_max' a ha⟩
  have h2 := card_le_card h1
  rw [Int.card_Icc] at h2
  have h3 : s.min' hs ≤ s.max' hs := s.min'_le _ (s.max'_mem hs)
  have h4 : ((#s : ℤ) : ℝ) ≤ ((s.max' hs + 1 - s.min' hs : ℤ) : ℝ) := by
    exact_mod_cast (Int.ofNat_le.2 h2).trans_eq (Int.toNat_of_nonneg (by linarith))
  have h5 := h _ (s.max'_mem hs) _ (s.min'_mem hs)
  push_cast at h4
  linarith

/-- Two numbers `a, b ≥ 0` with `(L - w)^2 < s + a^2`, `s + a^2 ≤ L^2` and the same for `b`, and
with `d a^2 ≥ s + a^2`, `d b^2 ≥ s + b^2`, differ by at most `2 √d w`. -/
private theorem sub_le_of_shell {d s L w a b : ℝ} (hd : 1 ≤ d) (hw : 0 < w) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hs : 0 ≤ s) (hL : 0 ≤ L) (haL : s + a ^ 2 ≤ L ^ 2)
    (hbL : L - w < √(s + b ^ 2)) (hbd : s + b ^ 2 ≤ d * b ^ 2) :
    a - b ≤ 2 * √d * w := by
  have hd1 : 1 ≤ √d := Real.one_le_sqrt.2 hd
  have hd2 : √d ^ 2 = d := Real.sq_sqrt (by linarith)
  rcases le_total L (2 * w) with h | h
  · have h1 : a ≤ L := abs_le_of_sq_le_sq' (by linarith) hL |>.2
    nlinarith
  · -- `√d b ≥ L - w ≥ L / 2`
    have h1 : √(s + b ^ 2) ≤ √d * b := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, hd2]
      exact hbd
    have h2 : (L - w) ^ 2 < s + b ^ 2 := (Real.lt_sqrt (by linarith)).1 hbL
    have h6 : 0 < b := by
      have h7 : 0 < √d * b := (by linarith : 0 < L - w).trans (hbL.trans_le h1)
      exact pos_of_mul_pos_right h7 (by positivity)
    by_contra! hab
    have h3 : (a - b) * (a + b) ≤ 2 * L * w := by nlinarith
    have h4 : 2 * √d * w * (2 * b) < (a - b) * (a + b) := by
      have : 0 < √d := by linarith
      have h5 : 2 * √d * w * (2 * b) ≤ 2 * √d * w * (a + b) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := mul_pos this hw
        linarith
      exact h5.trans_lt (mul_lt_mul_of_pos_right hab (by positivity))
    nlinarith

/-- **The number of lattice points in a spherical shell**: for `d ≥ 1`, `w ≥ 1` and `L ≥ 1` a finite
set of points of `ℤ^d` at distance more than `L - w` and at most `L` from a point of `ℝ^d` has at
most `6 d √d w (3 L)^{d - 1}` elements. -/
theorem card_latticeShell_le {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) {L w : ℝ}
    (hw : 1 ≤ w) (hL : 1 ≤ L) (Λ : Finset (Fin d → ℤ)) :
    (#{v ∈ Λ | L - w < dist (latticePoint v) x ∧ dist (latticePoint v) x ≤ L} : ℝ) ≤
      6 * d * √d * w * (3 * L) ^ (d - 1) := by
  classical
  have hd' : (1 : ℝ) ≤ d := Nat.one_le_cast.2 hd
  have hd1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 hd'
  have hne : (univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd⟩, mem_univ _⟩
  set W := {v ∈ Λ | L - w < dist (latticePoint v) x ∧ dist (latticePoint v) x ≤ L} with hW
  have hdist : ∀ v : Fin d → ℤ, dist (latticePoint v) x =
      √(∑ i, ((v i : ℝ) - x i) ^ 2) := fun v ↦ by
    simp [EuclideanSpace.dist_eq, Real.dist_eq, sq_abs]
  have hcoord : ∀ v ∈ W, ∑ i, ((v i : ℝ) - x i) ^ 2 ≤ L ^ 2 := fun v hv ↦ by
    have h1 := (mem_filter.1 hv).2.2
    rwa [hdist, Real.sqrt_le_left (by linarith)] at h1
  have hcoord' : ∀ v ∈ W, ∀ i, |(v i : ℝ) - x i| ≤ L := fun v hv i ↦
    abs_le_of_sq_le_sq ((single_le_sum (f := fun i ↦ ((v i : ℝ) - x i) ^ 2)
      (fun i _ ↦ sq_nonneg _) (mem_univ i)).trans (hcoord v hv)) (by linarith)
  -- the points whose coordinate `i` is large, with the sign `ε`
  let P : Fin d × Bool → Finset (Fin d → ℤ) := fun j ↦
    {v ∈ W | ∑ i, ((v i : ℝ) - x i) ^ 2 ≤ d * ((v j.1 : ℝ) - x j.1) ^ 2 ∧
      0 ≤ (if j.2 then (1 : ℝ) else -1) * ((v j.1 : ℝ) - x j.1)}
  have hcover : W ⊆ univ.biUnion P := fun v hv ↦ by
    obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i ↦ ((v i : ℝ) - x i) ^ 2) hne
    have h1 : ∑ i, ((v i : ℝ) - x i) ^ 2 ≤ d * ((v i : ℝ) - x i) ^ 2 := by
      simpa using sum_le_card_nsmul univ (fun i ↦ ((v i : ℝ) - x i) ^ 2) _ hi
    rcases le_total 0 ((v i : ℝ) - x i) with h | h
    · exact mem_biUnion.2 ⟨(i, true), mem_univ _, mem_filter.2 ⟨hv, h1, by simpa using h⟩⟩
    · exact mem_biUnion.2 ⟨(i, false), mem_univ _, mem_filter.2 ⟨hv, h1, by simpa using h⟩⟩
  -- for each of these sets, the other coordinates and the coordinate `i` are counted
  have hP : ∀ j, (#(P j) : ℝ) ≤ (2 * √d * w + 1) * (3 * L) ^ (d - 1) := fun ⟨i, ε⟩ ↦ by
    let f : (Fin d → ℤ) → ({k // k ≠ i} → ℤ) := fun v k ↦ v k
    let B : Finset ({k // k ≠ i} → ℤ) :=
      Fintype.piFinset fun k ↦ Icc ⌈x k - L⌉ ⌊x k + L⌋
    have hB : (#B : ℝ) ≤ (3 * L) ^ (d - 1) := by
      rw [Fintype.card_piFinset, Nat.cast_prod]
      refine (prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) fun k _ ↦ ?_).trans_eq
        ((prod_const (3 * L)).trans (by simp [Fintype.card_subtype_compl]))
      refine (card_int_le (D := 2 * L) (by linarith) fun a ha b hb ↦ ?_).trans (by linarith)
      have h1 := Int.le_floor.1 (mem_Icc.1 ha).2
      have h2 := Int.ceil_le.1 (mem_Icc.1 hb).1
      linarith
    have hf : ∀ v ∈ P (i, ε), f v ∈ B := fun v hv ↦ Fintype.mem_piFinset.2 fun k ↦ by
      have h1 := abs_le.1 (hcoord' v (mem_filter.1 hv).1 k)
      exact mem_Icc.2 ⟨Int.ceil_le.2 (by linarith [h1.1]), Int.le_floor.2 (by linarith [h1.2])⟩
    have hfib : ∀ b ∈ B, (#{v ∈ P (i, ε) | f v = b} : ℝ) ≤ 2 * √d * w + 1 := fun b _ ↦ by
      have hinj : Set.InjOn (fun v : Fin d → ℤ ↦ v i)
          ({v ∈ P (i, ε) | f v = b} : Finset (Fin d → ℤ)) := fun v hv v' hv' h ↦ by
        have h1 := ((mem_filter.1 hv).2).trans (mem_filter.1 hv').2.symm
        funext k
        by_cases hk : k = i
        · exact hk ▸ h
        · exact congrFun h1 ⟨k, hk⟩
      rw [← card_image_of_injOn hinj]
      refine card_int_le (by positivity) fun a ha a' ha' ↦ ?_
      obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
      obtain ⟨v', hv', rfl⟩ := mem_image.1 ha'
      obtain ⟨hv, hvb⟩ := mem_filter.1 hv
      obtain ⟨hv', hvb'⟩ := mem_filter.1 hv'
      obtain ⟨hvW, hvd, hvε⟩ := mem_filter.1 hv
      obtain ⟨hvW', hvd', hvε'⟩ := mem_filter.1 hv'
      -- the sum of the squares of the other coordinates is the same
      have hrest : ∑ k ∈ univ.erase i, ((v k : ℝ) - x k) ^ 2 =
          ∑ k ∈ univ.erase i, ((v' k : ℝ) - x k) ^ 2 := sum_congr rfl fun k hk ↦ by
        have : v k = v' k := congrFun (hvb.trans hvb'.symm) ⟨k, (mem_erase.1 hk).1⟩
        rw [this]
      have hsplit : ∀ v : Fin d → ℤ, ∑ k, ((v k : ℝ) - x k) ^ 2 =
          ∑ k ∈ univ.erase i, ((v k : ℝ) - x k) ^ 2 + ((v i : ℝ) - x i) ^ 2 := fun v ↦
        (sum_erase_add _ _ (mem_univ i)).symm
      have hs0 : 0 ≤ ∑ k ∈ univ.erase i, ((v' k : ℝ) - x k) ^ 2 :=
        sum_nonneg fun k _ ↦ sq_nonneg _
      have hvL := hcoord v hvW
      have hvL' := hcoord v' hvW'
      have hw1 := (mem_filter.1 hvW).2.1
      have hw1' := (mem_filter.1 hvW').2.1
      rw [hdist, hsplit] at hw1 hw1'
      rw [hsplit] at hvL hvL' hvd hvd'
      rw [hrest] at hw1 hvL hvd
      have hw0 : 0 < w := by linarith
      have hL0 : 0 ≤ L := by linarith
      cases ε with
      | true =>
        simp only [ite_true, one_mul] at hvε hvε'
        have := sub_le_of_shell hd' hw0 hvε hvε' hs0 hL0 hvL hw1' hvd'
        linarith
      | false =>
        simp only [Bool.false_eq_true, ite_false, neg_one_mul] at hvε hvε'
        have := sub_le_of_shell hd' hw0 hvε' hvε hs0 hL0 (by rwa [neg_sq])
          (by rwa [neg_sq]) (by rwa [neg_sq])
        linarith
    have h1 := card_eq_sum_card_fiberwise hf
    calc (#(P (i, ε)) : ℝ) = ∑ b ∈ B, (#{v ∈ P (i, ε) | f v = b} : ℝ) := by
          rw [h1, Nat.cast_sum]
      _ ≤ ∑ b ∈ B, (2 * √d * w + 1) := sum_le_sum hfib
      _ = (2 * √d * w + 1) * #B := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hB (by positivity)
  calc (#W : ℝ) ≤ ∑ j, (#(P j) : ℝ) := by
        exact_mod_cast (card_le_card hcover).trans card_biUnion_le
    _ ≤ ∑ _j : Fin d × Bool, (2 * √d * w + 1) * (3 * L) ^ (d - 1) := sum_le_sum fun j _ ↦ hP j
    _ = 2 * d * (2 * √d * w + 1) * (3 * L) ^ (d - 1) := by
        rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool]
        push_cast
        ring
    _ ≤ 2 * d * (3 * (√d * w)) * (3 * L) ^ (d - 1) := by
        have : 1 ≤ √(d : ℝ) * w := one_le_mul_of_one_le_of_one_le hd1 hw
        gcongr
        linarith
    _ = _ := by ring

end ManyBody
