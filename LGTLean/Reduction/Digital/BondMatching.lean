/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bonds split into matchings

The gauge–matter Hamiltonian of a lattice is a sum over bonds, and the digital simulation of
arXiv:1804.02082 splits the bonds into `q` classes of pairwise disjoint bonds (line 401 and
`Trott`, line 560). This file counts the bonds meeting a given bond, or a given pair of meeting
bonds, by their classes. No Hamiltonian enters: a bond `l` is an index with a set `ends l` of two
end points and a class `cls l : Fin q`.

The classes are matchings, `LGT.IsMatchingSplittingLE`, on the hypercubic lattice with open
boundary conditions, where a vertex on the boundary lies on no bond of some classes; they are
perfect matchings, `LGT.IsMatchingSplitting`, on the periodic lattice of even side `L > 2`. Every
sum over the bonds near a given bond is a sum of sums over the bonds at one vertex
(`exists_sum_meet`, `exists_sum_far`), and the latter is `Σ_k g(k)` for perfect matchings and at
most that for matchings. So the exact counts and the bounds have one proof.

## Main definitions

* `LGT.IsMatchingSplittingLE` — classes of bonds that are matchings, not necessarily perfect.
* `LGT.IsMatchingSplitting` — classes of bonds that are perfect matchings.
* `LGT.farCount` — the weighted number of third bonds at the far end points of two bonds.

## Main results

* `LGT.IsMatchingSplittingLE.toPerfect`, `LGT.IsMatchingSplitting.mul_card_class` — on a regular
  lattice the matchings are perfect, and of equal sizes.
* `LGT.IsMatchingSplitting.card_meet`, `LGT.IsMatchingSplitting.card_meet_lt`,
  `LGT.IsMatchingSplitting.card_far` — the counts of meeting bonds for perfect matchings.
* `LGT.IsMatchingSplittingLE.card_meet_le`, `LGT.IsMatchingSplittingLE.card_meet_lt_le`,
  `LGT.IsMatchingSplittingLE.card_far_le` — the bounds for matchings.
* `LGT.IsMatchingSplittingLE.sum_card_meet_lt_le` — the meeting pairs in different classes number
  at most `#E (q - 1)`.
* `LGT.IsMatchingSplittingLE.sum_card_meet_lt_mul_le` — the triples of three bonds, bounded for
  classes of equal size or at most two classes.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: the classes (line 401 and
`Trott`, line 560) and the counts of Appendix `App:error` (lines 1099–1182).
-/

open Finset

namespace LGT

/-! ### Sums over the classes -/

section Classes

variable {E : Type*} [Fintype E] {q : ℕ}

/-- The numbers of later classes add up to `q (q - 1)/2`.
The sum `Σ_x x` of arXiv:1804.02082, line 1180. -/
theorem sum_card_lt (q : ℕ) :
    ∑ k : Fin q, ((univ.filter fun j ↦ k < j).card : ℝ) = q * (q - 1) / 2 := by
  simp only [filter_lt_eq_Ioi, Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((q - 1 - i : ℕ) : ℝ)) q,
    sum_range_reflect (fun i ↦ (i : ℝ)) q]
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, ih]; push_cast; ring

/-- The squares of the numbers of later classes add up to `q (q - 1) (2q - 1)/6`.
The sum `Σ_x x²` of arXiv:1804.02082, line 1180. -/
theorem sum_card_lt_sq (q : ℕ) :
    ∑ k : Fin q, ((univ.filter fun j ↦ k < j).card : ℝ) ^ 2 = q * (q - 1) * (2 * q - 1) / 6 := by
  simp only [filter_lt_eq_Ioi, Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ ((q - 1 - i : ℕ) : ℝ) ^ 2) q,
    sum_range_reflect (fun i ↦ (i : ℝ) ^ 2) q]
  induction q with
  | zero => simp
  | succ q ih => rw [sum_range_succ, ih]; push_cast; ring

/-- With `n` the number of later classes, `Σ 2n (2n + 1) = 2 q (q - 1) ((2q - 1)/3 + 1/2)`.
arXiv:1804.02082, lines 1171–1180. -/
theorem sum_two_mul_card_lt_mul (q : ℕ) :
    ∑ k : Fin q, 2 * ((univ.filter fun j ↦ k < j).card : ℝ) *
        (2 * ((univ.filter fun j ↦ k < j).card : ℝ) + 1) =
      q * (2 * ((q - 1) * ((2 * q - 1) / 3 + 1 / 2))) := by
  have e (n : ℝ) : 2 * n * (2 * n + 1) = 4 * n ^ 2 + 2 * n := by ring
  simp only [e, sum_add_distrib, ← mul_sum, sum_card_lt_sq, sum_card_lt]
  ring

/-- **Classes of equal size**: if each of the `q` classes has `#E/q` bonds and `Σ_k g(k) = q c`,
then `Σ_l g(cls l) = #E c`. The factor `𝒩_links/(2d)` of the bonds of one gauge–matter part in
arXiv:1804.02082, lines 1120 and 1171–1180. -/
theorem sum_comp_eq_of_card_fiber {cls : E → Fin q}
    (hbal : ∀ k, q * (univ.filter fun l ↦ cls l = k).card = Fintype.card E) {g : Fin q → ℝ}
    {c : ℝ} (hg : ∑ k, g k = q * c) : ∑ l, g (cls l) = Fintype.card E * c := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : IsEmpty E := ⟨fun l ↦ (cls l).elim0⟩
    simp
  refine mul_left_cancel₀ (show (q : ℝ) ≠ 0 by positivity) ?_
  rw [mul_left_comm, ← hg, ← sum_fiberwise _ cls, mul_sum, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_congr rfl fun l hl ↦ by rw [(mem_filter.mp hl).2], sum_const, nsmul_eq_mul, ← mul_assoc,
    ← hbal k]
  push_cast
  rfl

/-- The weight that counts the bonds of the classes after `k` once and those of the class `k`
half, as `Secondorder` of arXiv:1804.02082 (lines 549–555) does: a function `g` of the class. -/
private theorem exists_laterWeight (cls : E → Fin q) (k : Fin q) :
    ∃ g : Fin q → ℝ, (∀ j, 0 ≤ g j) ∧ ∑ j, g j = (univ.filter fun j ↦ k < j).card + 1 / 2 ∧
      ∀ (Q : E → Prop) [DecidablePred Q], ((univ.filter fun c ↦ k < cls c ∧ Q c).card : ℝ) +
        ((univ.filter fun c ↦ cls c = k ∧ Q c).card : ℝ) / 2 = ∑ c with Q c, g (cls c) := by
  refine ⟨fun j ↦ (if k < j then 1 else 0) + (if j = k then 1 else 0) / 2,
    fun j ↦ by positivity, ?_, fun Q _ ↦ ?_⟩
  · simp [sum_add_distrib, ← sum_div]
  · simp only [sum_add_distrib, ← sum_div, sum_boole, filter_filter, and_comm]

end Classes

/-! ### Matchings -/

/-- **The third bonds of a pair of bonds `l`, `l'`**: the bonds with an end point in `l \ l'` or
`l' \ l`, those of later classes than `l` counted once and those of the class of `l` half. For
other third bonds the nested commutator of the three gauge–matter terms vanishes.
arXiv:1804.02082, `Secondorder` (lines 549–555) and lines 1171–1180. -/
noncomputable def farCount {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ} (ends : E → Finset V)
    (cls : E → Fin q) (l l' : E) : ℝ :=
  (univ.filter fun c ↦ cls l < cls c ∧
      ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l))).card +
    ((univ.filter fun c ↦ cls c = cls l ∧
      ¬(Disjoint (ends c) (ends l \ ends l') ∧
        Disjoint (ends c) (ends l' \ ends l))).card : ℝ) / 2

/-- **A bond with an end point in `l \ l'` or `l' \ l` meets `l` or `l'`.** arXiv:1804.02082,
lines 1171–1180. -/
theorem not_disjoint_or_of_not_disjoint_sdiff {V : Type*} [DecidableEq V] {s s' t : Finset V}
    (h : ¬(Disjoint t (s \ s') ∧ Disjoint t (s' \ s))) : ¬Disjoint s t ∨ ¬Disjoint s' t := by
  contrapose! h
  exact ⟨h.1.symm.mono_right sdiff_subset, h.2.symm.mono_right sdiff_subset⟩

/-- **A splitting of the bonds into matchings**: every bond `l` has two end points `ends l`,
different bonds have different end points, three pairwise meeting bonds share an end point, and
every vertex is an end point of at most one bond of each class. On the hypercubic lattice with
open boundary conditions the `2d` classes of arXiv:1804.02082 (the links of one direction
starting at even or at odd vertices, line 401 and `Trott`, line 560) have these properties; a
vertex on the boundary is an end point of no bond of some classes. -/
structure IsMatchingSplittingLE {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ}
    (ends : E → Finset V) (cls : E → Fin q) : Prop where
  /-- Every bond has two end points. -/
  card_ends : ∀ l, (ends l).card = 2
  /-- Different bonds have different end points. -/
  ends_injective : Function.Injective ends
  /-- Three pairwise meeting bonds have a common end point. -/
  triangle : ∀ l l' l'', ¬Disjoint (ends l) (ends l') → ¬Disjoint (ends l) (ends l'') →
    ¬Disjoint (ends l') (ends l'') → (ends l ∩ ends l' ∩ ends l'').Nonempty
  /-- Every vertex is an end point of at most one bond of each class. -/
  star_le : ∀ v k, (univ.filter fun l ↦ v ∈ ends l ∧ cls l = k).card ≤ 1

/-- **A splitting of the bonds into perfect matchings**: matchings such that at every vertex there
is exactly one bond of each class. On the periodic hypercubic lattice with even side `L > 2` the
`2d` classes of arXiv:1804.02082 (the links of one direction starting at even or at odd vertices,
line 401 and `Trott`, line 560) have this property. -/
structure IsMatchingSplitting {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ}
    (ends : E → Finset V) (cls : E → Fin q) : Prop extends IsMatchingSplittingLE ends cls where
  /-- Every vertex is an end point of exactly one bond of each class. -/
  star : ∀ v k, (univ.filter fun l ↦ v ∈ ends l ∧ cls l = k).card = 1

variable {V E : Type*} [DecidableEq V] [Fintype E] {q : ℕ} {ends : E → Finset V}
  {cls : E → Fin q}

namespace IsMatchingSplittingLE

variable (h : IsMatchingSplittingLE ends cls)
include h

/-- A bond is determined by two different end points. arXiv:1804.02082, lines 395–401. -/
theorem eq_of_mem {l l' : E} {x y : V} (hxy : x ≠ y) (hx : x ∈ ends l) (hy : y ∈ ends l)
    (hx' : x ∈ ends l') (hy' : y ∈ ends l') : l = l' := by
  have e : ∀ l, x ∈ ends l → y ∈ ends l → {x, y} = ends l := fun l hx hy ↦
    eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
      (by rw [h.card_ends, card_pair hxy])
  exact h.ends_injective ((e l hx hy).symm.trans (e l' hx' hy'))

/-- The end points of a bond at one of them. arXiv:1804.02082, lines 395–401. -/
theorem exists_eq_pair {l : E} {u : V} (hu : u ∈ ends l) : ∃ x, x ≠ u ∧ ends l = {u, x} := by
  obtain ⟨a, b, hab, e⟩ := card_eq_two.mp (h.card_ends l)
  rw [e, mem_insert, mem_singleton] at hu
  rcases hu with rfl | rfl
  · exact ⟨b, hab.symm, e⟩
  · exact ⟨a, hab, e.trans (pair_comm _ _)⟩

/-- A bond meets itself. arXiv:1804.02082, line 1161. -/
theorem not_disjoint_self (l : E) : ¬Disjoint (ends l) (ends l) := by
  obtain ⟨u, hu⟩ := card_pos.mp ((h.card_ends l).symm ▸ two_pos)
  exact not_disjoint_iff.mpr ⟨u, hu, hu⟩

/-- Meeting a bond or being it is meeting it. arXiv:1804.02082, line 1161. -/
theorem not_disjoint_or_eq_iff (l c : E) :
    (¬Disjoint (ends l) (ends c) ∨ l = c) ↔ ¬Disjoint (ends l) (ends c) :=
  or_iff_left_of_imp fun hc ↦ hc ▸ h.not_disjoint_self l

/-- **A bond meeting two different bonds that meet at `u` has the end point `u`.**
arXiv:1804.02082, lines 1171–1180. -/
theorem mem_of_not_disjoint {l l' c : E} {u : V} (hne : l ≠ l') (hu : u ∈ ends l)
    (hu' : u ∈ ends l') (hc : ¬Disjoint (ends l) (ends c)) (hc' : ¬Disjoint (ends l') (ends c)) :
    u ∈ ends c := by
  obtain ⟨w, hw⟩ := h.triangle l l' c (not_disjoint_iff.mpr ⟨u, hu, hu'⟩) hc hc'
  simp only [mem_inter] at hw
  by_cases hwu : w = u
  · exact hwu ▸ hw.2
  · exact absurd (h.eq_of_mem hwu hw.1.1 hu hw.1.2 hu') hne

/-- **Double counting of the end points**: `Σ_v Σ_{l ∋ v} f(l) = 2 Σ_l f(l)`, every bond having
two end points. arXiv:1804.02082, lines 1163–1164. -/
theorem sum_vertex_sum_star [Fintype V] (f : E → ℝ) :
    ∑ v, ∑ l with v ∈ ends l, f l = 2 * ∑ l, f l := by
  simp only [sum_filter]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, h.card_ends, nsmul_eq_mul]
  norm_num

/-- **The bonds meeting a bond**: they are the bonds at its two end points, which share only the
bond itself. arXiv:1804.02082, line 1161. -/
theorem exists_sum_meet (l : E) : ∃ x y, ∀ g : E → ℝ,
    ∑ c with ¬Disjoint (ends l) (ends c), g c + g l =
      ∑ c with x ∈ ends c, g c + ∑ c with y ∈ ends c, g c := by
  classical
  obtain ⟨x, y, hxy, e⟩ := card_eq_two.mp (h.card_ends l)
  refine ⟨x, y, fun g ↦ ?_⟩
  rw [← sum_union_inter, ← filter_or, ← filter_and, ← sum_singleton g l]
  congr 2 <;> ext c
  · simp [e, -not_and, not_and_or]
  · simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨by rintro rfl; simp [e], fun hc ↦ h.eq_of_mem hxy hc.1 hc.2 (by simp [e]) (by simp [e])⟩

/-- **The bonds at the far end points of two meeting bonds**: for different bonds `l` and `l'`
sharing the end point `u`, with other end points `x` and `y`, the bonds with an end point in
`l \ l' = {x}` or `l' \ l = {y}` are those at `x` and at `y`, no bond joining `x` and `y`.
arXiv:1804.02082, lines 1171–1180. -/
theorem exists_sum_far {l l' : E} (hll' : ¬Disjoint (ends l) (ends l')) (hne : l ≠ l') :
    ∃ x y, ∀ g : E → ℝ,
      ∑ c with ¬(Disjoint (ends c) (ends l \ ends l') ∧ Disjoint (ends c) (ends l' \ ends l)),
        g c = ∑ c with x ∈ ends c, g c + ∑ c with y ∈ ends c, g c := by
  classical
  obtain ⟨u, hu, hu'⟩ := not_disjoint_iff.mp hll'
  obtain ⟨x, hxu, ex⟩ := h.exists_eq_pair hu
  obtain ⟨y, hyu, ey⟩ := h.exists_eq_pair hu'
  have hxy : x ≠ y := by
    rintro rfl
    exact hne (h.ends_injective (ex.trans ey.symm))
  have hx : ends l \ ends l' = {x} := by ext w; simp only [ex, ey]; grind
  have hy : ends l' \ ends l = {y} := by ext w; simp only [ex, ey]; grind
  refine ⟨x, y, fun g ↦ ?_⟩
  rw [← sum_union, ← filter_or]
  · simp only [hx, hy, disjoint_singleton_right, not_and_or, not_not]
  refine disjoint_filter.mpr fun c _ hcx hcy ↦ ?_
  have hc := h.mem_of_not_disjoint hne hu hu' (not_disjoint_iff.mpr ⟨x, by simp [ex], hcx⟩)
    (not_disjoint_iff.mpr ⟨y, by simp [ey], hcy⟩)
  obtain rfl := h.eq_of_mem hxu hcx hc (by simp [ex]) hu
  rw [ex] at hcy
  grind

/-- **The classes at a vertex, bounded**: for `g ≥ 0`, summing `g` of the class over the bonds at
a vertex gives at most its sum over all classes. arXiv:1804.02082, line 1163. -/
theorem sum_star_le (v : V) {g : Fin q → ℝ} (hg : ∀ k, 0 ≤ g k) :
    ∑ l with v ∈ ends l, g (cls l) ≤ ∑ k, g k := by
  rw [← sum_fiberwise _ cls]
  refine sum_le_sum fun k _ ↦ ?_
  rw [sum_congr rfl fun l hl ↦ by rw [(mem_filter.mp hl).2], sum_const, filter_filter,
    nsmul_eq_mul]
  exact mul_le_of_le_one_left (hg k) (by exact_mod_cast h.star_le v k)

/-- **The bonds meeting a bond, bounded**: for `g ≥ 0`,
`Σ_{l' meets l} g(cls l') + g(cls l) ≤ 2 Σ_k g(k)`, the bond `l` lying at both of its end points.
arXiv:1804.02082, line 1161. -/
theorem sum_meet_add_le (l : E) {g : Fin q → ℝ} (hg : ∀ k, 0 ≤ g k) :
    ∑ l' with ¬Disjoint (ends l) (ends l'), g (cls l') + g (cls l) ≤ 2 * ∑ k, g k := by
  obtain ⟨x, y, e⟩ := h.exists_sum_meet l
  rw [e fun c ↦ g (cls c), two_mul]
  exact add_le_add (h.sum_star_le x hg) (h.sum_star_le y hg)

/-- **Every bond meets at most `2q - 1` bonds**, itself included.
The factor `2(2d - 1) + 1` of arXiv:1804.02082, line 1161. -/
theorem card_meet_le (l : E) :
    ((univ.filter fun l' ↦ ¬Disjoint (ends l) (ends l')).card : ℝ) ≤ 2 * q - 1 := by
  have e := h.sum_meet_add_le l (g := fun _ ↦ 1) fun _ ↦ zero_le_one
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at e
  linarith

/-- **A bond meets at most `2 n` bonds of later classes**, with `n` the number of later classes.
arXiv:1804.02082, line 1120. -/
theorem card_meet_lt_le (l : E) :
    ((univ.filter fun l' ↦ cls l < cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) ≤
      2 * (univ.filter fun k ↦ cls l < k).card := by
  simpa [filter_filter, and_comm] using
    h.sum_meet_add_le l (g := fun k ↦ if cls l < k then 1 else 0) fun k ↦ by positivity

/-- **A bond meets at most `2(q - 1)` bonds of other classes**: at each of its two end points at
most one bond of each other class. arXiv:1804.02082, line 1120. -/
theorem card_meet_ne_le (l : E) :
    ((univ.filter fun l' ↦ cls l ≠ cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) ≤
      2 * (q - 1) := by
  have hq : ((univ.filter fun k ↦ cls l ≠ k).card : ℝ) = q - 1 := by
    rw [filter_ne, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
      Nat.cast_pred (Fin.pos (cls l))]
  have e := h.sum_meet_add_le l (g := fun k ↦ if cls l ≠ k then 1 else 0) fun k ↦ by positivity
  simpa only [sum_boole, filter_filter, ne_eq, not_true_eq_false, ite_false, add_zero, hq,
    and_comm] using e

/-- **The third bonds of a triple of bonds with a nonvanishing nested commutator, bounded**: for
meeting bonds `l`, `l'` with `cls l < cls l'`, the bonds with an end point in `l \ l'` or
`l' \ l` in later classes, plus half those in the class of `l`, number at most `2n + 1`, with `n`
the number of classes after that of `l`: at most `n` later bonds and one bond of the class of `l`
at each of the two far end points. arXiv:1804.02082, lines 1171–1180. -/
theorem card_far_le {l l' : E} (hll' : ¬Disjoint (ends l) (ends l')) (hlt : cls l < cls l') :
    farCount ends cls l l' ≤ 2 * (univ.filter fun k ↦ cls l < k).card + 1 := by
  obtain ⟨g, hg, hs, hQ⟩ := exists_laterWeight cls (cls l)
  obtain ⟨x, y, e⟩ := h.exists_sum_far hll' fun e ↦ hlt.ne (congrArg cls e)
  rw [farCount, hQ, e]
  linarith [h.sum_star_le x hg, h.sum_star_le y hg]

/-- **The meeting pairs of bonds in different classes number at most `#E (q - 1)`**, for classes
of any sizes: a pair of meeting bonds in different classes is counted once, from the bond of the
earlier class, and a bond meets at most `2(q - 1)` bonds of other classes. The count of the
gauge–matter commutators `[H_{GM,i}, H_{GM,j}]`, `i < j`, of arXiv:1804.02082, line 1120. -/
theorem sum_card_meet_lt_le :
    ∑ l, ((univ.filter fun l' ↦ cls l < cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) ≤
      Fintype.card E * (q - 1) := by
  have e : 2 * ∑ l, ((univ.filter fun l' ↦ cls l < cls l' ∧
      ¬Disjoint (ends l) (ends l')).card : ℝ) =
      ∑ l, ((univ.filter fun l' ↦ cls l ≠ cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum]
    rw [two_mul]
    nth_rw 2 [sum_comm]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ sum_congr rfl fun l' _ ↦ ?_
    rcases lt_trichotomy (cls l) (cls l') with hlt | heq | hgt
    · simp [hlt, hlt.ne, hlt.not_gt]
    · simp [heq]
    · simp [hgt, hgt.ne', hgt.not_gt, disjoint_comm]
  have hle := e.trans_le (sum_le_sum fun l _ ↦ h.card_meet_ne_le l)
  rw [sum_const, card_univ, nsmul_eq_mul] at hle
  linarith

/-- **The triples of three bonds, bounded**: with `n(l)` the number of classes after that of `l`,
the meeting pairs `l`, `l'` with `cls l < cls l'`, each weighted with `2 n(l) + 1`, count at most
`2 #E (q - 1) ((2q - 1)/3 + 1/2)`, if the `q` classes have `#E/q` bonds each or if `q ≤ 2`. For
classes of equal size a bond meets at most `2 n(l)` bonds of later classes; for `q ≤ 2` the weight
is at most `3` and there are at most `#E (q - 1)` pairs. arXiv:1804.02082, lines 1171–1180. -/
theorem sum_card_meet_lt_mul_le
    (hq : (∀ k, q * (univ.filter fun l ↦ cls l = k).card = Fintype.card E) ∨ q ≤ 2) :
    ∑ l, ((univ.filter fun l' ↦ cls l < cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) *
        (2 * (univ.filter fun k ↦ cls l < k).card + 1) ≤
      Fintype.card E * (2 * ((q - 1) * ((2 * q - 1) / 3 + 1 / 2))) := by
  rcases hq with hbal | hq
  · rw [← sum_comp_eq_of_card_fiber hbal (sum_two_mul_card_lt_mul q)]
    exact sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_right (h.card_meet_lt_le l) (by positivity)
  have hn (l : E) : 2 * ((univ.filter fun k ↦ cls l < k).card : ℝ) + 1 ≤ 3 := by
    have : (univ.filter fun k ↦ cls l < k).card ≤ 1 := by
      rw [filter_lt_eq_Ioi, Fin.card_Ioi]
      omega
    have : ((univ.filter fun k ↦ cls l < k).card : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  refine (sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left (hn l) (Nat.cast_nonneg _)).trans ?_
  rw [← sum_mul]
  have hle := h.sum_card_meet_lt_le
  interval_cases q
  · have : IsEmpty E := ⟨fun l ↦ (cls l).elim0⟩
    simp
  · norm_num at hle ⊢
    linarith
  · norm_num at hle ⊢
    linarith

/-- **Matchings on a regular lattice are perfect**: if every vertex is an end point of `q` bonds,
it is an end point of exactly one bond of each of the `q` classes. arXiv:1804.02082, `Trott`
(line 560). -/
theorem toPerfect (hcard : ∀ v, (univ.filter fun l ↦ v ∈ ends l).card = q) :
    IsMatchingSplitting ends cls where
  toIsMatchingSplittingLE := h
  star v k := by
    refine (sum_eq_sum_iff_of_le fun k _ ↦ h.star_le v k).mp ?_ k (mem_univ k)
    simp only [← filter_filter]
    rw [← card_eq_sum_card_fiberwise fun l _ ↦ mem_univ (cls l), hcard]
    simp

end IsMatchingSplittingLE

/-! ### Perfect matchings -/

namespace IsMatchingSplitting

variable (h : IsMatchingSplitting ends cls)
include h

/-- **The classes at a vertex**: summing a function of the class over the bonds at a vertex gives
its sum over all classes. arXiv:1804.02082, line 1163. -/
theorem sum_star (v : V) (g : Fin q → ℝ) : ∑ l with v ∈ ends l, g (cls l) = ∑ k, g k := by
  rw [← sum_fiberwise _ cls]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [sum_congr rfl fun l hl ↦ by rw [(mem_filter.mp hl).2], sum_const, filter_filter, h.star,
    one_smul]

/-- Every vertex is an end point of `q` bonds. arXiv:1804.02082, line 1163. -/
theorem card_star (v : V) : ((univ.filter fun l ↦ v ∈ ends l).card : ℝ) = q := by
  simpa using h.sum_star v fun _ ↦ 1

/-- **Double counting**: `2 Σ_l g(cls l) = #V Σ_k g(k)`, every bond having two end points.
The factor `𝒩_links/d` of arXiv:1804.02082, lines 1120 and 1171. -/
theorem two_mul_sum [Fintype V] (g : Fin q → ℝ) :
    2 * ∑ l, g (cls l) = Fintype.card V * ∑ k, g k := by
  simp [← h.sum_vertex_sum_star, h.sum_star]

/-- **Perfect matchings have equal sizes**: each of the `q` classes has `#E/q` bonds. The factor
`𝒩_links/(2d)` of arXiv:1804.02082, lines 1120 and 1171. -/
theorem mul_card_class [Finite V] (k : Fin q) :
    q * (univ.filter fun l ↦ cls l = k).card = Fintype.card E := by
  have := Fintype.ofFinite V
  have h₁ := h.two_mul_sum fun j ↦ if j = k then 1 else 0
  have h₂ := h.two_mul_sum fun _ ↦ 1
  simp only [sum_boole, sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fin, filter_eq',
    mem_univ, ite_true, card_singleton, Nat.cast_one] at h₁ h₂
  exact_mod_cast (by linear_combination (q * h₁ - h₂) / 2 :
    (q * (univ.filter fun l ↦ cls l = k).card : ℝ) = Fintype.card E)

/-- **The bonds meeting a bond**: `Σ_{l' meets l} g(cls l') + g(cls l) = 2 Σ_k g(k)`.
arXiv:1804.02082, line 1161. -/
theorem sum_meet_add (l : E) (g : Fin q → ℝ) :
    ∑ l' with ¬Disjoint (ends l) (ends l'), g (cls l') + g (cls l) = 2 * ∑ k, g k := by
  obtain ⟨x, y, e⟩ := h.exists_sum_meet l
  rw [e fun c ↦ g (cls c), h.sum_star, h.sum_star, two_mul]

/-- Every bond meets `2q - 1` bonds, itself included.
The factor `2(2d - 1) + 1` of arXiv:1804.02082, line 1161. -/
theorem card_meet (l : E) :
    ((univ.filter fun l' ↦ ¬Disjoint (ends l) (ends l')).card : ℝ) = 2 * q - 1 := by
  have e := h.sum_meet_add l fun _ ↦ 1
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin] at e
  linarith

/-- A bond meets `2 n` bonds of later classes, with `n` the number of later classes.
arXiv:1804.02082, line 1120. -/
theorem card_meet_lt (l : E) :
    ((univ.filter fun l' ↦ cls l < cls l' ∧ ¬Disjoint (ends l) (ends l')).card : ℝ) =
      2 * (univ.filter fun k ↦ cls l < k).card := by
  simpa [filter_filter, and_comm] using h.sum_meet_add l fun k ↦ if cls l < k then 1 else 0

/-- **The third bonds of a triple of bonds with a nonvanishing nested commutator**: for meeting
bonds `l`, `l'` with `cls l < cls l'`, the bonds with an end point in `l \ l'` or `l' \ l` in
later classes, plus half those in the class of `l`, number `2n + 1`, with `n` the number of
classes after that of `l`: the `n` later bonds at each far end point, and the bond of the class
of `l` at the far end point of `l'`. arXiv:1804.02082, lines 1171–1180. -/
theorem card_far {l l' : E} (hll' : ¬Disjoint (ends l) (ends l')) (hlt : cls l < cls l') :
    farCount ends cls l l' = 2 * (univ.filter fun k ↦ cls l < k).card + 1 := by
  obtain ⟨g, -, hs, hQ⟩ := exists_laterWeight cls (cls l)
  obtain ⟨x, y, e⟩ := h.exists_sum_far hll' fun e ↦ hlt.ne (congrArg cls e)
  rw [farCount, hQ, e, h.sum_star, h.sum_star, hs]
  ring

end IsMatchingSplitting

end LGT
