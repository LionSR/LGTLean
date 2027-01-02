/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.LevelCuts

/-!
# The distance on the open hypercubic lattice

The open hypercubic lattice `LGT.hypercubicOpen L d` has the vertices `{0, …, L - 1}^d` and the
links from `x` to `x + e_μ`, for `x_μ < L - 1`. A path may pass links in both directions. Each link
changes one coordinate by one, so a path from `x` to `y` has at least `|x - y|₁ = ∑_i |x_i - y_i|`
links. Conversely there is a path with exactly this number of links, which changes a coordinate
with `x_i ≠ y_i` towards `y_i` in each step. So `|x - y|₁` is the distance of `x` and `y` in the
lattice.

## Main definitions

* `LGT.segmentSum` — the distance `|x - y|₁`.

## Main results

* `LGT.segmentSum_le_length` — a path from `x` to `y` has at least `|x - y|₁` links.
* `LGT.exists_length_eq_segmentSum` — some path has exactly `|x - y|₁` links.
-/

namespace LGT

variable {L d : ℕ}

/-- The distance `|x - y|₁ = Σ_i |x_i - y_i|` on `{0, …, L - 1}^d`. -/
def segmentSum (x y : Fin d → Fin L) : ℕ :=
  ∑ i, segmentDist (x i) (y i)

theorem segmentSum_comm (x y : Fin d → Fin L) : segmentSum x y = segmentSum y x :=
  Finset.sum_congr rfl fun i _ ↦ by simp only [segmentDist]; omega

/-- Along a link `e` in the direction `i`, from `x` to `x + e_i`, only the term of `i` in the
distance from `y` changes: `|x + e_i - y|₁ + |y_i - x_i| = |x - y|₁ + |y_i - (x_i + 1)|`. -/
theorem segmentSum_step (y : Fin d → Fin L) (e : HypercubicOpenLink L d) :
    segmentSum ((hypercubicOpen L d).dst e) y + ((y e.val.2 : ℤ) - e.val.1 e.val.2).natAbs =
      segmentSum ((hypercubicOpen L d).src e) y +
        ((y e.val.2 : ℤ) - (e.val.1 e.val.2 + 1)).natAbs := by
  classical
  simp only [segmentSum]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.val.2),
    ← Finset.add_sum_erase (a := e.val.2) (f := fun i ↦ segmentDist ((hypercubicOpen L d).src e i)
      (y i)) _ (Finset.mem_univ e.val.2)]
  have h : ∑ i ∈ Finset.univ.erase e.val.2, segmentDist ((hypercubicOpen L d).dst e i) (y i) =
      ∑ i ∈ Finset.univ.erase e.val.2, segmentDist ((hypercubicOpen L d).src e i) (y i) :=
    Finset.sum_congr rfl fun i hi ↦ by
      rw [show (hypercubicOpen L d).dst e i = (hypercubicOpen L d).src e i from
        hypercubicOpenStep_of_ne _ _ (Finset.ne_of_mem_erase hi)]
  have h1 : segmentDist ((hypercubicOpen L d).dst e e.val.2) (y e.val.2) =
      ((y e.val.2 : ℤ) - (e.val.1 e.val.2 + 1)).natAbs := by
    rw [segmentDist, show ((hypercubicOpen L d).dst e e.val.2 : ℕ) = e.val.1 e.val.2 + 1 from
      hypercubicOpenStep_self _ _ _, Nat.cast_add, Nat.cast_one]
  have h2 : segmentDist ((hypercubicOpen L d).src e e.val.2) (y e.val.2) =
      ((y e.val.2 : ℤ) - e.val.1 e.val.2).natAbs := rfl
  rw [h, h1, h2]
  ring

/-- **A path from `x` to `y` has at least `|x - y|₁` links.** -/
theorem segmentSum_le_length : ∀ {x y : Fin d → Fin L} (p : (hypercubicOpen L d).Path x y),
    segmentSum x y ≤ p.length
  | _, _, .nil v => by simp [segmentSum, segmentDist]
  | _, y, .forward e p => by
    have h1 := segmentSum_le_length p
    have h2 := segmentSum_step y e
    rw [Lattice.Path.length]
    omega
  | _, y, .backward e p => by
    have h1 := segmentSum_le_length p
    have h2 := segmentSum_step y e
    rw [Lattice.Path.length]
    omega

/-- **There is a path from `x` to `y` with `|x - y|₁` links.** -/
theorem exists_length_eq_segmentSum (x y : Fin d → Fin L) :
    ∃ p : (hypercubicOpen L d).Path x y, p.length = segmentSum x y := by
  induction hk : segmentSum x y generalizing x with
  | zero =>
    obtain rfl : x = y := funext fun i ↦ by
      have h := (Finset.sum_eq_zero_iff.1 hk) i (Finset.mem_univ i)
      simp only [segmentDist] at h
      exact Fin.ext (by omega)
    exact ⟨.nil x, rfl⟩
  | succ k ih =>
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! h
      rw [funext h] at hk
      simp [segmentSum, segmentDist] at hk
    have hi' : (x i : ℕ) ≠ y i := fun h ↦ hi (Fin.ext h)
    rcases lt_or_gt_of_ne hi' with h | h
    · -- a step in the direction `i`
      let e : HypercubicOpenLink L d := ⟨(x, i), show (x i : ℕ) + 1 < L by omega⟩
      have h2 : segmentSum ((hypercubicOpen L d).dst e) y + ((y i : ℤ) - x i).natAbs =
        segmentSum x y + ((y i : ℤ) - (x i + 1)).natAbs := segmentSum_step y e
      obtain ⟨p, hp⟩ := ih ((hypercubicOpen L d).dst e) (by omega)
      exact ⟨.forward e p, congrArg (· + 1) hp⟩
    · -- a step against the direction `i`
      let x' : Fin d → Fin L := Function.update x i ⟨x i - 1, by omega⟩
      have hx' : (x' i : ℕ) = x i - 1 := by simp [x']
      let e : HypercubicOpenLink L d := ⟨(x', i), show (x' i : ℕ) + 1 < L by omega⟩
      have hd : (hypercubicOpen L d).dst e = x := by
        funext j
        by_cases hj : j = i
        · subst hj
          refine Fin.ext ((hypercubicOpenStep_self _ _ _).trans ?_)
          change (x' j : ℕ) + 1 = _
          omega
        · refine (hypercubicOpenStep_of_ne _ _ hj).trans ?_
          simp [e, x', hj]
      have h2 : segmentSum ((hypercubicOpen L d).dst e) y + ((y i : ℤ) - x' i).natAbs =
        segmentSum ((hypercubicOpen L d).src e) y + ((y i : ℤ) - (x' i + 1)).natAbs :=
        segmentSum_step y e
      rw [hd] at h2
      obtain ⟨p, hp⟩ := ih ((hypercubicOpen L d).src e) (by omega)
      rw [← hd]
      exact ⟨.backward e p, congrArg (· + 1) hp⟩

end LGT
