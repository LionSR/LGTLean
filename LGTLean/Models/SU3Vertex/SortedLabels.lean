/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.BandSymmetry
import LGTLean.Models.SU3Vertex.OrderedChain

/-!
# Sorting the two triples of a chain does not change its matrices

## Setting

A loop chain `Q : LoopChain` is a pair of triples `x = Q.x`, `y = Q.y` in `ℕ³`, each with a zero
entry. With a length `n` and an excess `t` it describes a sector of the trivalent `SU(3)` vertex of
dimension `n + 1`, with the basis of naive kets `k_j`, `0 ≤ j ≤ n`, whose link quanta are
`X = x + j` (`rise Q.x j`) on the links `12, 20, 01` between the legs `0, 1, 2`, and
`Y = y + n - j` on the links `21, 02, 10`, and in which the determinant creator of one species
occurs `t` times.

The seventh Casimir operator is described on the chain by two five-diagonal matrices
`M_s = Q.mat s n t`, `s` being a species. Their entries are integers computed from the triples
`x + j` and `y + n - j`.

## Main definitions

* `LGT.SU3Vertex.LoopChart.Sorts`: `Sorts x y` if `y` is obtained from `x` by finitely many
  interchanges of neighbouring entries.

## Main result

`LGT.SU3Vertex.LoopChart.LoopChain.sorted_version`: for every chain `Q` there is a chain `R` whose
triples are the nondecreasing rearrangements of those of `Q`, with `R.mat s n t = Q.mat s n t` for
all `s`, `n`, `t`.

The two triples are sorted independently. The sectors of `Q` and `R` are in general different, and
so are the denominators `Q.scale`; only the matrices with cleared denominators agree. This suffices
for statements on the multiplicity of the eigenvalues of `M_A M_B`.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.PolynomialCertificate

/-- The triple `y` is obtained from `x` by finitely many interchanges of neighbouring entries. -/
inductive Sorts : (Fin 3 → ℕ) → (Fin 3 → ℕ) → Prop
  /-- No interchange. -/
  | refl (x) : Sorts x x
  /-- One interchange, followed by others. -/
  | step (b : Bool) {x y} (h : Sorts (interchange b x) y) : Sorts x y

/-- Every triple of natural numbers can be sorted by interchanges of neighbouring entries. -/
theorem sorted_counts (x : Fin 3 → ℕ) :
    ∃ y, Sorts x y ∧ InOrder (counts y) := by
  let P (v : Fin 3 → ℝ) :=
    ∀ u : Fin 3 → ℕ, counts u = v → ∃ y, Sorts u y ∧ InOrder (counts y)
  suffices P (counts x) from this x rfl
  refine order_counts (P := P) ?_ ?_ (counts_nonneg x)
  · rintro _ _ hv u rfl
    exact ⟨u, .refl _, hv⟩
  · rintro _ _ b _ h u rfl
    obtain ⟨y, hy, ho⟩ := h _ (counts_interchange b u)
    exact ⟨y, .step b hy, ho⟩

namespace Sorts

variable {x y : Fin 3 → ℕ}

/-- Interchanges preserve the property of having a zero entry. -/
theorem hasZero (h : Sorts x y) (hx : ∃ i, x i = 0) : ∃ i, y i = 0 := by
  induction h with
  | refl => exact hx
  | @step b x y _ ih =>
    apply ih
    obtain ⟨i, hi⟩ := hx
    refine ⟨interchange b id i, ?_⟩
    cases b <;> fin_cases i <;> exact hi

/-- Interchanges preserve the sum of the entries. -/
theorem sum_eq (h : Sorts x y) : ∑ i, y i = ∑ i, x i := by
  induction h with
  | refl => rfl
  | step b _ ih =>
    rw [ih]
    cases b <;> simp [interchange, Fin.sum_univ_three] <;> omega

/-- Interchanges commute with adding a number to all entries. -/
theorem rise_both (h : Sorts x y) (j : ℕ) : Sorts (rise x j) (rise y j) := by
  induction h with
  | refl => exact .refl _
  | @step b x y _ ih =>
    have he : rise (interchange b x) j = interchange b (rise x j) := by
      funext i; cases b <;> fin_cases i <;> rfl
    rw [he] at ih
    exact .step b ih

/-- `V(x) V(x - 1)` is invariant under interchanges. -/
theorem second (h : Sorts x y) : (secondSize y : ℝ) = secondSize x := by
  induction h with
  | refl => rfl
  | step b _ ih => exact ih.trans (second_interchange b _)

/-- The diagonal entry and the two nearest off-diagonal magnitudes of the matrix `M_s` are
invariant under interchanges in one of the two triples. -/
theorem entries (h : Sorts x y) (z : Fin 3 → ℕ) (s : Bool) (t : ℕ) :
    (center s y z t : ℝ) = center s x z t ∧
    (firstEntry s y z t : ℝ) = firstEntry s x z t ∧
    (firstEntry s z y t : ℝ) = firstEntry s z x t := by
  induction h with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | @step b x y _ ih =>
    have hh := first_interchange s b x z t
    exact ⟨ih.1.trans (center_interchange s b x z t),
      ih.2.1.trans hh.1, ih.2.2.trans hh.2⟩

end Sorts

namespace LoopChain

variable {Q R : LoopChain}

/-- If the triples of `R` are obtained by interchanges from those of `Q`, then the matrices `M_s`
of `Q` and `R` agree. -/
theorem sorted_mat (hx : Sorts Q.x R.x) (hy : Sorts Q.y R.y) (s : Bool) (n t : ℕ) :
    (R.mat s n t : Matrix _ _ ℝ) = Q.mat s n t := by
  ext i j
  have ha := hx.rise_both j.val
  have hb := hy.rise_both (n - j.val)
  have h := ha.entries (rise R.y (n - j.val)) s t
  have h' := hb.entries (rise Q.x j.val) s t
  simp only [mat, Matrix.of_apply]
  rw [h.1, h.2.1, h.2.2, ha.second, hb.second, center_symm s (rise Q.x j.val),
    h'.1, h'.2.1, h'.2.2, center_symm]

/-- **Sorting.** For every chain `Q` there is a chain `R` with nondecreasing triples, with the same
sums of the entries as those of `Q`, and with the same matrices `M_s` for all `s`, `n`, `t`. -/
theorem sorted_version (Q : LoopChain) :
    ∃ R : LoopChain, InOrder (counts R.x) ∧ InOrder (counts R.y) ∧
    (∑ i, R.x i) = ∑ i, Q.x i ∧ (∑ i, R.y i) = ∑ i, Q.y i ∧
    ∀ s n t, (R.mat s n t : Matrix _ _ ℝ) = Q.mat s n t := by
  obtain ⟨x, hx, ho⟩ := sorted_counts Q.x
  obtain ⟨y, hy, hp⟩ := sorted_counts Q.y
  exact ⟨⟨x, y, hx.hasZero Q.hx, hy.hasZero Q.hy⟩, ho, hp, hx.sum_eq, hy.sum_eq, sorted_mat hx hy⟩

end LoopChain

end LGT.SU3Vertex.LoopChart

end
