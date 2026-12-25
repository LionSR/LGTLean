/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ColumnNorm
import LGTLean.Net.MatrixElements
import LGTLean.Reduction.UniformSystem

/-!
# The columns of a Wilson loop

Let the entries of the link variables and of their inverses have columns whose sums of absolute
values are at most `c`, in a given basis. For a representation of dimension `r` a Wilson loop along
a path with `k ≥ 1` links then has columns with sums at most `(r c)^k`
(`LGT.GaugeSystem.isColumnBounded_wilsonLoop`): the trace of a product of `k` matrices of operators
has `r^k` terms.

Selection rules pass from the links to the Wilson lines: if the matrix elements of the link
variable of a link from `x` to `y`, and of its inverse from `y` to `x`, are zero unless a relation
`r_{xy}` holds between the basis states, and the relations compose, `r_{xy} ∘ r_{yz} ⊆ r_{xz}`, then
the matrix elements of a Wilson line from `x` to `y` are zero unless `r_{xy}` holds
(`LGT.GaugeSystem.elementsIn_wilsonLine`).

For a system with the same link at every link of the lattice, in a product basis, the hypotheses are
statements about one link (`LGT.GaugeSystem.IsUniform.isColumnBounded_linkEmb`,
`LGT.GaugeSystem.IsUniform.elementsIn_linkEmb`).

## Main results

* `LGT.GaugeSystem.isColumnBounded_wilsonLoop` — **the columns of a Wilson loop**.
* `LGT.GaugeSystem.elementsIn_wilsonLine` — selection rules of Wilson lines.
-/

open ManyBody Matrix

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} {Λ : Lattice V E} {X M : Type*}
  [AddCommGroup M] [Module ℂ M]

section Wilson

variable {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {S : GaugeSystem Λ D AL AM (Module.End ℂ M)}
  {b : Module.Basis X ℂ M}

section Column

variable {c : ℝ} (hc : 0 ≤ c) (hU : ∀ e i j, IsColumnBounded b (S.U e i j) c)
  (hUrev : ∀ e i j, IsColumnBounded b (S.Urev e i j) c)

omit [DecidableEq n] in
include hc in
/-- One more link: the columns of `Σ_l A_{jl} W_{lk}`. -/
theorem normOne_mul_apply_le {A W : Matrix n n (Module.End ℂ M)}
    (hA : ∀ i j, IsColumnBounded b (A i j) c) {C : ℝ} {k : n} {y : M}
    (hW : ∑ l, normOne b (W l k y) ≤ C) (j : n) : normOne b ((A * W) j k y) ≤ c * C := by
  rw [Matrix.mul_apply, LinearMap.sum_apply]
  refine (normOne_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun l _ ↦ (hA j l).apply_le (W l k y)) ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hW hc

include hc hU hUrev

/-- The columns of a Wilson line, summed over its first index. -/
theorem sum_normOne_wilsonLine_le : ∀ {x y : V} (p : Λ.Path x y) (k : n) (z : X),
    ∑ j, normOne b (S.wilsonLine p j k (b z)) ≤ (Fintype.card n * c) ^ p.length
  | _, _, .nil _, k, z => by
    rw [wilsonLine_nil, Finset.sum_eq_single k]
    · simp [normOne_basis, Lattice.Path.length]
    · intro j _ hj
      rw [Matrix.one_apply_ne hj, LinearMap.zero_apply, normOne_zero]
    · exact fun h ↦ absurd (Finset.mem_univ k) h
  | _, _, .forward e p, k, z => by
    rw [wilsonLine_forward]
    refine (Finset.sum_le_sum fun j _ ↦
      normOne_mul_apply_le hc (hU e) (sum_normOne_wilsonLine_le p k z) j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Lattice.Path.length, pow_succ']
    ring
  | _, _, .backward e p, k, z => by
    rw [wilsonLine_backward]
    refine (Finset.sum_le_sum fun j _ ↦
      normOne_mul_apply_le hc (hUrev e) (sum_normOne_wilsonLine_le p k z) j).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Lattice.Path.length, pow_succ']
    ring

/-- **The columns of a Wilson loop** along a path with at least one link have sums of absolute
values at most `(r c)^k`, `r` the dimension of the representation and `k` the number of links of the
path. -/
theorem isColumnBounded_wilsonLoop {x : V} (p : Λ.Path x x) (hp : 0 < p.length) :
    IsColumnBounded b (S.wilsonLoop p) ((Fintype.card n * c) ^ p.length) := fun z ↦ by
  rw [wilsonLoop, Matrix.trace, LinearMap.sum_apply]
  refine (normOne_sum_le _ _).trans ?_
  have key : ∀ k, normOne b (S.wilsonLine p k k (b z)) ≤
      c * (Fintype.card n * c) ^ (p.length - 1) := fun k ↦ by
    cases p with
    | nil => exact absurd hp (lt_irrefl _)
    | forward e p =>
      rw [wilsonLine_forward]
      exact normOne_mul_apply_le hc (hU e) (sum_normOne_wilsonLine_le hc hU hUrev p k z) k
    | backward e p =>
      rw [wilsonLine_backward]
      exact normOne_mul_apply_le hc (hUrev e) (sum_normOne_wilsonLine_le hc hU hUrev p k z) k
  refine (Finset.sum_le_sum fun k _ ↦ key k).trans_eq ?_
  obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hl, Nat.succ_sub_one, pow_succ']
  ring

end Column

/-- **Selection rules of Wilson lines.** -/
theorem elementsIn_wilsonLine {r : V → V → X → X → Prop} (h1 : ∀ x s, r x x s s)
    (hr : ∀ x y z s s' s'', r x y s s' → r y z s' s'' → r x z s s'')
    (hU : ∀ e i j, ElementsIn b (r (Λ.src e) (Λ.dst e)) (S.U e i j))
    (hUrev : ∀ e i j, ElementsIn b (r (Λ.dst e) (Λ.src e)) (S.Urev e i j)) :
    ∀ {x y : V} (p : Λ.Path x y) (i j : n), ElementsIn b (r x y) (S.wilsonLine p i j)
  | _, _, .nil _, i, j => by
    rw [wilsonLine_nil]
    by_cases h : i = j
    · rw [h, Matrix.one_apply_eq]
      exact ElementsIn.one (h1 _)
    · rw [Matrix.one_apply_ne h]
      exact ElementsIn.zero
  | _, _, .forward e p, i, j => by
    rw [wilsonLine_forward, Matrix.mul_apply]
    exact ElementsIn.sum _ fun l _ ↦
      (hU e i l).mul (hr _ _ _) (elementsIn_wilsonLine h1 hr hU hUrev p l j)
  | _, _, .backward e p, i, j => by
    rw [wilsonLine_backward, Matrix.mul_apply]
    exact ElementsIn.sum _ fun l _ ↦
      (hUrev e i l).mul (hr _ _ _) (elementsIn_wilsonLine h1 hr hU hUrev p l j)

end Wilson

namespace IsUniform

variable [DecidableEq V] [DecidableEq E] {AL AM Y Z : Type*} [Ring AL] [Algebra ℂ AL]
  [Ring AM] [Algebra ℂ AM]
  {S : GaugeSystem Λ D (fun _ ↦ AL) (fun _ ↦ AM) (Module.End ℂ M)}
  {b : Module.Basis ((V → Y) × (E → Z)) ℂ M} {ℓ : GaugeLink D AL} {μ : Matter D AM}
  {ρ : AL → Z → Z →₀ ℂ} {η : AM → Y → Y →₀ ℂ} (h : S.IsUniform b ℓ μ ρ η)

include h

/-- The columns of an operator of a link are those of the operator on the one link. -/
theorem isColumnBounded_linkEmb {a : AL} {c : ℝ}
    (ha : ∀ z, ∑ z' ∈ (ρ a z).support, ‖ρ a z z'‖ ≤ c) (e : E) :
    IsColumnBounded b (S.linkEmb e a) c := fun x ↦ by
  rw [h.linkEmb, Finsupp.sum]
  refine (normOne_sum_le _ _).trans ((Finset.sum_le_sum fun z _ ↦ ?_).trans (ha (x.2 e)))
  rw [normOne_smul, normOne_basis, mul_one]

/-- An operator of a link changes the label of this link only, by a matrix element of the operator
on the one link. -/
theorem elementsIn_linkEmb (a : AL) (e : E) :
    ElementsIn b (fun x x' ↦ ∃ z, ρ a (x'.2 e) z ≠ 0 ∧ x = (x'.1, Function.update x'.2 e z))
      (S.linkEmb e a) := fun x x' hx ↦ by
  rw [h.linkEmb, Finsupp.sum, map_sum, Finsupp.finsetSum_apply] at hx
  obtain ⟨z, hz, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  refine ⟨z, Finsupp.mem_support_iff.1 hz, ?_⟩
  by_contra h2
  rw [map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne h2, smul_zero] at h1
  exact h1 rfl

end IsUniform

end GaugeSystem

end LGT
