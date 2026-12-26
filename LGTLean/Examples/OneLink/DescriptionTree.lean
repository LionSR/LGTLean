/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Ring.GeomSum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Description trees of type `(2, 2)`

The trees of Cori and Schaeffer in the form used in arXiv:2611.11670, the text before equation
`eq:gww-tree-refinement`: plane trees with a natural number on every vertex such that a leaf has
label `2`, an internal vertex other than the root has a label between `2` and `2` plus the sum of
the labels of its children, and the root has the largest value allowed. The statistic `ν` is the
number of leaves plus the number of internal vertices whose label is the largest value allowed; the
root always counts.

A plane forest is encoded by its first tree and the remaining trees (`LGT.OneLink.PlaneForest`).
A description tree with `s ≥ 1` edges is its root with the forest of its children, a forest with `s`
vertices (`LGT.OneLink.descriptionTrees`). The polynomial
`F_n(z, y) = Σ_f z^{stat f} y^{labelSum f}` over the forests with `n` vertices satisfies
`(y - 1) F_{n+1}(y) = y² Σ_{i+j=n} ((1 + z (y - 1)) F_i(y) - F_i(1)) F_j(y)`
(`LGT.OneLink.forestSum_succ`).

Nothing here mentions a gauge theory; it is a statement of enumerative combinatorics and belongs in
a general library.
-/

open Finset

namespace LGT.OneLink

/-- A plane forest with a natural number on every vertex: empty, or the first tree, given by the
label of its root and the forest of the children of the root, followed by the other trees. -/
inductive PlaneForest
  | nil : PlaneForest
  | cons (label : ℕ) (children rest : PlaneForest) : PlaneForest
  deriving DecidableEq

namespace PlaneForest

/-- The sum of the labels of the roots. -/
def labelSum : PlaneForest → ℕ
  | nil => 0
  | cons l _ r => l + labelSum r

/-- The number of vertices. -/
def size : PlaneForest → ℕ
  | nil => 0
  | cons _ c r => size c + size r + 1

/-- The number of leaves. -/
def leaves : PlaneForest → ℕ
  | nil => 0
  | cons _ c r => (if c = nil then 1 else 0) + leaves c + leaves r

/-- The number of internal vertices whose label is `2` plus the sum of the labels of the
children. -/
def maximal : PlaneForest → ℕ
  | nil => 0
  | cons l c r => (if c ≠ nil ∧ l = 2 + labelSum c then 1 else 0) + maximal c + maximal r

/-- The condition of type `(2, 2)` on the labels: every label is between `2` and `2` plus the sum
of the labels of the children. For a leaf this says that the label is `2`. -/
def IsDescription : PlaneForest → Prop
  | nil => True
  | cons l c r => 2 ≤ l ∧ l ≤ 2 + labelSum c ∧ IsDescription c ∧ IsDescription r

/-- The statistic `ν` of arXiv:2611.11670: leaves and maximal internal vertices. -/
def stat (f : PlaneForest) : ℕ := leaves f + maximal f

theorem stat_cons (l : ℕ) (c r : PlaneForest) (h2 : 2 ≤ l) (hl : l ≤ 2 + labelSum c) :
    stat (cons l c r) = (if l = 2 + labelSum c then 1 else 0) + (stat c + stat r) := by
  by_cases hc : c = nil
  · subst hc
    have : l = 2 + labelSum nil := by simp only [labelSum] at hl ⊢; omega
    simp only [stat, leaves, maximal, this, ite_true, ne_eq, not_true_eq_false, false_and,
      ite_false]
    ring
  · simp only [stat, leaves, maximal, hc, ite_false, ne_eq, not_false_eq_true, true_and]
    ring

theorem one_le_stat {f : PlaneForest} (hf : f ≠ nil) : 1 ≤ stat f := by
  have h : ∀ g : PlaneForest, g ≠ nil → 1 ≤ leaves g := by
    intro g
    induction g with
    | nil => simp
    | cons l c r hc _ =>
      intro _
      by_cases h : c = nil
      · simp only [leaves, h, ite_true]; omega
      · have := hc h
        simp only [leaves]; omega
  exact (h f hf).trans (Nat.le_add_right _ _)

theorem size_eq_zero {f : PlaneForest} : size f = 0 ↔ f = nil := by
  cases f <;> simp [size]

/-- The description forests with `n` vertices. -/
def forests : ℕ → Finset PlaneForest
  | 0 => {nil}
  | n + 1 => (antidiagonal n).attach.biUnion fun p ↦
      have h1 : p.1.1 < n + 1 := by have := mem_antidiagonal.mp p.2; omega
      have h2 : p.1.2 < n + 1 := by have := mem_antidiagonal.mp p.2; omega
      ((forests p.1.1 ×ˢ forests p.1.2).sigma fun q ↦ Icc 2 (2 + labelSum q.1)).image
        fun q ↦ cons q.2 q.1.1 q.1.2

theorem mem_forests {n : ℕ} {f : PlaneForest} :
    f ∈ forests n ↔ IsDescription f ∧ size f = n := by
  induction f generalizing n with
  | nil =>
    cases n with
    | zero => simp [forests, IsDescription, size]
    | succ n => simp [forests, size]
  | cons l c r hc hr =>
    cases n with
    | zero => simp [forests, size]
    | succ n =>
      simp only [forests, mem_biUnion, mem_attach, true_and, Subtype.exists, mem_image, mem_sigma,
        mem_product, mem_Icc, Sigma.exists, Prod.exists, cons.injEq, mem_antidiagonal,
        IsDescription, size]
      constructor
      · rintro ⟨i, j, hij, c', r', l', ⟨⟨h1, h2⟩, h3, h4⟩, rfl, rfl, rfl⟩
        obtain ⟨a1, a2⟩ := hc.mp h1
        obtain ⟨b1, b2⟩ := hr.mp h2
        exact ⟨⟨h3, h4, a1, b1⟩, by omega⟩
      · rintro ⟨⟨h3, h4, a1, b1⟩, hs⟩
        exact ⟨size c, size r, by omega, c, r, l, ⟨⟨hc.mpr ⟨a1, rfl⟩, hr.mpr ⟨b1, rfl⟩⟩, h3, h4⟩,
          rfl, rfl, rfl⟩

end PlaneForest

open PlaneForest

/-- **The description trees of type `(2, 2)` with `s` edges**: a root with a nonempty forest `f` of
`s` further vertices and the largest label allowed, `2 + labelSum f`. -/
def descriptionTrees (s : ℕ) : Finset PlaneForest :=
  ((forests s).filter (· ≠ nil)).image fun f ↦ cons (2 + labelSum f) f nil

theorem mem_descriptionTrees {s : ℕ} {t : PlaneForest} :
    t ∈ descriptionTrees s ↔ ∃ l f, t = cons l f nil ∧ f ≠ nil ∧ l = 2 + labelSum f ∧
      IsDescription t ∧ size f = s := by
  simp only [descriptionTrees, mem_image, mem_filter, mem_forests]
  constructor
  · rintro ⟨f, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨_, f, rfl, h3, rfl, ⟨by omega, le_rfl, h1, trivial⟩, h2⟩
  · rintro ⟨l, f, rfl, h3, rfl, ⟨-, -, h1, -⟩, h2⟩
    exact ⟨f, ⟨⟨h1, h2⟩, h3⟩, rfl⟩

section Sum

variable {R : Type*} [CommRing R]

/-- `F_n(z, y) = Σ_f z^{stat f} y^{labelSum f}` over the description forests with `n` vertices. -/
def forestSum (n : ℕ) (z y : R) : R := ∑ f ∈ forests n, z ^ stat f * y ^ labelSum f

@[simp]
theorem forestSum_zero (z y : R) : forestSum 0 z y = 1 := by
  simp [forestSum, forests, stat, leaves, maximal, labelSum]

theorem map_forestSum {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) (z y : R) :
    φ (forestSum n z y) = forestSum n (φ z) (φ y) := by
  simp [forestSum]

/-- Summation over the label of the first root. -/
private theorem sum_label (S : ℕ) (z y : R) :
    (y - 1) * ∑ l ∈ Icc 2 (2 + S), z ^ (if l = 2 + S then 1 else 0) * y ^ l =
      y ^ 2 * ((1 + z * (y - 1)) * y ^ S - 1) := by
  have h1 : Icc 2 (2 + S) = insert (2 + S) (Ico 2 (2 + S)) := by
    ext a; simp only [mem_Icc, mem_insert, mem_Ico]; omega
  have h2 : ∑ l ∈ Ico 2 (2 + S), z ^ (if l = 2 + S then 1 else 0) * y ^ l =
      y ^ 2 * ∑ i ∈ range S, y ^ i := by
    rw [sum_Ico_eq_sum_range, mul_sum, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi ↦ ?_
    have : 2 + i ≠ 2 + S := by have := mem_range.mp hi; omega
    simp only [this, ite_false, pow_zero, one_mul, pow_add]
  rw [h1, sum_insert (by simp), h2]
  have h3 := mul_geom_sum y S
  simp only [ite_true, pow_one, pow_add]
  linear_combination y ^ 2 * h3

/-- **The equation with one catalytic variable** for the description forests. -/
theorem forestSum_succ (n : ℕ) (z y : R) :
    (y - 1) * forestSum (n + 1) z y = ∑ p ∈ antidiagonal n,
      y ^ 2 * ((1 + z * (y - 1)) * forestSum p.1 z y - forestSum p.1 z 1) * forestSum p.2 z y := by
  have hinj : Function.Injective fun q : (_ : PlaneForest × PlaneForest) × ℕ ↦
      cons q.2 q.1.1 q.1.2 := by
    rintro ⟨⟨c, r⟩, l⟩ ⟨⟨c', r'⟩, l'⟩ h
    simp only [cons.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  rw [forestSum, forests, sum_biUnion, mul_sum, ← sum_attach (antidiagonal n)]
  · refine sum_congr rfl fun p _ ↦ ?_
    rw [sum_image hinj.injOn, sum_sigma, sum_product]
    have h1 (c r : PlaneForest) : (y - 1) * ∑ l ∈ Icc 2 (2 + labelSum c),
        z ^ stat (cons l c r) * y ^ labelSum (cons l c r) =
        (y ^ 2 * ((1 + z * (y - 1)) * y ^ labelSum c - 1) * z ^ stat c) *
          (z ^ stat r * y ^ labelSum r) := by
      rw [← sum_label, mul_sum, mul_sum, sum_mul, sum_mul]
      refine sum_congr rfl fun l hl ↦ ?_
      obtain ⟨h2, h3⟩ := mem_Icc.mp hl
      rw [stat_cons l c r h2 h3, labelSum, pow_add, pow_add, pow_add]
      ring
    simp only [mul_sum (a := y - 1)] at h1 ⊢
    simp only [h1, ← mul_sum]
    rw [← sum_mul]
    simp only [forestSum, one_pow, mul_one]
    congr 1
    rw [mul_sum, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun c _ ↦ by ring
  · intro p _ p' _ hne
    rw [Function.onFun, disjoint_left]
    intro t ht ht'
    simp only [mem_image, mem_sigma, mem_product, Sigma.exists, Prod.exists] at ht ht'
    obtain ⟨c, r, l, ⟨⟨h1, h2⟩, -⟩, rfl⟩ := ht
    obtain ⟨c', r', l', ⟨⟨h1', h2'⟩, -⟩, h⟩ := ht'
    simp only [cons.injEq] at h
    obtain ⟨-, rfl, rfl⟩ := h
    apply hne
    ext
    · exact (mem_forests.mp h1).2.symm.trans (mem_forests.mp h1').2

/-- The generating polynomial of `ν` over the description trees with `s ≥ 1` edges. -/
theorem sum_descriptionTrees {s : ℕ} (hs : 1 ≤ s) (z : R) :
    z * ∑ t ∈ descriptionTrees s, z ^ (stat t - 2) = forestSum s z 1 := by
  have hinj : Function.Injective fun f : PlaneForest ↦ cons (2 + labelSum f) f nil :=
    fun f g h ↦ by simp only [cons.injEq] at h; exact h.2.1
  have hne : ∀ f ∈ forests s, f ≠ nil := by
    rintro f hf rfl
    have := (mem_forests.mp hf).2
    simp only [size] at this
    omega
  rw [descriptionTrees, sum_image hinj.injOn, filter_true_of_mem hne, mul_sum, forestSum]
  refine sum_congr rfl fun f hf ↦ ?_
  have h1 := one_le_stat (hne f hf)
  have h2 : stat (cons (2 + labelSum f) f nil) = stat f + 1 := by
    rw [stat_cons _ _ _ (by omega) le_rfl]
    simp only [ite_true, stat, leaves, maximal]
    omega
  rw [h2, one_pow, mul_one, ← pow_succ']
  congr 1
  omega

end Sum

end LGT.OneLink
