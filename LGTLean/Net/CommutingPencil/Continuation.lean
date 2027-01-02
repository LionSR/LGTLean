/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Finset.Max

/-!
# Continuation from a matrix with zeros

Consider finitely many continuous real quantities, initially nonnegative.
Away from the starting point assume that weak positivity implies strict
positivity. Near the starting point one still has to exclude a negative
minimum. A continuous test at possible minima will suffice, even when
some of the initial quantities vanish.

The application is to the entries of the companion and to the two factors
of determinant creation in the seventh Casimir problem in
`docs/conjectures/seventh_casimir.md`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.CommutingPencil

variable {α ι κ : Type*} [TopologicalSpace α] [PreconnectedSpace α]

/-- At each initial zero of `m` the test function `g` is strictly positive.
At a negative minimum it would be nonpositive. -/
theorem continue_signs [Finite ι] (o : α) (p : ι → Prop) (m g : α → ι → ℝ)
    (hm : ∀ i, Continuous fun z ↦ m z i) (hg : ∀ i, Continuous fun z ↦ g z i)
    (h₀ : ∀ i, p i → 0 ≤ m o i ∧ (m o i = 0 → 0 < g o i))
    (h₁ : ∀ z, z ≠ o → (∀ i, p i → 0 ≤ m z i) → ∀ i, p i → 0 < m z i)
    (h₂ : ∀ z, z ≠ o → ∀ i, p i → m z i < 0 →
      (∀ j, p j → m z i ≤ m z j) → g z i ≤ 0) :
    ∀ z, z ≠ o → ∀ i, p i → 0 < m z i := by
  classical
  let _ := Fintype.ofFinite ι
  let U := {z | ∀ i, p i → 0 ≤ m z i}
  have he : U = {z | ∀ i, p i → 0 < m z i ∨ 0 < g z i} := by
    ext z
    constructor
    · intro hz i hi
      by_cases h : z = o
      · subst z
        rcases (h₀ i hi).1.eq_or_lt with h | h
        · exact Or.inr ((h₀ i hi).2 h.symm)
        exact Or.inl h
      exact Or.inl (h₁ z h hz i hi)
    · intro hz i hi
      by_cases h : z = o
      · subst z
        exact (h₀ i hi).1
      by_contra! hneg
      obtain ⟨j, hj, hj'⟩ := exists_min_image (univ.filter p) (m z)
        ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩
      have hjp := (mem_filter.mp hj).2
      have hmin (k) (hk : p k) := hj' k (mem_filter.mpr ⟨mem_univ _, hk⟩)
      have hn := lt_of_le_of_lt (hmin i hi) hneg
      exact (hz j hjp).elim (not_lt.mpr hn.le) (not_lt.mpr (h₂ z h j hjp hn hmin))
  have hc : IsClopen U := by
    constructor
    · simp only [U, Set.ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_le continuous_const (hm i)
    · rw [he]
      simp only [Set.ofPred_forall, Set.ofPred_or]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun _ ↦
        (isOpen_lt continuous_const (hm i)).union (isOpen_lt continuous_const (hg i))
  have hu := hc.eq_univ ⟨o, fun i hi ↦ (h₀ i hi).1⟩
  exact fun z hz ↦ h₁ z hz (show z ∈ U by rw [hu]; exact Set.mem_univ _)

variable [Fintype ι]

private theorem test_minimum {d c r t m : ℝ} (hm : m < 0) (hc : 0 ≤ c)
    (he : d * m = c * t) (ht : m * r ≤ t) : d - c * r ≤ 0 := by
  apply sub_nonpos.mpr
  by_contra! h
  have hn := mul_lt_mul_of_neg_right h hm
  rw [he, mul_assoc, mul_comm r m] at hn
  exact hn.not_ge (mul_le_mul_of_nonneg_left ht hc)

private theorem product_bound {x y m : ℝ} (hm : m < 0)
    (hx : m ≤ x ∨ y = m) (hy : m ≤ y ∨ x = m) :
    m * (|x| + |y|) ≤ x * y := by
  have ha := mul_nonpos_of_nonpos_of_nonneg hm.le (abs_nonneg x)
  have hb := mul_nonpos_of_nonpos_of_nonneg hm.le (abs_nonneg y)
  rw [mul_add]
  rcases hx with hx | rfl
  swap
  · exact (add_le_of_nonpos_right hb).trans (by
      rw [mul_comm x]
      exact mul_le_mul_of_nonpos_left (le_abs_self x) hm.le)
  rcases hy with hy | rfl
  swap
  · exact (add_le_of_nonpos_left ha).trans
      (mul_le_mul_of_nonpos_left (le_abs_self y) hm.le)
  rcases le_total 0 x with h | h
  · exact (add_le_of_nonpos_right hb).trans (by
      rw [abs_of_nonneg h, mul_comm]
      exact mul_le_mul_of_nonneg_left hy h)
  rcases le_total 0 y with h' | h'
  · exact (add_le_of_nonpos_left ha).trans (by
      rw [abs_of_nonneg h']
      exact mul_le_mul_of_nonneg_right hx h')
  exact (add_nonpos ha hb).trans (mul_nonneg_of_nonpos_of_nonpos h h')

/-- Continue strict signs off the diagonal using a quadratic equation.
No condition is imposed on the diagonal entries. -/
theorem continue_square (o : α) (M : α → Matrix ι ι ℝ) (c : α → ℝ)
    (d : α → ι → ι → ℝ) (hm : Continuous M) (hc : Continuous c)
    (hd : ∀ i j, Continuous fun z ↦ d z i j) (h₀ : c o = 0)
    (hs : ∀ i j, i ≠ j → 0 ≤ M o i j ∧ (M o i j = 0 → 0 < d o i j))
    (h₁ : ∀ z, z ≠ o → (∀ i j, i ≠ j → 0 ≤ M z i j) → ∀ i j, i ≠ j → 0 < M z i j)
    (hn : ∀ z, z ≠ o → 0 ≤ c z)
    (he : ∀ z, z ≠ o → ∀ i j, i ≠ j → d z i j * M z i j = c z * (M z * M z) i j) :
    ∀ z, z ≠ o → ∀ i j, i ≠ j → 0 < M z i j := by
  let g := fun z (p : ι × ι) ↦ d z p.1 p.2 -
    c z * ∑ k, (|M z p.1 k| + |M z k p.2|)
  have hg (p : ι × ι) : Continuous fun z ↦ g z p :=
    (hd p.1 p.2).sub (hc.mul (continuous_finsetSum _ fun k _ ↦
      (hm.matrix_elem p.1 k).abs.add (hm.matrix_elem k p.2).abs))
  suffices H : ∀ z, z ≠ o → ∀ p : ι × ι, p.1 ≠ p.2 → 0 < M z p.1 p.2 from
    fun z hz i j ↦ H z hz (i, j)
  apply continue_signs o (fun p ↦ p.1 ≠ p.2) (fun z p ↦ M z p.1 p.2) g
    (fun p ↦ hm.matrix_elem _ _) hg
  · rintro ⟨i, j⟩ hij
    simpa [g, h₀] using hs i j hij
  · exact fun z hz h p ↦ h₁ z hz (fun i j ↦ h (i, j)) p.1 p.2
  rintro z hz ⟨i, j⟩ hij hneg hmin
  refine test_minimum hneg (hn z hz) (he z hz i j hij) ?_
  rw [Finset.mul_sum, Matrix.mul_apply]
  apply sum_le_sum
  intro k _
  apply product_bound hneg
  · by_cases h : i = k
    · exact Or.inr (by simp [h])
    exact Or.inl (hmin (i, k) h)
  · by_cases h : k = j
    · exact Or.inr (by simp [h])
    exact Or.inl (hmin (k, j) h)

/-- Continue strict signs in columns. A zero in a nonnegative column
would force the whole column to vanish. -/
theorem continue_columns [Finite κ] (o : α)
    (M : α → Matrix ι ι ℝ) (Z : α → Matrix ι κ ℝ)
    (c : α → ℝ) (d : α → ι → κ → ℝ)
    (hm : Continuous M) (hx : Continuous Z) (hc : Continuous c)
    (hd : ∀ i j, Continuous fun z ↦ d z i j) (h₀ : c o = 0)
    (hs : ∀ i j, 0 ≤ Z o i j ∧ (Z o i j = 0 → 0 < d o i j))
    (ha : ∀ z, z ≠ o → ∀ i j, i ≠ j → 0 < M z i j)
    (hb : ∀ z, z ≠ o → ∀ j, ∃ i, Z z i j ≠ 0)
    (hn : ∀ z, z ≠ o → 0 < c z)
    (he : ∀ z, z ≠ o → ∀ i j, d z i j * Z z i j = c z * (M z * Z z) i j) :
    ∀ z, z ≠ o → ∀ i j, 0 < Z z i j := by
  let g := fun z (p : ι × κ) ↦ d z p.1 p.2 - c z * ∑ k, M z p.1 k
  have hg (p : ι × κ) : Continuous fun z ↦ g z p :=
    (hd p.1 p.2).sub (hc.mul (continuous_finsetSum _ fun k _ ↦ hm.matrix_elem p.1 k))
  suffices H : ∀ z, z ≠ o → ∀ p : ι × κ, True → 0 < Z z p.1 p.2 from
    fun z hz i j ↦ H z hz (i, j) trivial
  apply continue_signs o (fun _ ↦ True) (fun z p ↦ Z z p.1 p.2) g
    (fun p ↦ hx.matrix_elem _ _) hg
  · rintro ⟨i, j⟩ _
    simpa [g, h₀] using hs i j
  · rintro z hz h ⟨i, j⟩ _
    apply lt_of_le_of_ne (h (i, j) trivial)
    intro hij
    obtain ⟨k, hk⟩ := hb z hz j
    have hik : i ≠ k := fun e ↦ hk (by rw [← e]; exact hij.symm)
    have hp : 0 < (M z * Z z) i j := by
      have hk' := lt_of_le_of_ne (h (k, j) trivial) (Ne.symm hk)
      refine sum_pos' ?_ ⟨k, mem_univ k, mul_pos (ha z hz i k hik) hk'⟩
      intro b _
      by_cases h' : i = b
      · change 0 = Z z i j at hij
        simp [← h', ← hij]
      exact mul_nonneg (ha z hz i b h').le (h (b, j) trivial)
    have e := he z hz i j
    change 0 = Z z i j at hij
    rw [← hij, mul_zero] at e
    exact (mul_pos (hn z hz) hp).ne e
  rintro z hz ⟨i, j⟩ _ hneg hmin
  refine test_minimum hneg (hn z hz).le (he z hz i j) ?_
  rw [Finset.mul_sum, Matrix.mul_apply]
  apply sum_le_sum
  intro k _
  rw [mul_comm]
  by_cases h : i = k
  · simp [h]
  exact mul_le_mul_of_nonneg_left (hmin (k, j) trivial) (ha z hz i k h).le

end ManyBody.CommutingPencil
