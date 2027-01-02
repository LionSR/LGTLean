/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InversePositive.PositiveSection
import LGTLean.Net.InversePositive.Continuation

/-!
# Solutions of two coupled five-diagonal equations on an initial interval

For real matrices `A`, `B` of order `n + 1`, a site `k`, boundary values `a`, `b` and `σ ≥ 0`,
consider the system

  `A x + σ y = 0`,  `B y + σ x = 0`   at the sites `i < k`,
  `x 0 = a`,  `y 0 = b`,  `x i = y i = 0` for `i > k`

(`Section A k σ a x y` and `Section B k σ b y x`). Let `w > 0` be a vector, `T > 0`, and `M` the
block of the rescaled matrix `(A i j w j / w i)` without the last row and the first column. Suppose
that `2 (T² + M i i) + ∑ j ≠ i, |M i j + M j i| < 0` for every `i` (`NegativeEnergy M (T ^ 2)`), and
the same for `B`. Then for `0 ≤ σ ≤ T²` the system has only the zero solution for `a = b = 0`, so it
is uniquely solvable.

If `A` and `B` are five-diagonal Z-matrices with positive column sums (`ColumnZ`), the solution is
strictly positive at the sites `i ≤ k` for `σ = 0` and `a, b > 0`. By continuity in `σ` it remains
so as long as no nonnegative solution has a zero at a site `i ≤ k`. This is the theorem `shoot`; the
exclusion of zeros is a hypothesis.

## Main definitions

* `ManyBody.InversePositive.sectionMap`: the system as a linear map.

## Main results

* `ManyBody.InversePositive.section_zero`: uniqueness.
* `ManyBody.InversePositive.shoot`: existence of a positive solution.
-/

open Matrix Finset

noncomputable section

namespace ManyBody.InversePositive

variable {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {x y z w : Fin (n + 1) → ℝ} {σ r : ℝ}
variable {k : Fin (n + 1)}

/-- If the shifted blocks of the rescaled matrices satisfy `NegativeEnergy` with the constant `T²`,
and `0 ≤ σ ≤ T²`, the coupled system on the sites up to `k` with boundary values zero has only the
zero solution. -/
theorem section_zero {T : ℝ} (hw : ∀ i, 0 < w i) (hT : 0 < T)
    (hA : NegativeEnergy (shifted (scaled A w)) (T ^ 2))
    (hB : NegativeEnergy (shifted (scaled B w)) (T ^ 2))
    (hs : 0 ≤ σ) (hr : σ ≤ T ^ 2) (ha : Section A k σ 0 x y)
    (hb : Section B k σ 0 y x) : x = 0 ∧ y = 0 := by
  suffices h : ∀ i, x i = 0 ∧ y i = 0 from
    ⟨funext fun i ↦ (h i).1, funext fun i ↦ (h i).2⟩
  by_contra! hn
  let s := univ.filter fun i ↦ ¬(x i = 0 ∧ y i = 0)
  have hmem (i) : i ∈ s ↔ ¬(x i = 0 ∧ y i = 0) := by simp only [s, mem_filter, mem_univ, true_and]
  have hp : s.Nonempty := by
    obtain ⟨i, hi⟩ := hn
    exact ⟨i, (hmem i).mpr (by tauto)⟩
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image id hp
  have hne := (hmem j).mp hj
  have hle : j ≤ k := le_of_not_gt fun h ↦ hne ⟨ha.after j h, hb.after j h⟩
  have ht (i) (hi : j < i) : x i = 0 ∧ y i = 0 := by
    by_contra h
    exact hi.not_ge (hmax i ((hmem i).mpr h))
  have hm := transmission (a := 0) (b := 0) (u := 0) hw hT hA hB hs hr le_rfl j
    ha.initial hb.initial (fun i hi ↦ (ht i hi).1) (fun i hi ↦ (ht i hi).2)
    (fun i hi ↦ by simp [ha.equation i (hi.trans_le hle)])
    (fun i hi ↦ by simp [hb.equation i (hi.trans_le hle)])
  have hp' : 0 < |x j| + |y j| := by
    by_cases h : x j = 0
    · simpa [h] using abs_pos.mpr (show y j ≠ 0 from fun hz ↦ hne ⟨h, hz⟩)
    exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _)
  exact (mul_pos (by positivity : 0 < 2 * T) hp').not_ge (by simpa using hm)

/-- Pairs of vectors on `n + 1` sites; the component `false` is `x` and `true` is `y`. -/
abbrev Paired (n : ℕ) := Bool × Fin (n + 1) → ℝ

/-- The linear map of the coupled system. Its component at site `0` is the boundary value; at a
site `i + 1 ≤ k` it is the equation at `i`; and at a site after `k` it is the value of the vector
there. -/
def sectionMap (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin (n + 1)) (t : ℝ) : Paired n →ₗ[ℝ] Paired n where
  toFun v p :=
    let i := p.2
    let j : Fin (n + 1) := ⟨i.val - 1, by omega⟩
    if i = 0 ∨ k < i then v p
    else ((if p.1 then B else A) *ᵥ fun l ↦ v (p.1, l)) j + t * v (!p.1, j)
  map_add' x y := by
    ext p
    simp only [Pi.add_apply]
    split
    · rfl
    rw [show (fun l ↦ x (p.1, l) + y (p.1, l)) =
      (fun l ↦ x (p.1, l)) + fun l ↦ y (p.1, l) from rfl, mulVec_add, Pi.add_apply]
    ring
  map_smul' a v := by
    ext p
    simp only [RingHom.id_apply, Pi.smul_apply]
    split
    · rfl
    rw [show (fun l ↦ a • v (p.1, l)) = a • fun l ↦ v (p.1, l) from rfl,
      mulVec_smul, Pi.smul_apply]
    simp only [smul_eq_mul]
    ring

/-- The right-hand side of the coupled system: the boundary values `a`, `b` at site `0` and zero
elsewhere. -/
def seed (n : ℕ) (a b : ℝ) : Paired n :=
  fun p ↦ if p.2 = 0 then (if p.1 then b else a) else 0

/-- A solution of the linear system consists of solutions of the two equations on the sites up to
`k`. -/
theorem sectionMap_component {v : Paired n} {a b : ℝ}
    (h : sectionMap A B k σ v = seed n a b)
    (s : Bool) :
    Section (if s then B else A) k σ (if s then b else a) (fun i ↦ v (s, i)) (fun i ↦
      v (!s, i)) where
  initial := by simpa [sectionMap, seed] using congrFun h (s, 0)
  after j hj := by
    have hz : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) hj).ne'
    simpa [sectionMap, seed, hj, hz] using congrFun h (s, j)
  equation i hi := by
    let j : Fin (n + 1) := ⟨i.val + 1, by omega⟩
    have hn : ¬ k < j := not_lt_of_ge (show i.val + 1 ≤ k.val from hi)
    have hz : j ≠ 0 := (show (0 : ℕ) < i.val + 1 by omega).ne' ∘ congrArg Fin.val
    have he : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = i := by ext; simp [j]
    simpa only [sectionMap, LinearMap.coe_mk, AddHom.coe_mk, seed, hz, hn, or_self, ite_false,
      he] using
      congrFun h (s, j)

private theorem sectionMap_continuous (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (k : Fin (n + 1)) (v : Paired n) (p : Bool × Fin (n + 1)) :
    Continuous fun t ↦ sectionMap A B k t v p := by
  simp only [sectionMap, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : p.2 = 0 ∨ k < p.2
  · simp only [ite_eq_left h]
    exact continuous_const
  simp only [ite_eq_right h]
  exact continuous_const.add (continuous_id.mul continuous_const)

/-- If the shifted blocks of the rescaled matrices satisfy `NegativeEnergy` with the constant `T²`,
the linear map of the coupled system is injective for `0 ≤ σ ≤ T²`. -/
theorem sectionMap_zero {T : ℝ} (hw : ∀ i, 0 < w i) (hT : 0 < T)
    (hA : NegativeEnergy (shifted (scaled A w)) (T ^ 2))
    (hB : NegativeEnergy (shifted (scaled B w)) (T ^ 2))
    (hs : 0 ≤ σ) (hr : σ ≤ T ^ 2) (v : Paired n)
    (hv : sectionMap A B k σ v = 0) : v = 0 := by
  have he : sectionMap A B k σ v = seed n 0 0 := by
    rw [hv]
    ext
    simp [seed]
  have hz := section_zero hw hT hA hB hs hr
    (sectionMap_component he false) (sectionMap_component he true)
  ext ⟨s, i⟩
  cases s
  · exact congrFun hz.1 i
  · exact congrFun hz.2 i

/-- Let `A`, `B` be five-diagonal Z-matrices with positive column sums, let the shifted blocks of
the rescaled matrices satisfy `NegativeEnergy` with the constant `T²`, and let `0 ≤ σ ≤ T²`. Suppose
that for `0 < t ≤ σ` every nonnegative solution of the system with coupling `t` and boundary values
`a, b > 0` is strictly positive at the sites `i ≤ k`. Then the system with coupling `σ` has a
solution that is strictly positive there. -/
theorem shoot {T a b : ℝ} (hw : ∀ i, 0 < w i) (hT : 0 < T)
    (hA : NegativeEnergy (shifted (scaled A w)) (T ^ 2))
    (hB : NegativeEnergy (shifted (scaled B w)) (T ^ 2))
    (ha : ColumnZ A) (hb : ColumnZ B)
    (hs : 0 ≤ σ) (hr : σ ≤ T ^ 2)
    (h₁ : 0 < a) (h₂ : 0 < b)
    (step : ∀ t, 0 < t → t ≤ σ → ∀ x y, Section A k t a x y → Section B k t b y x →
      0 ≤ x → 0 ≤ y → ∀ i ≤ k, 0 < x i ∧ 0 < y i) :
    ∃ x y, Section A k σ a x y ∧ Section B k σ b y x ∧ ∀ i ≤ k, 0 < x i ∧ 0 < y i := by
  let P : Bool × Fin (n + 1) → Prop := fun p ↦ p.2 ≤ k
  have hk (t : ℝ) (ht : t ∈ Set.Icc 0 σ) :=
    sectionMap_zero (k := k) hw hT hA hB ht.1 (ht.2.trans hr)
  have h₀ (v : Paired n) (hv : sectionMap A B k 0 v = seed n a b) : ∀ i, P i → 0 < v i := by
    rintro ⟨s, i⟩ hi
    cases s
    · exact ha.strict (sectionMap_component hv false) h₁ i hi
    · exact hb.strict (sectionMap_component hv true) h₂ i hi
  have hc (t : ℝ) (ht : t ∈ Set.Icc 0 σ) (v : Paired n) (hv : sectionMap A B k t v = seed n a b)
      (hn : ∀ i, P i → 0 ≤ v i) : ∀ i, P i → 0 < v i := by
    rcases ht.1.eq_or_lt with he | he
    · subst t
      exact h₀ _ hv
    have hp (s : Bool) : 0 ≤ fun i ↦ v (s, i) := by
      intro i
      rcases le_or_gt i k with hi | hi
      · exact hn (s, i) hi
      · exact ((sectionMap_component hv s).after i hi).ge
    have hu := step t he ht.2 _ _ (sectionMap_component hv false)
      (sectionMap_component hv true) (hp false) (hp true)
    rintro ⟨s, i⟩ hi
    cases s
    · exact (hu i hi).1
    · exact (hu i hi).2
  obtain ⟨v, hv, hp⟩ := continue_positive hs (seed n a b) (sectionMap A B k)
    (sectionMap_continuous A B k) hk P h₀ hc
  exact ⟨_, _, sectionMap_component hv false, sectionMap_component hv true,
    fun i hi ↦ ⟨hp (false, i) hi, hp (true, i) hi⟩⟩

end ManyBody.InversePositive

end
