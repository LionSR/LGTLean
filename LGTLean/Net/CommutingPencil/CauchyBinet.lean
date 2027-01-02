/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingPencil.Cauchy
import Mathlib.Data.Finset.Sort

/-!
# Cauchy–Binet and strict total positivity of a product

We sum over strictly increasing lists in the intermediate space. For positivity
of every minor the intermediate dimension must be at least the smaller outer
dimension. This includes both the single determinant maps and the Gram matrix
in the question of `docs/conjectures/seventh_casimir.md` (arXiv:2407.19181v2,
lines 883–885).
-/

open Finset Function Equiv

namespace Matrix

variable {ι μ κ R : Type*} [CommRing R] {k : ℕ}

private theorem sort_injection [LinearOrder μ] {p : Fin k → μ} (hp : Injective p) :
    ∃ (q : Fin k → μ) (σ : Perm (Fin k)), StrictMono q ∧ q ∘ σ = p := by
  let s := univ.image p
  have hc : s.card = k := by simp [s, card_image_of_injective _ hp]
  let e := s.orderEmbOfFin hc
  have h (i : Fin k) : ∃ j, e j = p i := by
    change p i ∈ Set.range (s.orderEmbOfFin hc)
    rw [range_orderEmbOfFin]
    exact mem_image_of_mem _ (mem_univ i)
  choose g hg using h
  have hg' : Injective g := fun i j he => hp (by rw [← hg, ← hg j, he])
  have hb := (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg', rfl⟩
  exact ⟨e, Equiv.ofBijective g hb, e.strictMono, funext hg⟩

private theorem sort_unique [LinearOrder μ] {p q : Fin k → μ} {σ τ : Perm (Fin k)}
    (hp : StrictMono p) (hq : StrictMono q) (he : p ∘ σ = q ∘ τ) :
    (p, σ) = (q, τ) := by
  have hr : Set.range p = Set.range q := by
    simpa only [Set.range_comp, Equiv.range_eq_univ, Set.image_univ]
      using congrArg Set.range he
  have h := hp.eq_of_range_eq hq hr
  subst q
  exact Prod.ext rfl (Equiv.ext fun i => hp.injective (congrFun he i))

variable [Fintype μ]

private theorem det_mul_expand (A : Matrix (Fin k) μ R) (B : Matrix μ (Fin k) R) :
    (A * B).det = ∑ p : Fin k → μ, (A.submatrix id p).det * ∏ i, B (p i) i := by
  simp only [det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ,
    submatrix_apply, id_eq, prod_mul_distrib, sum_mul, mul_assoc]
  rw [Finset.sum_comm]

open scoped Classical in
/-- Cauchy–Binet for a linearly ordered intermediate basis. -/
theorem det_mul_cauchyBinet [LinearOrder μ] (A : Matrix (Fin k) μ R) (B : Matrix μ (Fin k) R) :
    (A * B).det = ∑ p : Fin k → μ with StrictMono p,
      (A.submatrix id p).det * (B.submatrix p id).det := by
  rw [det_mul_expand]
  let g (p : Fin k → μ) := (A.submatrix id p).det * ∏ i, B (p i) i
  have hs : ∑ p with Injective p, g p = ∑ p, g p := by
    apply sum_filter_of_ne
    intro p _ h
    by_contra hn
    obtain ⟨i, j, he, hij⟩ := Function.not_injective_iff.mp hn
    have hz : (A.submatrix id p).det = 0 := by
      exact det_zero_of_column_eq hij fun k => by simp [he]
    exact h (by simp [g, hz])
  change ∑ p, g p = _
  rw [← hs]
  symm
  let s := univ.filter (fun p : Fin k → μ => StrictMono p)
  calc
    _ = ∑ ps ∈ s ×ˢ (univ : Finset (Perm (Fin k))), g (ps.1 ∘ ps.2) := by
      rw [sum_product]
      refine sum_congr rfl fun p _ => ?_
      rw [det_apply' (B.submatrix p id), mul_sum]
      refine sum_congr rfl fun σ _ => ?_
      have he : A.submatrix id (p ∘ σ) = (A.submatrix id p).submatrix id σ := rfl
      unfold g
      rw [he, det_permute']
      rw [← mul_assoc, mul_comm (A.submatrix id p).det]
      rfl
    _ = _ := by
      refine sum_bij (fun ps _ => ps.1 ∘ ps.2) ?_ ?_ ?_ (fun _ _ => rfl)
      · rintro ⟨p, σ⟩ h
        have hp : StrictMono p := (mem_filter.mp (mem_product.mp h).1).2
        exact mem_filter.mpr ⟨mem_univ _, hp.injective.comp σ.injective⟩
      · rintro ⟨p, σ⟩ h₁ ⟨q, τ⟩ h₂ h
        exact sort_unique (mem_filter.mp (mem_product.mp h₁).1).2
          (mem_filter.mp (mem_product.mp h₂).1).2 h
      · intro p hp
        obtain ⟨q, σ, hq, he⟩ := sort_injection (mem_filter.mp hp).2
        exact ⟨(q, σ), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hq⟩, mem_univ _⟩, he⟩

open scoped Classical in
/-- The version with lists of outer rows and columns. -/
theorem det_mul_submatrix_cauchyBinet [LinearOrder μ] (A : Matrix ι μ R) (B : Matrix μ κ R)
    (r : Fin k → ι) (c : Fin k → κ) :
    ((A * B).submatrix r c).det = ∑ p : Fin k → μ with StrictMono p,
      (A.submatrix r p).det * (B.submatrix p c).det := by
  rw [submatrix_mul A B r id c bijective_id, det_mul_cauchyBinet]
  rfl

/-- If the intermediate dimension is too small, every larger minor vanishes. -/
theorem det_mul_submatrix_eq_zero_of_card_lt [LinearOrder μ]
    (A : Matrix ι μ R) (B : Matrix μ κ R)
    (r : Fin k → ι) (c : Fin k → κ) (h : Fintype.card μ < k) :
    ((A * B).submatrix r c).det = 0 := by
  classical
  rw [det_mul_submatrix_cauchyBinet]
  apply sum_eq_zero
  intro p hp
  have he := Fintype.card_le_of_injective p (mem_filter.mp hp).2.injective
  rw [Fintype.card_fin] at he
  exact (h.not_ge he).elim

variable [LinearOrder μ] [PartialOrder ι] [PartialOrder κ] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix ι μ R} {B : Matrix μ κ R}

/-- Positivity for any order for which an intermediate minor is available. -/
theorem IsStrictlyTotallyPos.det_mul_submatrix_pos (hA : A.IsStrictlyTotallyPos)
    (hB : B.IsStrictlyTotallyPos) {r : Fin k → ι} {c : Fin k → κ}
    (hr : StrictMono r) (hc : StrictMono c) (hk : k ≤ Fintype.card μ) :
    0 < ((A * B).submatrix r c).det := by
  classical
  rw [det_mul_submatrix_cauchyBinet]
  apply sum_pos
  · intro p hp
    have h := (mem_filter.mp hp).2
    exact mul_pos (hA hr h) (hB h hc)
  let e := (univ : Finset μ).orderEmbOfFin (card_univ : (univ : Finset μ).card = Fintype.card μ)
  have he : StrictMono (fun i : Fin k => e (Fin.castLE hk i)) :=
    e.strictMono.comp (show StrictMono (Fin.castLE hk) from fun _ _ h => h)
  exact ⟨_, mem_filter.mpr ⟨mem_univ _, he⟩⟩

/-- The product is strictly totally positive up to the exact dimension obstruction. -/
theorem IsStrictlyTotallyPos.mul [Fintype ι] [Fintype κ] (hA : A.IsStrictlyTotallyPos)
    (hB : B.IsStrictlyTotallyPos)
    (h : min (Fintype.card ι) (Fintype.card κ) ≤ Fintype.card μ) :
    (A * B).IsStrictlyTotallyPos := by
  intro k r c hr hc
  apply hA.det_mul_submatrix_pos hB hr hc
  have hi := Fintype.card_le_of_injective r hr.injective
  have hj := Fintype.card_le_of_injective c hc.injective
  rw [Fintype.card_fin] at hi hj
  exact (le_min hi hj).trans h

/-- In particular, a tall strictly totally positive matrix has a strictly
totally positive Gram matrix. -/
theorem IsStrictlyTotallyPos.gram [Fintype κ] (hB : B.IsStrictlyTotallyPos)
    (h : Fintype.card κ ≤ Fintype.card μ) : (Bᵀ * B).IsStrictlyTotallyPos :=
  hB.transpose.mul hB ((min_le_left _ _).trans h)

end Matrix
