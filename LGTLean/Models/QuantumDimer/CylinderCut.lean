/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.DimerReflection
import LGTLean.Net.ReflectionMaximum
import Mathlib.Algebra.BigOperators.Fin

/-!
# The most probable boundary configuration of dimers on a cylinder

Cut a cylinder of the square lattice into two halves with `n` rows of even circumference `2 ℓ`. The
probability that the dimers across the cut are those at the set `S` of columns is
`Z_n(S)² / Z_{2n}`, where `Z_n(S)` is the partition function of a half without the vertices `S` of
its last row. The largest of these probabilities is the largest eigenvalue `p_max` of the reduced
density matrix of the Rokhsar–Kivelson state. Stéphan, Misguich and Pasquier, arXiv:1108.1699v2,
lines 616–629, and Shou, Shah, Lerner-Brecher, Aggarwal, Borodin and Galitski, arXiv:2601.15377v4,
`supplement.tex`, lines 753–757, use that it is attained at `S = ∅`, that is
`p_max = Z_n(∅)² / Z_{2n}`; the second source remarks that this is not proved. The first source
treats the square and the triangular lattice, the second one the triangular lattice.

This file proves `Z_n(S) ≤ Z_n(∅)` for the square lattice with weight `a ≥ 0` of the dimers along
the rows and weight `1` across them, if `n` is even, or if `2 a ^ ℓ ≥ 1`, in particular for equal
weights. For `n = 1` and `2 a ^ ℓ < 1` it is false.

**Scope restriction (square lattice):** the triangular lattice is in
`LGTLean/Models/QuantumDimer/TriangularCut.lean`, for equal weights at the cut; see
`docs/paper-gaps/smp12_ssla26_dimer_cut_weights.tex`.

The proof is by reflection positivity in the direction of the circumference, which leaves the empty
set and the whole row, and, for even `n`, by a reflection of the rows.

## Main results

* `LGT.QuantumDimer.cutPartition_le_of_weight` — **the case `2 a ^ ℓ ≥ 1`**, with the case
  `a = 1` in `LGT.QuantumDimer.cutPartition_one_le`.
* `LGT.QuantumDimer.cutPartition_le_of_even` — **the case of an even number of rows.**
-/

noncomputable section

namespace LGT

namespace QuantumDimer

open ReflectionMaximum

attribute [local instance] Classical.propDecidable

variable {ℓ : ℕ} [NeZero ℓ]

/-- The vertices of the cylinder: a column and a row. -/
abbrev Vertex (ℓ n : ℕ) : Type := ZMod (2 * ℓ) × Fin n

/-- The edges of the cylinder: `inl (x, y)` joins the columns `x` and `x + 1` of the row `y`, and
`inr (x, y)` joins the rows `y` and `y + 1` of the column `x`. -/
abbrev Edge (ℓ n : ℕ) : Type := (ZMod (2 * ℓ) × Fin n) ⊕ (ZMod (2 * ℓ) × Fin (n - 1))

/-- The ends of an edge. -/
def ends (ℓ n : ℕ) : Edge ℓ n → Set (Vertex ℓ n)
  | .inl e => {v | v.2 = e.2 ∧ (v.1 = e.1 ∨ v.1 = e.1 + 1)}
  | .inr e => {v | v.1 = e.1 ∧ (v.2.val = e.2.val ∨ v.2.val = e.2.val + 1)}

/-- The weights: `a` along the rows and `1` across them. -/
def weight (ℓ n : ℕ) (a : ℝ) : Edge ℓ n → ℝ
  | .inl _ => a
  | .inr _ => 1

omit [NeZero ℓ] in
theorem weight_nonneg {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (e : Edge ℓ n) : 0 ≤ weight ℓ n a e := by
  rcases e with e | e
  · exact ha
  · exact zero_le_one

/-- The vertices of the cylinder without the vertices `S` of the last row. -/
def remaining (n : ℕ) (S : Set (ZMod (2 * ℓ))) : Set (Vertex ℓ n) :=
  {v | ¬ (v.2.val + 1 = n ∧ v.1 ∈ S)}

/-- **The partition function `Z_n(S)`** of a cylinder of `n` rows without the vertices `S` of its
last row. -/
def cutPartition (n : ℕ) (a : ℝ) (S : Set (ZMod (2 * ℓ))) : ℝ :=
  Dimer.partition (ends ℓ n) (weight ℓ n a) (remaining n S)

/-! ### The reflections of the columns -/

/-- The reflection of the cylinder through the centre of the bond `(c, c + 1)` of the columns. -/
def columnReflection (n : ℕ) (a : ℝ) (c : ZMod (2 * ℓ)) :
    Dimer.Reflection (ends ℓ n) (weight ℓ n a) where
  θ
    | .inl e => .inl (reflect c (e.1 + 1), e.2)
    | .inr e => .inr (reflect c e.1, e.2)
  τ v := (reflect c v.1, v.2)
  side v := IsRight c v.1
  edgeSide
    | .inl e => IsRight c e.1
    | .inr e => IsRight c e.1
  θ_θ := by
    rintro (e | e)
    · simp only [Sum.inl.injEq]
      refine Prod.ext ?_ rfl
      simp only [reflect]
      ring
    · simp [reflect_reflect]
  τ_τ v := by simp [reflect_reflect]
  side_τ v := isRight_reflect c v.1
  mem_ends_θ := by
    have h : ∀ u v : ZMod (2 * ℓ), v = reflect c u ↔ reflect c v = u := fun u v ↦
      ⟨fun h ↦ by rw [h, reflect_reflect], fun h ↦ by rw [← h, reflect_reflect]⟩
    rintro (e | e) v
    · have h1 : reflect c (e.1 + 1) + 1 = reflect c e.1 := by simp only [reflect]; ring
      simp only [ends, Set.mem_ofPred_eq, h1, h]
      exact and_congr_right fun _ ↦ or_comm
    · simp only [ends, Set.mem_ofPred_eq, h]
  w_θ := by rintro (e | e) <;> rfl
  edgeSide_θ := by
    rintro (e | e) he
    · have h : IsRight c e.1 ↔ IsRight c (e.1 + 1) := by
        by_contra h
        refine he ?_
        simp only [add_one_eq_reflect h, reflect_reflect]
      simp only [isRight_reflect, h]
    · exact isRight_reflect c e.1
  side_of_mem := by
    rintro (e | e) he hs v hv
    · have h : IsRight c e.1 ↔ IsRight c (e.1 + 1) := by
        by_contra h
        refine he ?_
        simp only [add_one_eq_reflect h, reflect_reflect]
      rcases hv.2 with h1 | h1
      · rw [h1]
        exact hs
      · rw [h1]
        exact h.mp hs
    · rw [hv.1]
      exact hs

theorem symmetrize_remaining (n : ℕ) (a : ℝ) (c : ZMod (2 * ℓ)) (S : Set (ZMod (2 * ℓ))) :
    (columnReflection n a c).symmetrize (remaining n S) = remaining n (symmetrize c S) := by
  ext v
  by_cases hv : IsRight c v.1 <;>
    simp [Dimer.Reflection.symmetrize, columnReflection, remaining, symmetrize, hv]

theorem preimage_remaining (n : ℕ) (a : ℝ) (c : ZMod (2 * ℓ)) (S : Set (ZMod (2 * ℓ))) :
    (columnReflection n a c).τ ⁻¹' remaining n S = remaining n (reflect c ⁻¹' S) := rfl

theorem cutPartition_nonneg (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (S : Set (ZMod (2 * ℓ))) :
    0 ≤ cutPartition n a S :=
  Dimer.partition_nonneg _ (weight_nonneg ha) _

/-- By reflection positivity the largest `Z_n(S)` is at the empty set or at the whole row. -/
theorem cutPartition_le_max (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (S : Set (ZMod (2 * ℓ))) :
    cutPartition (ℓ := ℓ) n a S ≤
      max (cutPartition (ℓ := ℓ) n a ∅) (cutPartition (ℓ := ℓ) n a Set.univ) := by
  refine le_max (ℓ := ℓ) (cutPartition n a) (cutPartition_nonneg n ha) (fun c S ↦ ?_) S
  have h := (columnReflection n a c).partition_sq_le (weight_nonneg ha) (remaining n S)
  rwa [preimage_remaining, symmetrize_remaining, symmetrize_remaining] at h

/-! ### Coverings of the last row -/

omit [NeZero ℓ] in
theorem ends_nonempty (n : ℕ) (e : Edge ℓ n) : (ends ℓ n e).Nonempty := by
  rcases e with e | e
  · exact ⟨e, rfl, Or.inl rfl⟩
  · exact ⟨(e.1, ⟨e.2.val, by omega⟩), rfl, Or.inl rfl⟩

omit [NeZero ℓ] in
theorem remaining_empty (n : ℕ) : remaining (ℓ := ℓ) n ∅ = Set.univ := by simp [remaining]

/-- The vertices of the last row. -/
def lastRow (ℓ n : ℕ) : Set (Vertex ℓ n) := {v | v.2.val + 1 = n}

omit [NeZero ℓ] in
theorem remaining_univ_union (n : ℕ) : remaining (ℓ := ℓ) n Set.univ ∪ lastRow ℓ n = Set.univ := by
  ext v
  simp [remaining, lastRow, em']

omit [NeZero ℓ] in
theorem disjoint_remaining_univ (n : ℕ) : Disjoint (remaining (ℓ := ℓ) n Set.univ) (lastRow ℓ n) :=
  Set.disjoint_left.mpr fun _ hv hv' ↦ hv ⟨hv', Set.mem_univ _⟩

theorem cutPartition_univ_mul_le (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    cutPartition (ℓ := ℓ) n a Set.univ * Dimer.partition (ends ℓ n) (weight ℓ n a) (lastRow ℓ n) ≤
      cutPartition (ℓ := ℓ) n a ∅ := by
  have h := Dimer.partition_mul_partition_le (weight_nonneg ha) (ends_nonempty n)
    (disjoint_remaining_univ (ℓ := ℓ) n)
  rwa [remaining_univ_union, ← remaining_empty] at h

/-- The parity of a column. -/
def parity (x : ZMod (2 * ℓ)) : ZMod 2 := ZMod.castHom (dvd_mul_right 2 ℓ) (ZMod 2) x

omit [NeZero ℓ] in
theorem parity_add_one (x : ZMod (2 * ℓ)) : parity (x + 1) = parity x + 1 := by simp [parity]

/-- The covering of the last row by the bonds of one parity. -/
def rowCover (n : ℕ) (hn : 0 < n) (j : ZMod 2) : Finset (Edge ℓ n) :=
  (Finset.univ.filter fun x : ZMod (2 * ℓ) ↦ parity x = j).map
    ⟨fun x ↦ .inl (x, ⟨n - 1, by omega⟩), fun x y h ↦ by simpa using h⟩

theorem mem_rowCover {n : ℕ} {hn : 0 < n} {j : ZMod 2} {e : Edge ℓ n} :
    e ∈ rowCover n hn j ↔ ∃ x, parity x = j ∧ .inl (x, ⟨n - 1, by omega⟩) = e := by
  simp only [rowCover, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem isCover_rowCover (n : ℕ) (hn : 0 < n) (j : ZMod 2) :
    Dimer.IsCover (ends ℓ n) (lastRow ℓ n) (rowCover n hn j) := by
  rintro ⟨x, y⟩
  by_cases hy : y.val + 1 = n
  · have hy' : (⟨n - 1, by omega⟩ : Fin n) = y := Fin.ext (by simp only; omega)
    have hj : ∀ i : ZMod 2, i ≠ j → i = j + 1 ∧ i - 1 = j := by
      revert j
      decide
    have h0 : ∀ i : ZMod 2, i + 1 ≠ i := by decide
    rw [ite_eq_left (show (x, y) ∈ lastRow ℓ n from hy), Dimer.degree, Finset.card_eq_one]
    by_cases hx : parity x = j
    · refine ⟨.inl (x, y), Finset.ext fun e ↦ ?_⟩
      rw [Finset.mem_filter, mem_rowCover, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x', hx', rfl⟩, h⟩
        rcases h.2 with h1 | h1
        · rw [hy', show x' = x from h1.symm]
        · have h2 : x = x' + 1 := h1
          rw [h2, parity_add_one, hx'] at hx
          exact absurd hx (h0 j)
      · rintro rfl
        exact ⟨⟨x, hx, by rw [hy']⟩, rfl, Or.inl rfl⟩
    · refine ⟨.inl (x - 1, y), Finset.ext fun e ↦ ?_⟩
      have h1 : parity (x - 1) = j := by
        have h2 := parity_add_one (x - 1)
        rw [sub_add_cancel] at h2
        rw [← (hj _ hx).2, h2, add_sub_cancel_right]
      rw [Finset.mem_filter, mem_rowCover, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x', hx', rfl⟩, h⟩
        rcases h.2 with h2 | h2
        · have h3 : x = x' := h2
          exact absurd (h3 ▸ hx') hx
        · have h3 : x = x' + 1 := h2
          rw [hy', h3, add_sub_cancel_right]
      · rintro rfl
        exact ⟨⟨x - 1, h1, by rw [hy']⟩, rfl, Or.inr (sub_add_cancel x 1).symm⟩
  · rw [ite_eq_right (show (x, y) ∉ lastRow ℓ n from hy), Dimer.degree, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    intro e he h
    obtain ⟨x', -, rfl⟩ := mem_rowCover.mp he
    refine hy ?_
    have : y = ⟨n - 1, by omega⟩ := h.1
    rw [this]
    simp only
    omega

theorem card_parity (j : ZMod 2) :
    (Finset.univ.filter fun x : ZMod (2 * ℓ) ↦ parity x = j).card = ℓ := by
  have h1 : ∀ i : ZMod 2, (Finset.univ.filter fun x : ZMod (2 * ℓ) ↦ parity x = i + 1).card =
      (Finset.univ.filter fun x : ZMod (2 * ℓ) ↦ parity x = i).card := fun i ↦ by
    refine (Finset.card_equiv (Equiv.addRight 1) fun x ↦ ?_).symm
    simp [parity_add_one]
  have h2 : ∑ i : ZMod 2, (Finset.univ.filter fun x : ZMod (2 * ℓ) ↦ parity x = i).card =
      2 * ℓ := by
    rw [← Finset.card_eq_sum_card_fiberwise (fun x _ ↦ Finset.mem_univ (parity x)),
      Finset.card_univ, ZMod.card]
  have h3 : ∑ i : ZMod 2, (Finset.univ.filter fun x : ZMod (2 * ℓ) ↦ parity x = i).card =
      (Finset.univ.filter fun x : ZMod (2 * ℓ) ↦ parity x = j).card +
      (Finset.univ.filter fun x : ZMod (2 * ℓ) ↦ parity x = j + 1).card := by
    have h4 : ∀ g : ZMod 2 → ℕ, ∀ j, ∑ i, g i = g j + g (j + 1) := by
      intro g j
      fin_cases j
      · exact Fin.sum_univ_two g
      · exact (Fin.sum_univ_two g).trans (add_comm _ _)
    exact h4 _ j
  rw [h1] at h3
  omega

theorem prod_rowCover (n : ℕ) (hn : 0 < n) (a : ℝ) (j : ZMod 2) :
    ∏ e ∈ rowCover (ℓ := ℓ) n hn j, weight ℓ n a e = a ^ ℓ := by
  rw [rowCover, Finset.prod_map]
  exact (Finset.prod_const a).trans (by rw [card_parity])

theorem rowCover_zero_ne_one (n : ℕ) (hn : 0 < n) :
    rowCover (ℓ := ℓ) n hn 0 ≠ rowCover n hn 1 := fun h ↦ by
    have h1 : (.inl (0, ⟨n - 1, by omega⟩) : Edge ℓ n) ∈ rowCover n hn 0 :=
      mem_rowCover.mpr ⟨0, by simp [parity], rfl⟩
    rw [h, mem_rowCover] at h1
    obtain ⟨x, hx, h2⟩ := h1
    simp only [Sum.inl.injEq, Prod.mk.injEq, and_true] at h2
    rw [h2] at hx
    simp [parity] at hx

/-- The last row has at least two coverings. -/
theorem two_mul_pow_le_partition_lastRow (n : ℕ) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) :
    2 * a ^ ℓ ≤ Dimer.partition (ends ℓ n) (weight ℓ n a) (lastRow ℓ n) := by
  have hne := rowCover_zero_ne_one (ℓ := ℓ) n hn
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun M ↦ if Dimer.IsCover (ends ℓ n) (lastRow ℓ n) M then ∏ e ∈ M, weight ℓ n a e else 0)
    (Finset.subset_univ {rowCover (ℓ := ℓ) n hn 0, rowCover n hn 1}) fun M _ _ ↦ by
      split_ifs
      · exact Finset.prod_nonneg fun e _ ↦ weight_nonneg ha e
      · exact le_rfl
  rw [Finset.sum_pair hne, ite_eq_left (isCover_rowCover n hn 0),
    ite_eq_left (isCover_rowCover n hn 1), prod_rowCover, prod_rowCover, ← two_mul] at h
  exact h

/-- **The boundary configuration without dimers across the cut is the most probable one**, for the
square lattice of even circumference, if the weight `a` along the rows satisfies
`2 a ^ ℓ ≥ 1`. -/
theorem cutPartition_le_of_weight (n : ℕ) (hn : 0 < n) {a : ℝ} (ha : 0 ≤ a) (h : 1 ≤ 2 * a ^ ℓ)
    (S : Set (ZMod (2 * ℓ))) :
    cutPartition (ℓ := ℓ) n a S ≤ cutPartition (ℓ := ℓ) n a ∅ := by
  refine (cutPartition_le_max n ha S).trans (max_le le_rfl ?_)
  refine le_trans ?_ (cutPartition_univ_mul_le n ha)
  exact le_mul_of_one_le_right (cutPartition_nonneg n ha _)
    (h.trans (two_mul_pow_le_partition_lastRow n hn ha))

/-- **The case of equal weights**, of arXiv:1108.1699 for the square lattice. -/
theorem cutPartition_one_le (n : ℕ) (hn : 0 < n) (S : Set (ZMod (2 * ℓ))) :
    cutPartition (ℓ := ℓ) n 1 S ≤ cutPartition (ℓ := ℓ) n 1 ∅ :=
  cutPartition_le_of_weight n hn zero_le_one (by norm_num) S

/-! ### An even number of rows -/

/-- The reflection of the rows of a cylinder with `2 m` rows. -/
def rowReflection (m : ℕ) (a : ℝ) :
    Dimer.Reflection (ends ℓ (2 * m)) (weight ℓ (2 * m) a) where
  θ
    | .inl e => .inl (e.1, e.2.rev)
    | .inr e => .inr (e.1, e.2.rev)
  τ v := (v.1, v.2.rev)
  side v := v.2.val < m
  edgeSide
    | .inl e => e.2.val < m
    | .inr e => e.2.val < m
  θ_θ := by rintro (e | e) <;> simp
  τ_τ v := by simp
  side_τ v := by
    have := v.2.isLt
    simp only [Fin.val_rev]
    omega
  mem_ends_θ := by
    rintro (e | e) v
    · have h : v.2 = e.2.rev ↔ v.2.rev = e.2 := ⟨fun h ↦ by rw [h, Fin.rev_rev], fun h ↦ by
        rw [← h, Fin.rev_rev]⟩
      simp only [ends, Set.mem_ofPred_eq, h]
    · have h1 := v.2.isLt
      have h2 := e.2.isLt
      simp only [ends, Set.mem_ofPred_eq, Fin.val_rev]
      refine and_congr_right fun _ ↦ ?_
      omega
  w_θ := by rintro (e | e) <;> rfl
  edgeSide_θ := by
    rintro (e | e) he
    · have := e.2.isLt
      simp only [Fin.val_rev]
      omega
    · have h1 := e.2.isLt
      have h2 : e.2.val + 1 ≠ m := fun h ↦ he (by
        refine congrArg Sum.inr (Prod.ext rfl (Fin.ext ?_))
        simp only [Fin.val_rev]
        omega)
      simp only [Fin.val_rev]
      omega
  side_of_mem := by
    rintro (e | e) he hs v hv
    · have h : v.2 = e.2 := hv.1
      simpa only [h] using hs
    · have h2 : e.2.val + 1 ≠ m := fun h ↦ he (by
        refine congrArg Sum.inr (Prod.ext rfl (Fin.ext ?_))
        simp only [Fin.val_rev]
        omega)
      have h3 : e.2.val < m := hs
      have h4 := hv.2
      omega

/-- The rows except the first and the last one. -/
def interior (ℓ n : ℕ) : Set (Vertex ℓ n) := {v | v.2.val ≠ 0 ∧ v.2.val + 1 ≠ n}

/-- The rows except the last two. -/
def lower (ℓ n : ℕ) : Set (Vertex ℓ n) := {v | v.2.val + 2 < n}

/-- The last two rows. -/
def lastTwo (ℓ n : ℕ) : Set (Vertex ℓ n) := {v | n ≤ v.2.val + 2}

theorem cutPartition_univ_sq_le (m : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    cutPartition (ℓ := ℓ) (2 * m) a Set.univ ^ 2 ≤ cutPartition (ℓ := ℓ) (2 * m) a ∅ *
      Dimer.partition (ends ℓ (2 * m)) (weight ℓ (2 * m) a) (interior ℓ (2 * m)) := by
  have h := (rowReflection (ℓ := ℓ) m a).partition_sq_le (weight_nonneg ha)
    (remaining (2 * m) Set.univ)
  have h1 : (rowReflection (ℓ := ℓ) m a).symmetrize (remaining (2 * m) Set.univ) = Set.univ := by
    ext v
    have hv := v.2.isLt
    by_cases hs : v.2.val < m <;>
      simp [Dimer.Reflection.symmetrize, rowReflection, remaining, hs, Fin.val_rev] <;> omega
  have h2 : (rowReflection (ℓ := ℓ) m a).symmetrize
      ((rowReflection (ℓ := ℓ) m a).τ ⁻¹' remaining (2 * m) Set.univ) = interior ℓ (2 * m) := by
    ext v
    have hv := v.2.isLt
    by_cases hs : v.2.val < m <;>
      simp [Dimer.Reflection.symmetrize, rowReflection, remaining, interior, hs, Fin.val_rev] <;>
      omega
  rw [h1, h2] at h
  rwa [cutPartition, cutPartition, remaining_empty]

/-- The reversal of the first `n - 1` of `n` rows. -/
def shiftRow (n : ℕ) (y : Fin n) : Fin n :=
  if h : y.val + 1 = n then y else ⟨n - 2 - y.val, by omega⟩

theorem shiftRow_val {n : ℕ} (y : Fin n) :
    (shiftRow n y).val = if y.val + 1 = n then y.val else n - 2 - y.val := by
  unfold shiftRow
  split_ifs <;> rfl

theorem shiftRow_involutive (n : ℕ) : Function.Involutive (shiftRow n) := fun y ↦ Fin.ext <| by
  have := y.isLt
  rw [shiftRow_val, shiftRow_val]
  split_ifs <;> omega

/-- The rows between the first and the last one fit into the first `n - 2` rows. -/
theorem partition_interior_le (n : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    Dimer.partition (ends ℓ n) (weight ℓ n a) (interior ℓ n) ≤
      Dimer.partition (ends ℓ n) (weight ℓ n a) (lower ℓ n) := by
  let h : Vertex ℓ n ≃ Vertex ℓ n :=
    Equiv.prodCongr (Equiv.refl _) (shiftRow_involutive n).toPerm
  let g : Edge ℓ n ≃ Edge ℓ n := Equiv.sumCongr
    (Equiv.prodCongr (Equiv.refl _) (shiftRow_involutive n).toPerm)
    (Equiv.prodCongr (Equiv.refl _) (shiftRow_involutive (n - 1)).toPerm)
  have h1 : h.symm ⁻¹' interior ℓ n = lower ℓ n := by
    ext v
    have hv := v.2.isLt
    change (shiftRow n v.2).val ≠ 0 ∧ (shiftRow n v.2).val + 1 ≠ n ↔ v.2.val + 2 < n
    rw [shiftRow_val]
    split_ifs <;> omega
  rw [← h1]
  refine Dimer.partition_le_of_equiv (weight_nonneg ha) g h ?_ (by rintro (e | e) <;> rfl)
  rintro (e | e) he v
  · change (v.2 = shiftRow n e.2 ∧ _) ↔ (shiftRow n v.2 = e.2 ∧ _)
    refine and_congr_left fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [h, shiftRow_involutive]
    · rw [← h, shiftRow_involutive]
  · have hv := v.2.isLt
    have hy := e.2.isLt
    have h2 := he (show (e.1, (⟨e.2.val, by omega⟩ : Fin n)) ∈ ends ℓ n (.inr e) from
      ⟨rfl, Or.inl rfl⟩)
    have h3 := he (show (e.1, (⟨e.2.val + 1, by omega⟩ : Fin n)) ∈ ends ℓ n (.inr e) from
      ⟨rfl, Or.inr rfl⟩)
    simp only [interior, Set.mem_ofPred_eq] at h2 h3
    change (v.1 = e.1 ∧ (v.2.val = (shiftRow (n - 1) e.2).val ∨
      v.2.val = (shiftRow (n - 1) e.2).val + 1)) ↔ (v.1 = e.1 ∧
        ((shiftRow n v.2).val = e.2.val ∨ (shiftRow n v.2).val = e.2.val + 1))
    rw [shiftRow_val, shiftRow_val]
    refine and_congr_right fun _ ↦ ?_
    split_ifs <;> omega

theorem one_le_partition_lastTwo (n : ℕ) (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ Dimer.partition (ends ℓ n) (weight ℓ n a) (lastTwo ℓ n) := by
  let M : Finset (Edge ℓ n) := Finset.univ.map
    ⟨fun x : ZMod (2 * ℓ) ↦ .inr (x, ⟨n - 2, by omega⟩), fun x y h ↦ by simpa using h⟩
  have hM : ∀ e, e ∈ M ↔ ∃ x, .inr (x, ⟨n - 2, by omega⟩) = e := fun e ↦ by
    simp only [M, Finset.mem_map, Finset.mem_univ, true_and]
    rfl
  have hc : Dimer.IsCover (ends ℓ n) (lastTwo ℓ n) M := by
    intro v
    have hv := v.2.isLt
    by_cases h : v ∈ lastTwo ℓ n
    · have h' : n ≤ v.2.val + 2 := h
      rw [ite_eq_left h, Dimer.degree, Finset.card_eq_one]
      refine ⟨.inr (v.1, ⟨n - 2, by omega⟩), Finset.ext fun e ↦ ?_⟩
      rw [Finset.mem_filter, hM, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨x, rfl⟩, h1⟩
        rw [show v.1 = x from h1.1]
      · rintro rfl
        refine ⟨⟨_, rfl⟩, rfl, ?_⟩
        simp only
        omega
    · rw [ite_eq_right h, Dimer.degree, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he h1
      obtain ⟨x, rfl⟩ := (hM e).mp he
      refine h ?_
      have h2 : v.2.val = n - 2 ∨ v.2.val = n - 2 + 1 := h1.2
      change n ≤ v.2.val + 2
      omega
  refine le_trans (le_of_eq ?_) (Dimer.prod_le_partition (weight_nonneg ha) hc)
  rw [Finset.prod_map]
  exact (Finset.prod_const_one).symm

theorem partition_lower_le (n : ℕ) (hn : 2 ≤ n) {a : ℝ} (ha : 0 ≤ a) :
    Dimer.partition (ends ℓ n) (weight ℓ n a) (lower ℓ n) ≤ cutPartition (ℓ := ℓ) n a ∅ := by
  have hd : Disjoint (lower ℓ n) (lastTwo ℓ n) := Set.disjoint_left.mpr fun v hv hv' ↦ by
    simp only [lower, lastTwo, Set.mem_ofPred_eq] at hv hv'
    omega
  have hu : lower ℓ n ∪ lastTwo ℓ n = Set.univ := Set.eq_univ_of_forall fun v ↦
    (lt_or_ge (v.2.val + 2) n)
  have h := Dimer.partition_mul_partition_le (weight_nonneg ha) (ends_nonempty n) hd
  rw [hu, ← remaining_empty] at h
  exact (le_mul_of_one_le_right (Dimer.partition_nonneg _ (weight_nonneg ha) _)
    (one_le_partition_lastTwo n hn ha)).trans h

/-- **The boundary configuration without dimers across the cut is the most probable one**, for the
square lattice of even circumference, for an even number of rows of each half and arbitrary
nonnegative weights. -/
theorem cutPartition_le_of_even (m : ℕ) (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a)
    (S : Set (ZMod (2 * ℓ))) :
    cutPartition (ℓ := ℓ) (2 * m) a S ≤ cutPartition (ℓ := ℓ) (2 * m) a ∅ := by
  refine (cutPartition_le_max _ ha S).trans (max_le le_rfl ?_)
  have h1 := cutPartition_univ_sq_le (ℓ := ℓ) m ha
  have h2 := (partition_interior_le (ℓ := ℓ) (2 * m) ha).trans
    (partition_lower_le (2 * m) (by omega) ha)
  have h0 := cutPartition_nonneg (ℓ := ℓ) (2 * m) ha ∅
  refine abs_le_of_sq_le_sq' ?_ h0 |>.2
  exact h1.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h2 h0)

end QuantumDimer

end LGT
