/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Gauge.Lattices.HypercubicOpen
import LGTLean.Gauge.FluxTube
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Blocks of the open hypercubic lattice

The squares of the hypercubic lattice `{0, …, L - 1}^d` are the plaquettes `(x, μ, ν)` with `μ < ν`,
one for each pair of orientations of `LGT.HypercubicOpenPlaquetteIndex`
(`LGT.HypercubicOpenSquare`); there are `d(d-1)/2 · (L - 1)² L^{d-2}` of them
(`LGT.card_hypercubicOpenSquare`).

For `k L ≤ M` the lattice of side `M` contains `k^d` disjoint translates of the lattice of side `L`,
by the vectors `L i`, `i ∈ {0, …, k - 1}^d` (`LGT.hypercubicOpenBlock`). The translates of links and
squares are links and squares, and the flow of a translated square is the translated flow
(`LGT.flow_hypercubicOpenBlockSquare`).

## Main definitions

* `LGT.HypercubicOpenSquare`, `LGT.hypercubicOpenSquare` — the squares and their closed paths.
* `LGT.hypercubicOpenBlock`, `LGT.hypercubicOpenBlockLink`, `LGT.hypercubicOpenBlockSquare` — the
  translates of vertices, links and squares.

## Main results

* `LGT.card_hypercubicOpenSquare` — the number of squares.
* `LGT.flow_hypercubicOpenBlockSquare` — the flow of a translated square.
* `LGT.divergence_eq_zero_of_blocks` — fluxes without divergence in every block have none.
-/

open Finset

namespace LGT

variable {L M k d : ℕ}

/-! ### Squares -/

variable (L d) in
/-- **The squares of the open hypercubic lattice**: the plaquettes `(x, μ, ν)` with `μ < ν`. -/
abbrev HypercubicOpenSquare : Type :=
  {p : HypercubicOpenPlaquetteIndex L d // p.1.2.1.1 < p.1.2.1.2}

/-- The closed path around a square. -/
def hypercubicOpenSquare (p : HypercubicOpenSquare L d) :
    Σ x : Fin d → Fin L, (hypercubicOpen L d).Path x x :=
  ⟨p.1.1.1, hypercubicOpenPlaquette p.1⟩

/-- Transporting a path does not change its flow. -/
theorem Lattice.Path.flow_cast {V E : Type*} [DecidableEq E] {Λ : Lattice V E} {x x' y y' : V}
    (hx : x = x') (hy : y = y') (p : Λ.Path x y) : (p.cast hx hy).flow = p.flow := by
  subst hx hy
  rfl

/-- **The flow of a plaquette**: one on the first two links, minus one on the other two. -/
theorem flow_hypercubicOpenPlaquette (p : HypercubicOpenPlaquetteIndex L d) :
    (hypercubicOpenPlaquette p).flow = Pi.single p.link₁ 1 + Pi.single p.link₂ 1 -
      Pi.single p.link₃ 1 - Pi.single p.link₄ 1 := by
  simp only [hypercubicOpenPlaquette, Lattice.Path.flow, Lattice.Path.flow_cast]
  abel

theorem abs_flow_hypercubicOpenPlaquette_le (p : HypercubicOpenPlaquetteIndex L d)
    (e : HypercubicOpenLink L d) : |(hypercubicOpenPlaquette p).flow e| ≤ 1 := by
  have h1 : ¬(e = p.link₁ ∧ e = p.link₂) := fun h ↦
    p.1.2.2 (congrArg (fun l : HypercubicOpenLink L d ↦ l.1.2) (h.1.symm.trans h.2))
  have h2 : ¬(e = p.link₃ ∧ e = p.link₄) := fun h ↦
    p.1.2.2 (congrArg (fun l : HypercubicOpenLink L d ↦ l.1.2) (h.1.symm.trans h.2))
  rw [flow_hypercubicOpenPlaquette]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.single_apply]
  have key : ∀ (a b c d : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d],
      ¬(a ∧ b) → ¬(c ∧ d) → |(if a then 1 else 0) + (if b then 1 else 0) - (if c then 1 else 0) -
        (if d then 1 else 0)| ≤ (1 : ℤ) := by
    intro a b c d _ _ _ _ hab hcd
    split_ifs <;> simp_all
  exact key _ _ _ _ h1 h2

/-- **Every link lies in at most `2 (d - 1)` squares**, since the two orientations of a square are
two of at most `4 (d - 1)` plaquettes with orientation. -/
theorem card_filter_flow_hypercubicOpenSquare_le (e : HypercubicOpenLink L d) :
    (univ.filter fun p : HypercubicOpenSquare L d ↦
      (hypercubicOpenSquare p).2.flow e ≠ 0).card ≤ 2 * (d - 1) := by
  classical
  set A := univ.filter fun p : HypercubicOpenSquare L d ↦ (hypercubicOpenSquare p).2.flow e ≠ 0
  have hmem : ∀ p ∈ A, e ∈ (hypercubicOpenPlaquette p.1).links := fun p hp ↦ by_contra fun h ↦
    (mem_filter.1 hp).2 (Lattice.Path.flow_eq_zero_of_notMem_links _ h)
  have hdisj : Disjoint (A.image Subtype.val)
      (A.image fun p ↦ hypercubicOpenPlaquetteSwap p.1) := by
    refine disjoint_left.2 fun q h1 h2 ↦ ?_
    obtain ⟨p, -, rfl⟩ := mem_image.1 h1
    obtain ⟨p', -, h3⟩ := mem_image.1 h2
    have h4 := p.2
    rw [← h3] at h4
    exact lt_asymm h4 p'.2
  have h1 : (A.image Subtype.val ∪ A.image fun p ↦ hypercubicOpenPlaquetteSwap p.1) ⊆
      univ.filter fun p ↦ e ∈ (hypercubicOpenPlaquette p).links := by
    refine union_subset (image_subset_iff.2 fun p hp ↦ ?_) (image_subset_iff.2 fun p hp ↦ ?_)
    · exact mem_filter.2 ⟨mem_univ _, hmem p hp⟩
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      have h2 := hmem p hp
      rw [links_hypercubicOpenPlaquette] at h2 ⊢
      change e ∈ ({p.1.link₄, p.1.link₃, p.1.link₂, p.1.link₁} : Finset _)
      simp only [mem_insert, mem_singleton] at h2 ⊢
      tauto
  have h2 := (card_le_card h1).trans (card_filter_mem_links_hypercubicOpenPlaquette_le e)
  rw [card_union_of_disjoint hdisj, card_image_of_injective _ Subtype.val_injective,
    card_image_of_injective _ fun p p' h ↦ Subtype.val_injective
      (involutive_hypercubicOpenPlaquetteSwap.injective h)] at h2
  omega

/-! ### Translates -/

/-- **The vertex `x` of the block `i`**: the translate `x + L i`. -/
def hypercubicOpenBlock (h : k * L ≤ M) (i : Fin d → Fin k) (x : Fin d → Fin L) : Fin d → Fin M :=
  fun μ ↦ ⟨L * i μ + x μ, by
    have h1 : L * (i μ + 1) ≤ L * k := Nat.mul_le_mul_left L (i μ).2
    have h2 := (x μ).2
    rw [Nat.mul_comm k] at h
    rw [Nat.mul_add] at h1
    omega⟩

@[simp]
theorem hypercubicOpenBlock_apply (h : k * L ≤ M) (i : Fin d → Fin k) (x : Fin d → Fin L)
    (μ : Fin d) : (hypercubicOpenBlock h i x μ : ℕ) = L * i μ + x μ := rfl

theorem hypercubicOpenBlock_succ_lt (h : k * L ≤ M) (i : Fin d → Fin k) {x : Fin d → Fin L}
    {μ : Fin d} (hx : (x μ : ℕ) + 1 < L) : (hypercubicOpenBlock h i x μ : ℕ) + 1 < M := by
  have h1 : L * (i μ + 1) ≤ L * k := Nat.mul_le_mul_left L (i μ).2
  rw [Nat.mul_comm k] at h
  rw [Nat.mul_add] at h1
  rw [hypercubicOpenBlock_apply]
  omega

/-- The block and the vertex in it are determined by the vertex. -/
theorem hypercubicOpenBlock_inj (h : k * L ≤ M) {i i' : Fin d → Fin k} {x x' : Fin d → Fin L}
    (he : hypercubicOpenBlock h i x = hypercubicOpenBlock h i' x') : i = i' ∧ x = x' := by
  have h1 : ∀ μ, (i μ : ℕ) = i' μ ∧ (x μ : ℕ) = x' μ := fun μ ↦ by
    have h2 := congrArg (fun y ↦ ((y μ : Fin M) : ℕ)) he
    simp only [hypercubicOpenBlock_apply] at h2
    have hL : 0 < L := (Nat.zero_le _).trans_lt (x μ).2
    have h3 := congrArg (· / L) h2
    have h4 := congrArg (· % L) h2
    simp only [Nat.mul_add_div hL, Nat.div_eq_of_lt (x μ).2, Nat.div_eq_of_lt (x' μ).2,
      Nat.mul_add_mod, Nat.mod_eq_of_lt (x μ).2, Nat.mod_eq_of_lt (x' μ).2, Nat.add_zero] at h3 h4
    exact ⟨h3, h4⟩
  exact ⟨funext fun μ ↦ Fin.ext (h1 μ).1, funext fun μ ↦ Fin.ext (h1 μ).2⟩

/-- A translate of a step is a step. -/
theorem hypercubicOpenStep_block (h : k * L ≤ M) (i : Fin d → Fin k) (x : Fin d → Fin L) (μ : Fin d)
    (hx : (x μ : ℕ) + 1 < L) (hx' : (hypercubicOpenBlock h i x μ : ℕ) + 1 < M) :
    hypercubicOpenStep (hypercubicOpenBlock h i x) μ hx' =
      hypercubicOpenBlock h i (hypercubicOpenStep x μ hx) := by
  funext ν
  ext
  by_cases hν : ν = μ
  · subst hν
    simp [Nat.add_assoc]
  · simp [hypercubicOpenStep_of_ne _ _ hν]

/-- **The link `e` of the block `i`.** -/
def hypercubicOpenBlockLink (h : k * L ≤ M) (p : (Fin d → Fin k) × HypercubicOpenLink L d) :
    HypercubicOpenLink M d :=
  ⟨(hypercubicOpenBlock h p.1 p.2.1.1, p.2.1.2), hypercubicOpenBlock_succ_lt h p.1 p.2.2⟩

theorem injective_hypercubicOpenBlockLink (h : k * L ≤ M) :
    Function.Injective (hypercubicOpenBlockLink (d := d) h) := fun p p' he ↦ by
  have h1 := congrArg (fun l : HypercubicOpenLink M d ↦ l.1) he
  obtain ⟨h2, h3⟩ := hypercubicOpenBlock_inj h (Prod.ext_iff.1 h1).1
  exact Prod.ext h2 (Subtype.ext (Prod.ext h3 (Prod.ext_iff.1 h1).2))

/-- **The square `p` of the block `i`.** -/
def hypercubicOpenBlockSquare (h : k * L ≤ M) (p : (Fin d → Fin k) × HypercubicOpenSquare L d) :
    HypercubicOpenSquare M d :=
  ⟨⟨(hypercubicOpenBlock h p.1 p.2.1.1.1, p.2.1.1.2),
    hypercubicOpenBlock_succ_lt h p.1 p.2.1.2.1, hypercubicOpenBlock_succ_lt h p.1 p.2.1.2.2⟩,
    p.2.2⟩

theorem injective_hypercubicOpenBlockSquare (h : k * L ≤ M) :
    Function.Injective (hypercubicOpenBlockSquare (d := d) h) := fun p p' he ↦ by
  have h1 := congrArg (fun q : HypercubicOpenSquare M d ↦ q.1.1) he
  obtain ⟨h2, h3⟩ := hypercubicOpenBlock_inj h (Prod.ext_iff.1 h1).1
  exact Prod.ext h2 (Subtype.ext (Subtype.ext (Prod.ext h3 (Prod.ext_iff.1 h1).2)))

/-- The indicator of a translated link, at a translated link. -/
theorem single_hypercubicOpenBlockLink (h : k * L ≤ M) (i i' : Fin d → Fin k)
    (l e : HypercubicOpenLink L d) :
    (Pi.single (hypercubicOpenBlockLink h (i, l)) 1 : HypercubicOpenLink M d → ℤ)
        (hypercubicOpenBlockLink h (i', e)) =
      if i' = i then (Pi.single l 1 : HypercubicOpenLink L d → ℤ) e else 0 := by
  have hinj := injective_hypercubicOpenBlockLink (d := d) h
  by_cases hi : i' = i
  · subst hi
    rw [ite_eq_left rfl]
    by_cases he : e = l
    · subst he
      rw [Pi.single_eq_same, Pi.single_eq_same]
    · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne fun h1 ↦ he (Prod.ext_iff.1 (hinj h1)).2]
  · rw [ite_eq_right hi, Pi.single_eq_of_ne fun h1 ↦ hi (Prod.ext_iff.1 (hinj h1)).1]

/-- The flow of a translated square, in terms of the translated links. -/
theorem flow_hypercubicOpenBlockSquare_eq (h : k * L ≤ M) (i : Fin d → Fin k)
    (p : HypercubicOpenSquare L d) :
    (hypercubicOpenSquare (hypercubicOpenBlockSquare h (i, p))).2.flow =
      Pi.single (hypercubicOpenBlockLink h (i, p.1.link₁)) 1 +
        Pi.single (hypercubicOpenBlockLink h (i, p.1.link₂)) 1 -
          Pi.single (hypercubicOpenBlockLink h (i, p.1.link₃)) 1 -
            Pi.single (hypercubicOpenBlockLink h (i, p.1.link₄)) 1 := by
  have h2 : (hypercubicOpenBlockSquare h (i, p)).1.link₂ =
      hypercubicOpenBlockLink h (i, p.1.link₂) :=
    Subtype.ext (Prod.ext (hypercubicOpenStep_block h i _ _ p.1.2.1 _) rfl)
  have h3 : (hypercubicOpenBlockSquare h (i, p)).1.link₃ =
      hypercubicOpenBlockLink h (i, p.1.link₃) :=
    Subtype.ext (Prod.ext (hypercubicOpenStep_block h i _ _ p.1.2.2 _) rfl)
  rw [hypercubicOpenSquare, flow_hypercubicOpenPlaquette, h2, h3]
  rfl

/-- **The flow of a translated square** on the links of the blocks. -/
theorem flow_hypercubicOpenBlockSquare (h : k * L ≤ M) (i i' : Fin d → Fin k)
    (p : HypercubicOpenSquare L d) (e : HypercubicOpenLink L d) :
    (hypercubicOpenSquare (hypercubicOpenBlockSquare h (i, p))).2.flow
        (hypercubicOpenBlockLink h (i', e)) =
      if i' = i then (hypercubicOpenSquare p).2.flow e else 0 := by
  rw [flow_hypercubicOpenBlockSquare_eq, hypercubicOpenSquare, flow_hypercubicOpenPlaquette]
  simp only [Pi.sub_apply, Pi.add_apply, single_hypercubicOpenBlockLink]
  split_ifs <;> simp

/-- The flow of a translated square is zero on the links outside the blocks. -/
theorem flow_hypercubicOpenBlockSquare_eq_zero (h : k * L ≤ M) (i : Fin d → Fin k)
    (p : HypercubicOpenSquare L d) {e : HypercubicOpenLink M d}
    (he : e ∉ Set.range (hypercubicOpenBlockLink (d := d) h)) :
    (hypercubicOpenSquare (hypercubicOpenBlockSquare h (i, p))).2.flow e = 0 := by
  have h1 : ∀ l, (Pi.single (hypercubicOpenBlockLink h (i, l)) 1 : HypercubicOpenLink M d → ℤ) e =
      0 := fun l ↦ Pi.single_eq_of_ne (fun h2 ↦ he ⟨_, h2.symm⟩) _
  rw [flow_hypercubicOpenBlockSquare_eq]
  simp only [Pi.sub_apply, Pi.add_apply, h1]
  norm_num

/-! ### The number of squares -/

/-- The pairs `μ < ν` of directions. -/
theorem two_mul_card_lt_pairs (d : ℕ) :
    2 * Fintype.card {q : Fin d × Fin d // q.1 < q.2} = d * (d - 1) := by
  have h1 : Fintype.card {q : Fin d × Fin d // q.1 < q.2} = ∑ ν : Fin d, (ν : ℕ) := by
    rw [Fintype.card_subtype, card_filter, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun ν _ ↦ ?_
    rw [← card_filter, ← Fin.card_Iio]
    exact congrArg card (by ext; simp)
  rw [h1, Fin.sum_univ_eq_sum_range (fun i ↦ i) d, Nat.mul_comm, sum_range_id_mul_two]

/-- The vertices at which a square in the plane of `μ ≠ ν` starts. -/
theorem card_filter_succ_lt_two {μ ν : Fin d} (hμν : μ ≠ ν) (hL : 0 < L) :
    (Fintype.card {x : Fin d → Fin L // (x μ : ℕ) + 1 < L ∧ (x ν : ℕ) + 1 < L} : ℝ) =
      (1 - 1 / L) ^ 2 * (L : ℝ) ^ d := by
  classical
  have hL' : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have h : (univ.filter fun x : Fin d → Fin L ↦ (x μ : ℕ) + 1 < L ∧ (x ν : ℕ) + 1 < L) =
      Fintype.piFinset fun i ↦ if i ∈ ({μ, ν} : Finset (Fin d)) then
        (univ.filter fun a : Fin L ↦ (a : ℕ) + 1 < L) else univ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ i
      split_ifs with hi
      · rcases mem_insert.1 hi with rfl | hi
        · simpa using h1
        · rw [mem_singleton.1 hi]
          simpa using h2
      · exact mem_univ _
    · intro hx
      have h1 := hx μ
      have h2 := hx ν
      simp only [mem_insert, mem_singleton, true_or, or_true, ite_true, mem_filter, mem_univ,
        true_and] at h1 h2
      exact ⟨h1, h2⟩
  rw [Fintype.card_subtype, h, Fintype.card_piFinset, Nat.cast_prod]
  have h3 : ∀ i : Fin d, (((if i ∈ ({μ, ν} : Finset (Fin d)) then
      (univ.filter fun a : Fin L ↦ (a : ℕ) + 1 < L) else univ).card : ℕ) : ℝ) =
        (if i ∈ ({μ, ν} : Finset (Fin d)) then (1 - 1 / (L : ℝ)) else 1) * L := fun i ↦ by
    split_ifs
    · rw [card_filter_succ_lt, Nat.cast_sub hL]
      field_simp
      simp
    · simp
  rw [prod_congr rfl fun i _ ↦ h3 i, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
    prod_ite_mem, univ_inter, prod_const, card_pair hμν]

/-- **There are `d (d - 1) / 2 · (1 - 1/L)² L^d` squares.** -/
theorem card_hypercubicOpenSquare (hL : 0 < L) :
    (Fintype.card (HypercubicOpenSquare L d) : ℝ) =
      d * (d - 1) / 2 * (1 - 1 / L) ^ 2 * (L : ℝ) ^ d := by
  let e : HypercubicOpenSquare L d ≃ Σ q : {q : Fin d × Fin d // q.1 < q.2},
      {x : Fin d → Fin L // (x q.1.1 : ℕ) + 1 < L ∧ (x q.1.2 : ℕ) + 1 < L} :=
    { toFun := fun p ↦ ⟨⟨p.1.1.2.1, p.2⟩, ⟨p.1.1.1, p.1.2⟩⟩
      invFun := fun s ↦ ⟨⟨(s.2.1, ⟨s.1.1, s.1.2.ne⟩), s.2.2⟩, s.1.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have h1 : (2 : ℝ) * Fintype.card {q : Fin d × Fin d // q.1 < q.2} = d * (d - 1) := by
    have h2 := two_mul_card_lt_pairs d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · have h3 := congrArg (Nat.cast (R := ℝ)) h2
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd] at h3
      simpa using h3
  rw [Fintype.card_congr e, Fintype.card_sigma, Nat.cast_sum,
    sum_congr rfl fun q _ ↦ card_filter_succ_lt_two q.2.ne hL, sum_const, card_univ, nsmul_eq_mul]
  linear_combination ((1 - 1 / (L : ℝ)) ^ 2 * (L : ℝ) ^ d / 2) * h1

/-! ### Gauss' law -/

/-- **Gauss' law in blocks**: a flux that vanishes outside the blocks and has no divergence in every
block has no divergence on the lattice. -/
theorem divergence_eq_zero_of_blocks (h : k * L ≤ M) {l : HypercubicOpenLink M d → ℤ}
    (h0 : ∀ e ∉ Set.range (hypercubicOpenBlockLink (d := d) h), l e = 0)
    (hl : ∀ i v, (hypercubicOpen L d).divergence
      (fun e ↦ l (hypercubicOpenBlockLink h (i, e))) v = 0) (v : Fin d → Fin M) :
    (hypercubicOpen M d).divergence l v = 0 := by
  have key : ∀ s : HypercubicOpenLink M d → (Fin d → Fin M),
      ∑ e, (if s e = v then l e else 0) = ∑ i, ∑ e : HypercubicOpenLink L d,
        if s (hypercubicOpenBlockLink h (i, e)) = v then l (hypercubicOpenBlockLink h (i, e))
          else 0 := fun s ↦ by
    rw [← Fintype.sum_prod_type' (f := fun i (e : HypercubicOpenLink L d) ↦
      if s (hypercubicOpenBlockLink h (i, e)) = v then l (hypercubicOpenBlockLink h (i, e)) else 0)]
    exact (Fintype.sum_of_injective _ (injective_hypercubicOpenBlockLink h) _ _
      (fun e he ↦ by rw [h0 e he, ite_self]) fun p ↦ rfl).symm
  rw [Lattice.divergence, key, key, ← sum_sub_distrib]
  refine sum_eq_zero fun i _ ↦ ?_
  have hsrc : ∀ e : HypercubicOpenLink L d,
      (hypercubicOpen M d).src (hypercubicOpenBlockLink h (i, e)) =
        hypercubicOpenBlock h i ((hypercubicOpen L d).src e) := fun _ ↦ rfl
  have hdst : ∀ e : HypercubicOpenLink L d,
      (hypercubicOpen M d).dst (hypercubicOpenBlockLink h (i, e)) =
        hypercubicOpenBlock h i ((hypercubicOpen L d).dst e) := fun e ↦
    hypercubicOpenStep_block h i e.1.1 e.1.2 e.2 _
  by_cases hv : ∃ x, hypercubicOpenBlock h i x = v
  · obtain ⟨x, rfl⟩ := hv
    have hx : ∀ x', hypercubicOpenBlock h i x' = hypercubicOpenBlock h i x ↔ x' = x := fun x' ↦
      ⟨fun he ↦ (hypercubicOpenBlock_inj h he).2, fun he ↦ he ▸ rfl⟩
    refine Eq.trans ?_ (hl i x)
    exact congrArg₂ (· - ·)
      (sum_congr rfl fun e _ ↦ ite_congr (propext ((hsrc e).congr_left.trans (hx _)))
        (fun _ ↦ rfl) fun _ ↦ rfl)
      (sum_congr rfl fun e _ ↦ ite_congr (propext ((hdst e).congr_left.trans (hx _)))
        (fun _ ↦ rfl) fun _ ↦ rfl)
  · have hx : ∀ x', hypercubicOpenBlock h i x' ≠ v := fun x' he ↦ hv ⟨x', he⟩
    rw [sum_eq_zero fun e _ ↦ ite_eq_right fun he ↦ hx _ ((hsrc e).symm.trans he),
      sum_eq_zero fun e _ ↦ ite_eq_right fun he ↦ hx _ ((hdst e).symm.trans he), sub_zero]

end LGT
