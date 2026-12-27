/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicPlaquettePairs

/-!
# The number of plaquettes with a common link

Let `p` be a plaquette of the hypercubic torus of period `L ≥ 3` with the directions `{μ', ν'}`. The
number of the plaquettes `r ≠ p` with the directions `{μ, ν}` that have a link in common with `p` is
four times the number of common directions if the directions are different, and four if they are the
same (`LGT.card_common_link`). In three dimensions two different pairs of directions have exactly
one direction in common, so the number is four for all pairs (`LGT.card_common_link_three`). In `D`
dimensions a plaquette has a link in common with `8 D - 12` others (`LGT.card_common_link_all`).

*Proof.* Count the pairs of a plaquette `r` and a link of `p` in `r`. A link of the direction `κ`
lies in two plaquettes with the directions `{μ, ν}` if `κ` is one of them, and in none otherwise.
-/

open Finset

namespace LGT

variable {L D : ℕ} [NeZero L] [Fact (1 < L)]

omit [NeZero L] in
/-- The links of a plaquette. -/
theorem mem_links_hypercubicSquares_iff {z w : Fin D → ZMod L} {κ : Fin D}
    {q : {μν : Fin D × Fin D // μν.1 < μν.2}} :
    (w, κ) ∈ (hypercubicSquares L D (z, q)).2.links ↔
      (κ = q.val.1 ∧ (w = z ∨ w = z + Pi.single q.val.2 1)) ∨
        (κ = q.val.2 ∧ (w = z ∨ w = z + Pi.single q.val.1 1)) :=
  mem_links_hypercubicPlaquette_iff

/-- The plaquettes with given directions at a link. -/
theorem card_filter_mem_links_directions (q : {μν : Fin D × Fin D // μν.1 < μν.2})
    (e : (Fin D → ZMod L) × Fin D) :
    #{z | e ∈ (hypercubicSquares L D (z, q)).2.links} =
      if e.2 = q.val.1 ∨ e.2 = q.val.2 then 2 else 0 := by
  obtain ⟨w, κ⟩ := e
  have hne := q.property.ne
  have h1 : ∀ ρ : Fin D, #{z : Fin D → ZMod L | w = z ∨ w = z + Pi.single ρ 1} = 2 := fun ρ ↦ by
    have h2 : (univ.filter fun z : Fin D → ZMod L ↦ w = z ∨ w = z + Pi.single ρ 1) =
        {w, w - Pi.single ρ 1} := by
      ext z
      rw [mem_filter, mem_insert, mem_singleton, eq_comm (a := w), eq_sub_iff_add_eq,
        eq_comm (a := w) (b := z + _)]
      simp
    rw [h2, card_pair fun h ↦ ?_]
    have h3 := congrFun (sub_eq_self.1 h.symm) ρ
    rw [Pi.single_eq_same, Pi.zero_apply] at h3
    exact one_ne_zero h3
  simp only [mem_links_hypercubicSquares_iff]
  by_cases h2 : κ = q.val.1
  · rw [ite_eq_left (.inl h2), ← h1 q.val.2]
    congr 1
    ext z
    have h3 : κ ≠ q.val.2 := fun h ↦ hne (h2.symm.trans h)
    simp [h2, hne]
  · by_cases h3 : κ = q.val.2
    · rw [ite_eq_left (.inr h3), ← h1 q.val.1]
      congr 1
      ext z
      simp [h3, hne.symm]
    · rw [ite_eq_right (by simp [h2, h3])]
      simp [h2, h3]

omit [NeZero L] in
/-- The sum over the links of a plaquette. -/
theorem sum_links_hypercubicSquares {M : Type*} [AddCommMonoid M]
    (p : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2})
    (f : (Fin D → ZMod L) × Fin D → M) : ∑ e ∈ (hypercubicSquares L D p).2.links, f e =
      (f (p.1, p.2.val.1) + f (p.1 + Pi.single p.2.val.2 1, p.2.val.1)) +
        (f (p.1, p.2.val.2) + f (p.1 + Pi.single p.2.val.1 1, p.2.val.2)) := by
  have hne := p.2.property.ne
  have hs : ∀ (x : Fin D → ZMod L) (ρ : Fin D), x + Pi.single ρ 1 ≠ x := fun x ρ h ↦ by
    have h3 := congrFun (add_eq_left.1 h) ρ
    rw [Pi.single_eq_same, Pi.zero_apply] at h3
    exact one_ne_zero h3
  have h1 : (hypercubicSquares L D p).2.links = {(p.1, p.2.val.1),
      (p.1 + Pi.single p.2.val.2 1, p.2.val.1), (p.1, p.2.val.2),
      (p.1 + Pi.single p.2.val.1 1, p.2.val.2)} := by
    ext ⟨w, κ⟩
    rw [show p = (p.1, p.2) from rfl, mem_links_hypercubicSquares_iff]
    simp only [mem_insert, mem_singleton, Prod.mk.injEq]
    tauto
  rw [h1, sum_insert, sum_insert, sum_pair]
  · rw [add_assoc]
  · simp [(hs _ _).symm]
  · simp [hne]
  · simp [hne, (hs _ _).symm]

omit [NeZero L] in
/-- The sum over the links of a plaquette of a function of the direction. -/
theorem sum_links_directions (p : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2})
    (f : Fin D → ℕ) : ∑ e ∈ (hypercubicSquares L D p).2.links, f e.2 =
      2 * f p.2.val.1 + 2 * f p.2.val.2 := by
  rw [sum_links_hypercubicSquares]
  ring

/-- The number of the pairs of directions that contain a given one is `D - 1`. -/
theorem card_directions_containing (μ : Fin D) :
    #{q : {μν : Fin D × Fin D // μν.1 < μν.2} | μ = q.val.1 ∨ μ = q.val.2} = D - 1 := by
  have h1 : #(univ.erase μ) = D - 1 := by
    rw [card_erase_of_mem (mem_univ μ), card_univ, Fintype.card_fin]
  rw [← h1]
  refine card_bij' (fun q _ ↦ if μ = q.val.1 then q.val.2 else q.val.1)
    (fun ν hν ↦ if h : μ < ν then ⟨(μ, ν), h⟩ else ⟨(ν, μ), lt_of_le_of_ne (not_lt.1 h)
      (ne_of_mem_erase hν)⟩) (fun q hq ↦ ?_) (fun ν hν ↦ ?_) (fun q hq ↦ ?_) fun ν hν ↦ ?_
  · have h2 := q.property
    split_ifs with h
    · simpa [h] using h2.ne'
    · simpa using Ne.symm h
  · split_ifs <;> simp
  · obtain ⟨⟨x, y⟩, hxy⟩ := q
    simp only [mem_filter, mem_univ, true_and] at hq
    dsimp only at hxy hq ⊢
    by_cases h : μ = x
    · subst h
      simp [hxy]
    · obtain rfl : μ = y := hq.resolve_left h
      simp [h, hxy.not_gt]
  · have h2 := ne_of_mem_erase hν
    by_cases h : μ < ν
    · simp [h]
    · simp [h, h2.symm]

/-- **The number of plaquettes with given directions that have a link in common with `p`.** -/
theorem card_common_link (hL : 3 ≤ L) (q : {μν : Fin D × Fin D // μν.1 < μν.2})
    (p : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2}) :
    #{z | (z, q) ≠ p ∧ ¬Disjoint (hypercubicSquares L D p).2.links
        (hypercubicSquares L D (z, q)).2.links} + (if q = p.2 then 4 else 0) =
      2 * (if p.2.val.1 = q.val.1 ∨ p.2.val.1 = q.val.2 then 2 else 0) +
        2 * (if p.2.val.2 = q.val.1 ∨ p.2.val.2 = q.val.2 then 2 else 0) := by
  have h1 : ∀ z, ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D (z, q)).2.links).card =
      (if (z, q) ≠ p ∧ ¬Disjoint (hypercubicSquares L D p).2.links
        (hypercubicSquares L D (z, q)).2.links then 1 else 0) + if (z, q) = p then 4 else 0 :=
    fun z ↦ by
      by_cases hz : (z, q) = p
      · rw [hz, inter_self, card_links_hypercubicSquares]
        simp
      · have h2 := card_inter_links_hypercubicSquares_le hL (Ne.symm hz)
        rw [ite_eq_right hz, add_zero]
        by_cases h3 : Disjoint (hypercubicSquares L D p).2.links
            (hypercubicSquares L D (z, q)).2.links
        · rw [ite_eq_right fun h ↦ h.2 h3, disjoint_iff_inter_eq_empty.1 h3, card_empty]
        · rw [ite_eq_left ⟨hz, h3⟩]
          refine le_antisymm h2 (card_pos.2 ?_)
          exact not_disjoint_iff_nonempty_inter.1 h3
  have h2 : ∑ z, ((hypercubicSquares L D p).2.links ∩
      (hypercubicSquares L D (z, q)).2.links).card =
      ∑ e ∈ (hypercubicSquares L D p).2.links,
        (if e.2 = q.val.1 ∨ e.2 = q.val.2 then 2 else 0 : ℕ) := by
    have h3 : ∀ z, ((hypercubicSquares L D p).2.links ∩
        (hypercubicSquares L D (z, q)).2.links).card =
        ∑ e ∈ (hypercubicSquares L D p).2.links,
          if e ∈ (hypercubicSquares L D (z, q)).2.links then 1 else 0 := fun z ↦ by
      rw [sum_boole, filter_mem_eq_inter]
      rfl
    simp_rw [h3]
    rw [sum_comm]
    refine sum_congr rfl fun e _ ↦ ?_
    rw [← card_filter_mem_links_directions, sum_boole]
    rfl
  rw [sum_links_directions p fun κ ↦ if κ = q.val.1 ∨ κ = q.val.2 then 2 else 0] at h2
  rw [← h2, sum_congr rfl fun z _ ↦ h1 z, sum_add_distrib, sum_boole]
  congr 1
  by_cases hq : q = p.2
  · rw [ite_eq_left hq, sum_eq_single p.1]
    · rw [ite_eq_left (show (p.1, q) = p from Prod.ext rfl hq)]
    · intro z _ hz
      rw [ite_eq_right fun h ↦ hz (congrArg Prod.fst h)]
    · simp
  · rw [ite_eq_right hq]
    exact (sum_eq_zero fun z _ ↦ ite_eq_right fun h ↦ hq (congrArg Prod.snd h)).symm

/-- **Every plaquette has a link in common with `8 D - 12` others.** -/
theorem card_common_link_all (hL : 3 ≤ L)
    (p : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2}) :
    #{r | r ≠ p ∧ ¬Disjoint (hypercubicSquares L D p).2.links
        (hypercubicSquares L D r).2.links} + 12 = 8 * D := by
  classical
  have h1 : #{r | r ≠ p ∧ ¬Disjoint (hypercubicSquares L D p).2.links
      (hypercubicSquares L D r).2.links} = ∑ q, #{z | (z, q) ≠ p ∧
        ¬Disjoint (hypercubicSquares L D p).2.links (hypercubicSquares L D (z, q)).2.links} := by
    simp_rw [card_filter]
    rw [Fintype.sum_prod_type_right]
  have h2 := sum_congr (rfl : (univ : Finset {μν : Fin D × Fin D // μν.1 < μν.2}) = univ)
    fun q _ ↦ card_common_link hL q p
  have h3 : ∀ μ : Fin D, ∑ q : {μν : Fin D × Fin D // μν.1 < μν.2},
      2 * (if μ = q.val.1 ∨ μ = q.val.2 then 2 else 0) = 4 * (D - 1) := fun μ ↦ by
    rw [← card_directions_containing μ, card_filter, mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> rfl
  rw [sum_add_distrib, sum_add_distrib, ← h1, h3, h3, sum_ite_eq' univ p.2,
    ite_eq_left (mem_univ _)] at h2
  have h4 : 2 ≤ D := by
    have h5 := p.2.property
    have h6 := p.2.val.2.isLt
    have h7 : p.2.val.1.val < p.2.val.2.val := h5
    omega
  omega

/-- **In three dimensions** every plaquette has a link in common with four others of each pair of
directions. -/
theorem card_common_link_three (hL : 3 ≤ L) (q : {μν : Fin 3 × Fin 3 // μν.1 < μν.2})
    (p : (Fin 3 → ZMod L) × {μν : Fin 3 × Fin 3 // μν.1 < μν.2}) :
    #{z | (z, q) ≠ p ∧ ¬Disjoint (hypercubicSquares L 3 p).2.links
        (hypercubicSquares L 3 (z, q)).2.links} = 4 := by
  have h1 := card_common_link hL q p
  have h2 : ∀ q q' : {μν : Fin 3 × Fin 3 // μν.1 < μν.2},
      2 * (if q'.val.1 = q.val.1 ∨ q'.val.1 = q.val.2 then 2 else 0) +
        2 * (if q'.val.2 = q.val.1 ∨ q'.val.2 = q.val.2 then 2 else 0) =
          4 + if q = q' then 4 else 0 := by decide
  rw [h2 q p.2] at h1
  omega

end LGT
