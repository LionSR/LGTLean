/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import LGTLean.Net.ConnectedColouring
import LGTLean.Reduction.BandLocality
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Connected sets of links, and sums of discrete energies

Let `Γ` be a graph on the vertices of a lattice. A set of links is connected
(`LGT.connectedLinks`) if the initial vertices of its links are connected in `Γ`. The union of two
connected sets that meet is connected (`LGT.union_mem_connectedLinks`), and the least number of
links of a connected set that contains two links is larger than the distance of their initial
vertices (`LGT.dist_lt_coverSize`).

If an energy `C ≥ 0` on a set takes only finitely many values below every bound and its nonzero
values are at least `c > 0`, then a number `y` has a positive distance from all sums
`∑_e C(x_e) ≠ y`, uniformly in the number of the terms (`LGT.exists_gap_sum`).
-/

open Finset ManyBody LGT.PatternGap
open scoped Pointwise

noncomputable section

namespace LGT

section Links

variable {V E : Type*} [DecidableEq V] [DecidableEq E]

/-- **The connected sets of links** for a graph `Γ` on the vertices: the initial vertices of the
links are connected in `Γ`. -/
def connectedLinks (Λ : Lattice V E) (Γ : SimpleGraph V) : Set (Finset E) :=
  {X | IsConnectedIn Γ (X.image Λ.src)}

/-- The union of two connected sets of links that meet is connected. -/
theorem union_mem_connectedLinks {Λ : Lattice V E} {Γ : SimpleGraph V} :
    ∀ X ∈ connectedLinks Λ Γ, ∀ Y ∈ connectedLinks Λ Γ, (X ∩ Y).Nonempty →
      X ∪ Y ∈ connectedLinks Λ Γ := by
  rintro X hX Y hY ⟨e, he⟩
  obtain ⟨h1, h2⟩ := Finset.mem_inter.1 he
  change IsConnectedIn Γ ((X ∪ Y).image Λ.src)
  rw [Finset.image_union]
  exact IsConnectedIn.union hX hY (Finset.not_disjoint_iff.2
    ⟨Λ.src e, Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩)

/-- **The number of links of a connected set is larger than the distance of two of its links**, if
there are at least as many links as vertices. -/
theorem dist_lt_coverSize [Fintype V] [Fintype E] {Λ : Lattice V E} {Γ : SimpleGraph V}
    (hcard : Fintype.card V ≤ Fintype.card E) {A : Finset E} {e e' : E} (he : e ∈ A)
    (he' : e' ∈ A) : Γ.dist (Λ.src e) (Λ.src e') < coverSize (connectedLinks Λ Γ) A := by
  rcases exists_card_eq_coverSize (connectedLinks Λ Γ) A with ⟨S, hS, hA, h⟩ | h
  · obtain ⟨p, hp⟩ := (hS ⟨_, Finset.mem_image_of_mem Λ.src (hA he)⟩
      ⟨_, Finset.mem_image_of_mem Λ.src (hA he')⟩).exists_isPath
    have h1 : p.length < (S.image Λ.src).card := by simpa using hp.length_lt
    have h2 := SimpleGraph.dist_le (p.map (SimpleGraph.Embedding.induce
      ((S.image Λ.src : Finset V) : Set V)).toHom)
    rw [SimpleGraph.Walk.length_map] at h2
    have h3 := Finset.card_image_le (s := S) (f := Λ.src)
    exact lt_of_le_of_lt h2 (by omega)
  · rw [h]
    by_cases hr : Γ.Reachable (Λ.src e) (Λ.src e')
    · obtain ⟨p, hp⟩ := hr.exists_isPath
      exact lt_of_le_of_lt (SimpleGraph.dist_le p) (hp.length_lt.trans_le hcard)
    · rw [SimpleGraph.dist_eq_zero_of_not_reachable hr]
      exact Fintype.card_pos_iff.2 ⟨e⟩

end Links

universe w

/-- **The sums of discrete energies are discrete**, uniformly in the number of the terms. -/
theorem exists_gap_sum {κ : Type*} {C : κ → ℝ} {c : ℝ} (hc : 0 < c)
    (hC : ∀ k, C k = 0 ∨ c ≤ C k) (hfin : ∀ r, {k | C k ≤ r}.Finite) (y : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {E : Type w} [Fintype E] (x : E → κ),
      ∑ e, C (x e) = y ∨ δ ≤ |∑ e, C (x e) - y| := by
  classical
  have hC0 : ∀ k, 0 ≤ C k := fun k ↦ by
    rcases hC k with h | h
    exacts [h.ge, hc.le.trans h]
  -- the values, and the sums of at most `m` of them
  set S : Finset ℝ := insert 0 ((hfin (y + 1)).toFinset.image C) with hS
  have h0S : (0 : ℝ) ∈ S := Finset.mem_insert_self _ _
  obtain ⟨m, hm⟩ := exists_nat_ge ((y + 1) / c)
  have hsum : ∀ {E : Type w} (s : Finset E) (x : E → κ), (∀ e ∈ s, C (x e) ≤ y + 1) →
      ∑ e ∈ s, C (x e) ∈ s.card • S := by
    intro E s x hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert e s he ih =>
      rw [Finset.sum_insert he, Finset.card_insert_of_notMem he, succ_nsmul, add_comm (C _)]
      refine Finset.add_mem_add (ih fun e' he' ↦ hs e' (Finset.mem_insert_of_mem he')) ?_
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        ((hfin (y + 1)).mem_toFinset.2 (hs e (Finset.mem_insert_self _ _))))
  have hlow : ∀ {E : Type w} [Fintype E] (x : E → κ), ∑ e, C (x e) ≤ y + 1 →
      ∑ e, C (x e) ∈ m • S := by
    intro E _ x hx
    set s := Finset.univ.filter fun e ↦ C (x e) ≠ 0 with hs
    have h1 : ∑ e ∈ s, C (x e) = ∑ e, C (x e) := Finset.sum_filter_ne_zero _
    have h2 : ∀ e, C (x e) ≤ y + 1 := fun e ↦
      (Finset.single_le_sum (f := fun e ↦ C (x e)) (fun e _ ↦ hC0 _) (Finset.mem_univ e)).trans hx
    have h3 : s.card ≤ m := by
      have h4 : (s.card : ℝ) * c ≤ ∑ e ∈ s, C (x e) := by
        rw [← nsmul_eq_mul]
        exact Finset.card_nsmul_le_sum _ _ _ fun e he ↦
          (hC _).resolve_left (Finset.mem_filter.1 he).2
      have h5 : (s.card : ℝ) ≤ (y + 1) / c := by
        rw [le_div_iff₀ hc]
        linarith
      exact_mod_cast h5.trans hm
    rw [← h1]
    exact Finset.nsmul_subset_nsmul_right h0S h3 (hsum s x fun e _ ↦ h2 e)
  -- the least distance
  set D := insert 1 (((m • S).erase y).image fun z ↦ |z - y|) with hD
  have hDne : D.Nonempty := Finset.insert_nonempty _ _
  refine ⟨D.min' hDne, ?_, fun x ↦ ?_⟩
  · have h1 := D.min'_mem hDne
    rcases Finset.mem_insert.1 h1 with h2 | h2
    · rw [h2]; exact one_pos
    · obtain ⟨z, hz, h3⟩ := Finset.mem_image.1 h2
      rw [← h3]
      exact abs_pos.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hz))
  · by_cases hx : ∑ e, C (x e) ≤ y + 1
    · refine or_iff_not_imp_left.2 fun hne ↦ D.min'_le _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem (fun z ↦ |z - y|) (Finset.mem_erase.2 ⟨hne, hlow x hx⟩)))
    · refine .inr ((D.min'_le 1 (Finset.mem_insert_self _ _)).trans ?_)
      rw [not_le] at hx
      exact (by linarith : (1 : ℝ) ≤ ∑ e, C (x e) - y).trans (le_abs_self _)

end LGT

end
