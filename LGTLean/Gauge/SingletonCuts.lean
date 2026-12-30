/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.ChargeDistance
import LGTLean.Gauge.ConcaveTransport

/-!
# Links fixed by singleton cuts

Let an integer potential change by at most one per link from zero at one source
to `R` at the other. The `R` level cuts are disjoint. On a given support `J`,
each cut containing a single link of `J` fixes its flux, up to orientation,
for every realization on that support. Such a link cannot lie on a closed
trail in `J`. These observations use no choice of paths carrying the charge.
-/

open Finset

namespace LGT.Lattice

variable {V E X : Type*} [AddCommGroup X] (Λ : Lattice V E) (φ : V → ℤ) (R : ℕ)

/-- Links of `J` crossing the level between `j` and `j+1`. -/
def sliceLinks (J : Finset E) (j : Fin R) : Finset E :=
  J.filter fun e ↦ φ (Λ.src e) < (j.val : ℤ) + 1 ↔ ¬φ (Λ.dst e) < (j.val : ℤ) + 1

/-- Flux across a level, with positive sign from lower to higher potential. -/
def sliceFlux (l : E → X) (j : Fin R) (e : E) : X :=
  ((if φ (Λ.src e) < (j.val : ℤ) + 1 then (1 : ℤ) else 0) -
    (if φ (Λ.dst e) < (j.val : ℤ) + 1 then (1 : ℤ) else 0)) • l e

variable [DecidableEq E]

/-- The occupied links whose flux is not fixed by a singleton level cut.
This also includes links that cross none of the chosen cuts. -/
def unforcedLinks (J : Finset E) : Finset E :=
  J.filter fun e ↦ ∀ j, Λ.sliceLinks φ R J j ≠ {e}

variable {Λ φ R} {J : Finset E} {e : E} {j : Fin R}

omit [DecidableEq E] in
/-- A height function certifies a lower bound on every path length. -/
theorem Path.sub_le_length (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1) :
    ∀ {x y : V} (p : Λ.Path x y), φ y - φ x ≤ (p.length : ℤ)
  | _, _, .nil _ => by simp
  | _, _, .forward e p => by
    have hp := Path.sub_le_length hφ p
    have := abs_le.mp (hφ e)
    rw [Path.length]
    omega
  | _, _, .backward e p => by
    have hp := Path.sub_le_length hφ p
    have := abs_le.mp (hφ e)
    rw [Path.length]
    omega

/-- A link at constant height crosses none of the chosen cuts. -/
theorem mem_unforcedLinks_of_eq (he : e ∈ J) (h : φ (Λ.src e) = φ (Λ.dst e)) :
    e ∈ Λ.unforcedLinks φ R J := by
  refine mem_filter.mpr ⟨he, fun j hj ↦ ?_⟩
  have hs : e ∈ Λ.sliceLinks φ R J j := by simp [hj]
  have ht := (mem_filter.mp hs).2
  rw [h] at ht
  exact iff_not_self ht

omit [DecidableEq E] in
theorem sliceLinks_disjoint (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1)
    (J : Finset E) : ∀ i : Fin R, ∀ j : Fin R, i ≠ j →
      Disjoint (Λ.sliceLinks φ R J i) (Λ.sliceLinks φ R J j) := by
  intro i j hij
  refine disjoint_left.mpr fun e hi hj ↦ hij ?_
  have h := (Λ.eq_max_of_crossing (hφ e) (mem_filter.mp hi).2).trans
    (Λ.eq_max_of_crossing (hφ e) (mem_filter.mp hj).2).symm
  exact Fin.ext (by omega)

omit [DecidableEq E] in
theorem sliceFlux_eq_or_neg (l : E → X) (he : e ∈ Λ.sliceLinks φ R J j) :
    Λ.sliceFlux φ R l j e = l e ∨ Λ.sliceFlux φ R l j e = -l e := by
  have h := (mem_filter.mp he).2
  by_cases hs : φ (Λ.src e) < (j.val : ℤ) + 1
  · left
    simp [sliceFlux, hs, h.mp hs]
  right
  simp [sliceFlux, hs, not_not.mp (mt h.mpr hs)]

omit [DecidableEq E] in
theorem sum_sliceFlux [Fintype V] [DecidableEq V] [Fintype E] {l : E → X}
    (hs : ∀ e, e ∉ J → l e = 0) (j : Fin R) :
    ∑ e ∈ Λ.sliceLinks φ R J j, Λ.sliceFlux φ R l j e =
      ∑ v, (if φ v < (j.val : ℤ) + 1 then (1 : ℤ) else 0) • Λ.divergence l v := by
  rw [sum_zsmul_divergence]
  refine sum_subset (subset_univ _) fun e _ he ↦ ?_
  unfold sliceFlux
  by_cases heJ : e ∈ J
  · simp only [sliceLinks, mem_filter, heJ, true_and] at he
    split_ifs <;> simp_all only [sub_self, zero_smul] <;> tauto
  rw [hs e heJ, smul_zero]

omit [DecidableEq E] in
theorem sum_sliceFlux_pairCharge [Finite V] [DecidableEq V] [Fintype E]
    {l : E → X} {x y : V} {a : X} (hd : Λ.divergence l = pairCharge x y a)
    (hs : ∀ e, e ∉ J → l e = 0) (hx : φ x = 0) (hy : φ y = R) (j : Fin R) :
    ∑ e ∈ Λ.sliceLinks φ R J j, Λ.sliceFlux φ R l j e = a := by
  let := Fintype.ofFinite V
  rw [sum_sliceFlux hs, hd]
  have h₁ : φ x < (j.val : ℤ) + 1 := by omega
  have h₂ : ¬φ y < (j.val : ℤ) + 1 := by omega
  simp [pairCharge, smul_sub, sum_sub_distrib, Pi.single_apply, smul_ite, h₁, h₂]

/-- A link outside the exceptional set carries the entire charge up to sign. -/
theorem eq_or_neg_of_notMem_unforcedLinks [Finite V] [DecidableEq V] [Fintype E]
    {l : E → X} {x y : V} {a : X} (hd : Λ.divergence l = pairCharge x y a)
    (hs : ∀ e, e ∉ J → l e = 0) (hx : φ x = 0) (hy : φ y = R) (he : e ∈ J)
    (hn : e ∉ Λ.unforcedLinks φ R J) : l e = a ∨ l e = -a := by
  obtain ⟨j, hj⟩ := not_forall_not.mp fun h ↦ hn (mem_filter.mpr ⟨he, h⟩)
  have h := sum_sliceFlux_pairCharge hd hs hx hy j
  rw [hj, sum_singleton] at h
  have hh := sliceFlux_eq_or_neg l (show e ∈ Λ.sliceLinks φ R J j by simp [hj])
  rw [h] at hh
  exact hh.imp Eq.symm (fun he ↦ by rw [he, neg_neg])

theorem card_le_add_card_unforcedLinks (Λ : Lattice V E) (φ : V → ℤ) (R : ℕ) (J : Finset E) :
    J.card ≤ R + (Λ.unforcedLinks φ R J).card := by
  let f (j : Fin R) := if (Λ.sliceLinks φ R J j).card = 1 then Λ.sliceLinks φ R J j else ∅
  have hsub : J ⊆ (univ.biUnion f) ∪ Λ.unforcedLinks φ R J := by
    intro e he
    by_cases h : ∀ j, Λ.sliceLinks φ R J j ≠ {e}
    · exact mem_union_right _ (mem_filter.mpr ⟨he, h⟩)
    obtain ⟨j, hj⟩ := not_forall_not.mp h
    exact mem_union_left _ (mem_biUnion.mpr ⟨j, mem_univ _, by simp [f, hj]⟩)
  have hcard : (univ.biUnion f).card ≤ R := by
    refine (card_biUnion_le_card_mul _ _ 1 (fun j _ ↦ ?_)).trans (by simp)
    unfold f
    split <;> simp [*]
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_right hcard _))

/-- A closed trail in the occupied links avoids all the singleton cuts. -/
theorem Path.links_subset_unforcedLinks [Finite V] [Finite E] {z : V} (p : Λ.Path z z)
    (hp : p.links.card = p.length) (hJ : p.links ⊆ J) (φ : V → ℤ) (R : ℕ) :
    p.links ⊆ Λ.unforcedLinks φ R J := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite E
  intro e he
  refine mem_filter.mpr ⟨hJ he, fun j hj ↦ ?_⟩
  have hs (e : E) (hn : e ∉ J) := Path.flow_eq_zero_of_notMem_links p (fun h ↦ hn (hJ h))
  have h := sum_sliceFlux (Λ := Λ) (φ := φ) hs j
  simp only [hj, sum_singleton, p.divergence_flow_loop, smul_zero, sum_const_zero] at h
  have h' := sliceFlux_eq_or_neg p.flow (show e ∈ Λ.sliceLinks φ R J j by simp [hj])
  have := p.flow_eq_one_or_neg_one hp e he
  omega

end LGT.Lattice
