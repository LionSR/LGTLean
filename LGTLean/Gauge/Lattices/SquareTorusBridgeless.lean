/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DivergenceFree
import LGTLean.Gauge.Lattices.SquareTorus
import Mathlib.Data.ZMod.Basic

/-!
# Bridgeless sets of links on the square torus

On the `L × L` square torus with `L ≥ 4`, a nonempty set of links in which no cut is crossed by
exactly one link has at least four links: the boundary of a plaquette is the smallest. If the
set contains both horizontal and vertical links, a cut along a column is crossed by two of its
horizontal links and a cut along a row by two of its vertical links. If it contains horizontal
links only, the cut around a single vertex shows that it runs along a whole row, which winds
around the torus and has `L ≥ 4` links; likewise for vertical links. For `L ≤ 3` a winding line
is shorter than a plaquette.

The sets of links carrying flux of a closed `ℤ₂` flux and of a divergence-free integer flux are
bridgeless, so this bounds from below the strong-coupling energy of every excitation above the
vacuum of the `ℤ₂` and of the `U(1)` theory.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, file `progrep.tex`, lines 1106–1132: every
link carrying flux raises the strong-coupling energy by the Casimir. The lower bound by four
links is not spelled out there.

## Main results

* `LGT.card_links_squarePlaquette` — the four links of a plaquette are distinct for `L ≥ 2`.
* `LGT.injective_links_squarePlaquette` — different plaquettes have different links for `L ≥ 2`.
* `LGT.card_filter_mem_links_squarePlaquette_le` — every link lies on at most two plaquettes.
* `LGT.four_le_card_of_isBridgeless` — a nonempty bridgeless set of links of the torus has at
  least four links for `L ≥ 4`.
* `LGT.four_le_sum_sq_of_isDivergenceFree` — a nonzero divergence-free integer flux on the torus
  has `Σ_e l_e² ≥ 4` for `L ≥ 4`.
-/

open Finset

namespace LGT

variable {L : ℕ}

/-- For `L ≥ 2` the four links of a plaquette are distinct. -/
theorem card_links_squarePlaquette (hL : 2 ≤ L) (v : ZMod L × ZMod L) :
    (squarePlaquette v).links.card = (squarePlaquette v).length := by
  have : Fact (1 < L) := ⟨hL⟩
  simp [squarePlaquette, Lattice.Path.links, Lattice.Path.length, Finset.card_insert_of_notMem,
    Prod.ext_iff]

theorem length_squarePlaquette (v : ZMod L × ZMod L) : (squarePlaquette v).length = 4 :=
  rfl

/-- Different plaquettes have different sets of links, for every side `L ≥ 2`. -/
theorem injective_links_squarePlaquette (hL : 2 ≤ L) :
    Function.Injective fun v : ZMod L × ZMod L ↦ (squarePlaquette v).links := by
  have : Fact (1 < L) := ⟨hL⟩
  intro v w h
  have h1 : (v, false) ∈ (squarePlaquette w).links := (Finset.ext_iff.mp h _).mp (by
    simp [squarePlaquette, Lattice.Path.links])
  have h2 : (v, true) ∈ (squarePlaquette w).links := (Finset.ext_iff.mp h _).mp (by
    simp [squarePlaquette, Lattice.Path.links])
  obtain ⟨v₁, v₂⟩ := v
  obtain ⟨w₁, w₂⟩ := w
  simp only [squarePlaquette, Lattice.Path.links, mem_insert, Prod.mk.injEq] at h1 h2
  simp only [and_true, and_false, or_false, false_or, Bool.false_eq_true, Bool.true_eq_false,
    notMem_empty] at h1 h2
  rcases h1 with h1 | h1
  · exact Prod.ext h1.1 h1.2
  · rcases h2 with h2 | h2
    · exact absurd (h1.1.symm.trans h2.1) (by simp)
    · exact Prod.ext h2.1 h2.2

/-- Every link of the torus lies on at most two plaquettes. -/
theorem card_filter_mem_links_squarePlaquette_le [NeZero L] (e : (ZMod L × ZMod L) × Bool) :
    #{v : ZMod L × ZMod L | e ∈ (squarePlaquette v).links} ≤ 2 := by
  obtain ⟨⟨x, y⟩, b⟩ := e
  refine (card_le_card (t := {(x, y), if b then (x - 1, y) else (x, y - 1)})
    fun v hv ↦ ?_).trans card_le_two
  have h := (mem_filter.mp hv).2
  simp only [squarePlaquette, Lattice.Path.links, mem_insert, Prod.mk.injEq] at h
  obtain ⟨v₁, v₂⟩ := v
  cases b <;> simp_all [eq_sub_iff_add_eq]
  all_goals tauto

variable {c : (ZMod L × ZMod L) × Bool → Prop}

/-- **A bridgeless set through a horizontal link contains a second horizontal link**: cut the
torus along the column to the right of the link. -/
theorem exists_ne_horizontal (hL : 2 ≤ L) (hc : (squareTorus L).IsBridgeless c)
    {v : ZMod L × ZMod L} (hv : c (v, false)) : ∃ e, e ≠ (v, false) ∧ c e ∧ e.2 = false := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨⟨w, b⟩, hne, he, hA⟩ := hc (fun w ↦ w.1 = v.1 + 1) _ hv (by simp)
  refine ⟨(w, b), hne, he, ?_⟩
  cases b
  · rfl
  · exact absurd Iff.rfl hA

/-- **A bridgeless set through a vertical link contains a second vertical link**: cut the torus
along the row above the link. -/
theorem exists_ne_vertical (hL : 2 ≤ L) (hc : (squareTorus L).IsBridgeless c)
    {v : ZMod L × ZMod L} (hv : c (v, true)) : ∃ e, e ≠ (v, true) ∧ c e ∧ e.2 = true := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨⟨w, b⟩, hne, he, hA⟩ := hc (fun w ↦ w.2 = v.2 + 1) _ hv (by simp)
  refine ⟨(w, b), hne, he, ?_⟩
  cases b
  · exact absurd Iff.rfl hA
  · rfl

/-- A bridgeless set of horizontal links runs along a whole row. -/
theorem horizontal_succ (hL : 2 ≤ L) (hc : (squareTorus L).IsBridgeless c)
    (hW : ∀ e, c e → e.2 = false) {v : ZMod L × ZMod L} (hv : c (v, false)) :
    c ((v.1 + 1, v.2), false) := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨⟨w, b⟩, hne, he, hA⟩ := hc (fun w ↦ w = (v.1 + 1, v.2)) _ hv (by simp [Prod.ext_iff])
  obtain rfl : b = false := hW _ he
  by_cases hw : w = (v.1 + 1, v.2)
  · rwa [hw] at he
  · refine absurd ?_ hne
    have h : (w.1 + 1, w.2) = (v.1 + 1, v.2) := by
      by_contra h
      exact hA ⟨fun h' ↦ absurd h' hw, fun h' ↦ absurd h' h⟩
    simp only [Prod.mk.injEq, add_left_inj] at h
    rw [Prod.ext h.1 h.2]

/-- A bridgeless set of vertical links runs along a whole column. -/
theorem vertical_succ (hL : 2 ≤ L) (hc : (squareTorus L).IsBridgeless c)
    (hH : ∀ e, c e → e.2 = true) {v : ZMod L × ZMod L} (hv : c (v, true)) :
    c ((v.1, v.2 + 1), true) := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨⟨w, b⟩, hne, he, hA⟩ := hc (fun w ↦ w = (v.1, v.2 + 1)) _ hv (by simp [Prod.ext_iff])
  obtain rfl : b = true := hH _ he
  by_cases hw : w = (v.1, v.2 + 1)
  · rwa [hw] at he
  · refine absurd ?_ hne
    have h : (w.1, w.2 + 1) = (v.1, v.2 + 1) := by
      by_contra h
      exact hA ⟨fun h' ↦ absurd h' hw, fun h' ↦ absurd h' h⟩
    simp only [Prod.mk.injEq, add_left_inj] at h
    rw [Prod.ext h.1 h.2]

theorem natCast_injOn_four (hL : 4 ≤ L) (x : ZMod L) :
    Set.InjOn (fun k : Fin 4 ↦ x + ((k : ℕ) : ZMod L)) Set.univ := by
  intro k _ k' _ h
  simp only [add_right_inj, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (k.isLt.trans_le hL),
    Nat.mod_eq_of_lt (k'.isLt.trans_le hL)] at h
  exact Fin.ext h

/-- **A nonempty bridgeless set of links of the torus has at least four links** for `L ≥ 4`: if
it runs in both directions it crosses a column cut twice and a row cut twice, and if it runs in
one direction only it winds around the torus. -/
theorem four_le_card_of_isBridgeless [NeZero L] (hL : 4 ≤ L) [DecidablePred c]
    (hc : (squareTorus L).IsBridgeless c) (hne : ∃ e, c e) : 4 ≤ #{e | c e} := by
  by_cases hW : ∀ e, c e → e.2 = false
  · obtain ⟨⟨v, b⟩, hv⟩ := hne
    obtain rfl : b = false := hW _ hv
    have hall : ∀ k : ℕ, c ((v.1 + k, v.2), false) := fun k ↦ by
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        simpa [add_assoc] using horizontal_succ (by omega) hc hW ih
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ)
      (fun k : Fin 4 ↦ ((v.1 + ((k : ℕ) : ZMod L), v.2), false)) (fun k _ ↦ by simp [hall])
      fun k _ k' _ h ↦ natCast_injOn_four hL v.1 trivial trivial (by simpa using h)
  by_cases hH : ∀ e, c e → e.2 = true
  · obtain ⟨⟨v, b⟩, hv⟩ := hne
    obtain rfl : b = true := hH _ hv
    have hall : ∀ k : ℕ, c ((v.1, v.2 + k), true) := fun k ↦ by
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        simpa [add_assoc] using vertical_succ (by omega) hc hH ih
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ)
      (fun k : Fin 4 ↦ ((v.1, v.2 + ((k : ℕ) : ZMod L)), true)) (fun k _ ↦ by simp [hall])
      fun k _ k' _ h ↦ natCast_injOn_four hL v.2 trivial trivial (by simpa using h)
  push Not at hW hH
  obtain ⟨⟨v, b⟩, hv, hb⟩ := hW
  obtain ⟨⟨w, b'⟩, hw, hb'⟩ := hH
  simp only [ne_eq, Bool.not_eq_false] at hb
  simp only [ne_eq, Bool.not_eq_true] at hb'
  subst hb hb'
  obtain ⟨e₁, he₁, hc₁, h₁⟩ := exists_ne_vertical (by omega) hc hv
  obtain ⟨e₂, he₂, hc₂, h₂⟩ := exists_ne_horizontal (by omega) hc hw
  have hsplit := Finset.card_filter_add_card_filter_not (s := ({e | c e} : Finset _))
    fun e ↦ e.2 = true
  have hv2 : 1 < #{e ∈ ({e | c e} : Finset _) | e.2 = true} :=
    Finset.one_lt_card_iff.mpr ⟨_, _, by simp [hv], by simp [hc₁, h₁], he₁.symm⟩
  have hh2 : 1 < #{e ∈ ({e | c e} : Finset _) | ¬ e.2 = true} :=
    Finset.one_lt_card_iff.mpr ⟨_, _, by simp [hw], by simp [hc₂, h₂], he₂.symm⟩
  omega

/-- **A nonzero divergence-free integer flux on the torus has `Σ_e l_e² ≥ 4`** for `L ≥ 4`:
`Σ_e l_e² ≥ Σ_e |l_e|` is at least the number of links carrying flux, which form a nonempty
bridgeless set. -/
theorem four_le_sum_sq_of_isDivergenceFree [NeZero L] (hL : 4 ≤ L)
    {l : (ZMod L × ZMod L) × Bool → ℤ} (hl : (squareTorus L).IsDivergenceFree l) (hne : l ≠ 0) :
    4 ≤ ∑ e, l e ^ 2 := by
  obtain ⟨e, he⟩ := Function.ne_iff.mp hne
  have h1 := four_le_card_of_isBridgeless hL hl.isBridgeless ⟨e, he⟩
  have h2 := Lattice.card_support_le_sum_sq l
  omega

end LGT
