/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.DivergenceFree
import LGTLean.Gauge.Lattices.HypercubicTorus

/-!
# Closed fluxes on the hypercubic torus occupy at least four links

On the hypercubic torus `(ℤ_L)^d` with `L ≥ 4`, a nonempty set of links that no cut meets in
exactly one link (`LGT.Lattice.IsBridgeless`) has at least four links: the boundary of a plaquette
is the smallest. The cut across the direction `μ` at a link of the set is met by a second link
of the direction `μ`, so a set containing links of two directions has at least four; if all links
have the same direction, the cut around a vertex shows that the set contains a whole line, which
winds around the torus and has `L ≥ 4` links. For `L ≤ 3` a winding line is shorter than a
plaquette. The square torus is `LGTLean/Gauge/Lattices/SquareTorusBridgeless.lean`.

The file also counts the plaquettes through a link when every square is listed once, with its
directions in increasing order: `2 (d - 1)`, half the number of
`LGT.card_filter_mem_links_hypercubicPlaquette`.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1106–1132: every link carrying flux
raises the strong-coupling energy. The bound by four links is not spelled out there.

## Main definitions

* `LGT.hypercubicSquares` — the plaquettes with directions in increasing order.

## Main results

* `LGT.four_le_card_of_isBridgeless_hypercubic` — a nonempty bridgeless set of links has at least
  four links for `L ≥ 4`.
* `LGT.card_filter_mem_links_hypercubicSquares_le` — a link lies in at most `2 (d - 1)` plaquettes.
-/

open Finset

namespace LGT

variable {L d : ℕ} {c : (Fin d → ZMod L) × Fin d → Prop}

/-- A bridgeless set through a link of the direction `μ` contains a second link of that direction:
cut the torus across `μ` at the end of the link. -/
theorem exists_ne_same_direction (hL : 2 ≤ L) (hc : (hypercubicTorus L d).IsBridgeless c)
    {v : Fin d → ZMod L} {μ : Fin d} (hv : c (v, μ)) : ∃ e, e ≠ (v, μ) ∧ c e ∧ e.2 = μ := by
  have : Fact (1 < L) := ⟨hL⟩
  obtain ⟨⟨w, ν⟩, hne, he, hA⟩ := hc (fun w ↦ w μ = v μ + 1) _ hv (by simp)
  refine ⟨(w, ν), hne, he, ?_⟩
  by_contra hν
  exact hA (by simp [Ne.symm hν])

/-- A bridgeless set of links of one direction runs along a whole line. -/
theorem direction_succ (hL : 2 ≤ L) (hc : (hypercubicTorus L d).IsBridgeless c) {μ : Fin d}
    (hμ : ∀ e, c e → e.2 = μ) {v : Fin d → ZMod L} (hv : c (v, μ)) :
    c (v + Pi.single μ 1, μ) := by
  have : Fact (1 < L) := ⟨hL⟩
  have h0 := single_one_ne_zero (L := L) μ
  obtain ⟨⟨w, ν⟩, hne, he, hA⟩ := hc (fun w ↦ w = v + Pi.single μ 1) _ hv (by simp [h0])
  obtain rfl : ν = μ := hμ _ he
  by_cases hw : w = v + Pi.single ν 1
  · rwa [hw] at he
  · refine absurd ?_ hne
    have h : w + Pi.single ν 1 = v + Pi.single ν 1 := by
      by_contra h
      exact hA ⟨fun h' ↦ absurd h' hw, fun h' ↦ absurd h' h⟩
    rw [add_right_cancel h]

/-- **A nonempty bridgeless set of links of the hypercubic torus has at least four links** for
`L ≥ 4`. -/
theorem four_le_card_of_isBridgeless_hypercubic [NeZero L] (hL : 4 ≤ L) [DecidablePred c]
    (hc : (hypercubicTorus L d).IsBridgeless c) (hne : ∃ e, c e) : 4 ≤ #{e | c e} := by
  obtain ⟨⟨v, μ⟩, hv⟩ := hne
  by_cases hμ : ∀ e, c e → e.2 = μ
  · have hall : ∀ k : ℕ, c (v + Pi.single μ (k : ZMod L), μ) := fun k ↦ by
      induction k with
      | zero => simpa using hv
      | succ k ih =>
        have := direction_succ (by omega) hc hμ ih
        rwa [add_assoc, ← Pi.single_add, ← Nat.cast_succ] at this
    have hinj : Set.InjOn
        (fun k : Fin 4 ↦ (v + Pi.single μ ((k : ℕ) : ZMod L), μ))
        (Finset.univ : Finset (Fin 4)) := by
      intro k _ k' _ h
      have h1 := congrFun (congrArg Prod.fst h) μ
      simp only [Pi.add_apply, Pi.single_eq_same, add_right_inj, ZMod.natCast_eq_natCast_iff',
        Nat.mod_eq_of_lt (k.isLt.trans_le hL), Nat.mod_eq_of_lt (k'.isLt.trans_le hL)] at h1
      exact Fin.ext h1
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ) (t := {e | c e}) _
      (fun k _ ↦ by simp [hall]) hinj
  · push Not at hμ
    obtain ⟨⟨w, ν⟩, hw, hν⟩ := hμ
    obtain ⟨e₁, he₁, hc₁, h₁⟩ := exists_ne_same_direction (by omega) hc hv
    obtain ⟨e₂, he₂, hc₂, h₂⟩ := exists_ne_same_direction (by omega) hc hw
    have hsplit := Finset.card_filter_add_card_filter_not (s := ({e | c e} : Finset _))
      fun e ↦ e.2 = μ
    have h3 : 1 < #{e ∈ ({e | c e} : Finset _) | e.2 = μ} :=
      Finset.one_lt_card_iff.mpr ⟨_, _, by simp [hv], by simp [hc₁, h₁], he₁.symm⟩
    have h4 : 1 < #{e ∈ ({e | c e} : Finset _) | ¬ e.2 = μ} :=
      Finset.one_lt_card_iff.mpr ⟨(w, ν), e₂, by simpa [hw] using hν,
        by simpa [hc₂, h₂] using hν, he₂.symm⟩
    omega

/-- **The plaquettes of the hypercubic torus**, every square once: the closed paths
`LGT.hypercubicPlaquette` at every vertex in the plane of two directions `μ < ν`. -/
def hypercubicSquares (L d : ℕ) : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} →
    Σ x : Fin d → ZMod L, (hypercubicTorus L d).Path x x :=
  fun p ↦ ⟨p.1, hypercubicPlaquette p.1 p.2.val.1 p.2.val.2⟩

/-- A plaquette has four links. -/
theorem card_links_hypercubicSquares [Fact (1 < L)]
    (p : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}) :
    (hypercubicSquares L d p).2.links.card = 4 :=
  card_links_hypercubicPlaquette _ p.2.property.ne

/-- **Every link lies in at most `2 (d - 1)` plaquettes**, every square being counted once. -/
theorem card_filter_mem_links_hypercubicSquares_le [NeZero L] [Fact (1 < L)]
    (e : (Fin d → ZMod L) × Fin d) :
    #{p | e ∈ (hypercubicSquares L d p).2.links} ≤ 2 * (d - 1) := by
  set A := #{p | e ∈ (hypercubicSquares L d p).2.links} with hA
  -- Both orders of the directions give the same links, so the squares are counted twice below.
  let f : ((Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2}) × Bool →
      (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 ≠ μν.2} := fun a ↦
    (a.1.1, cond a.2 ⟨a.1.2.val, a.1.2.property.ne⟩
      ⟨(a.1.2.val.2, a.1.2.val.1), a.1.2.property.ne'⟩)
  have h : A * 2 ≤ 4 * (d - 1) := by
    rw [← card_filter_mem_links_hypercubicPlaquette e, hA, ← Fintype.card_bool,
      ← Finset.card_univ (α := Bool), ← Finset.card_product]
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · rintro ⟨⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩, b⟩ h
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, mem_filter, mem_univ,
        true_and, and_true, hypercubicSquares, links_hypercubicPlaquette, mem_insert,
        mem_singleton] at h
      cases b
      · simp only [f, Bool.cond_false, Finset.coe_filter, mem_univ, true_and,
          links_hypercubicPlaquette, mem_insert, mem_singleton, Set.mem_ofPred_eq]
        tauto
      · simpa only [f, Bool.cond_true, Finset.coe_filter, mem_univ, true_and,
          links_hypercubicPlaquette, mem_insert, mem_singleton, Set.mem_ofPred_eq] using h
    · rintro ⟨⟨x, ⟨⟨μ, ν⟩, hμν⟩⟩, b⟩ - ⟨⟨x', ⟨⟨μ', ν'⟩, hμν'⟩⟩, b'⟩ - h
      have h1 : μ < ν := hμν
      have h2 : μ' < ν' := hμν'
      cases b <;> cases b' <;>
        simp only [f, Bool.cond_true, Bool.cond_false, Prod.mk.injEq, Subtype.mk.injEq] at h <;>
        obtain ⟨rfl, rfl, rfl⟩ := h
      · rfl
      · exact absurd h1 h2.asymm
      · exact absurd h1 h2.asymm
      · rfl
  omega

end LGT
