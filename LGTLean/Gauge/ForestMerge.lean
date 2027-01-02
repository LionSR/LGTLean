/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Wiring.Labels
import LGTLean.Gauge.ForestSchedule

/-!
# Contracting a leaf of a forest with a bounded number of terminals

Let `f : A → V` place finitely many terminals at the vertices of a lattice, and let `D` be a set of
links. `load f x` is the number of terminals at `x`. The condition `Fits D t B f` is

    load f x + (t - 1) · (number of ends at x of links of D) ≤ B    for all x.

Let `e ∉ D` be a link, and let one of its ends carry fewer than `t` terminals. If `D ∪ {e}`
satisfies the condition, then so does `D` after the terminals at this end are moved to the other end
of `e`: the other end receives at most `t - 1` terminals and has one link less. This is the step in
the division of a forest into blocks with at most `B` terminals in
`LGTLean/Gauge/ForestPartition.lean`.

## Main definitions

* `LGT.Lattice.incidences`, `LGT.Lattice.changes`, `LGT.Lattice.Fits`.

## Main results

* `LGT.Lattice.Fits.merge`, `LGT.Lattice.changes_merge`.
-/

open Finset QuantumCircuit.Wiring

noncomputable section

namespace LGT.Lattice

variable {V E A : Type*} [DecidableEq V] [DecidableEq E] [Fintype A]
  {Λ : Lattice V E} {D S : Finset E} {e : E}

/-- The number of ends at `u` of the links of `D`. A loop counts twice. -/
def incidences (Λ : Lattice V E) (D : Finset E) (u : V) :=
  ∑ e ∈ D, ((if Λ.src e = u then 1 else 0) + if Λ.dst e = u then 1 else 0)

/-- The number of the links of `D` whose ends have different values under `g`. -/
def changes (Λ : Lattice V E) (D : Finset E) (g : V → V) :=
  ∑ e ∈ D, if g (Λ.src e) = g (Λ.dst e) then 0 else 1

/-- At each vertex `x`, the number of terminals plus `t - 1` times the number of ends of links of
`D` is at most `B`. -/
def Fits (Λ : Lattice V E) (D : Finset E) (t B : ℕ) (f : A → V) : Prop :=
  ∀ x, load f x + (t - 1) * Λ.incidences D x ≤ B

variable {s : Bool} {t B : ℕ} {f : A → V}

/-- The condition is preserved when a link is removed. -/
theorem Fits.drop (h : Λ.Fits (insert e D) t B f) : Λ.Fits D t B f := by
  intro x
  refine le_trans (Nat.add_le_add_left ?_ _) (h x)
  exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_insert ..))

omit [DecidableEq E] in
theorem tip_mem (Λ : Lattice V E) (he : e ∈ D) (s : Bool) :
    Λ.tip e s ∈ Λ.endpoints D := by
  cases s
  exacts [dst_mem_endpoints he, src_mem_endpoints he]

/-- Let fewer than `t` terminals lie at the end `Λ.tip e s` of a link `e ∉ D`. If `D ∪ {e}`
satisfies the condition, then `D` satisfies it after these terminals are moved to the other end of
`e`. -/
theorem Fits.merge (h : Λ.Fits (insert e D) t B f) (he : e ∉ D)
    (ht : load f (Λ.tip e s) < t) :
    Λ.Fits D t B (Function.update id (Λ.tip e s) (Λ.tip e (!s)) ∘ f) := by
  intro x
  refine (Nat.add_le_add_right (load_redirect ..) _).trans ?_
  by_cases hx : x = Λ.tip e (!s)
  · rw [ite_eq_left hx]
    have h' := h x
    rw [incidences, sum_insert he, mul_add] at h'
    have hc : 1 ≤ ((if Λ.src e = x then 1 else 0) + if Λ.dst e = x then 1 else 0) := by
      cases s <;> simp [hx, tip]
    have hl := Nat.mul_le_mul_left (t - 1) hc
    unfold incidences
    omega
  rw [ite_eq_right hx, add_zero]
  exact h.drop x

/-- Let the end `Λ.tip e s` of `e ∉ D` be no end of a link of `D`. If it is first mapped to the
other end of `e`, then `e` is not counted, and the number of the links of `D ∪ {e}` whose ends have
different values is that for `D`. -/
theorem changes_merge (g : V → V) (he : e ∉ D) (hv : Λ.tip e s ∉ Λ.endpoints D) :
    Λ.changes (insert e D) (g ∘ Function.update id (Λ.tip e s) (Λ.tip e (!s))) =
      Λ.changes D g := by
  have hh (w : V) (hw : w ∈ Λ.endpoints D) :
      Function.update id (Λ.tip e s) (Λ.tip e (!s)) w = w :=
    Function.update_of_ne (show w ≠ Λ.tip e s from fun h ↦ hv (h ▸ hw)) _ _
  have h1 : Function.update id (Λ.tip e s) (Λ.tip e (!s)) (Λ.src e) =
      Function.update id (Λ.tip e s) (Λ.tip e (!s)) (Λ.dst e) := by
    cases s <;> simp [tip, Function.update_apply]
  rw [changes, sum_insert he, Function.comp_apply, Function.comp_apply, h1,
    ite_eq_left rfl, zero_add]
  exact sum_congr rfl fun i hi ↦ by
    simp only [Function.comp_apply, hh _ (src_mem_endpoints hi), hh _ (dst_mem_endpoints hi)]

end LGT.Lattice

end
