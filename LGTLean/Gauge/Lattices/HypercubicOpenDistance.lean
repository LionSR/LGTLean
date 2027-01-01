/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.HypercubicOpen
import Mathlib.Tactic.Linarith

/-!
# Cubes in the open hypercubic lattice

The distance `max_i |x_i - y_i|` of two vertices of the open hypercubic lattice
`{0, …, L - 1}^d` changes by at most one along a link, and at most `2 d (2r + 1)^{d-1}` links lead
from the vertices at distance at most `r` from a given vertex to the other vertices. The number does
not depend on `L`.

## Main definitions

* `LGT.supDist` — the distance `max_i |x_i - y_i|`.

## Main results

* `LGT.supDist_step` — the distance changes by at most one along a link.
* `LGT.card_surface_le` — the number of links that leave a cube.
-/

open Finset

namespace LGT

variable {L d : ℕ}

/-- **The distance `max_i |x_i - y_i|`** of two vertices of the hypercubic lattice. -/
def supDist (x y : Fin d → Fin L) : ℕ :=
  univ.sup fun i ↦ ((x i : ℤ) - (y i : ℤ)).natAbs

theorem natAbs_le_supDist (x y : Fin d → Fin L) (i : Fin d) :
    ((x i : ℤ) - (y i : ℤ)).natAbs ≤ supDist x y :=
  le_sup (f := fun i ↦ ((x i : ℤ) - (y i : ℤ)).natAbs) (mem_univ i)

theorem supDist_le_iff {x y : Fin d → Fin L} {r : ℕ} :
    supDist x y ≤ r ↔ ∀ i, ((x i : ℤ) - (y i : ℤ)).natAbs ≤ r := by
  simp [supDist, Finset.sup_le_iff]

theorem supDist_self (x : Fin d → Fin L) : supDist x x = 0 :=
  Nat.le_zero.1 (supDist_le_iff.2 fun i ↦ by simp)

/-- The distance from a vertex changes by at most one along a link. -/
theorem supDist_step (x₀ : Fin d → Fin L) (e : HypercubicOpenLink L d) :
    supDist ((hypercubicOpen L d).src e) x₀ ≤ supDist ((hypercubicOpen L d).dst e) x₀ + 1 ∧
      supDist ((hypercubicOpen L d).dst e) x₀ ≤ supDist ((hypercubicOpen L d).src e) x₀ + 1 := by
  obtain ⟨⟨x, μ⟩, hx⟩ := e
  constructor <;> refine supDist_le_iff.2 fun i ↦ ?_
  · have h := natAbs_le_supDist (hypercubicOpenStep x μ hx) x₀ i
    dsimp only at h ⊢
    by_cases hi : i = μ
    · subst hi
      rw [hypercubicOpenStep_self] at h
      push_cast at h
      omega
    · rw [hypercubicOpenStep_of_ne _ _ hi] at h
      omega
  · have h := natAbs_le_supDist x x₀ i
    dsimp only at h ⊢
    by_cases hi : i = μ
    · subst hi
      rw [hypercubicOpenStep_self]
      push_cast
      omega
    · rw [hypercubicOpenStep_of_ne _ _ hi]
      omega

/-- **The surface of a cube**: at most `2 (n + 1) (2r + 1)^n` links of the open lattice in `n + 1`
dimensions lead from distance `r` to distance `r + 1` from a vertex, or back. -/
theorem card_surface_le {n : ℕ} (x₀ : Fin (n + 1) → Fin L) (r : ℕ) :
    (univ.filter fun e : HypercubicOpenLink L (n + 1) ↦
      (supDist ((hypercubicOpen L (n + 1)).src e) x₀ = r ∧
        supDist ((hypercubicOpen L (n + 1)).dst e) x₀ = r + 1) ∨
      (supDist ((hypercubicOpen L (n + 1)).dst e) x₀ = r ∧
        supDist ((hypercubicOpen L (n + 1)).src e) x₀ = r + 1)).card ≤
      2 * (n + 1) * (2 * r + 1) ^ n := by
  -- the coordinates of a link of the surface
  have key : ∀ e ∈ univ.filter fun e : HypercubicOpenLink L (n + 1) ↦
      (supDist ((hypercubicOpen L (n + 1)).src e) x₀ = r ∧
        supDist ((hypercubicOpen L (n + 1)).dst e) x₀ = r + 1) ∨
      (supDist ((hypercubicOpen L (n + 1)).dst e) x₀ = r ∧
        supDist ((hypercubicOpen L (n + 1)).src e) x₀ = r + 1),
      ((e.1.1 e.1.2 : ℤ) = x₀ e.1.2 + r ∨ (e.1.1 e.1.2 : ℤ) = x₀ e.1.2 - r - 1) ∧
        ∀ i, i ≠ e.1.2 → ((e.1.1 i : ℤ) - (x₀ i : ℤ)).natAbs ≤ r := by
    rintro ⟨⟨x, μ⟩, hx⟩ he
    simp only [mem_filter, mem_univ, true_and] at he
    dsimp only
    have h1 : ∀ i, i ≠ μ → ((x i : ℤ) - (x₀ i : ℤ)).natAbs ≤ r := fun i hi ↦ by
      rcases he with ⟨h, -⟩ | ⟨h, -⟩
      · exact h ▸ natAbs_le_supDist x x₀ i
      · have h2 := natAbs_le_supDist (hypercubicOpenStep x μ hx) x₀ i
        rwa [hypercubicOpenStep_of_ne _ _ hi, h] at h2
    refine ⟨?_, h1⟩
    rcases he with ⟨h, h'⟩ | ⟨h, h'⟩
    · left
      have h2 := natAbs_le_supDist x x₀ μ
      rw [h] at h2
      have h3 : ¬supDist (hypercubicOpenStep x μ hx) x₀ ≤ r := by omega
      rw [supDist_le_iff, not_forall] at h3
      obtain ⟨i, hi⟩ := h3
      have hiμ : i = μ := by
        by_contra hne
        rw [hypercubicOpenStep_of_ne _ _ hne] at hi
        exact hi (h1 i hne)
      subst hiμ
      rw [hypercubicOpenStep_self] at hi
      push_cast at hi
      omega
    · right
      have h2 := natAbs_le_supDist (hypercubicOpenStep x μ hx) x₀ μ
      rw [h, hypercubicOpenStep_self] at h2
      push_cast at h2
      have h3 : ¬supDist x x₀ ≤ r := by omega
      rw [supDist_le_iff, not_forall] at h3
      obtain ⟨i, hi⟩ := h3
      have hiμ : i = μ := by
        by_contra hne
        exact hi (h1 i hne)
      subst hiμ
      omega
  -- the coordinates determine the link
  let F : HypercubicOpenLink L (n + 1) → Bool × Fin (n + 1) × (Fin n → Fin (2 * r + 1)) := fun e ↦
    (decide ((e.1.1 e.1.2 : ℤ) = x₀ e.1.2 + r), e.1.2, fun j ↦
      Fin.ofNat (2 * r + 1) ((e.1.1 (e.1.2.succAbove j) : ℤ) - x₀ (e.1.2.succAbove j) + r).toNat)
  have hF : ∀ e e' : HypercubicOpenLink L (n + 1),
      ((e.1.1 e.1.2 : ℤ) = x₀ e.1.2 + r ∨ (e.1.1 e.1.2 : ℤ) = x₀ e.1.2 - r - 1) →
      (∀ i, i ≠ e.1.2 → ((e.1.1 i : ℤ) - (x₀ i : ℤ)).natAbs ≤ r) →
      ((e'.1.1 e'.1.2 : ℤ) = x₀ e'.1.2 + r ∨ (e'.1.1 e'.1.2 : ℤ) = x₀ e'.1.2 - r - 1) →
      (∀ i, i ≠ e'.1.2 → ((e'.1.1 i : ℤ) - (x₀ i : ℤ)).natAbs ≤ r) → F e = F e' → e = e' := by
    rintro ⟨⟨x, μ⟩, hx⟩ ⟨⟨x', ν⟩, hx'⟩ h1 h2 h1' h2' h
    simp only [F, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨h3, rfl, h4⟩ := h
    dsimp only at h1 h2 h1' h2' h3
    have hxx : x = x' := by
      funext i
      rcases eq_or_ne i μ with rfl | hi
      · refine Fin.ext ?_
        by_cases h5 : (x i : ℤ) = x₀ i + r
        · have := h3.1 h5
          omega
        · have h6 : ¬(x' i : ℤ) = x₀ i + r := fun h ↦ h5 (h3.2 h)
          have h7 := h1.resolve_left h5
          have h8 := h1'.resolve_left h6
          omega
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        have h5 := congrArg Fin.val (congrFun h4 j)
        have h6 := h2 _ hi
        have h7 := h2' _ hi
        simp only [Fin.ofNat_eq_cast, Fin.val_natCast] at h5
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h5
        exact Fin.ext (by omega)
    subst hxx
    rfl
  calc _ ≤ (univ : Finset (Bool × Fin (n + 1) × (Fin n → Fin (2 * r + 1)))).card :=
        card_le_card_of_injOn F (fun _ _ ↦ mem_univ _) fun e he e' he' h ↦
          hF e e' (key e he).1 (key e he).2 (key e' he').1 (key e' he').2 h
    _ = 2 * (n + 1) * (2 * r + 1) ^ n := by
        rw [card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
          Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_assoc]

end LGT
