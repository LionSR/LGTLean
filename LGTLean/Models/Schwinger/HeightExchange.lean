/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Exchange of two height functions on a cluster

Let `P` and `Q` be integer functions on a graph and `s` an integer. Let `C` be the cluster of the
points with `P - Q - s > 0` that are connected, through such points, to a given set `B`. Replace
`(P, Q)` by `(P - s, Q + s)` on `C` and by `(Q, P)` outside `C`. If `P - Q` changes by at most one
along every edge and `P - Q - s ≥ 0` on `B`, then

* the increments of the two functions along every edge are unchanged or interchanged;
* the map is injective.

This is applied to walks in time of a pair of height configurations of the lattice Schwinger
model, of which one hops at a time. The paper version of the argument is in
`docs/conjectures/charge_sector_ordering.md`, section 2.

## Main results

* `LGT.HeightExchange.increments` — the increments along an edge.
* `LGT.HeightExchange.injective` — injectivity.
* `LGT.HeightExchange.pairStep_exchange` — the exchange maps walks of pairs to walks of pairs.
-/

noncomputable section

namespace LGT

namespace HeightExchange

section Graph

variable {S : Type*} (R : S → S → Prop) (B : Set S)

/-- The points connected to `B` through points at which `D > 0`. -/
def cluster (D : S → ℤ) : Set S :=
  {y | ∃ x ∈ B, 0 < D x ∧ Relation.ReflTransGen (fun a b ↦ R a b ∧ 0 < D b) x y}

/-- The excess `P - Q - s`. -/
def excess (s : ℤ) (z : S → ℤ × ℤ) (x : S) : ℤ := (z x).1 - (z x).2 - s

open Classical in
/-- The exchange: `(P - s, Q + s)` on the cluster and `(Q, P)` outside. -/
def exchange (s : ℤ) (z : S → ℤ × ℤ) (x : S) : ℤ × ℤ :=
  if x ∈ cluster R B (excess s z) then ((z x).1 - s, (z x).2 + s) else ((z x).2, (z x).1)

variable {R B} {s : ℤ} {z : S → ℤ × ℤ}

theorem pos_of_mem_cluster {D : S → ℤ} {y : S} (h : y ∈ cluster R B D) : 0 < D y := by
  obtain ⟨x, -, hx, hxy⟩ := h
  induction hxy with
  | refl => exact hx
  | tail _ h _ => exact h.2

theorem mem_cluster_of_step {D : S → ℤ} {x y : S} (h : x ∈ cluster R B D) (hxy : R x y)
    (hy : 0 < D y) : y ∈ cluster R B D := by
  obtain ⟨b, hb, hb', hbx⟩ := h
  exact ⟨b, hb, hb', hbx.tail ⟨hxy, hy⟩⟩

theorem mem_cluster_of_mem {D : S → ℤ} {x : S} (h : x ∈ B) (hx : 0 < D x) :
    x ∈ cluster R B D := ⟨x, h, hx, .refl⟩

theorem exchange_of_mem {x : S} (h : x ∈ cluster R B (excess s z)) :
    exchange R B s z x = ((z x).1 - s, (z x).2 + s) := by
  rw [exchange, ite_eq_left h]

theorem exchange_of_notMem {x : S} (h : x ∉ cluster R B (excess s z)) :
    exchange R B s z x = ((z x).2, (z x).1) := by
  rw [exchange, ite_eq_right h]

/-- Along an edge that leaves the cluster the excess goes from `1` to `0`. -/
theorem excess_boundary (hD : ∀ x y, R x y → |excess s z x - excess s z y| ≤ 1) {x y : S}
    (hxy : R x y) (hx : x ∈ cluster R B (excess s z)) (hy : y ∉ cluster R B (excess s z)) :
    excess s z x = 1 ∧ excess s z y = 0 := by
  have h1 := pos_of_mem_cluster hx
  have h2 : ¬ 0 < excess s z y := fun h ↦ hy (mem_cluster_of_step hx hxy h)
  have h3 := abs_le.mp (hD x y hxy)
  omega

/-- **The increments of the two functions along an edge are unchanged or interchanged.** -/
theorem increments (hR : ∀ x y, R x y → R y x)
    (hD : ∀ x y, R x y → |excess s z x - excess s z y| ≤ 1) {x y : S} (hxy : R x y) :
    ((exchange R B s z y).1 - (exchange R B s z x).1 = (z y).1 - (z x).1 ∧
      (exchange R B s z y).2 - (exchange R B s z x).2 = (z y).2 - (z x).2) ∨
    ((exchange R B s z y).1 - (exchange R B s z x).1 = (z y).2 - (z x).2 ∧
      (exchange R B s z y).2 - (exchange R B s z x).2 = (z y).1 - (z x).1) := by
  by_cases hx : x ∈ cluster R B (excess s z) <;> by_cases hy : y ∈ cluster R B (excess s z)
  · left
    rw [exchange_of_mem hx, exchange_of_mem hy]
    constructor <;> ring
  · left
    have h := excess_boundary hD hxy hx hy
    rw [exchange_of_mem hx, exchange_of_notMem hy]
    simp only [excess] at h ⊢
    omega
  · left
    have h := excess_boundary hD (hR _ _ hxy) hy hx
    rw [exchange_of_mem hy, exchange_of_notMem hx]
    simp only [excess] at h ⊢
    omega
  · right
    rw [exchange_of_notMem hx, exchange_of_notMem hy]
    exact ⟨rfl, rfl⟩

/-- The cluster is recovered from the result of the exchange. -/
theorem cluster_exchange (hD : ∀ x y, R x y → |excess s z x - excess s z y| ≤ 1)
    (hB : ∀ x ∈ B, 0 ≤ excess s z x) :
    cluster R B (excess (-s) (exchange R B s z)) = cluster R B (excess s z) := by
  have h1 : ∀ x ∈ cluster R B (excess s z),
      excess (-s) (exchange R B s z) x = excess s z x := by
    intro x hx
    rw [excess, exchange_of_mem hx, excess]
    ring
  have h2 : ∀ x ∉ cluster R B (excess s z),
      excess (-s) (exchange R B s z) x = -excess s z x := by
    intro x hx
    rw [excess, exchange_of_notMem hx, excess]
    ring
  ext y
  constructor
  · rintro ⟨x, hx, hx', hxy⟩
    induction hxy with
    | refl =>
      by_contra hc
      rw [h2 x hc] at hx'
      linarith [hB x hx]
    | tail _ h ih =>
      by_contra hc
      have h3 := h.2
      rw [h2 _ hc, (excess_boundary hD h.1 ih hc).2] at h3
      exact absurd h3 (by norm_num)
  · rintro ⟨x, hx, hx', hxy⟩
    induction hxy with
    | refl =>
      exact mem_cluster_of_mem hx (by rwa [h1 x (mem_cluster_of_mem hx hx')])
    | @tail a b hab h ih =>
      have ha : a ∈ cluster R B (excess s z) := ⟨x, hx, hx', hab⟩
      exact mem_cluster_of_step ih h.1 (by rw [h1 b (mem_cluster_of_step ha h.1 h.2)]; exact h.2)

/-- **The exchange is injective** on the pairs with `P - Q - s ≥ 0` on `B`. -/
theorem injective {z' : S → ℤ × ℤ}
    (hD : ∀ x y, R x y → |excess s z x - excess s z y| ≤ 1)
    (hD' : ∀ x y, R x y → |excess s z' x - excess s z' y| ≤ 1)
    (hB : ∀ x ∈ B, 0 ≤ excess s z x) (hB' : ∀ x ∈ B, 0 ≤ excess s z' x)
    (h : exchange R B s z = exchange R B s z') : z = z' := by
  have hc : cluster R B (excess s z) = cluster R B (excess s z') := by
    rw [← cluster_exchange hD hB, ← cluster_exchange hD' hB', h]
  funext x
  have hx := congrFun h x
  by_cases hm : x ∈ cluster R B (excess s z)
  · rw [exchange_of_mem hm, exchange_of_mem (hc ▸ hm), Prod.mk.injEq] at hx
    exact Prod.ext (by omega) (by omega)
  · rw [exchange_of_notMem hm, exchange_of_notMem (hc ▸ hm), Prod.mk.injEq] at hx
    exact Prod.ext hx.2 hx.1

end Graph

/-! ### Walks of pairs of configurations -/

/-- Neighbouring points of `Fin n` in either order. -/
def Near {n : ℕ} (i j : Fin n) : Prop := (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i

/-- The edges in space and in time. -/
def Edge {k n : ℕ} (x y : Fin (k + 1) × Fin n) : Prop :=
  (x.1 = y.1 ∧ Near x.2 y.2) ∨ (Near x.1 y.1 ∧ x.2 = y.2)

theorem Edge.symm {k n : ℕ} {x y : Fin (k + 1) × Fin n} (h : Edge x y) : Edge y x := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact .inl ⟨h1.symm, h2.symm⟩
  · exact .inr ⟨h1.symm, h2.symm⟩

/-- One hop of one of the two configurations: one height of one of them changes by one. -/
def PairHop {n : ℕ} (a b : Fin n → ℤ × ℤ) : Prop :=
  ∃ j, (∀ i, i ≠ j → b i = a i) ∧
    ((|(b j).1 - (a j).1| = 1 ∧ (b j).2 = (a j).2) ∨
      ((b j).1 = (a j).1 ∧ |(b j).2 - (a j).2| = 1))

/-- The steps of the two configurations in space lie in the same set of two consecutive
integers `τ j, τ j + 1`. -/
def Allowed {n : ℕ} (τ : Fin n → ℤ) (a : Fin n → ℤ × ℤ) : Prop :=
  ∀ i j : Fin n, (i : ℕ) + 1 = j →
    ((a j).1 - (a i).1 = τ j ∨ (a j).1 - (a i).1 = τ j + 1) ∧
      ((a j).2 - (a i).2 = τ j ∨ (a j).2 - (a i).2 = τ j + 1)

/-- A walk of pairs: in every step the pair stays or one configuration hops. -/
structure IsWalk {k n : ℕ} (τ : Fin n → ℤ) (z : Fin (k + 1) × Fin n → ℤ × ℤ) : Prop where
  allowed : ∀ t, Allowed τ fun j ↦ z (t, j)
  step : ∀ t t' : Fin (k + 1), (t : ℕ) + 1 = t' →
    ((fun j ↦ z (t', j)) = fun j ↦ z (t, j)) ∨ PairHop (fun j ↦ z (t, j)) fun j ↦ z (t', j)

variable {k n : ℕ} {τ : Fin n → ℤ} {z : Fin (k + 1) × Fin n → ℤ × ℤ} {s : ℤ}

/-- Along a walk the difference of the two heights changes by at most one on every edge. -/
theorem IsWalk.abs_excess_sub_le (h : IsWalk τ z) (x y : Fin (k + 1) × Fin n) (hxy : Edge x y) :
    |excess s z x - excess s z y| ≤ 1 := by
  have key : ∀ x y : Fin (k + 1) × Fin n,
      (x.1 = y.1 ∧ (x.2 : ℕ) + 1 = y.2) ∨ ((x.1 : ℕ) + 1 = y.1 ∧ x.2 = y.2) →
        |excess s z x - excess s z y| ≤ 1 := by
    rintro ⟨t, i⟩ ⟨t', j⟩ (⟨rfl, h1⟩ | ⟨h1, rfl⟩)
    · have h2 := h.allowed t i j h1
      simp only [excess] at h2 ⊢
      rw [abs_le]
      omega
    · simp only [excess]
      rcases h.step t t' h1 with h2 | ⟨l, h2, h3⟩
      · rw [show z (t', i) = z (t, i) from congrFun h2 i]
        simp
      · by_cases hil : i = l
        · subst hil
          simp only at h3
          rcases h3 with ⟨h3, h4⟩ | ⟨h3, h4⟩
          · rcases (abs_eq zero_le_one).mp h3 with h5 | h5 <;> rw [abs_le] <;> omega
          · rcases (abs_eq zero_le_one).mp h4 with h5 | h5 <;> rw [abs_le] <;> omega
        · rw [show z (t', i) = z (t, i) from h2 i hil]
          simp
  rcases hxy with ⟨h1, h2 | h2⟩ | ⟨h1 | h1, h2⟩
  · exact key x y (.inl ⟨h1, h2⟩)
  · rw [abs_sub_comm]
    exact key y x (.inl ⟨h1.symm, h2⟩)
  · exact key x y (.inr ⟨h1, h2⟩)
  · rw [abs_sub_comm]
    exact key y x (.inr ⟨h1, h2.symm⟩)

/-- The exchange of a walk of pairs. -/
abbrev exch (B : Set (Fin (k + 1) × Fin n)) (s : ℤ) (z : Fin (k + 1) × Fin n → ℤ × ℤ) :
    Fin (k + 1) × Fin n → ℤ × ℤ := exchange Edge B s z

variable {B : Set (Fin (k + 1) × Fin n)}

theorem IsWalk.increments (h : IsWalk τ z) {x y : Fin (k + 1) × Fin n} (hxy : Edge x y) :
    ((exch B s z y).1 - (exch B s z x).1 = (z y).1 - (z x).1 ∧
      (exch B s z y).2 - (exch B s z x).2 = (z y).2 - (z x).2) ∨
    ((exch B s z y).1 - (exch B s z x).1 = (z y).2 - (z x).2 ∧
      (exch B s z y).2 - (exch B s z x).2 = (z y).1 - (z x).1) :=
  HeightExchange.increments (fun _ _ ↦ Edge.symm) h.abs_excess_sub_le hxy

/-- **The exchange keeps which steps of a walk are hops.** -/
theorem IsWalk.step_exch (h : IsWalk τ z) {t t' : Fin (k + 1)} (ht : (t : ℕ) + 1 = t') :
    (((fun j ↦ z (t', j)) = fun j ↦ z (t, j)) →
      (fun j ↦ exch B s z (t', j)) = fun j ↦ exch B s z (t, j)) ∧
    (PairHop (fun j ↦ z (t, j)) (fun j ↦ z (t', j)) →
      PairHop (fun j ↦ exch B s z (t, j)) fun j ↦ exch B s z (t', j)) := by
  have hinc := fun j ↦ h.increments (B := B) (s := s)
    (x := (t, j)) (y := (t', j)) (.inr ⟨.inl ht, rfl⟩)
  have same : ∀ j, z (t', j) = z (t, j) → exch B s z (t', j) = exch B s z (t, j) := by
    intro j hj
    have h1 := hinc j
    rw [hj] at h1
    exact Prod.ext (by omega) (by omega)
  refine ⟨fun h1 ↦ funext fun j ↦ same j (congrFun h1 j), ?_⟩
  rintro ⟨j, h1, h2⟩
  refine ⟨j, fun i hi ↦ same i (h1 i hi), ?_⟩
  simp only at h2 ⊢
  rcases hinc j with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h2 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · exact .inl ⟨by rw [h3, h5], by omega⟩
  · exact .inr ⟨by omega, by rw [h4, h6]⟩
  · exact .inr ⟨by omega, by rw [h4, h5]⟩
  · exact .inl ⟨by rw [h3, h6], by omega⟩

/-- **The exchange maps walks of pairs to walks of pairs.** -/
theorem IsWalk.exch (h : IsWalk τ z) : IsWalk τ (exch B s z) where
  allowed t i j hij := by
    have h1 := h.allowed t i j hij
    have h2 := h.increments (B := B) (s := s) (x := (t, i)) (y := (t, j)) (.inl ⟨rfl, .inl hij⟩)
    simp only at h1 h2 ⊢
    omega
  step t t' ht := by
    have h1 := h.step_exch (B := B) (s := s) ht
    exact (h.step t t' ht).imp h1.1 h1.2

/-- **The exchange of walks is injective** when `P - Q - s ≥ 0` on `B`. -/
theorem IsWalk.exch_injective {z' : Fin (k + 1) × Fin n → ℤ × ℤ} (h : IsWalk τ z)
    (h' : IsWalk τ z') (hB : ∀ x ∈ B, 0 ≤ excess s z x) (hB' : ∀ x ∈ B, 0 ≤ excess s z' x)
    (heq : HeightExchange.exch B s z = HeightExchange.exch B s z') : z = z' :=
  HeightExchange.injective h.abs_excess_sub_le h'.abs_excess_sub_le hB hB' heq

/-- The sum of the squares of the two heights does not increase, for `s = 0` and `s = 1`. -/
theorem sq_add_sq_exch_le (hs : s = 0 ∨ s = 1) (x : Fin (k + 1) × Fin n) :
    (exch B s z x).1 ^ 2 + (exch B s z x).2 ^ 2 ≤ (z x).1 ^ 2 + (z x).2 ^ 2 := by
  unfold exch
  by_cases hx : x ∈ cluster Edge B (excess s z)
  · have h1 := pos_of_mem_cluster hx
    rw [exchange_of_mem hx]
    simp only [excess] at h1 ⊢
    rcases hs with rfl | rfl <;> nlinarith
  · rw [exchange_of_notMem hx]
    exact (add_comm _ _).le

end HeightExchange

end LGT

end
