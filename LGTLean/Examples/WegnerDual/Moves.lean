/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Divergence
import LGTLean.Net.CubicCells
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Plaquette moves on a periodic cubic lattice

The lattice is `ℤ/L₀ × ℤ/L₁ × ℤ/L₂`; a chain assigns to every link an element of an abelian group
`A`. The boundary `bd μ ν r a` is the chain `a ∂p` of the plaquette `p` at `r` in the directions
`μ, ν`. A *move* adds `bd μ ν r a` to a chain which is not zero on some link in the third direction
that meets the plaquette. These are the moves of arXiv:2409.10612, eq. (psi-relation), there for
`A = ℤ/2`.

`Add l μ ν r` says that the boundary of the plaquette can be added by moves to every chain which
is not zero at the link `l`, and vanishes there itself. The main tool is `Add.trans`: if `l`
allows a plaquette `p'` and a link `l'` of `p'` allows `p`, then `l` allows `p`, by adding `∂p'`,
then `∂p`, and removing `∂p'`.
-/

namespace LGT.WegnerDual

/-- The links: `(v, μ)` goes from `v` to `v + μ̂`. -/
abbrev Link (L : Fin 3 → ℕ) : Type := CubicCells.TorusVertex L × Fin 3

variable {L : Fin 3 → ℕ} {A : Type*} [AddCommGroup A]

/-- The unit vector in the direction `i`. -/
def u (i : Fin 3) : CubicCells.TorusVertex L := Pi.single i 1

@[simp] lemma u_same (i : Fin 3) : (u i : CubicCells.TorusVertex L) i = 1 := Pi.single_eq_same i 1

lemma u_ne {i j : Fin 3} (h : j ≠ i) : (u i : CubicCells.TorusVertex L) j = 0 :=
    Pi.single_eq_of_ne h 1

/-- The periodic cubic lattice. -/
abbrev cubicTorus (L : Fin 3 → ℕ) : Lattice (CubicCells.TorusVertex L) (Link L) where
  src e := e.1
  dst e := e.1 + u e.2

/-- The boundary of the plaquette at `r` in the directions `μ`, `ν`, times `a`. -/
def bd (μ ν : Fin 3) (r : CubicCells.TorusVertex L) (a : A) : Link L → A :=
  Pi.single (r, μ) a + Pi.single (r + u μ, ν) a - Pi.single (r + u ν, μ) a - Pi.single (r, ν) a

lemma bd_apply (μ ν : Fin 3) (r : CubicCells.TorusVertex L) (a : A) (l : Link L) :
    bd μ ν r a l = (if l = (r, μ) then a else 0) + (if l = (r + u μ, ν) then a else 0) -
      (if l = (r + u ν, μ) then a else 0) - (if l = (r, ν) then a else 0) := by
  simp [bd, Pi.single_apply]

lemma bd_swap (μ ν : Fin 3) (r : CubicCells.TorusVertex L) (a : A) :
    bd ν μ r a = bd μ ν r (-a) := by
  funext l; rw [bd_apply, bd_apply]; split_ifs <;> abel

lemma bd_add (μ ν : Fin 3) (r : CubicCells.TorusVertex L) (a b : A) : bd μ ν r (a + b) = bd μ ν r a
    + bd μ ν r b := by
  funext l; rw [Pi.add_apply, bd_apply, bd_apply, bd_apply]; split_ifs <;> abel

lemma bd_zero (μ ν : Fin 3) (r : CubicCells.TorusVertex L) : bd μ ν r (0 : A) = 0 := by
  funext l; rw [bd_apply]; simp

lemma bd_neg (μ ν : Fin 3) (r : CubicCells.TorusVertex L) (a : A) :
    bd μ ν r (-a) = -bd μ ν r a := by
  rw [eq_neg_iff_add_eq_zero, ← bd_add, neg_add_cancel, bd_zero]

lemma bd_third {μ ν l : Fin 3} (h1 : l ≠ μ) (h2 : l ≠ ν) (r v : CubicCells.TorusVertex L) (a : A) :
    bd μ ν r a (v, l) = 0 := by
  rw [bd_apply]; simp [h1, h2]

lemma bd_left {μ ν : Fin 3} (h : μ ≠ ν) (r v : CubicCells.TorusVertex L) (a : A) :
    bd μ ν r a (v, μ) = (if v = r then a else 0) - if v = r + u ν then a else 0 := by
  rw [bd_apply]; simp [h]

lemma bd_right {μ ν : Fin 3} (h : μ ≠ ν) (r v : CubicCells.TorusVertex L) (a : A) :
    bd μ ν r a (v, ν) = (if v = r + u μ then a else 0) - if v = r then a else 0 := by
  rw [bd_apply]; simp [h.symm]

/-- The corners of the plaquette at `r` in the directions `μ`, `ν`. -/
def IsCorner (μ ν : Fin 3) (r c : CubicCells.TorusVertex L) : Prop :=
  c = r ∨ c = r + u μ ∨ c = r + u ν ∨ c = r + u μ + u ν

lemma IsCorner.swap {μ ν : Fin 3} {r c : CubicCells.TorusVertex L} (h : IsCorner μ ν r c) : IsCorner
    ν μ r c := by
  rcases h with h | h | h | h
  exacts [Or.inl h, Or.inr (Or.inr (Or.inl h)), Or.inr (Or.inl h),
    Or.inr (Or.inr (Or.inr (by rw [h]; abel)))]

/-- The link `l` meets the plaquette at a site and is orthogonal to it. -/
def Perp (l : Link L) (μ ν : Fin 3) (r : CubicCells.TorusVertex L) : Prop :=
  l.2 ≠ μ ∧ l.2 ≠ ν ∧ (IsCorner μ ν r l.1 ∨ IsCorner μ ν r (l.1 + u l.2))

/-- **A move**: the multiple of the boundary of a plaquette is added to a chain which is not zero
on a link orthogonal to the plaquette and touching it. -/
def Step (σ τ : Link L → A) : Prop :=
  ∃ μ ν r a l, μ ≠ ν ∧ Perp l μ ν r ∧ σ l ≠ 0 ∧ τ = σ + bd μ ν r a

/-- Chains related by moves. -/
abbrev Rel : (Link L → A) → (Link L → A) → Prop := Relation.EqvGen Step

lemma Rel.symm {σ τ : Link L → A} (h : Rel σ τ) : Rel τ σ := Relation.EqvGen.symm _ _ h

lemma Rel.trans {σ τ ρ : Link L → A} (h : Rel σ τ) (h' : Rel τ ρ) : Rel σ ρ :=
  Relation.EqvGen.trans _ _ _ h h'

variable (A) in
/-- The boundary of the plaquette vanishes at the link `l`, and can be added by moves to every
chain which does not vanish at `l`. -/
def Add (l : Link L) (μ ν : Fin 3) (r : CubicCells.TorusVertex L) : Prop :=
  (∀ a : A, bd μ ν r a l = 0) ∧ ∀ (σ : Link L → A) (a : A), σ l ≠ 0 → Rel σ (σ + bd μ ν r a)

lemma Add.swap {l : Link L} {μ ν : Fin 3} {r : CubicCells.TorusVertex L} (h : Add A l μ ν r) : Add A
    l ν μ r :=
  ⟨fun a ↦ by rw [bd_swap]; exact h.1 _, fun σ a hσ ↦ by rw [bd_swap]; exact h.2 σ _ hσ⟩

lemma Add.of_perp {l : Link L} {μ ν : Fin 3} {r : CubicCells.TorusVertex L} (hμν : μ ≠ ν)
    (h : Perp l μ ν r) :
    Add A l μ ν r :=
  ⟨fun a ↦ bd_third h.1 h.2.1 r l.1 a, fun _ a hσ ↦
    Relation.EqvGen.rel _ _ ⟨μ, ν, r, a, l, hμν, h, hσ, rfl⟩⟩

/-- **The catalyst.** -/
lemma Add.trans [Nontrivial A] {l l' : Link L} {μ ν μ' ν' : Fin 3} {r r' : CubicCells.TorusVertex L}
    (h' : Add A l μ' ν' r') (h : Add A l' μ ν r) (hl' : ∀ a : A, a ≠ 0 → bd μ' ν' r' a l' ≠ 0)
    (hl : ∀ a : A, bd μ ν r a l = 0) : Add A l μ ν r := by
  refine ⟨hl, fun σ a hσ ↦ ?_⟩
  by_cases h0 : σ l' = 0
  · obtain ⟨b, hb⟩ := exists_ne (0 : A)
    have h1 := h'.2 σ b hσ
    have h2 := h.2 (σ + bd μ' ν' r' b) a (by rw [Pi.add_apply, h0, zero_add]; exact hl' b hb)
    have h3 := h'.2 (σ + bd μ ν r a) b (by rw [Pi.add_apply, hl, add_zero]; exact hσ)
    refine (h1.trans h2).trans ?_
    rw [add_right_comm]
    exact h3.symm
  · exact h.2 σ a h0

lemma add_u_ne {i : Fin 3} (h : 2 ≤ L i) (r : CubicCells.TorusVertex L) : r + u i ≠ r := by
  intro h'
  have h1 := congrFun (add_eq_left.1 h') i
  rw [u_same, Pi.zero_apply] at h1
  have : Fact (1 < L i) := ⟨h⟩
  exact one_ne_zero h1

/-- From a plaquette in the directions `μ, ν` to one in the directions `ν, l` with a common
corner. -/
lemma Add.hop [Nontrivial A] {l₀ : Link L} {μ ν l : Fin 3} {r r' c : CubicCells.TorusVertex L}
    (hμν : μ ≠ ν)
    (hμl : μ ≠ l) (hνl : ν ≠ l) (hL : 2 ≤ L ν) (h : Add A l₀ μ ν r') (hc' : IsCorner μ ν r' c)
    (hc : IsCorner ν l r c) (hl : ∀ a : A, bd ν l r a l₀ = 0) : Add A l₀ ν l r := by
  obtain ⟨b, hb, hbc⟩ : ∃ b, (b = r' ∨ b = r' + u ν) ∧ (c = b ∨ c = b + u μ) := by
    rcases hc' with h | h | h | h
    exacts [⟨r', Or.inl rfl, Or.inl h⟩, ⟨r', Or.inl rfl, Or.inr h⟩, ⟨_, Or.inr rfl, Or.inl h⟩,
      ⟨_, Or.inr rfl, Or.inr (by rw [h]; abel)⟩]
  refine h.trans (l' := (b, μ)) (Add.of_perp hνl ⟨hμν, hμl, ?_⟩) (fun a ha ↦ ?_) hl
  · rcases hbc with rfl | rfl
    exacts [Or.inl hc, Or.inr hc]
  · rw [bd_left hμν]
    rcases hb with rfl | rfl
    · simpa [(add_u_ne hL b).symm] using ha
    · simpa [add_u_ne hL r'] using ha

end LGT.WegnerDual
