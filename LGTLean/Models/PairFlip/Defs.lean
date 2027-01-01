/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Complex.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# The pair-flip model on a graph

The model of arXiv:2108.10324v2, `draft_fragmentation.tex`, lines 932-940 (`eq:PFHamil`; Moudgalya,
Motrunich, *Hilbert space fragmentation and commutant algebras*), on the vertices `V` of a graph
`G`. Each vertex has one of the colours `C`, and
```
H = Σ_{⟨i,j⟩} Σ_{α,β} [g^{α,β}_{ij} (|α α⟩⟨β β|)_{ij} + h.c.] + Σ_i Σ_α λ^α_i (|α⟩⟨α|)_i
```
with arbitrary couplings `g` and `λ`. So two neighbours of the same colour can change their colour
together. The model is defined for every graph.

The *fragments* are the connected components of the graph of configurations in which two different
ones are joined if `H` has a matrix element between them (`moveGraph`). For generic couplings, that
is, if `g^{α,β}_{ij} + conj g^{β,α}_{ij} ≠ 0` for `α ≠ β`, these are exactly the flips of a pair of
neighbours (`moveGraph_adj_iff`).

If `G` is bipartite, the number of vertices of each colour on one side minus that on the other is
conserved (`charge`, `charge_eq_of_reachable`). These are the charges of `eq:PFsymmetries`, lines
951-957, which the source introduces for every bipartite lattice.
-/

open Finset

namespace LGT.PairFlip

variable {V C : Type*}

/-- Two configurations differ by the flip of a pair of neighbours of the same colour. -/
def moveGraph (G : SimpleGraph V) (C : Type*) : SimpleGraph (V → C) where
  Adj s s' := s ≠ s' ∧ ∃ u v, G.Adj u v ∧ s u = s v ∧ s' u = s' v ∧
    ∀ x, x ≠ u → x ≠ v → s x = s' x
  symm := ⟨fun _ _ ⟨h, u, v, huv, h1, h2, h3⟩ ↦
    ⟨h.symm, u, v, huv, h2, h1, fun x hu hv ↦ (h3 x hu hv).symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- The configuration has two neighbours of the same colour. The source calls such a pair a dimer.
-/
def HasDimer (G : SimpleGraph V) (s : V → C) : Prop := ∃ u v, G.Adj u v ∧ s u = s v

/-- The configurations without a dimer are frozen. -/
theorem not_adj_of_not_hasDimer {G : SimpleGraph V} {s : V → C} (h : ¬HasDimer G s) (s' : V → C) :
    ¬(moveGraph G C).Adj s s' := fun ⟨_, u, v, huv, h1, _⟩ ↦ h ⟨u, v, huv, h1⟩

section Hamiltonian

variable [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]

/-- The operator `|α α⟩⟨β β|` on the two ends of an edge. -/
def pairOp (e : Sym2 V) (α β : C) : Matrix (V → C) (V → C) ℂ :=
  Matrix.of fun s s' ↦
    if (∀ x ∈ e, s x = α) ∧ (∀ x ∈ e, s' x = β) ∧ ∀ x, x ∉ e → s x = s' x then 1 else 0

/-- The projector onto the colour `α` of the vertex `i`. -/
def colourProj (i : V) (α : C) : Matrix (V → C) (V → C) ℂ :=
  Matrix.diagonal fun s ↦ if s i = α then 1 else 0

/-- The Hamiltonian of the pair-flip model, `eq:PFHamil` of the source. -/
noncomputable def hamiltonian (G : SimpleGraph V) [DecidableRel G.Adj] (g : Sym2 V → C → C → ℂ)
    (l : V → C → ℝ) : Matrix (V → C) (V → C) ℂ :=
  ∑ e ∈ G.edgeFinset, ∑ α, ∑ β,
      (g e α β • pairOp e α β + (g e α β • pairOp e α β).conjTranspose) +
    ∑ i, ∑ α, (l i α : ℂ) • colourProj i α

theorem hamiltonian_apply_of_ne (G : SimpleGraph V) [DecidableRel G.Adj] (g : Sym2 V → C → C → ℂ)
    (l : V → C → ℝ) {s s' : V → C} (h : s ≠ s') :
    hamiltonian G g l s s' = ∑ e ∈ G.edgeFinset, ∑ α, ∑ β,
      (g e α β + star (g e β α)) * pairOp e α β s s' := by
  have hsymm (e : Sym2 V) (α β : C) : star (pairOp e α β s' s) = pairOp e β α s s' := by
    simp only [pairOp, Matrix.of_apply]
    rw [apply_ite star, star_one, star_zero]
    refine if_congr ?_ rfl rfl
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, fun x hx ↦ (h3 x hx).symm⟩
  rw [hamiltonian, Matrix.add_apply]
  have h0 : (∑ i, ∑ α, (l i α : ℂ) • colourProj i α) s s' = 0 := by
    simp [Matrix.sum_apply, colourProj, Matrix.diagonal_apply_ne _ h]
  rw [h0, add_zero]
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
    smul_eq_mul, star_mul', hsymm, sum_add_distrib, add_mul]
  congr 1
  exact sum_congr rfl fun e _ ↦ sum_comm

/-- For generic couplings, two different configurations are joined exactly if the Hamiltonian has a
matrix element between them. -/
theorem moveGraph_adj_iff (G : SimpleGraph V) [DecidableRel G.Adj] {g : Sym2 V → C → C → ℂ}
    (hg : ∀ e ∈ G.edgeSet, ∀ α β, α ≠ β → g e α β + star (g e β α) ≠ 0) (l : V → C → ℝ)
    {s s' : V → C} (h : s ≠ s') :
    (moveGraph G C).Adj s s' ↔ hamiltonian G g l s s' ≠ 0 := by
  rw [hamiltonian_apply_of_ne G g l h]
  constructor
  · rintro ⟨-, u, v, huv, h1, h2, h3⟩
    have hu : s u ≠ s' u := by
      intro hu
      apply h
      ext1 x
      by_cases hxu : x = u
      · rw [hxu, hu]
      · by_cases hxv : x = v
        · rw [hxv, ← h1, ← h2, hu]
        · exact h3 x hxu hxv
    have hv : s v ≠ s' v := by rwa [← h1, ← h2]
    rw [sum_eq_single_of_mem s(u, v) (by simpa using huv), sum_eq_single_of_mem (s u) (mem_univ _),
      sum_eq_single_of_mem (s' u) (mem_univ _)]
    · have e : pairOp s(u, v) (s u) (s' u) s s' = 1 := by
        rw [pairOp, Matrix.of_apply]
        refine ite_eq_left ⟨?_, ?_, fun x hx ↦ ?_⟩
        · simp [h1]
        · simp [h2]
        · rw [Sym2.mem_iff, not_or] at hx
          exact h3 x hx.1 hx.2
      rw [e, mul_one]
      exact hg _ huv _ _ hu
    · intro β _ hβ
      rw [pairOp, Matrix.of_apply, ite_eq_right, mul_zero]
      rintro ⟨-, h4, -⟩
      exact hβ (h4 u (by simp)).symm
    · intro α _ hα
      refine sum_eq_zero fun β _ ↦ ?_
      rw [pairOp, Matrix.of_apply, ite_eq_right, mul_zero]
      rintro ⟨h4, -, -⟩
      exact hα (h4 u (by simp)).symm
    · intro e _ hne
      refine sum_eq_zero fun α _ ↦ sum_eq_zero fun β _ ↦ ?_
      rw [pairOp, Matrix.of_apply, ite_eq_right, mul_zero]
      rintro ⟨-, -, h4⟩
      refine hne ((Sym2.mem_and_mem_iff huv.ne).1 ⟨?_, ?_⟩)
      · by_contra hx
        exact hu (h4 u hx)
      · by_contra hx
        exact hv (h4 v hx)
  · intro hne
    obtain ⟨e, he, h1⟩ := exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨α, -, h2⟩ := exists_ne_zero_of_sum_ne_zero h1
    obtain ⟨β, -, h3⟩ := exists_ne_zero_of_sum_ne_zero h2
    have h4 := right_ne_zero_of_mul h3
    rw [pairOp, Matrix.of_apply, ite_ne_right_iff] at h4
    obtain ⟨⟨h5, h6, h7⟩, -⟩ := h4
    induction e with
    | _ u v =>
      refine ⟨h, u, v, by simpa using he, ?_, ?_, fun x hu hv ↦ h7 x ?_⟩
      · rw [h5 u (by simp), h5 v (by simp)]
      · rw [h6 u (by simp), h6 v (by simp)]
      · rw [Sym2.mem_iff, not_or]
        exact ⟨hu, hv⟩

end Hamiltonian

/-! ### The charges -/

section Charge

variable [Fintype V] [DecidableEq C]

/-- The number of vertices with the colour `c` on the side `false` minus that on the side `true`. -/
def charge (side : V → Bool) (s : V → C) (c : C) : ℤ :=
  ∑ x, if s x = c then (if side x then -1 else 1) else 0

theorem charge_eq_of_adj {G : SimpleGraph V} {side : V → Bool}
    (hside : ∀ u v, G.Adj u v → side u ≠ side v) {s s' : V → C}
    (h : (moveGraph G C).Adj s s') (c : C) : charge side s c = charge side s' c := by
  classical
  obtain ⟨-, u, v, huv, h1, h2, h3⟩ := h
  have hne := huv.ne
  have key (t : V → C) (ht : t u = t v) :
      charge side t c = ∑ x ∈ (univ.erase u).erase v,
        if t x = c then (if side x then (-1 : ℤ) else 1) else 0 := by
    rw [charge, ← add_sum_erase _ _ (mem_univ u),
      ← add_sum_erase _ _ (mem_erase.2 ⟨hne.symm, mem_univ v⟩), ht, ← add_assoc]
    have := hside u v huv
    cases hu : side u <;> cases hv : side v <;> split_ifs <;> simp_all
  rw [key s h1, key s' h2]
  refine sum_congr rfl fun x hx ↦ ?_
  simp only [mem_erase, mem_univ, and_true] at hx
  rw [h3 x hx.2 hx.1]

/-- The charges are conserved. -/
theorem charge_eq_of_reachable {G : SimpleGraph V} {side : V → Bool}
    (hside : ∀ u v, G.Adj u v → side u ≠ side v) {s s' : V → C}
    (h : (moveGraph G C).Reachable s s') : charge side s = charge side s' := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons h _ ih => rw [← ih]; exact funext fun c ↦ charge_eq_of_adj hside h c

end Charge

end LGT.PairFlip
