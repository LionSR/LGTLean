/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ColourSinglet.Flux
import Mathlib.Tactic.Linarith

/-!
# The transitions of the hopping term in the colour-singlet basis

In the colour-singlet basis without gauge links, the hopping term between the sites `k` and
`k + 1` changes the states of these two sites by one of the sixteen transitions of the source's
table, for instance `|0⟩ ⊗ |2⟩ → |1₋⟩ ⊗ |1₊⟩` or `|1₊⟩ ⊗ |0⟩ → |0⟩ ⊗ |1₊⟩`. Each transition keeps
the sum of the charge shifts `q_k + q_{k+1}` and the sum of the occupations `n_k + n_{k+1}`.

Since `j_l = j_0 + Σ_{p ≤ l} q_p`, a change of the states of the sites `k` and `k + 1` that keeps
`q_k + q_{k+1}` leaves every flux unchanged except `j_k`, the flux on the link between the two
sites. In particular it keeps `j_N` and so the sector `j_0 = 0 = j_N`. The coefficients of the
hopping term, which depend on `j_{k-1}` and `j_k`, are not formalized here.

Source: Sala, Shi, Kühn, Bañuls, Demler and Cirac, arXiv:1707.06434v2, lines 396–429
(`tab:transitions_no_gauge`) and line 172.

## Main definitions

* `LGT.ColourSinglet.hopTransitions` — the sixteen transitions of the table.

## Main results

* `LGT.ColourSinglet.twiceCharge_add_eq_of_mem_hopTransitions`,
  `LGT.ColourSinglet.occupation_add_eq_of_mem_hopTransitions` — every transition keeps
  `q_k + q_{k+1}` and `n_k + n_{k+1}`.
* `LGT.ColourSinglet.twiceFlux_eq_of_twiceCharge_add_eq` — changing two neighbouring sites while
  keeping the sum of their charge shifts changes only the flux between them.
* `LGT.ColourSinglet.twiceFlux_hop_eq` — the same for the transitions of the table.
-/

namespace LGT

namespace ColourSinglet

open Finset LocalState

/-- The transitions `(α_k, α_{k+1}) → (α'_k, α'_{k+1})` induced by the hopping term between
neighbouring sites. Source: arXiv:1707.06434v2, lines 398–428 (`tab:transitions_no_gauge`). -/
def hopTransitions : List ((LocalState × LocalState) × (LocalState × LocalState)) :=
  [((zero, two), (oneMinus, onePlus)), ((zero, two), (onePlus, oneMinus)),
    ((oneMinus, onePlus), (zero, two)), ((onePlus, oneMinus), (zero, two)),
    ((oneMinus, onePlus), (two, zero)), ((onePlus, oneMinus), (two, zero)),
    ((two, zero), (oneMinus, onePlus)), ((two, zero), (onePlus, oneMinus)),
    ((oneMinus, zero), (zero, oneMinus)), ((onePlus, zero), (zero, onePlus)),
    ((zero, oneMinus), (oneMinus, zero)), ((zero, onePlus), (onePlus, zero)),
    ((two, oneMinus), (oneMinus, two)), ((two, onePlus), (onePlus, two)),
    ((oneMinus, two), (two, oneMinus)), ((onePlus, two), (two, onePlus))]

/-- Every transition of the hopping term keeps `q_k + q_{k+1}`.
Source: arXiv:1707.06434v2, lines 398–428. -/
theorem twiceCharge_add_eq_of_mem_hopTransitions :
    ∀ t ∈ hopTransitions, t.1.1.twiceCharge + t.1.2.twiceCharge =
      t.2.1.twiceCharge + t.2.2.twiceCharge := by
  simp [hopTransitions, twiceCharge]

/-- Every transition of the hopping term keeps `n_k + n_{k+1}`.
Source: arXiv:1707.06434v2, lines 398–428. -/
theorem occupation_add_eq_of_mem_hopTransitions :
    ∀ t ∈ hopTransitions, t.1.1.occupation + t.1.2.occupation =
      t.2.1.occupation + t.2.2.occupation := by
  simp [hopTransitions, occupation]

variable {N : ℕ} (twiceJ₀ : ℤ)

/-- Changing the states of the neighbouring sites `i` and `i + 1` while keeping the sum of their
charge shifts leaves every flux unchanged except the flux on link `i + 1` between them.
Source: arXiv:1707.06434v2, line 165 (`jk_recursion`). -/
theorem twiceFlux_eq_of_twiceCharge_add_eq {α β : Configuration N} {i : ℕ} (hi : i + 1 < N)
    (hout : ∀ p : Fin N, p.val ≠ i → p.val ≠ i + 1 → α p = β p)
    (hq : (α ⟨i, by omega⟩).twiceCharge + (α ⟨i + 1, hi⟩).twiceCharge =
      (β ⟨i, by omega⟩).twiceCharge + (β ⟨i + 1, hi⟩).twiceCharge)
    {k : ℕ} (hk : k ≠ i + 1) :
    twiceFlux twiceJ₀ α k = twiceFlux twiceJ₀ β k := by
  have hd : ∀ p : Fin N, p.val ≠ i → p.val ≠ i + 1 →
      (α p).twiceCharge - (β p).twiceCharge = 0 := fun p h1 h2 ↦ by
    rw [hout p h1 h2, sub_self]
  suffices h : ∑ p : Fin N with p.val < k, ((α p).twiceCharge - (β p).twiceCharge) = 0 by
    rw [sum_sub_distrib, sub_eq_zero] at h
    simp only [twiceFlux, h]
  rcases Nat.lt_or_ge k (i + 1) with hlt | hge
  · refine sum_eq_zero fun p hp ↦ hd p ?_ ?_ <;>
      · rw [mem_filter] at hp
        omega
  · rw [← sum_subset (s₁ := {⟨i, by omega⟩, ⟨i + 1, hi⟩}), sum_pair]
    · linarith
    · simp [Fin.ext_iff]
    · intro p hp
      simp only [mem_insert, mem_singleton, Fin.ext_iff] at hp
      simp only [mem_filter, mem_univ, true_and]
      omega
    · intro p _ hp
      simp only [mem_insert, mem_singleton, Fin.ext_iff, not_or] at hp
      exact hd p hp.1 hp.2

/-- **The hopping term changes only the flux between the two sites it acts on**: applying a
transition of the table at the sites `i` and `i + 1` leaves every flux except that on link
`i + 1` unchanged; in particular it keeps `j_N`.
Source: arXiv:1707.06434v2, lines 165 (`jk_recursion`) and 398–428. -/
theorem twiceFlux_hop_eq (α : Configuration N) {i : ℕ} (hi : i + 1 < N)
    {t : (LocalState × LocalState) × (LocalState × LocalState)} (ht : t ∈ hopTransitions)
    (hα : (α ⟨i, by omega⟩, α ⟨i + 1, hi⟩) = t.1) {k : ℕ} (hk : k ≠ i + 1) :
    twiceFlux twiceJ₀
        (Function.update (Function.update α ⟨i, by omega⟩ t.2.1) ⟨i + 1, hi⟩ t.2.2) k =
      twiceFlux twiceJ₀ α k := by
  have hne : (⟨i, by omega⟩ : Fin N) ≠ ⟨i + 1, hi⟩ := by simp [Fin.ext_iff]
  refine (twiceFlux_eq_of_twiceCharge_add_eq twiceJ₀ hi (fun p h1 h2 ↦ ?_) ?_ hk).symm
  · rw [Function.update_of_ne (by simp [Fin.ext_iff, h2]),
      Function.update_of_ne (by simp [Fin.ext_iff, h1])]
  · have h := twiceCharge_add_eq_of_mem_hopTransitions t ht
    rw [← hα] at h
    rw [Function.update_self, Function.update_of_ne hne, Function.update_self, h]

end ColourSinglet

end LGT
