/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The colour-singlet basis of the `SU(2)` chain without gauge links

In the colour-singlet basis of the `SU(2)` lattice gauge theory on an open chain, a basis state
is labelled by the occupation `n_k ∈ {0, 1, 2}` of every site and the flux `j_k` of every link,
and the Gauss law says that `j_k = j_{k-1}` when `n_k ∈ {0, 2}` and `j_k = j_{k-1} ± ½` when
`n_k = 1`. Splitting the singly occupied state into `|1₋⟩` and `|1₊⟩`, according to the sign of
the change of the flux, makes every flux a function of the site states: with the four site states
`|0⟩, |1₋⟩, |1₊⟩, |2⟩` of charge shift `q = 0, -½, ½, 0` and occupation `n = 0, 1, 1, 2`,

  `j_k = j_0 + Σ_{p=1}^k q_p`,

where `j_0` is the flux at the left boundary. The gauge field is thereby eliminated, and a basis
state of `N` sites is a word `α : Fin N → LocalState`. Not every word is physical: a flux is a
total angular momentum, and a word is physical when every `j_k` is nonnegative. For `j_0 = 0`
this says that up to every site there are at least as many `|1₊⟩` as `|1₋⟩`.

To avoid fractions the flux is recorded as `2 j_k`, an integer, and the charge shift as `2 q`.
Site `p` of the source (`p = 1, …, N`) is `p - 1 : Fin N`, so `2 j_k` sums over the sites
`p : Fin N` with `p < k`.

Source: Sala, Shi, Kühn, Bañuls, Demler and Cirac, arXiv:1707.06434v2, lines 148–155
(`gauss_law_reduced_basis`), 160–172 (`jk_recursion`, `eq:redbasis`), 174 (the physical
configurations for `j_0 = 0`), and 388–394 (`eq:nk`, `eq:qk`).

**Local fix (wording of the counting argument):** the source's appendix (line 360) describes the
paths it counts by the opposite of its own condition at lines 174 and 357; the condition used here
is the one of those lines, which keeps the flux nonnegative. Recorded in
`docs/paper-gaps/sskbdc17_dyck_condition.tex`.

## Main definitions

* `LGT.ColourSinglet.LocalState` — the four site states `|0⟩, |1₋⟩, |1₊⟩, |2⟩`.
* `LGT.ColourSinglet.LocalState.twiceCharge`, `LGT.ColourSinglet.LocalState.occupation` — `2 q`
  and `n` of a site state.
* `LGT.ColourSinglet.twiceFlux` — the flux `2 j_k` of a word.
* `LGT.ColourSinglet.IsPhysical` — every flux is nonnegative.

## Main results

* `LGT.ColourSinglet.twiceFlux_succ` — the reduced Gauss law `j_k = j_{k-1} + q_k`.
* `LGT.ColourSinglet.LocalState.twiceCharge_eq_zero_iff`,
  `LGT.ColourSinglet.LocalState.occupation_eq_one_iff` — the flux is unchanged across a site
  with `n ∈ {0, 2}` and changes by `±½` across a site with `n = 1`.
* `LGT.ColourSinglet.isPhysical_snoc_iff` — a word with one more site is physical if and only
  if the shorter word is physical and the new flux is nonnegative.
* `LGT.ColourSinglet.twiceFlux_zero_eq` — for `j_0 = 0`, `2 j_k = l_{k,+} - l_{k,-}`.
* `LGT.ColourSinglet.isPhysical_zero_iff` — for `j_0 = 0`, a word is physical if and only if
  `l_{k,-} ≤ l_{k,+}` for every `k`.
-/

namespace LGT

namespace ColourSinglet

/-- The four states of a site in the basis without gauge links: empty, singly occupied with the
flux decreasing or increasing across the site, and doubly occupied.
Source: arXiv:1707.06434v2, line 162. -/
inductive LocalState
  /-- The empty site `|0⟩`. -/
  | zero
  /-- The singly occupied site `|1₋⟩`, across which the flux decreases by `½`. -/
  | oneMinus
  /-- The singly occupied site `|1₊⟩`, across which the flux increases by `½`. -/
  | onePlus
  /-- The doubly occupied site `|2⟩`. -/
  | two
  deriving DecidableEq, Repr

namespace LocalState

instance : Fintype LocalState :=
  ⟨{zero, oneMinus, onePlus, two}, fun a ↦ by cases a <;> decide⟩

theorem univ_eq : (Finset.univ : Finset LocalState) = {zero, oneMinus, onePlus, two} := rfl

theorem card_eq : Fintype.card LocalState = 4 := rfl

/-- Twice the charge shift `q̂ = ½ (|1₊⟩⟨1₊| - |1₋⟩⟨1₋|)` of a site state.
Source: arXiv:1707.06434v2, line 393 (`eq:qk`). -/
def twiceCharge : LocalState → ℤ
  | zero => 0
  | oneMinus => -1
  | onePlus => 1
  | two => 0

/-- The occupation `n̂ = |1₋⟩⟨1₋| + |1₊⟩⟨1₊| + 2 |2⟩⟨2|` of a site state.
Source: arXiv:1707.06434v2, line 392 (`eq:nk`). -/
def occupation : LocalState → ℕ
  | zero => 0
  | oneMinus => 1
  | onePlus => 1
  | two => 2

/-- The flux does not change across a site with `n ∈ {0, 2}`.
Source: arXiv:1707.06434v2, line 154 (`gauss_law_reduced_basis`). -/
theorem twiceCharge_eq_zero_iff (a : LocalState) : a.twiceCharge = 0 ↔ a.occupation ≠ 1 := by
  cases a <;> decide

/-- The flux changes by `±½` across a singly occupied site.
Source: arXiv:1707.06434v2, line 154 (`gauss_law_reduced_basis`). -/
theorem occupation_eq_one_iff (a : LocalState) :
    a.occupation = 1 ↔ a.twiceCharge = 1 ∨ a.twiceCharge = -1 := by
  cases a <;> decide

theorem neg_one_le_twiceCharge (a : LocalState) : -1 ≤ a.twiceCharge := by
  cases a <;> decide

theorem twiceCharge_le_one (a : LocalState) : a.twiceCharge ≤ 1 := by
  cases a <;> decide

/-- `2 q = [α = |1₊⟩] - [α = |1₋⟩]`. -/
theorem twiceCharge_eq (a : LocalState) :
    a.twiceCharge = (if a = onePlus then 1 else 0) - (if a = oneMinus then 1 else 0) := by
  cases a <;> decide

end LocalState

open Finset LocalState

/-- A basis state of `N` sites: the site state `α p` at every site `p`, which is site `p + 1` of
the source. Source: arXiv:1707.06434v2, line 170 (`eq:redbasis`). -/
abbrev Configuration (N : ℕ) := Fin N → LocalState

variable {N : ℕ}

/-- Twice the flux `j_k = j_0 + Σ_{p=1}^k q̂_p` on link `k`, from twice the boundary flux `j_0`.
For `k ≥ N` it is the flux `j_N` to the right of the last site.
Source: arXiv:1707.06434v2, lines 163–166 (`jk_recursion`). -/
def twiceFlux (twiceJ₀ : ℤ) (α : Configuration N) (k : ℕ) : ℤ :=
  twiceJ₀ + ∑ p : Fin N with p.val < k, (α p).twiceCharge

variable (twiceJ₀ : ℤ) (α : Configuration N)

@[simp]
theorem twiceFlux_zero : twiceFlux twiceJ₀ α 0 = twiceJ₀ := by
  simp [twiceFlux]

/-- **The reduced Gauss law**: `j_{k+1} = j_k + q_{k+1}`.
Source: arXiv:1707.06434v2, line 154 (`gauss_law_reduced_basis`). -/
theorem twiceFlux_succ {k : ℕ} (hk : k < N) :
    twiceFlux twiceJ₀ α (k + 1) = twiceFlux twiceJ₀ α k + (α ⟨k, hk⟩).twiceCharge := by
  have hset : Finset.univ.filter (fun p : Fin N ↦ p.val < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter fun p : Fin N ↦ p.val < k) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [twiceFlux, twiceFlux, hset, Finset.sum_insert (by simp), add_comm _ (∑ _ ∈ _, _),
    add_assoc]

/-- Beyond the last site the flux is `j_N`. -/
theorem twiceFlux_of_le {k : ℕ} (hk : N ≤ k) :
    twiceFlux twiceJ₀ α k = twiceFlux twiceJ₀ α N := by
  simp only [twiceFlux, add_right_inj]
  congr 1
  ext p
  simp [lt_of_lt_of_le p.isLt hk]

/-- Appending a site to the right leaves the fluxes `j_0, …, j_N` unchanged. -/
theorem twiceFlux_snoc_of_le (a : LocalState) {k : ℕ} (hk : k ≤ N) :
    twiceFlux twiceJ₀ (Fin.snoc α a : Configuration (N + 1)) k = twiceFlux twiceJ₀ α k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [twiceFlux_succ _ _ (by omega : k < N + 1), twiceFlux_succ _ _ (by omega : k < N),
      ih (by omega)]
    simp [Fin.snoc, show k < N by omega]

/-- The flux to the right of an appended site. -/
theorem twiceFlux_snoc_last (a : LocalState) :
    twiceFlux twiceJ₀ (Fin.snoc α a : Configuration (N + 1)) (N + 1) =
      twiceFlux twiceJ₀ α N + a.twiceCharge := by
  rw [twiceFlux_succ _ _ (Nat.lt_succ_self N), twiceFlux_snoc_of_le _ _ _ le_rfl]
  simp [Fin.snoc]

/-- For `j_0 = 0`, twice the flux on link `k` is the number `l_{k,+}` of sites up to `k` in
`|1₊⟩` minus the number `l_{k,-}` of those in `|1₋⟩`.
Source: arXiv:1707.06434v2, line 174. -/
theorem twiceFlux_zero_eq (k : ℕ) :
    twiceFlux 0 α k = (#{p : Fin N | p.val < k ∧ α p = onePlus} : ℤ) -
      #{p : Fin N | p.val < k ∧ α p = oneMinus} := by
  simp only [twiceFlux, zero_add, twiceCharge_eq, Finset.sum_sub_distrib,
    Finset.sum_boole, Finset.filter_filter]

/-- A word is physical when every flux `j_0, …, j_N` is nonnegative: the fluxes are total
angular momenta. Source: arXiv:1707.06434v2, line 174. -/
def IsPhysical (twiceJ₀ : ℤ) (α : Configuration N) : Prop :=
  ∀ k ≤ N, 0 ≤ twiceFlux twiceJ₀ α k

instance : DecidablePred (IsPhysical (N := N) twiceJ₀) := fun α ↦ by
  unfold IsPhysical
  infer_instance

/-- A word with an appended site is physical if and only if the word is physical and the flux
to the right of the new site is nonnegative. -/
theorem isPhysical_snoc_iff (a : LocalState) :
    IsPhysical twiceJ₀ (Fin.snoc α a : Configuration (N + 1)) ↔
      IsPhysical twiceJ₀ α ∧ 0 ≤ twiceFlux twiceJ₀ α N + a.twiceCharge := by
  refine ⟨fun h ↦ ⟨fun k hk ↦ ?_, ?_⟩, fun ⟨h, hN⟩ k hk ↦ ?_⟩
  · rw [← twiceFlux_snoc_of_le twiceJ₀ α a hk]
    exact h k (by omega)
  · rw [← twiceFlux_snoc_last]
    exact h (N + 1) le_rfl
  · rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
    · rw [twiceFlux_snoc_of_le twiceJ₀ α a (by omega)]
      exact h k (by omega)
    · rw [show k = N + 1 by omega, twiceFlux_snoc_last]
      exact hN

/-- For `j_0 = 0`, a word is physical if and only if, up to every site `k`, the number
`l_{k,-}` of sites in `|1₋⟩` does not exceed the number `l_{k,+}` of sites in `|1₊⟩`.
Source: arXiv:1707.06434v2, line 174. -/
theorem isPhysical_zero_iff :
    IsPhysical 0 α ↔ ∀ k ≤ N, #{p : Fin N | p.val < k ∧ α p = oneMinus} ≤
      #{p : Fin N | p.val < k ∧ α p = onePlus} := by
  refine forall₂_congr fun k _ ↦ ?_
  rw [twiceFlux_zero_eq, sub_nonneg]
  norm_cast

end ColourSinglet

end LGT
