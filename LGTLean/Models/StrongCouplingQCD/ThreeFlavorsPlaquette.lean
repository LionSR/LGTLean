/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.StrongCouplingQCD.ForcedTrace

/-!
# Three flavors: negative weights without baryons after the sum over all hadron states

The model of a site with three flavors is that of `LGTLean/Models/StrongCouplingQCD/ThreeFlavors.lean`: the
labels `u, d, u', d', s, s'` are `0, …, 5`, and a site with `k` quarks of each color has baryon
number `k - 3`. Here the weight of a configuration is summed over all hadron states of all sites.

* `weight₃_plaquette`: four sites on a square, all with baryon number zero, and 36 pion exchanges
  between neighbors have the weight `-2²⁴ / 3¹⁷`. A weight is a product of traces, so it does not
  depend on a basis of the hadron states.
* `exists_neg_of_signs`: for the baryon numbers `-1, 0, 1` no signs attached to the pion operators
  make all traces over the hadron states of a site nonnegative. This says nothing about other bases;
  they are covered by the first statement.

For two flavors all weights without baryons are nonnegative, by such a choice of signs
(`LGTLean/Models/StrongCouplingQCD/SignRule.lean`).

**Why.** Nine operators `E_{ab}` which move a quark from an unprimed to a primed label leave only
one state of a site with baryon number zero, the one with all unprimed labels filled. The amplitude
from it to the state with all primed labels filled is, up to a positive factor, a coefficient of
`det(x)³` for a matrix `x` of `3 × 3` variables. The six terms of a `3 × 3` determinant contain
signs which no change of signs of the variables removes, in contrast to a `2 × 2` determinant.

**Scope restriction (derivation of the model):** the passage from the lattice path integral to the
Fock space of a site is a paper argument that was compared with the integral over a single site for
two flavors only; see `docs/paper-gaps/strong_coupling_two_flavors.tex`.
-/

open Finset

namespace LGT.StrongCoupling

/-! ### Configurations -/

section Weight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The exchange of a pion between two sites: the operator `E_{ab}` at `source` and `E_{ba}` at
`target`. -/
structure Exchange₃ (V : Type*) where
  /-- The first site. -/
  source : V
  /-- The second site. -/
  target : V
  /-- The new flavor label at the first site. -/
  a : Fin 6
  /-- The old flavor label at the first site. -/
  b : Fin 6

/-- Whether a flavor label is primed. -/
def isPrimed : Fin 6 → Bool := ![false, false, true, true, false, true]

/-- The flavor labels of the pion operators which a list of exchanges applies at a site. -/
def localOperators₃ (l : List (Exchange₃ V)) (x : V) : List (Fin 6 × Fin 6) :=
  l.flatMap fun e ↦ if e.source = x then [(e.a, e.b)] else if e.target = x then [(e.b, e.a)] else []

/-- **The weight of a configuration with three flavors**, summed over all hadron states. The site
`x` has the baryon number `k x - 3`. The last exchange of the list is the first in time, and the
operators are `E / √3`, as in `weight`. -/
noncomputable def weight₃ (k : V → ℕ) (l : List (Exchange₃ V)) : ℂ :=
  (3 : ℂ)⁻¹ ^ l.length * ∏ x, LinearMap.trace ℂ _ (pionProduct₃ (k x) (localOperators₃ l x))

end Weight

/-! ### States with empty and filled labels -/

/-- The modes of the unprimed labels. -/
def unprimedModes : Finset ℕ := {0, 1, 2, 3, 4, 5, 12, 13, 14}

/-- The modes of the primed labels. -/
def primedModes : Finset ℕ := {6, 7, 8, 9, 10, 11, 15, 16, 17}

/-- The modes of the labels `u, d`. -/
def lightModes : Finset ℕ := {0, 1, 2, 3, 4, 5}

/-- The state in which exactly the unprimed labels are filled. -/
def unprimedState : ℕ := 28735

/-- The state in which exactly the primed labels are filled. -/
def primedState : ℕ := 233408

theorem eq_of_testBit {s t : ℕ} (hs : s < 2 ^ 18) (ht : t < 2 ^ 18)
    (h : ∀ (a : Fin 6) (c : Fin 3), s.testBit (mode₃ a c) = t.testBit (mode₃ a c)) : s = t := by
  refine Nat.eq_of_testBit_eq fun i ↦ ?_
  by_cases hi : i < 18
  · have := h ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩
    have e : mode₃ ⟨i / 3, by omega⟩ ⟨i % 3, by omega⟩ = i := by simp only [mode₃]; omega
    rwa [e] at this
  · have h18 : 2 ^ 18 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hi)
    rw [Nat.testBit_lt_two_pow (hs.trans_le h18), Nat.testBit_lt_two_pow (ht.trans_le h18)]

/-- A criterion for `Forces` that can be checked for each color by itself. -/
theorem forces_of {k : ℕ} {U : Finset ℕ} {β : Bool} {s₀ : ℕ} (hs₀ : s₀ < 2 ^ 18)
    (h : ∀ (c : Fin 3) (f : Fin 6 → Bool), ∑ a, cond (f a) 1 0 = k →
      (∀ a, mode₃ a c ∈ U → f a = β) → ∀ a, f a = s₀.testBit (mode₃ a c)) : Forces k U β s₀ :=
  fun s hs hk hU ↦ eq_of_testBit hs hs₀ fun a c ↦
    h c (fun a ↦ s.testBit (mode₃ a c)) (hk c) (fun _ ha ↦ hU _ ha) a

theorem forces_unprimed : Forces 3 unprimedModes true unprimedState :=
  forces_of (by decide) (by decide +kernel)

theorem forces_primed : Forces 3 primedModes true primedState :=
  forces_of (by decide) (by decide +kernel)

theorem forces_two : Forces 2 lightModes true 63 := forces_of (by decide) (by decide +kernel)

theorem forces_four : Forces 4 lightModes false 262080 := forces_of (by decide) (by decide +kernel)

theorem unprimedState_mem : Finsupp.single unprimedState (1 : ℂ) ∈ siteStates₃ 3 :=
  single_mem (by decide) ![true, true, false, false, true, false] (by decide) (by decide)

theorem primedState_mem : Finsupp.single primedState (1 : ℂ) ∈ siteStates₃ 3 :=
  single_mem (by decide) ![false, false, true, true, false, true] (by decide) (by decide)

theorem two_mem : Finsupp.single 63 (1 : ℂ) ∈ siteStates₃ 2 :=
  single_mem (by decide) ![true, true, false, false, false, false] (by decide) (by decide)

theorem four_mem : Finsupp.single 262080 (1 : ℂ) ∈ siteStates₃ 4 :=
  single_mem (by decide) ![false, false, true, true, true, true] (by decide) (by decide)

/-! ### The plaquette -/

/-- 36 pion exchanges on a square with the sites `0, 1, 2, 3` in cyclic order. -/
def plaquette : List (Exchange₃ (Fin 4)) :=
  [⟨2, 3, 4, 5⟩, ⟨2, 3, 4, 5⟩, ⟨2, 3, 4, 5⟩, ⟨2, 3, 1, 3⟩, ⟨2, 3, 1, 3⟩, ⟨2, 3, 1, 3⟩,
    ⟨2, 3, 0, 2⟩, ⟨2, 3, 0, 2⟩, ⟨2, 3, 0, 2⟩, ⟨0, 1, 4, 5⟩, ⟨0, 1, 4, 5⟩, ⟨0, 1, 4, 5⟩,
    ⟨0, 1, 1, 3⟩, ⟨0, 1, 1, 3⟩, ⟨0, 1, 1, 3⟩, ⟨0, 1, 0, 2⟩, ⟨0, 1, 0, 2⟩, ⟨0, 1, 0, 2⟩,
    ⟨0, 1, 5, 4⟩, ⟨0, 1, 5, 4⟩, ⟨0, 1, 5, 4⟩, ⟨2, 3, 3, 4⟩, ⟨2, 3, 3, 4⟩, ⟨2, 3, 2, 4⟩,
    ⟨2, 3, 5, 1⟩, ⟨2, 3, 5, 1⟩, ⟨0, 3, 3, 1⟩, ⟨0, 1, 3, 1⟩, ⟨0, 1, 3, 1⟩, ⟨2, 1, 2, 1⟩,
    ⟨2, 3, 5, 0⟩, ⟨2, 1, 3, 0⟩, ⟨2, 3, 2, 0⟩, ⟨0, 3, 2, 0⟩, ⟨0, 1, 2, 0⟩, ⟨0, 1, 2, 0⟩]

/-- The exchanges are exchanges of pions between neighboring sites of the square. -/
theorem plaquette_pion : ∀ e ∈ plaquette, isPrimed e.a ≠ isPrimed e.b ∧
    (e.target = e.source + 1 ∨ e.source = e.target + 1) := by decide

theorem trace_plaquette_zero :
    LinearMap.trace ℂ _ (pionProduct₃ 3 (localOperators₃ plaquette 0)) = 46656 := by
  have e : localOperators₃ plaquette 0 =
      (localOperators₃ plaquette 0).take 9 ++ (localOperators₃ plaquette 0).drop 9 :=
    (List.take_append_drop _ _).symm
  rw [e]
  refine (trace_pionProduct₃ (c := 46656) forces_unprimed _ _ (by decide) (by decide)
    (by decide +kernel) unprimedState_mem).trans (by norm_num)

theorem trace_plaquette_one :
    LinearMap.trace ℂ _ (pionProduct₃ 3 (localOperators₃ plaquette 1)) = -15552 := by
  have e : localOperators₃ plaquette 1 =
      (localOperators₃ plaquette 1).take 9 ++ (localOperators₃ plaquette 1).drop 9 :=
    (List.take_append_drop _ _).symm
  rw [e]
  refine (trace_pionProduct₃ (c := -15552) forces_primed _ _ (by decide) (by decide)
    (by decide +kernel) primedState_mem).trans (by norm_num)

theorem trace_plaquette_two :
    LinearMap.trace ℂ _ (pionProduct₃ 3 (localOperators₃ plaquette 2)) = -5184 := by
  have e : localOperators₃ plaquette 2 =
      (localOperators₃ plaquette 2).take 9 ++ (localOperators₃ plaquette 2).drop 9 :=
    (List.take_append_drop _ _).symm
  rw [e]
  refine (trace_pionProduct₃ (c := -5184) forces_unprimed _ _ (by decide) (by decide)
    (by decide +kernel) unprimedState_mem).trans (by norm_num)

theorem trace_plaquette_three :
    LinearMap.trace ℂ _ (pionProduct₃ 3 (localOperators₃ plaquette 3)) = -5184 := by
  have e : localOperators₃ plaquette 3 =
      (localOperators₃ plaquette 3).take 9 ++ (localOperators₃ plaquette 3).drop 9 :=
    (List.take_append_drop _ _).symm
  rw [e]
  refine (trace_pionProduct₃ (c := -5184) forces_primed _ _ (by decide) (by decide)
    (by decide +kernel) primedState_mem).trans (by norm_num)

/-- **A negative weight without baryons for three flavors, after the sum over all hadron states.**
All four sites of the square have baryon number zero. -/
theorem weight₃_plaquette : weight₃ (fun _ ↦ 3) plaquette = -(2 ^ 24 / 3 ^ 17) := by
  rw [weight₃, Fin.prod_univ_four, trace_plaquette_zero, trace_plaquette_one, trace_plaquette_two,
    trace_plaquette_three]
  have : plaquette.length = 36 := by decide
  rw [this]
  norm_num

/-! ### No choice of signs -/

/-- Every operator of a list three times. -/
def cubes (l : List (Fin 6 × Fin 6)) : List (Fin 6 × Fin 6) := l.flatMap fun p ↦ [p, p, p]

theorem prod_cubes (σ : Fin 6 × Fin 6 → ℤˣ) (l : List (Fin 6 × Fin 6)) :
    ((cubes l).map σ).prod = (l.map σ).prod := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    have h : cubes (p :: l) = [p, p, p] ++ cubes l := rfl
    rw [h, List.map_append, List.prod_append, ih]
    simp [Int.units_mul_self]

/-- The statement that the signs `σ` of the pion operators make all traces nonnegative over the
hadron states of a site with `k` quarks of each color. -/
def SignsWork (k : ℕ) (σ : Fin 6 × Fin 6 → ℤˣ) : Prop :=
  ∀ l : List (Fin 6 × Fin 6), (∀ p ∈ l, isPrimed p.1 ≠ isPrimed p.2) →
    0 ≤ (((l.map σ).prod : ℤ) : ℝ) * (LinearMap.trace ℂ _ (pionProduct₃ k l)).re

/-- If the signs work, the sign of a word with trace `c` is the sign of `c`. -/
theorem SignsWork.prod_eq {k : ℕ} {σ : Fin 6 × Fin 6 → ℤˣ} (h : SignsWork k σ) {U : Finset ℕ}
    {β : Bool} {s₀ : ℕ} (hF : Forces k U β s₀) (hmem : Finsupp.single s₀ (1 : ℂ) ∈ siteStates₃ k)
    (l₁ l₂ : List (Fin 6 × Fin 6)) (hpi : ∀ p ∈ cubes l₁ ++ cubes l₂, isPrimed p.1 ≠ isPrimed p.2)
    (hl : ∀ p ∈ cubes l₂, Lowers U β p) (hU : (cubes l₂).length = U.card) (ε : ℤˣ) {n : ℕ}
    (hn : 0 < n)
    (hc : isMultiple s₀ (ε * n) (applyPions₃ (cubes l₁ ++ cubes l₂) [(s₀, 1)]) = true) :
    (l₁.map σ).prod * (l₂.map σ).prod = ε := by
  have h1 := h _ hpi
  rw [trace_pionProduct₃ hF _ _ hl hU hc hmem, List.map_append, List.prod_append, prod_cubes,
    prod_cubes] at h1
  generalize (l₁.map σ).prod * (l₂.map σ).prod = τ at h1 ⊢
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rcases Int.units_eq_one_or τ with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl <;>
    first | rfl | (exfalso; simp at h1; linarith)

/-- No signs of the pion operators work for the baryon number `0`. -/
theorem not_signsWork_three (σ : Fin 6 × Fin 6 → ℤˣ) : ¬ SignsWork 3 σ := by
  intro h
  have h0 := h.prod_eq forces_unprimed unprimedState_mem [(0, 2), (1, 3), (4, 5)]
    [(2, 0), (3, 1), (5, 4)] (by decide) (by decide) (by decide) (1) (n := 46656) (by norm_num)
    (by decide +kernel)
  have h1 := h.prod_eq forces_unprimed unprimedState_mem [(0, 2), (1, 3), (4, 5)]
    [(2, 0), (5, 1), (3, 4)] (by decide) (by decide) (by decide) (-1) (n := 46656) (by norm_num)
    (by decide +kernel)
  have h2 := h.prod_eq forces_unprimed unprimedState_mem [(0, 2), (1, 3), (4, 5)]
    [(3, 0), (2, 1), (5, 4)] (by decide) (by decide) (by decide) (-1) (n := 46656) (by norm_num)
    (by decide +kernel)
  have h3 := h.prod_eq forces_unprimed unprimedState_mem [(0, 2), (1, 3), (4, 5)]
    [(3, 0), (5, 1), (2, 4)] (by decide) (by decide) (by decide) (1) (n := 46656) (by norm_num)
    (by decide +kernel)
  have h4 := h.prod_eq forces_unprimed unprimedState_mem [(0, 2), (1, 3), (4, 5)]
    [(5, 0), (2, 1), (3, 4)] (by decide) (by decide) (by decide) (1) (n := 46656) (by norm_num)
    (by decide +kernel)
  have h5 := h.prod_eq forces_unprimed unprimedState_mem [(0, 2), (1, 3), (4, 5)]
    [(5, 0), (3, 1), (2, 4)] (by decide) (by decide) (by decide) (-1) (n := 46656) (by norm_num)
    (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    at h0 h1 h2 h3 h4 h5
  have hp := congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 h3) h4
  have hq := congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 h2) h5
  refine absurd (hp.symm.trans (Eq.trans ?_ hq)) (by decide)
  refine Units.ext ?_
  push_cast
  ring

/-- No signs of the pion operators work for the baryon number `-1`. -/
theorem not_signsWork_two (σ : Fin 6 × Fin 6 → ℤˣ) : ¬ SignsWork 2 σ := by
  intro h
  have h0 := h.prod_eq forces_two two_mem [(0, 2), (1, 3)]
    [(2, 0), (3, 1)] (by decide) (by decide) (by decide) (1) (n := 1296) (by norm_num)
    (by decide +kernel)
  have h1 := h.prod_eq forces_two two_mem [(0, 3), (1, 5)]
    [(3, 0), (5, 1)] (by decide) (by decide) (by decide) (1) (n := 1296) (by norm_num)
    (by decide +kernel)
  have h2 := h.prod_eq forces_two two_mem [(0, 5), (1, 2)]
    [(5, 0), (2, 1)] (by decide) (by decide) (by decide) (1) (n := 1296) (by norm_num)
    (by decide +kernel)
  have h3 := h.prod_eq forces_two two_mem [(0, 3), (1, 2)]
    [(2, 0), (3, 1)] (by decide) (by decide) (by decide) (-1) (n := 1296) (by norm_num)
    (by decide +kernel)
  have h4 := h.prod_eq forces_two two_mem [(0, 5), (1, 3)]
    [(3, 0), (5, 1)] (by decide) (by decide) (by decide) (-1) (n := 1296) (by norm_num)
    (by decide +kernel)
  have h5 := h.prod_eq forces_two two_mem [(0, 2), (1, 5)]
    [(5, 0), (2, 1)] (by decide) (by decide) (by decide) (-1) (n := 1296) (by norm_num)
    (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    at h0 h1 h2 h3 h4 h5
  have hp := congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 h1) h2
  have hq := congrArg₂ (· * ·) (congrArg₂ (· * ·) h3 h4) h5
  refine absurd (hp.symm.trans (Eq.trans ?_ hq)) (by decide)
  refine Units.ext ?_
  push_cast
  ring

/-- No signs of the pion operators work for the baryon number `1`. -/
theorem not_signsWork_four (σ : Fin 6 × Fin 6 → ℤˣ) : ¬ SignsWork 4 σ := by
  intro h
  have h0 := h.prod_eq forces_four four_mem [(2, 0), (3, 1)]
    [(0, 2), (1, 3)] (by decide) (by decide) (by decide) (1) (n := 1296) (by norm_num)
    (by decide +kernel)
  have h1 := h.prod_eq forces_four four_mem [(3, 0), (5, 1)]
    [(0, 3), (1, 5)] (by decide) (by decide) (by decide) (1) (n := 1296) (by norm_num)
    (by decide +kernel)
  have h2 := h.prod_eq forces_four four_mem [(5, 0), (2, 1)]
    [(0, 5), (1, 2)] (by decide) (by decide) (by decide) (1) (n := 1296) (by norm_num)
    (by decide +kernel)
  have h3 := h.prod_eq forces_four four_mem [(2, 1), (3, 0)]
    [(0, 2), (1, 3)] (by decide) (by decide) (by decide) (-1) (n := 1296) (by norm_num)
    (by decide +kernel)
  have h4 := h.prod_eq forces_four four_mem [(3, 1), (5, 0)]
    [(0, 3), (1, 5)] (by decide) (by decide) (by decide) (-1) (n := 1296) (by norm_num)
    (by decide +kernel)
  have h5 := h.prod_eq forces_four four_mem [(5, 1), (2, 0)]
    [(0, 5), (1, 2)] (by decide) (by decide) (by decide) (-1) (n := 1296) (by norm_num)
    (by decide +kernel)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    at h0 h1 h2 h3 h4 h5
  have hp := congrArg₂ (· * ·) (congrArg₂ (· * ·) h0 h1) h2
  have hq := congrArg₂ (· * ·) (congrArg₂ (· * ·) h3 h4) h5
  refine absurd (hp.symm.trans (Eq.trans ?_ hq)) (by decide)
  refine Units.ext ?_
  push_cast
  ring

/-- **No choice of signs for three flavors.** For the baryon numbers `-1, 0, 1` and all signs `σ`
of the pion operators there is a product of pion operators whose trace over the hadron states of a
site, multiplied by the signs of its factors, is negative. -/
theorem exists_neg_of_signs {k : ℕ} (hk : k = 2 ∨ k = 3 ∨ k = 4) (σ : Fin 6 × Fin 6 → ℤˣ) :
    ∃ l : List (Fin 6 × Fin 6), (∀ p ∈ l, isPrimed p.1 ≠ isPrimed p.2) ∧
      (((l.map σ).prod : ℤ) : ℝ) * (LinearMap.trace ℂ _ (pionProduct₃ k l)).re < 0 := by
  have h : ¬ SignsWork k σ := by
    rcases hk with rfl | rfl | rfl
    exacts [not_signsWork_two σ, not_signsWork_three σ, not_signsWork_four σ]
  unfold SignsWork at h
  push Not at h
  exact h

end LGT.StrongCoupling
