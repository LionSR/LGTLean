/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FactorExploration
import LGTLean.Net.FreeBadChains
import LGTLean.Net.PlaquetteRatio

/-!
# Cells of the gauge theory with matter, and what is behind a surface of good cells

The random clusters of `LGTLean/Net/GroupShell.lean` for a finite abelian group `B` in a box of the
space-time lattice, the direction `2` being time, with `m` steps in a unit of time. A *cell* is a
plaquette in space during a unit of time. It is *good* if

1. the plaquette is closed at all steps of the unit,
2. each of its four links has a closed plaquette in time in this unit,
3. its four links are not open at any step of the unit.

Nothing is asked of the links in time. Cells are neighbours if their coordinates differ by at most
one and one coordinate is the same.

* `LGT.CubicCells.coeff_eq_zero_of_good`: **a chain on open plaquettes whose boundary is on open
  links vanishes on the plaquettes in time between good cells.**
* `LGT.CubicCells.explored`: the plaquettes and links of the bad cells that are joined to the
  outside of the box by a chain of bad cells.
* `LGT.CubicCells.groupFactor_split`: **the factor splits at the boundary of the explored part.**
* `LGT.CubicCells.mean_ratio_le_of_exploration`: **so the influence of the surface of the box on an
  element is at most the probability of a chain of bad cells from the surface to this element.**

This is the counterpart, for the couplings where the dual clusters have an infinite cluster, of the
good shells in `LGTLean/Net/GoodShell.lean`.

This file mentions no quantum model; it belongs in QICLean.
-/

open Finset

noncomputable section

namespace LGT.CubicCells

open GroupClusters GroupChains FactorClusters BadChains

variable {n : Fin 3 → ℕ} {m : ℕ}

/-! ### Cells -/

/-- The cells that a plaquette belongs to. The place of a cell is that of its plaquette in space and
the number of its unit of time. -/
def PlaqCell (m : ℕ) (q : (Fin 3 → ℤ) × Fin 3) (a : Fin 3 → ℤ) : Prop :=
  (a 0 = q.1 0 ∨ q.2 = 0 ∧ a 0 = q.1 0 - 1) ∧ (a 1 = q.1 1 ∨ q.2 = 1 ∧ a 1 = q.1 1 - 1) ∧
    a 2 = (if q.2 = 2 then q.1 2 - 1 else q.1 2) / m

/-- The cells that a link belongs to. -/
def LinkCell (m : ℕ) (q : (Fin 3 → ℤ) × Fin 3) (a : Fin 3 → ℤ) : Prop :=
  (a 0 = q.1 0 ∨ q.2 ≠ 0 ∧ a 0 = q.1 0 - 1) ∧ (a 1 = q.1 1 ∨ q.2 ≠ 1 ∧ a 1 = q.1 1 - 1) ∧
    a 2 = (if q.2 = 2 then q.1 2 else q.1 2 - 1) / m

/-- The cells of a plaquette or a link. -/
def ElemCell (m : ℕ) (e : BoxPlaq n ⊕ BoxLink n) (a : Fin 3 → ℤ) : Prop :=
  e.elim (fun p ↦ PlaqCell m (cellPoint p) a) fun l ↦ LinkCell m (cellPoint l) a

/-- Neighbours. -/
def CellNear (a b : Fin 3 → ℤ) : Prop := (∀ j, |a j - b j| ≤ 1) ∧ ∃ j, a j = b j

theorem CellNear.symm {a b : Fin 3 → ℤ} (h : CellNear a b) : CellNear b a :=
  ⟨fun j ↦ by rw [abs_sub_comm]; exact h.1 j, h.2.imp fun _ h ↦ h.symm⟩

/-- The plaquette at a place is there and closed. -/
def ClosedAt (O : Finset (BoxPlaq n ⊕ BoxLink n)) (q : (Fin 3 → ℤ) × Fin 3) : Prop :=
  ∃ p : BoxPlaq n, cellPoint p = q ∧ .inl p ∉ O

/-- **A good cell.** See the module docstring. -/
structure IsGoodCell (m : ℕ) (a : Fin 3 → ℤ) (O : Finset (BoxPlaq n ⊕ BoxLink n)) : Prop where
  face : ∀ t, a 2 * m < t → t ≤ (a 2 + 1) * m → ClosedAt O (![a 0, a 1, t], 2)
  wall₀ : ∀ s : ℤ, s = 0 ∨ s = 1 →
    ∃ t, a 2 * m ≤ t ∧ t < (a 2 + 1) * m ∧ ClosedAt O (![a 0 + s, a 1, t], 0)
  wall₁ : ∀ s : ℤ, s = 0 ∨ s = 1 →
    ∃ t, a 2 * m ≤ t ∧ t < (a 2 + 1) * m ∧ ClosedAt O (![a 0, a 1 + s, t], 1)
  link : ∀ l : BoxLink n, .inr l ∈ O → l.val.2 ≠ 2 → ¬LinkCell m (cellPoint l) a

variable (n) in
/-- The cells outside of the box, and those at its upper end in time. -/
def outerCell (m : ℕ) : Set (Fin 3 → ℤ) :=
  {a | ¬((0 ≤ a 0 ∧ a 0 < n 0) ∧ (0 ≤ a 1 ∧ a 1 < n 1) ∧ 0 ≤ a 2 ∧ (a 2 + 1) * m < n 2)}

/-- The bad cells; those outside of the box are bad. -/
def IsBad (m : ℕ) (a : Fin 3 → ℤ) (O : Finset (BoxPlaq n ⊕ BoxLink n)) : Prop :=
  a ∈ outerCell n m ∨ ¬IsGoodCell m a O

theorem div_eq_of_unit (hm : 0 < m) {t u : ℤ} (h1 : u * m ≤ t) (h2 : t < (u + 1) * m) :
    t / m = u := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  refine le_antisymm (Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hm').2 h2))
    ((Int.le_ediv_iff_mul_le hm').2 h1)

theorem unit_of_div (hm : 0 < m) (t : ℤ) : t / m * m ≤ t ∧ t < (t / m + 1) * m := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  exact ⟨Int.ediv_mul_le _ hm'.ne', (Int.ediv_lt_iff_lt_mul hm').1 (by omega)⟩

/-- **A cell is a function of its elements.** -/
theorem IsGoodCell.congr (hm : 0 < m) {a : Fin 3 → ℤ} {O A : Finset (BoxPlaq n ⊕ BoxLink n)}
    (h : ∀ e ∈ O, ElemCell m e a → e ∈ A) (hA : IsGoodCell m a A) : IsGoodCell m a O := by
  have key : ∀ q, PlaqCell m q a → ClosedAt A q → ClosedAt O q := fun q hq ⟨p, hp, h1⟩ ↦
    ⟨p, hp, fun h2 ↦ h1 (h _ h2 (by simpa [ElemCell, hp] using hq))⟩
  refine ⟨fun t h1 h2 ↦ key _ ?_ (hA.face t h1 h2), fun s hs ↦ ?_, fun s hs ↦ ?_,
    fun l hl h1 h2 ↦ hA.link l (h _ hl h2) h1 h2⟩
  · refine ⟨.inl rfl, .inl rfl, ?_⟩
    simpa using (div_eq_of_unit hm (by omega) (by omega) : (t - 1) / (m : ℤ) = a 2).symm
  · obtain ⟨t, h1, h2, h3⟩ := hA.wall₀ s hs
    refine ⟨t, h1, h2, key _ ⟨?_, .inl rfl, ?_⟩ h3⟩
    · rcases hs with rfl | rfl <;> simp
    · simpa using (div_eq_of_unit hm h1 h2).symm
  · obtain ⟨t, h1, h2, h3⟩ := hA.wall₁ s hs
    refine ⟨t, h1, h2, key _ ⟨.inl rfl, ?_, ?_⟩ h3⟩
    · rcases hs with rfl | rfl <;> simp
    · simpa using (div_eq_of_unit hm h1 h2).symm

theorem IsBad.congr (hm : 0 < m) {a : Fin 3 → ℤ} {O A : Finset (BoxPlaq n ⊕ BoxLink n)}
    (h : ∀ e ∈ O, ElemCell m e a → e ∈ A) (hO : IsBad m a O) : IsBad m a A :=
  hO.imp_right fun h1 h2 ↦ h1 (h2.congr hm h)

theorem IsBad.mono (hm : 0 < m) {a : Fin 3 → ℤ} {O O' : Finset (BoxPlaq n ⊕ BoxLink n)}
    (h : O ⊆ O') (hO : IsBad m a O) : IsBad m a O' := hO.congr hm fun _ he _ ↦ h he

/-! ### Chains vanish between good cells -/

section Chains

variable {A : Type*} [AddCommGroup A] {O : Finset (BoxPlaq n ⊕ BoxLink n)} {S : BoxPlaq n → A}

/-- A function that is constant in the interior of a unit and zero at one step vanishes. -/
theorem eq_zero_of_unit {s : ℤ → A} {a b t₀ : ℤ} (h : ∀ t, a < t → t < b → s t = s (t - 1))
    (h0 : a ≤ t₀ ∧ t₀ < b) (hs : s t₀ = 0) {t : ℤ} (ht : a ≤ t ∧ t < b) : s t = 0 := by
  have h1 : ∀ k : ℕ, a + k < b → s (a + k) = s a := fun k ↦ by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      push_cast at hk ⊢
      rw [h _ (by omega) (by omega), ← ih (by omega)]
      congr 1
      ring
  have h2 : ∀ t, a ≤ t → t < b → s t = s a := fun t ha hb ↦ by
    have := h1 (t - a).toNat (by omega)
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
  rw [h2 t ht.1 ht.2, ← h2 t₀ h0.1 h0.2, hs]

theorem coeff_eq_zero_of_closedAt (hS : ∀ p, S p ≠ 0 → .inl p ∈ O) {q : (Fin 3 → ℤ) × Fin 3}
    (hq : ClosedAt O q) : coeff S q = 0 := by
  by_contra h
  obtain ⟨p, hp, h1⟩ := exists_of_coeff_ne_zero h
  obtain ⟨p', hp', h2⟩ := hq
  rw [← hp] at hp'
  exact h2 (cellPoint_injective hp' ▸ hS p h1)

variable {e : BoxLink n → A}

/-- **A chain on open plaquettes with its boundary on open links vanishes on a plaquette between
good cells.** -/
theorem coeff_eq_zero_of_good (hm : 0 < m) (hS : ∀ p, S p ≠ 0 → .inl p ∈ O)
    (he : ∀ l, e l ≠ 0 → .inr l ∈ O) (h : OrientedCells.boundary n A S + e = 0)
    {q : (Fin 3 → ℤ) × Fin 3} (hq : ∀ a, PlaqCell m q a → IsGoodCell m a O) : coeff S q = 0 := by
  -- the boundary at a link that is not open
  have hb : ∀ q : (Fin 3 → ℤ) × Fin 3, (∀ l : BoxLink n, cellPoint l = q → .inr l ∉ O) →
      coeff (OrientedCells.boundary n A S) q = 0 := fun q hq ↦ by
    by_contra h1
    obtain ⟨l, hl, h2⟩ := exists_of_coeff_ne_zero h1
    have h3 := congrFun h l
    rw [Pi.add_apply, Pi.zero_apply] at h3
    refine hq l hl (he l fun h4 ↦ h2 ?_)
    rwa [h4, add_zero] at h3
  obtain ⟨x, k⟩ := q
  obtain ⟨x₀, x₁, t, rfl⟩ : ∃ x₀ x₁ t, x = ![x₀, x₁, t] := ⟨x 0, x 1, x 2, (vec_eta x).symm⟩
  obtain ⟨hu1, hu2⟩ := unit_of_div hm t
  have hdiv : ∀ {t' : ℤ}, t / m * m < t' → t' < (t / m + 1) * m → (t' - 1) / (m : ℤ) = t / m :=
    fun h1 h2 ↦ div_eq_of_unit hm (by omega) (by omega)
  fin_cases k
  · -- the normal `0`
    have ha := hq ![x₀, x₁, t / m] ⟨.inl rfl, .inl rfl, rfl⟩
    have ha' := hq ![x₀ - 1, x₁, t / m] ⟨.inr ⟨rfl, rfl⟩, .inl rfl, rfl⟩
    obtain ⟨t₀, h1, h2, h3⟩ := ha.wall₀ 0 (.inl rfl)
    refine eq_zero_of_unit (s := fun t ↦ coeff S (![x₀, x₁, t], 0)) (fun t' h4 h5 ↦ ?_) ⟨h1, h2⟩
      (coeff_eq_zero_of_closedAt hS (by simpa using h3)) ⟨hu1, hu2⟩
    have h6 := hb (![x₀, x₁, t'], 1) fun l hl hlO ↦ ha.link l hlO
      (by rw [show l.val.2 = 1 from (Prod.ext_iff.1 hl).2]; decide)
      (by rw [hl]; exact ⟨.inl rfl, .inl rfl, (hdiv h4 h5).symm⟩)
    rw [OrientedCells.coeff_boundary] at h6
    have h7 := coeff_eq_zero_of_closedAt hS (ha.face t' h4 h5.le)
    have h8 := coeff_eq_zero_of_closedAt hS (ha'.face t' h4 h5.le)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h7 h8
    simp only [show (1 : Fin 3) + 2 = 0 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
      (vec_sub_unit _ _ _).1, (vec_sub_unit _ _ _).2.2, h7, h8, sub_zero, add_zero] at h6
    exact sub_eq_zero.1 h6
  · -- the normal `1`
    have ha := hq ![x₀, x₁, t / m] ⟨.inl rfl, .inl rfl, rfl⟩
    have ha' := hq ![x₀, x₁ - 1, t / m] ⟨.inl rfl, .inr ⟨rfl, rfl⟩, rfl⟩
    obtain ⟨t₀, h1, h2, h3⟩ := ha.wall₁ 0 (.inl rfl)
    refine eq_zero_of_unit (s := fun t ↦ coeff S (![x₀, x₁, t], 1)) (fun t' h4 h5 ↦ ?_) ⟨h1, h2⟩
      (coeff_eq_zero_of_closedAt hS (by simpa using h3)) ⟨hu1, hu2⟩
    have h6 := hb (![x₀, x₁, t'], 0) fun l hl hlO ↦ ha.link l hlO
      (by rw [show l.val.2 = 0 from (Prod.ext_iff.1 hl).2]; decide)
      (by rw [hl]; exact ⟨.inl rfl, .inl rfl, (hdiv h4 h5).symm⟩)
    rw [OrientedCells.coeff_boundary] at h6
    have h7 := coeff_eq_zero_of_closedAt hS (ha.face t' h4 h5.le)
    have h8 := coeff_eq_zero_of_closedAt hS (ha'.face t' h4 h5.le)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h7 h8
    simp only [show (0 : Fin 3) + 2 = 2 from rfl, show (0 : Fin 3) + 1 = 1 from rfl,
      (vec_sub_unit _ _ _).2.1, (vec_sub_unit _ _ _).2.2, h7, h8, sub_zero, zero_add] at h6
    exact (sub_eq_zero.1 h6).symm
  · -- a plaquette in space
    obtain ⟨h1, h2⟩ := unit_of_div hm (t - 1)
    exact coeff_eq_zero_of_closedAt hS
      ((hq ![x₀, x₁, (t - 1) / m] ⟨.inl rfl, .inl rfl, rfl⟩).face t (by simpa using by omega)
        (by simpa using by omega))

end Chains

/-! ### The cells around a link -/

/-- The cells of the plaquettes and of the link at a place. -/
def Around (m : ℕ) (q : (Fin 3 → ℤ) × Fin 3) (a : Fin 3 → ℤ) : Prop :=
  (a 0 = q.1 0 ∨ q.2 ≠ 0 ∧ a 0 = q.1 0 - 1) ∧ (a 1 = q.1 1 ∨ q.2 ≠ 1 ∧ a 1 = q.1 1 - 1) ∧
    (a 2 = q.1 2 / m ∨ q.2 ≠ 2 ∧ a 2 = (q.1 2 - 1) / m)

theorem LinkCell.around {q : (Fin 3 → ℤ) × Fin 3} {a : Fin 3 → ℤ} (h : LinkCell m q a) :
    Around m q a := by
  refine ⟨h.1, h.2.1, ?_⟩
  have h2 := h.2.2
  split_ifs at h2 with h3
  exacts [.inl h2, .inr ⟨h3, h2⟩]

/-- Two consecutive steps are in the same unit or in consecutive units. -/
theorem div_sub_one (hm : 0 < m) (t : ℤ) :
    (t - 1) / (m : ℤ) = t / m ∨ (t - 1) / (m : ℤ) = t / m - 1 := by
  obtain ⟨h1, h2⟩ := unit_of_div hm t
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  by_cases h : t / m * m ≤ t - 1
  · exact .inl (div_eq_of_unit hm h (by omega))
  · refine .inr (div_eq_of_unit hm ?_ ?_)
    · rw [sub_mul, one_mul]; omega
    · rw [sub_add_cancel]; omega

/-- **The cells around a link are neighbours.** -/
theorem Around.near (hm : 0 < m) {q : (Fin 3 → ℤ) × Fin 3} {a b : Fin 3 → ℤ}
    (ha : Around m q a) (hb : Around m q b) : CellNear a b := by
  obtain ⟨x, k⟩ := q
  obtain ⟨a0, a1, a2⟩ := ha
  obtain ⟨b0, b1, b2⟩ := hb
  dsimp only at a0 a1 a2 b0 b1 b2
  have h := div_sub_one hm (x 2)
  refine ⟨fun j ↦ ?_, k, ?_⟩
  · rw [abs_le]
    fin_cases j
    · change -1 ≤ a 0 - b 0 ∧ a 0 - b 0 ≤ 1; omega
    · change -1 ≤ a 1 - b 1 ∧ a 1 - b 1 ≤ 1; omega
    · change -1 ≤ a 2 - b 2 ∧ a 2 - b 2 ≤ 1; omega
  · fin_cases k
    · change a 0 = b 0; simp at a0 b0; omega
    · change a 1 = b 1; simp at a1 b1; omega
    · change a 2 = b 2; simp at a2 b2; omega

/-- The four plaquettes at a link. -/
def PlaqAt (q q' : (Fin 3 → ℤ) × Fin 3) : Prop :=
  q' = (q.1, q.2 + 2) ∨ q' = (q.1 - unit (q.2 + 1), q.2 + 2) ∨
    q' = (q.1 - unit (q.2 + 2), q.2 + 1) ∨ q' = (q.1, q.2 + 1)

theorem PlaqAt.around {q q' : (Fin 3 → ℤ) × Fin 3} (h : PlaqAt q q') {a : Fin 3 → ℤ}
    (ha : PlaqCell m q' a) : Around m q a := by
  obtain ⟨x, k⟩ := q
  obtain ⟨a0, a1, a2⟩ := ha
  unfold Around
  fin_cases k <;> rcases h with rfl | rfl | rfl | rfl <;>
    simp [unit] at a0 a1 a2 ⊢ <;> omega

/-! ### The explored part -/

variable {O : Finset (BoxPlaq n ⊕ BoxLink n)}

/-- The bad cells that are joined to the outside. -/
def OuterBad (m : ℕ) (O : Finset (BoxPlaq n ⊕ BoxLink n)) (a : Fin 3 → ℤ) : Prop :=
  BadReach (IsBad m) CellNear O (outerCell n m) a

open scoped Classical in
/-- **The explored part**: the elements of the bad cells that are joined to the outside. -/
def explored (m : ℕ) (O : Finset (BoxPlaq n ⊕ BoxLink n)) : Finset (BoxPlaq n ⊕ BoxLink n) :=
  univ.filter fun e ↦ ∃ a, OuterBad m O a ∧ ElemCell m e a

theorem mem_explored {e : BoxPlaq n ⊕ BoxLink n} :
    e ∈ explored m O ↔ ∃ a, OuterBad m O a ∧ ElemCell m e a := by simp [explored]

/-- Closing elements that are not explored does not change what is explored. -/
theorem explored_eq (hm : 0 < m) {A : Finset (BoxPlaq n ⊕ BoxLink n)} (h : O ∩ explored m O ⊆ A)
    (hA : A ⊆ O) : explored m A = explored m O := by
  have h1 : ∀ a, OuterBad m O a → IsBad m a A → OuterBad m A a := fun a ha ↦ by
    have hc : ∀ a, OuterBad m O a → IsBad m a A := fun a ha ↦ ha.bad.congr hm fun e he hea ↦
      h (mem_inter.2 ⟨he, mem_explored.2 ⟨a, ha, hea⟩⟩)
    induction ha with
    | start hb _ => exact fun h ↦ .start hb h
    | step h2 hadj _ ih => exact fun h ↦ .step (ih (hc _ h2)) hadj h
  have h2 : ∀ a, OuterBad m A a ↔ OuterBad m O a := fun a ↦
    ⟨fun ha ↦ ha.mono fun _ ↦ IsBad.mono hm hA, fun ha ↦ h1 a ha (ha.bad.congr hm fun e he hea ↦
      h (mem_inter.2 ⟨he, mem_explored.2 ⟨a, ha, hea⟩⟩))⟩
  ext e
  simp only [mem_explored, h2]

/-! ### The factor splits -/

section Split

variable {A : Type*} [AddCommGroup A]

variable (A) in
/-- The chains that open elements span. -/
def spanOf (O : Finset (BoxPlaq n ⊕ BoxLink n)) : AddSubgroup (BoxLink n → A) :=
  openSpan (OrientedCells.boundary n A) {p | .inl p ∈ O} {l | .inr l ∈ O}

theorem mem_spanOf {w : BoxLink n → A} : w ∈ spanOf A O ↔ ∃ (S : BoxPlaq n → A)
    (e : BoxLink n → A), (∀ p, S p ≠ 0 → .inl p ∈ O) ∧ (∀ l, e l ≠ 0 → .inr l ∈ O) ∧
      OrientedCells.boundary n A S + e = w := by
  rw [spanOf, openSpan, AddSubgroup.mem_sup]
  constructor
  · rintro ⟨_, ⟨S, hS, rfl⟩, e, he, rfl⟩
    exact ⟨S, e, fun p hp ↦ by_contra fun h ↦ hp (hS p h), fun l hl ↦ by_contra fun h ↦
      hl (he l h), rfl⟩
  · rintro ⟨S, e, hS, he, rfl⟩
    exact ⟨_, ⟨S, fun p hp ↦ by_contra fun h ↦ hp (hS p h), rfl⟩, e, fun l hl ↦
      by_contra fun h ↦ hl (he l h), rfl⟩

theorem spanOf_union (O O' : Finset (BoxPlaq n ⊕ BoxLink n)) :
    spanOf A (O ∪ O') = spanOf A O ⊔ spanOf A O' := by
  classical
  refine le_antisymm (fun w hw ↦ ?_) (sup_le (fun w hw ↦ ?_) fun w hw ↦ ?_)
  · obtain ⟨S, e, hS, he, rfl⟩ := mem_spanOf.1 hw
    let S₁ : BoxPlaq n → A := fun p ↦ if .inl p ∈ O then S p else 0
    let e₁ : BoxLink n → A := fun l ↦ if .inr l ∈ O then e l else 0
    refine AddSubgroup.mem_sup.2 ⟨_, mem_spanOf.2 ⟨S₁, e₁, fun p hp ↦ ?_, fun l hl ↦ ?_, rfl⟩, _,
      mem_spanOf.2 ⟨S - S₁, e - e₁, fun p hp ↦ ?_, fun l hl ↦ ?_, rfl⟩, ?_⟩
    · by_contra h; exact hp (ite_eq_right h)
    · by_contra h; exact hl (ite_eq_right h)
    · have h1 : .inl p ∉ O := fun h ↦ hp (by simp [S₁, h])
      refine (mem_union.1 (hS p fun h ↦ hp ?_)).resolve_left h1
      simp [S₁, h]
    · have h1 : .inr l ∉ O := fun h ↦ hl (by simp [e₁, h])
      refine (mem_union.1 (he l fun h ↦ hl ?_)).resolve_left h1
      simp [e₁, h]
    · rw [map_sub]
      abel
  · obtain ⟨S, e, hS, he, rfl⟩ := mem_spanOf.1 hw
    exact mem_spanOf.2 ⟨S, e, fun p h ↦ mem_union_left _ (hS p h),
      fun l h ↦ mem_union_left _ (he l h), rfl⟩
  · obtain ⟨S, e, hS, he, rfl⟩ := mem_spanOf.1 hw
    exact mem_spanOf.2 ⟨S, e, fun p h ↦ mem_union_right _ (hS p h),
      fun l h ↦ mem_union_right _ (he l h), rfl⟩

/-- **The explored part and the rest span chains that have only zero in common.** -/
theorem disjoint_spanOf (hm : 0 < m) (O : Finset (BoxPlaq n ⊕ BoxLink n)) :
    Disjoint (spanOf A (O \ explored m O)) (spanOf A (O ∩ explored m O)) := by
  classical
  rw [AddSubgroup.disjoint_def]
  intro w hw₁ hw₂
  obtain ⟨S₁, e₁, hS₁, he₁, h₁⟩ := mem_spanOf.1 hw₁
  obtain ⟨S₂, e₂, hS₂, he₂, h₂⟩ := mem_spanOf.1 hw₂
  have hS : ∀ p, (S₂ - S₁) p ≠ 0 → .inl p ∈ O := fun p hp ↦ by
    by_contra h
    have h3 : S₁ p = 0 := by_contra fun g ↦ h (mem_sdiff.1 (hS₁ p g)).1
    have h4 : S₂ p = 0 := by_contra fun g ↦ h (mem_inter.1 (hS₂ p g)).1
    exact hp (by rw [Pi.sub_apply, h3, h4, sub_zero])
  have he : ∀ l, (e₂ - e₁) l ≠ 0 → .inr l ∈ O := fun l hl ↦ by
    by_contra h
    have h3 : e₁ l = 0 := by_contra fun g ↦ h (mem_sdiff.1 (he₁ l g)).1
    have h4 : e₂ l = 0 := by_contra fun g ↦ h (mem_inter.1 (he₂ l g)).1
    exact hl (by rw [Pi.sub_apply, h3, h4, sub_zero])
  have h0 : OrientedCells.boundary n A (S₂ - S₁) + (e₂ - e₁) = 0 := by
    rw [map_sub, sub_add_sub_comm, h₁, h₂, sub_self]
  -- a plaquette of the chain has a bad cell
  have hbad : ∀ p, (S₂ - S₁) p ≠ 0 → ∃ a, PlaqCell m (cellPoint p) a ∧ IsBad m a O := fun p hp ↦ by
    by_contra! h
    refine hp ?_
    rw [← coeff_cellPoint (S₂ - S₁) p]
    exact coeff_eq_zero_of_good hm hS he h0 fun a ha ↦ by_contra fun g ↦ h a ha (.inr g)
  rw [← h₂]
  funext l
  rw [Pi.zero_apply]
  -- the elements at the link are all explored, or none of them
  have key : (∀ q, PlaqAt (cellPoint l) q → coeff S₂ q = coeff (S₂ - S₁) q) ∧
      e₂ l = (e₂ - e₁) l ∨ (∀ q, PlaqAt (cellPoint l) q → coeff S₂ q = 0) ∧ e₂ l = 0 := by
    by_cases hC : ∃ a, OuterBad m O a ∧ Around m (cellPoint l) a
    · obtain ⟨a, ha, hal⟩ := hC
      have hjoin : ∀ b, Around m (cellPoint l) b → IsBad m b O → OuterBad m O b :=
        fun b hb hB ↦ .step ha (hal.near hm hb) hB
      refine .inl ⟨fun q hq ↦ ?_, ?_⟩
      · suffices h : coeff S₁ q = 0 by
          have h3 : coeff S₂ q - coeff S₁ q = coeff (S₂ - S₁) q := by
            simp only [coeff, ← sum_sub_distrib, Pi.sub_apply]
            exact sum_congr rfl fun p _ ↦ by split_ifs <;> simp
          rw [← h3, h, sub_zero]
        by_contra h
        obtain ⟨p, rfl, h3⟩ := exists_of_coeff_ne_zero h
        have h4 := (mem_sdiff.1 (hS₁ p h3)).2
        have h5 : S₂ p = 0 := by_contra fun g ↦ h4 (mem_inter.1 (hS₂ p g)).2
        obtain ⟨b, hb, hB⟩ := hbad p (by rw [Pi.sub_apply, h5, zero_sub]; exact neg_ne_zero.2 h3)
        exact h4 (mem_explored.2 ⟨b, hjoin b (hq.around hb) hB, hb⟩)
      · suffices h : e₁ l = 0 by rw [Pi.sub_apply, h, sub_zero]
        by_contra h
        obtain ⟨h3, h4⟩ := mem_sdiff.1 (he₁ l h)
        by_cases hl : l.val.2 = 2
        · refine h4 (mem_explored.2 ⟨a, ha, hal.1, hal.2.1, ?_⟩)
          have hl' : (cellPoint l).2 = 2 := hl
          rw [ite_eq_left hl']
          exact hal.2.2.resolve_right fun g ↦ g.1 hl'
        · let b : Fin 3 → ℤ := ![(cellPoint l).1 0, (cellPoint l).1 1, ((cellPoint l).1 2 - 1) / m]
          have hb : LinkCell m (cellPoint l) b := by
            refine ⟨.inl rfl, .inl rfl, ?_⟩
            rw [ite_eq_right (show ¬(cellPoint l).2 = 2 from hl)]
            rfl
          exact h4 (mem_explored.2 ⟨b, hjoin b hb.around (.inr fun g ↦ g.link l h3 hl hb), hb⟩)
    · push Not at hC
      refine .inr ⟨fun q hq ↦ ?_, ?_⟩
      · by_contra h
        obtain ⟨p, rfl, h3⟩ := exists_of_coeff_ne_zero h
        obtain ⟨a, ha, hap⟩ := mem_explored.1 (mem_inter.1 (hS₂ p h3)).2
        exact hC a ha (hq.around hap)
      · by_contra h
        obtain ⟨a, ha, hal⟩ := mem_explored.1 (mem_inter.1 (he₂ l h)).2
        exact hC a ha (LinkCell.around hal)
  have hbd : ∀ S : BoxPlaq n → A, OrientedCells.boundary n A S l =
      coeff (OrientedCells.boundary n A S) ((cellPoint l).1, (cellPoint l).2) := fun S ↦
    (coeff_cellPoint _ l).symm
  rw [Pi.add_apply, hbd, OrientedCells.coeff_boundary]
  rcases key with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · rw [h3 _ (.inl rfl), h3 _ (.inr (.inl rfl)), h3 _ (.inr (.inr (.inl rfl))),
      h3 _ (.inr (.inr (.inr rfl))), h4, ← OrientedCells.coeff_boundary, ← hbd]
    exact congrFun h0 l
  · rw [h3 _ (.inl rfl), h3 _ (.inr (.inl rfl)), h3 _ (.inr (.inr (.inl rfl))),
      h3 _ (.inr (.inr (.inr rfl))), h4]
    simp

theorem card_sup_of_disjoint {X : Type*} [AddCommGroup X] {H K : AddSubgroup X}
    (h : Disjoint H K) : Nat.card (H ⊔ K : AddSubgroup X) = Nat.card H * Nat.card K := by
  rw [← Nat.card_prod]
  symm
  refine Nat.card_congr (Equiv.ofBijective (fun x : H × K ↦
    (⟨x.1 + x.2, AddSubgroup.add_mem_sup x.1.property x.2.property⟩ : (H ⊔ K : AddSubgroup X)))
      ⟨fun x y hxy ↦ AddSubgroup.add_injective_of_disjoint h (Subtype.ext_iff.1 hxy), fun z ↦ ?_⟩)
  obtain ⟨y, hy, z', hz, h1⟩ := AddSubgroup.mem_sup.1 z.property
  exact ⟨(⟨y, hy⟩, ⟨z', hz⟩), Subtype.ext h1⟩

end Split

variable {B : Type*} [AddCommGroup B] [Finite B]

/-- The factor is the inverse of the number of the spanned chains. -/
theorem groupFactor_mul_card (O : Finset (BoxPlaq n ⊕ BoxLink n)) :
    groupFactor n B O * Nat.card (spanOf (AddChar B ℂ) O) =
      Nat.card (BoxLink n → AddChar B ℂ) := by
  have h1 : groupFactor n B O = Nat.card (annihilator (spanOf (AddChar B ℂ) O)) := by
    refine congrArg (Nat.cast (R := ℝ)) (Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_))
    exact mem_solutions_iff_annihilator
  rw [h1]
  exact_mod_cast card_annihilator_mul (spanOf (AddChar B ℂ) O)

/-- **The factor splits at the boundary of the explored part.** -/
theorem groupFactor_split (hm : 0 < m) (O : Finset (BoxPlaq n ⊕ BoxLink n)) :
    groupFactor n B O * groupFactor n B ∅ =
      groupFactor n B (O \ explored m O) * groupFactor n B (O ∩ explored m O) := by
  have h1 := card_sup_of_disjoint (disjoint_spanOf (A := AddChar B ℂ) hm O)
  rw [← spanOf_union, sdiff_union_inter] at h1
  have h2 := groupFactor_mul_card (B := B) O
  have h3 := groupFactor_mul_card (B := B) (O \ explored m O)
  have h4 := groupFactor_mul_card (B := B) (O ∩ explored m O)
  have h5 := groupFactor_mul_card (n := n) (B := B) ∅
  have h6 : Nat.card (spanOf (AddChar B ℂ) (∅ : Finset (BoxPlaq n ⊕ BoxLink n))) = 1 := by
    rw [AddSubgroup.card_eq_one, AddSubgroup.eq_bot_iff_forall]
    intro w hw
    obtain ⟨S, e, hS, he, rfl⟩ := mem_spanOf.1 hw
    have hS0 : S = 0 := funext fun p ↦ by_contra fun h ↦ notMem_empty _ (hS p h)
    have he0 : e = 0 := funext fun l ↦ by_contra fun h ↦ notMem_empty _ (he l h)
    rw [hS0, he0, map_zero, add_zero]
  rw [h6, Nat.cast_one, mul_one] at h5
  rw [h1, Nat.cast_mul] at h2
  have hc : ∀ O : Finset (BoxPlaq n ⊕ BoxLink n),
      (Nat.card (spanOf (AddChar B ℂ) O) : ℝ) ≠ 0 := fun O ↦ Nat.cast_ne_zero.2 Nat.card_pos.ne'
  refine mul_right_cancel₀ (mul_ne_zero (hc (O \ explored m O)) (hc (O ∩ explored m O))) ?_
  rw [h5]
  linear_combination (Nat.card (BoxLink n → AddChar B ℂ) : ℝ) * h2 -
    groupFactor n B (O ∩ explored m O) * Nat.card (spanOf (AddChar B ℂ) (O ∩ explored m O)) * h3 -
      Nat.card (BoxLink n → AddChar B ℂ) * h4

/-! ### The influence of the surface -/

/-- **A chain of bad cells from the outside comes to a cell of the element or next to it.** -/
def IsNearOuter (m : ℕ) (x : BoxPlaq n ⊕ BoxLink n) (O : Finset (BoxPlaq n ⊕ BoxLink n)) : Prop :=
  ∃ a b, OuterBad m O a ∧ ElemCell m x b ∧ (a = b ∨ CellNear a b)

/-- Else one more element is not seen by the exploration. -/
theorem explored_insert (hm : 0 < m) {x : BoxPlaq n ⊕ BoxLink n} (h : ¬IsNearOuter m x O) :
    x ∉ explored m O ∧ explored m (insert x O) = explored m O := by
  have h1 : ∀ a, OuterBad m (insert x O) a → OuterBad m O a := fun a ha ↦ by
    have hc : ∀ a, ¬ElemCell m x a → IsBad m a (insert x O) → IsBad m a O := fun a ha h ↦
      h.congr hm fun e he hea ↦ (mem_insert.1 he).resolve_left fun g ↦ ha (by rw [← g]; exact hea)
    induction ha with
    | start hb _ => exact .start hb (.inl hb)
    | step _ hadj hB ih => exact .step ih hadj (hc _ (fun g ↦ h ⟨_, _, ih, g, .inr hadj⟩) hB)
  have h2 : x ∉ explored m (insert x O) := fun g ↦ by
    obtain ⟨a, ha, hxa⟩ := mem_explored.1 g
    exact h ⟨a, a, h1 a ha, hxa, .inl rfl⟩
  have h3 := explored_eq hm (O := insert x O) (A := O) (fun e he ↦ by
    obtain ⟨h4, h5⟩ := mem_inter.1 he
    exact (mem_insert.1 h4).resolve_left fun g ↦ h2 (g ▸ h5)) (subset_insert _ _)
  exact ⟨h3 ▸ h2, h3.symm⟩

theorem ratio_eq_of_not_near (hm : 0 < m) {x : BoxPlaq n ⊕ BoxLink n} (h : ¬IsNearOuter m x O) :
    ratio (groupFactor n B) x O = ratio (groupFactor n B) x (O \ explored m O) := by
  obtain ⟨h1, h2⟩ := explored_insert hm h
  have h3 := groupFactor_split (B := B) hm O
  have h4 := groupFactor_split (B := B) hm (insert x O)
  rw [h2, insert_sdiff_of_notMem _ h1, insert_inter_of_notMem h1] at h4
  have hc := fun O : Finset (BoxPlaq n ⊕ BoxLink n) ↦ ((groupFactor n B).pos O).ne'
  rw [ratio, ratio, div_eq_div_iff (hc _) (hc _)]
  refine mul_right_cancel₀ (mul_ne_zero (hc ∅) (hc (O ∩ explored m O))) ?_
  linear_combination groupFactor n B (O \ explored m O) * groupFactor n B (O ∩ explored m O) * h4 -
    groupFactor n B (insert x (O \ explored m O)) * groupFactor n B (O ∩ explored m O) * h3

/-- The links in the surface are always explored. -/
theorem mem_explored_of_isBoundary (hm : 0 < m) {l : BoxLink n} (h : IsBoundary l) :
    .inr l ∈ explored m O := by
  suffices h1 : ∃ a ∈ outerCell n m, LinkCell m (cellPoint l) a by
    obtain ⟨a, ha, hl⟩ := h1
    exact mem_explored.2 ⟨a, .start ha (.inl ha), hl⟩
  obtain ⟨j, hj, h⟩ := h
  set q := cellPoint l with hq
  have hq2 : q.2 = l.val.2 := rfl
  have hqj : ∀ j, q.1 j = ((l.val.1 j : ℕ) : ℤ) := fun _ ↦ rfl
  rw [← hq2] at hj
  obtain ⟨t, ht⟩ : ∃ t, t = (if q.2 = 2 then q.1 2 else q.1 2 - 1) / (m : ℤ) := ⟨_, rfl⟩
  have hj2 : j = 2 → ¬(0 ≤ t ∧ (t + 1) * m < n 2) := fun h2 h3 ↦ by
    subst h2
    rw [ite_eq_right hj.symm, hqj] at ht
    obtain ⟨h4, h5⟩ := unit_of_div hm (((l.val.1 2 : ℕ) : ℤ) - 1)
    rw [← ht] at h4 h5
    have h6 := mul_nonneg h3.1 (Nat.cast_nonneg (α := ℤ) m)
    rcases h with h | h <;> rw [h] at h4 h5
    · push_cast at h4; omega
    · omega
  by_cases h0 : j = 0 ∧ (l.val.1 0 : ℕ) = 0
  · refine ⟨![q.1 0 - 1, q.1 1, t], fun h1 ↦ ?_, .inr ⟨h0.1 ▸ hj.symm, rfl⟩, .inl rfl, ht⟩
    have h2 : (0 : ℤ) ≤ q.1 0 - 1 := h1.1.1
    rw [hqj, h0.2] at h2
    simp at h2
  by_cases h1 : j = 1 ∧ (l.val.1 1 : ℕ) = 0
  · refine ⟨![q.1 0, q.1 1 - 1, t], fun h2 ↦ ?_, .inl rfl, .inr ⟨h1.1 ▸ hj.symm, rfl⟩, ht⟩
    have h3 : (0 : ℤ) ≤ q.1 1 - 1 := h2.2.1.1
    rw [hqj, h1.2] at h3
    simp at h3
  refine ⟨![q.1 0, q.1 1, t], fun h2 ↦ ?_, .inl rfl, .inl rfl, ht⟩
  have h3 : q.1 0 < n 0 := h2.1.2
  have h4 : q.1 1 < n 1 := h2.2.1.2
  have h5 : 0 ≤ t ∧ (t + 1) * m < n 2 := h2.2.2
  rw [hqj] at h3 h4
  fin_cases j
  · simp at h h0; omega
  · simp at h h1; omega
  · exact hj2 rfl h5

open scoped Classical in
/-- **The influence of the surface of the box on an element.** `p'` differs from `p` at the links in
the surface only. -/
theorem mean_ratio_le_of_exploration (hm : 0 < m) {p p' : BoxPlaq n ⊕ BoxLink n → ℝ}
    (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p' e ≤ 1) (hpp : ∀ e, p e ≤ p' e)
    (hS : ∀ e, (∀ l, e = .inr l → ¬IsBoundary l) → p' e = p e) (x : BoxPlaq n ⊕ BoxLink n) :
    mean (groupFactor n B) p' (ratio (groupFactor n B) x) ≤
      mean (groupFactor n B) p (ratio (groupFactor n B) x) +
        mean (groupFactor n B) p' fun O ↦ if IsNearOuter m x O then 1 else 0 :=
  mean_le_add_of_exploration hp hp1 hpp (ratio_nonneg x) (ratio_le_one x) (ratio_mono x)
    (T := explored m) (fun _ _ h hA ↦ explored_eq hm h hA) (groupFactor_split hm)
      (fun _ e he ↦ hS e fun _ hl hb ↦ he (hl ▸ mem_explored_of_isBoundary hm hb))
        fun _ h ↦ ratio_eq_of_not_near hm h

end LGT.CubicCells
