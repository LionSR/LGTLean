/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Elementary
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.CharP.Two

/-!
# The contours of a set of cells on a torus

The cells are the points of the torus `(ℤ/L)³`, and a *face* `(x, i)` is between the cells `x` and
`x + e_i`. A *field* is a function of the faces with values in `ℤ₂`. It is *without flux* if its sum
around every square of four cells vanishes. Two faces are neighbours in the graph
`LGT.ContourField.faceGraph` if they belong to one square.

Let `X` be a set of cells. A *contour* is a connected component, in this graph, of the set of the
faces between `X` and its complement (`LGT.ContourField.contours`).

* `LGT.ContourField.exists_potential`: a field without flux that vanishes near two planes is a
  gradient.
* `LGT.ContourField.exists_potential_of_connected`: **the field of a connected set of `k` faces,
  `2 k ≤ L`, if it has no flux, is the gradient of a function that vanishes at a distance of more
  than `2 k` from these faces.**
* `LGT.ContourField.exists_decomposition`: **if all contours of `X` have at most `L/2` faces, then
  the indicator of `X` is a constant plus the sum of the potentials of the contours**, in `ℤ₂`.

So there is one kind of cells outside of all contours. No statement on inner and outer sides or on
nested contours is needed.

The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Relation

noncomputable section

namespace LGT.ContourField

variable {L : ℕ} [NeZero L]

/-- The faces: `(x, i)` is between `x` and `x + e_i`. -/
abbrev Face (L : ℕ) : Type := TorusSite 3 L × Fin 3

omit [NeZero L] in
theorem add_torusUnit_self (x : TorusSite 3 L) (i : Fin 3) :
    (x + torusUnit i : TorusSite 3 L) i = x i + 1 := by
  simp [torusUnit]

omit [NeZero L] in
theorem add_torusUnit_ne (x : TorusSite 3 L) {i j : Fin 3} (h : j ≠ i) :
    (x + torusUnit i : TorusSite 3 L) j = x j := by
  simp [torusUnit, h]

/-- The sum around every square vanishes. -/
def FluxFree (f : Face L → ZMod 2) : Prop :=
  ∀ x i j, f (x, i) + f (x + torusUnit i, j) + f (x + torusUnit j, i) + f (x, j) = 0

/-- The gradient of a function of the cells. -/
def grad (ψ : TorusSite 3 L → ZMod 2) (e : Face L) : ZMod 2 := ψ e.1 + ψ (e.1 + torusUnit e.2)

omit [NeZero L] in
theorem fluxFree_grad (ψ : TorusSite 3 L → ZMod 2) : FluxFree (grad ψ) := by
  intro x i j
  simp only [grad]
  rw [add_right_comm x (torusUnit i) (torusUnit j)]
  linear_combination CharTwo.add_self_eq_zero (ψ x) +
    CharTwo.add_self_eq_zero (ψ (x + torusUnit i)) +
    CharTwo.add_self_eq_zero (ψ (x + torusUnit j)) +
    CharTwo.add_self_eq_zero (ψ (x + torusUnit j + torusUnit i))

/-- A function without gradient is constant. -/
theorem eq_of_grad_eq_zero {ψ : TorusSite 3 L → ZMod 2} (h : ∀ e,
    grad ψ e = 0) (x y : TorusSite 3 L) :
    ψ x = ψ y := by
  have h1 : ∀ x i, ψ (x + torusUnit i) = ψ x := fun x i ↦ (CharTwo.add_eq_zero.1 (h (x, i))).symm
  have h2 : ∀ x i (n : ℕ), ψ (x + n • torusUnit i) = ψ x := fun x i n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, ← add_assoc, h1, ih]
  have h3 : ∀ x : TorusSite 3 L, ψ x = ψ 0 := fun x ↦ by
    have h4 : x = 0 + (x 0).val • torusUnit 0 + (x 1).val • torusUnit 1 +
        (x 2).val • torusUnit 2 := by
      funext k
      fin_cases k <;> simp [torusUnit, -ZMod.natCast_val, ZMod.natCast_zmod_val]
    rw [h4, h2, h2, h2]
  rw [h3 x, h3 y]

/-! ### Potentials -/

/-- The sum of a field along the first direction. -/
def lineSum (f : Face L → ZMod 2) (x : TorusSite 3 L) (m : ℕ) : ZMod 2 :=
  ∑ j ∈ range m, f (x + j • torusUnit 0, 0)

omit [NeZero L] in
theorem lineSum_succ (f : Face L → ZMod 2) (x : TorusSite 3 L) (m : ℕ) :
    lineSum f x (m + 1) = f (x, 0) + lineSum f (x + torusUnit 0) m := by
  rw [lineSum, sum_range_succ', add_comm, zero_nsmul, add_zero, lineSum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [succ_nsmul', add_assoc]

omit [NeZero L] in
/-- Two neighbouring lines. -/
theorem lineSum_add {f : Face L → ZMod 2} (hf : FluxFree f) (x : TorusSite 3 L) (i : Fin 3)
    (m : ℕ) :
    lineSum f x m + lineSum f (x + torusUnit i) m = f (x, i) + f (x + m • torusUnit 0, i) := by
  induction m with
  | zero => simp [lineSum, CharTwo.add_self_eq_zero]
  | succ m ih =>
    have h1 := hf (x + m • torusUnit 0 : TorusSite 3 L) 0 i
    have h2 : x + torusUnit i + m • torusUnit 0 = x + m • torusUnit 0 + torusUnit i :=
      add_right_comm _ _ _
    have h3 : x + (m + 1) • torusUnit 0 = x + m • torusUnit 0 + torusUnit 0 := by
      rw [succ_nsmul, add_assoc]
    have h4 : ∀ x, lineSum f x (m + 1) = lineSum f x m + f (x + m • torusUnit 0, 0) := fun x ↦
      sum_range_succ _ _
    rw [h4, h4, h2, h3]
    linear_combination ih + h1 - CharTwo.add_self_eq_zero (f (x + m • torusUnit 0 + torusUnit 0, i))

omit [NeZero L] in
theorem line_zero (x : TorusSite 3 L) (m : ℕ) :
    (x + m • torusUnit 0 : TorusSite 3 L) 0 = x 0 + m := by
  simp [torusUnit]

omit [NeZero L] in
theorem line_ne (x : TorusSite 3 L) (m : ℕ) {c : Fin 3} (hc : c ≠ 0) :
    (x + m • torusUnit 0 : TorusSite 3 L) c = x c := by
  simp [torusUnit, hc]

omit [NeZero L] in
theorem line_period (x : TorusSite 3 L) : x + L • torusUnit 0 = x := by
  funext c
  by_cases hc : c = 0
  · subst hc; rw [line_zero, ZMod.natCast_self, add_zero]
  · exact line_ne x L hc

/-- **A potential.** The field vanishes on the faces that begin in the plane `x 0 = h₀`, and on
those of the direction `0` in the plane `x 1 = h₁`. -/
theorem exists_potential {f : Face L → ZMod 2} (hf : FluxFree f) {h₀ h₁ : ZMod L}
    (H₀ : ∀ x i, x 0 = h₀ → f (x, i) = 0) (H₁ : ∀ x : TorusSite 3 L, x 1 = h₁ → f (x, 0) = 0) :
    grad (fun x ↦ lineSum f x (h₀ - x 0).val) = f := by
  have hL : 0 < L := NeZero.pos L
  -- the sum along a closed line vanishes
  have hcirc : ∀ x, lineSum f x L = 0 := fun x ↦ by
    have h1 : ∀ x, lineSum f (x + torusUnit 1) L = lineSum f x L := fun x ↦ by
      have h2 := lineSum_add hf x 1 L
      rw [line_period, CharTwo.add_self_eq_zero] at h2
      exact (CharTwo.add_eq_zero.1 h2).symm
    have h2 : ∀ (n : ℕ) x, lineSum f (x + n • torusUnit 1) L = lineSum f x L := fun n x ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [succ_nsmul, ← add_assoc, h1, ih]
    rw [← h2 (h₁ - x 1).val x]
    refine sum_eq_zero fun j _ ↦ H₁ _ ?_
    rw [line_ne _ _ (by decide : (1 : Fin 3) ≠ 0)]
    simp [torusUnit, -ZMod.natCast_val, ZMod.natCast_zmod_val]
  funext ⟨x, i⟩
  simp only [grad]
  by_cases hi : i = 0
  · subst hi
    rw [add_torusUnit_self]
    by_cases hx : x 0 = h₀
    · have h1 : (h₀ - (x 0 + 1)).val = L - 1 := by
        have h2 : h₀ - (x 0 + 1) = ((L - 1 : ℕ) : ZMod L) := by
          rw [Nat.cast_sub hL, ZMod.natCast_self, hx]
          push_cast
          ring
        rw [h2, ZMod.val_cast_of_lt (by omega)]
      have h2 := lineSum_succ f x (L - 1)
      rw [Nat.sub_add_cancel hL, hcirc, H₀ x 0 hx, zero_add] at h2
      have h3 : (h₀ - x 0).val = 0 := by rw [hx, sub_self, ZMod.val_zero]
      have h4 : lineSum f x 0 = 0 := by simp [lineSum]
      rw [h1, h3, h4, ← h2, H₀ x 0 hx, add_zero]
    · have h0 : h₀ - x 0 ≠ 0 := sub_ne_zero.2 (Ne.symm hx)
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ((ZMod.val_ne_zero _).2 h0)
      have hmL : m + 1 < L := by
        have := ZMod.val_lt (h₀ - x 0)
        omega
      have h1 : (h₀ - (x 0 + 1)).val = m := by
        have h2 : h₀ - (x 0 + 1) = (m : ZMod L) := by
          have h3 : h₀ - x 0 = ((m + 1 : ℕ) : ZMod L) := by
            rw [← Nat.succ_eq_add_one, ← hm, ZMod.natCast_zmod_val]
          push_cast at h3
          linear_combination h3
        rw [h2, ZMod.val_cast_of_lt (by omega)]
      rw [h1, hm, Nat.succ_eq_add_one, lineSum_succ]
      linear_combination CharTwo.add_self_eq_zero (lineSum f (x + torusUnit 0) m)
  · rw [add_torusUnit_ne x (Ne.symm hi), lineSum_add hf]
    rw [H₀ (x + (h₀ - x 0).val • torusUnit 0) i (by rw [line_zero, ZMod.natCast_zmod_val]; ring),
      add_zero]

/-! ### The graph of the faces -/

/-- The faces of a square. -/
def square (x : TorusSite 3 L) (i j : Fin 3) : Finset (Face L) :=
  {(x, i), (x + torusUnit i, j), (x + torusUnit j, i), (x, j)}

/-- Two faces are neighbours if they belong to one square. -/
def faceGraph (L : ℕ) [NeZero L] : SimpleGraph (Face L) where
  Adj a b := a ≠ b ∧ ∃ x i j, a ∈ square x i j ∧ b ∈ square x i j
  symm := ⟨fun _ _ ⟨h, x, i, j, h1, h2⟩ ↦ ⟨h.symm, x, i, j, h2, h1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem natAbs_one_le : ((1 : ZMod L).valMinAbs).natAbs ≤ 1 := by
  have h := ZMod.natAbs_valMinAbs_le (1 : ZMod L)
  rcases Nat.lt_or_ge L 2 with h1 | h1
  · omega
  · rw [ZMod.valMinAbs_natAbs_eq_min]
    have : Fact (1 < L) := ⟨h1⟩
    exact (min_le_left _ _).trans (ZMod.val_one L).le

omit [NeZero L] in
theorem natAbs_sub_le {a b c : ZMod L} : (a - c).valMinAbs.natAbs ≤
    (a - b).valMinAbs.natAbs + (b - c).valMinAbs.natAbs := by
  have h := (ZMod.natAbs_valMinAbs_add_le (a - b) (b - c)).trans (Int.natAbs_add_le _ _)
  rwa [sub_add_sub_cancel] at h

/-- Neighbouring faces begin at cells with a distance of at most one. -/
theorem natAbs_sub_le_of_adj {a b : Face L} (h : (faceGraph L).Adj a b) (c : Fin 3) :
    (a.1 c - b.1 c).valMinAbs.natAbs ≤ 1 := by
  obtain ⟨-, x, i, j, ha, hb⟩ := h
  -- both cells are `x`, or `x` and a step
  have h1 : ∀ a ∈ square x i j, a.1 c = x c ∨ a.1 c = x c + 1 := fun a ha ↦ by
    have h2 : ∀ k, (x + torusUnit k : TorusSite 3 L) c = x c ∨
        (x + torusUnit k : TorusSite 3 L) c = x c + 1 :=
        fun k ↦ by
      by_cases hk : c = k
      · subst hk; exact .inr (add_torusUnit_self x c)
      · exact .inl (add_torusUnit_ne x hk)
    simp only [square, mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    exacts [.inl rfl, h2 i, h2 j, .inl rfl]
  have hone := natAbs_one_le (L := L)
  rcases h1 a ha with h2 | h2 <;> rcases h1 b hb with h3 | h3 <;> rw [h2, h3]
  · simp
  · rw [sub_add_cancel_left, ZMod.natAbs_valMinAbs_neg]; exact hone
  · rw [add_sub_cancel_left]; exact hone
  · simp

/-- A connected set of `k` faces is in a box. -/
theorem natAbs_sub_lt_of_connected {γ : Finset (Face L)}
    (hγ : ((faceGraph L).induce (γ : Set (Face L))).Connected) {a b : Face L} (ha : a ∈ γ)
    (hb : b ∈ γ) (c : Fin 3) : (b.1 c - a.1 c).valMinAbs.natAbs < #γ := by
  classical
  obtain ⟨p, hp⟩ := (hγ.preconnected ⟨a, ha⟩ ⟨b, hb⟩).exists_isPath
  have h1 : p.length < #γ := by
    have h2 := hp.length_lt
    simpa using h2
  have key : ∀ (u v : (γ : Set (Face L))) (p : ((faceGraph L).induce (γ : Set (Face L))).Walk u v),
      (v.val.1 c - u.val.1 c).valMinAbs.natAbs ≤ p.length := fun u v p ↦ by
    induction p with
    | nil => simp
    | @cons u v w h p ih =>
      have h2 := natAbs_sub_le_of_adj (SimpleGraph.Adj.symm h : (faceGraph L).Adj v.val u.val) c
      have h3 := natAbs_sub_le (a := w.val.1 c) (b := v.val.1 c) (c := u.val.1 c)
      rw [SimpleGraph.Walk.length_cons]
      exact h3.trans (Nat.add_le_add ih h2)
  exact lt_of_le_of_lt (key _ _ p) h1

open scoped Classical in
/-- The field of a set of faces. -/
def fieldOf (γ : Finset (Face L)) (e : Face L) : ZMod 2 := if e ∈ γ then 1 else 0

/-- **The potential of a small connected set of faces without flux.** -/
theorem exists_potential_of_connected {γ : Finset (Face L)}
    (hγ : ((faceGraph L).induce (γ : Set (Face L))).Connected) (hf : FluxFree (fieldOf γ))
    (hL : 2 * #γ ≤ L) : ∃ ψ : TorusSite 3 L → ZMod 2, grad ψ = fieldOf γ ∧
      ∀ x, ψ x ≠ 0 → ∀ a ∈ γ, ∀ c, (x c - a.1 c).valMinAbs.natAbs ≤ 2 * #γ := by
  classical
  obtain ⟨⟨a, ha⟩⟩ := hγ.nonempty
  have ha : a ∈ γ := ha
  set k := #γ with hk
  have hk0 : 0 < k := card_pos.2 ⟨a, ha⟩
  have hdist : ∀ b ∈ γ, ∀ c, (b.1 c - a.1 c).valMinAbs.natAbs < k := fun b hb c ↦
    natAbs_sub_lt_of_connected hγ ha hb c
  have hkabs : ((k : ZMod L).valMinAbs).natAbs = k := by
    rw [ZMod.valMinAbs_natCast_of_le_half (by omega), Int.natAbs_natCast]
  -- a plane without faces
  have hplane : ∀ c, ∀ x : TorusSite 3 L, x c = a.1 c + k → ∀ i, fieldOf γ (x, i) = 0 :=
      fun c x hx i ↦
    ite_eq_right fun h ↦ by
      have h1 := hdist _ h c
      simp only [hx, add_sub_cancel_left, hkabs, lt_self_iff_false] at h1
  have hgrad := exists_potential hf (h₀ := a.1 0 + k) (h₁ := a.1 1 + k)
    (fun x i hx ↦ hplane 0 x hx i) fun x hx ↦ hplane 1 x hx 0
  set ψ : TorusSite 3 L → ZMod 2 := fun x ↦ lineSum (fieldOf γ) x (a.1 0 + k - x 0).val with hψ
  -- near the face `a`
  have hnear : ∀ x, ψ x ≠ 0 → ∀ c, (x c - a.1 c).valMinAbs.natAbs ≤ k := fun x hx c ↦ by
    by_cases hc : c = 0
    · subst hc
      by_contra! hfar
      apply hx
      -- from the plane to `x` there is no face
      set m := (x 0 - (a.1 0 + k)).val with hm
      set y : TorusSite 3 L := x + (a.1 0 + k - x 0).val • torusUnit 0 with hy
      have hy0 : y 0 = a.1 0 + k := by rw [hy, line_zero, ZMod.natCast_zmod_val]; ring
      have hyx : y + m • torusUnit 0 = x := by
        funext c
        by_cases hc : c = 0
        · subst hc; rw [line_zero, hy0, hm, ZMod.natCast_zmod_val]; ring
        · rw [line_ne _ _ hc, hy, line_ne _ _ hc]
      have hmk : k + m + k ≤ L := by
        rw [ZMod.valMinAbs_natAbs_eq_min] at hfar
        have h1 := lt_min_iff.1 hfar
        have h2 : m = (x 0 - a.1 0).val - k := by
          rw [hm]
          have h3 : x 0 - (a.1 0 + k) = (((x 0 - a.1 0).val - k : ℕ) : ZMod L) := by
            rw [Nat.cast_sub h1.1.le, ZMod.natCast_zmod_val]
            ring
          rw [h3, ZMod.val_cast_of_lt]
          have := ZMod.val_lt (x 0 - a.1 0)
          omega
        omega
      have h1 : ∀ j ≤ m, ψ (y + j • torusUnit 0) = 0 := fun j ↦ by
        induction j with
        | zero =>
          intro _
          simp only [hψ]
          rw [zero_nsmul, add_zero, hy0, sub_self, ZMod.val_zero]
          simp [lineSum]
        | succ j ih =>
          intro hj
          have h2 := ih (by omega)
          have h3 := congrFun hgrad (y + j • torusUnit 0, 0)
          have h4 : fieldOf γ (y + j • torusUnit 0, 0) = 0 := ite_eq_right fun h ↦ by
            have h5 := hdist _ h 0
            simp only at h5
            rw [line_zero, hy0, add_assoc, add_sub_cancel_left, ← Nat.cast_add,
              ZMod.valMinAbs_natAbs_eq_min, ZMod.val_cast_of_lt (by omega)] at h5
            omega
          rw [h4] at h3
          simp only [grad] at h3
          rw [succ_nsmul, ← add_assoc]
          exact (CharTwo.add_eq_zero.1 h3).symm.trans h2
      have h2 := h1 m le_rfl
      rwa [hyx] at h2
    · obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hx
      have h1 : (x + j • torusUnit 0, (0 : Fin 3)) ∈ γ := by
        by_contra h
        exact hj (ite_eq_right h)
      have h2 := hdist _ h1 c
      simp only [line_ne _ _ hc] at h2
      exact h2.le
  refine ⟨ψ, hgrad, fun x hx b hb c ↦ ?_⟩
  have h1 := natAbs_sub_le (a := x c) (b := a.1 c) (c := b.1 c)
  have h2 := hnear x hx c
  have h3 := natAbs_sub_lt_of_connected hγ hb ha c
  omega

/-! ### The contours -/

section Contours

variable (X : Set (TorusSite 3 L))

open scoped Classical in
/-- The indicator of a set of cells. -/
def indicator (x : TorusSite 3 L) : ZMod 2 := if x ∈ X then 1 else 0

open scoped Classical in
/-- The faces between a set and its complement. -/
def boundary : Finset (Face L) := univ.filter fun e ↦ ¬ (e.1 ∈ X ↔ e.1 + torusUnit e.2 ∈ X)

open scoped Classical in
/-- The contour through a face. -/
def contourAt (e : Face L) : Finset (Face L) :=
  (boundary X).filter (ReflTransGen (fun a b ↦ (faceGraph L).Adj a b ∧ b ∈ boundary X) e)

open scoped Classical in
/-- **The contours of a set of cells.** -/
def contours : Finset (Finset (Face L)) := (boundary X).image (contourAt X)

variable {X}

theorem mem_boundary {e : Face L} : e ∈ boundary X ↔ ¬ (e.1 ∈ X ↔ e.1 + torusUnit e.2 ∈ X) := by
  simp [boundary]

theorem mem_contourAt {e e' : Face L} : e' ∈ contourAt X e ↔ e' ∈ boundary X ∧
    ReflTransGen (fun a b ↦ (faceGraph L).Adj a b ∧ b ∈ boundary X) e e' := by
  simp [contourAt]

theorem mem_contours {γ : Finset (Face L)} :
    γ ∈ contours X ↔ ∃ e ∈ boundary X, contourAt X e = γ := by
  simp [contours]

theorem self_mem_contourAt {e : Face L} (he : e ∈ boundary X) : e ∈ contourAt X e :=
  mem_contourAt.2 ⟨he, .refl⟩

/-- Two contours with a common face are equal. -/
theorem contourAt_eq {e e' : Face L} (he : e ∈ boundary X) (h : e' ∈ contourAt X e) :
    contourAt X e' = contourAt X e := by
  obtain ⟨he', h1⟩ := mem_contourAt.1 h
  have hsymm : ∀ a b, a ∈ boundary X →
      ReflTransGen (fun a b ↦ (faceGraph L).Adj a b ∧ b ∈ boundary X) a b →
        ReflTransGen (fun a b ↦ (faceGraph L).Adj a b ∧ b ∈ boundary X) b a := fun a b ha h ↦ by
    have key : b ∈ boundary X ∧
        ReflTransGen (fun a b ↦ (faceGraph L).Adj a b ∧ b ∈ boundary X) b a := by
      induction h with
      | refl => exact ⟨ha, .refl⟩
      | tail _ h2 ih => exact ⟨h2.2, .head ⟨h2.1.symm, ih.1⟩ ih.2⟩
    exact key.2
  ext a
  rw [mem_contourAt, mem_contourAt]
  exact and_congr_right fun _ ↦ ⟨fun h2 ↦ h1.trans h2, fun h2 ↦ (hsymm _ _ he h1).trans h2⟩

theorem subset_boundary {γ : Finset (Face L)} (hγ : γ ∈ contours X) : γ ⊆ boundary X := by
  obtain ⟨e, -, rfl⟩ := mem_contours.1 hγ
  exact fun a ha ↦ (mem_contourAt.1 ha).1

theorem eq_contourAt {γ : Finset (Face L)} (hγ : γ ∈ contours X) {e : Face L} (he : e ∈ γ) :
    γ = contourAt X e := by
  obtain ⟨e', h1, rfl⟩ := mem_contours.1 hγ
  exact (contourAt_eq h1 he).symm

/-- Different contours are disjoint. -/
theorem disjoint_contours {γ γ' : Finset (Face L)} (hγ : γ ∈ contours X) (hγ' : γ' ∈ contours X)
    (h : γ ≠ γ') : Disjoint γ γ' := disjoint_left.2 fun _ he he' ↦
  h ((eq_contourAt hγ he).trans (eq_contourAt hγ' he').symm)

/-- Contours are connected. -/
theorem connected_of_mem_contours {γ : Finset (Face L)} (hγ : γ ∈ contours X) :
    ((faceGraph L).induce (γ : Set (Face L))).Connected := by
  obtain ⟨e, he, rfl⟩ := mem_contours.1 hγ
  have h0 := self_mem_contourAt he
  have h1 : ∀ a (ha : a ∈ contourAt X e), ((faceGraph L).induce
      (contourAt X e : Set (Face L))).Reachable ⟨e, h0⟩ ⟨a, ha⟩ := fun a ha ↦ by
    have h2 := (mem_contourAt.1 ha).2
    induction h2 with
    | refl => rfl
    | @tail b c h3 h4 ih =>
      have hb : b ∈ contourAt X e := by
        refine mem_contourAt.2 ⟨?_, h3⟩
        rcases h3.cases_tail with h5 | ⟨d, -, h5⟩
        · rw [h5]; exact he
        · exact h5.2
      exact (ih hb).trans (SimpleGraph.Adj.reachable (by exact h4.1))
  have : Nonempty (contourAt X e : Set (Face L)) := ⟨⟨e, h0⟩⟩
  exact ⟨fun a b ↦ (h1 a.val a.property).symm.trans (h1 b.val b.property)⟩

theorem grad_indicator (e : Face L) : grad (indicator X) e = fieldOf (boundary X) e := by
  classical
  simp only [grad, indicator, fieldOf, mem_boundary]
  by_cases h1 : e.1 ∈ X <;> by_cases h2 : e.1 + torusUnit e.2 ∈ X <;> simp
    [h1, h2, CharTwo.add_self_eq_zero]

/-- Contours have no flux. -/
theorem fluxFree_of_mem_contours {γ : Finset (Face L)} (hγ : γ ∈ contours X) :
    FluxFree (fieldOf γ) := by
  classical
  intro x i j
  by_cases h : ∃ a ∈ square x i j, a ∈ γ
  · obtain ⟨a, ha, haγ⟩ := h
    have h1 : ∀ b ∈ square x i j, fieldOf γ b = grad (indicator X) b := fun b hb ↦ by
      rw [grad_indicator]
      simp only [fieldOf]
      have h2 : b ∈ γ ↔ b ∈ boundary X := ⟨fun h ↦ subset_boundary hγ h, fun h ↦ by
        by_cases hab : a = b
        · rwa [← hab]
        · rw [eq_contourAt hγ haγ]
          exact mem_contourAt.2 ⟨h, .single ⟨⟨hab, x, i, j, ha, hb⟩, h⟩⟩⟩
      simp only [h2]
    rw [h1 _ (by simp [square]), h1 _ (by simp [square]), h1 _ (by simp [square]),
      h1 _ (by simp [square])]
    exact fluxFree_grad _ x i j
  · push Not at h
    have h1 : ∀ b ∈ square x i j, fieldOf γ b = 0 := fun b hb ↦ ite_eq_right (h b hb)
    rw [h1 _ (by simp [square]), h1 _ (by simp [square]), h1 _ (by simp [square]),
      h1 _ (by simp [square])]
    simp

/-- The field of the boundary is the sum of the fields of the contours. -/
theorem sum_fieldOf_contours (e : Face L) :
    ∑ γ ∈ contours X, fieldOf γ e = fieldOf (boundary X) e := by
  classical
  by_cases he : e ∈ boundary X
  · rw [sum_eq_single (contourAt X e)]
    · simp [fieldOf, he, self_mem_contourAt he]
    · exact fun γ hγ hne ↦ ite_eq_right fun h ↦ hne (eq_contourAt hγ h)
    · exact fun h ↦ absurd (mem_contours.2 ⟨e, he, rfl⟩) h
  · have h1 : ∀ γ ∈ contours X, fieldOf γ e = 0 := fun γ hγ ↦
      ite_eq_right fun h ↦ he (subset_boundary hγ h)
    rw [sum_eq_zero h1]
    simp [fieldOf, he]

open scoped Classical in
/-- **The potential of a contour**, if it has at most `L/2` faces. -/
def potential (γ : Finset (Face L)) : TorusSite 3 L → ZMod 2 :=
  if h : ∃ ψ : TorusSite 3 L → ZMod 2, grad ψ = fieldOf γ ∧
    ∀ x, ψ x ≠ 0 → ∀ a ∈ γ, ∀ i, (x i - a.1 i).valMinAbs.natAbs ≤ 2 * #γ then h.choose else 0

theorem potential_spec {γ : Finset (Face L)} (hγ : γ ∈ contours X) (hL : 2 * #γ ≤ L) :
    grad (potential γ) = fieldOf γ ∧ ∀ x, potential γ x ≠ 0 → ∀ a ∈ γ, ∀ i,
      (x i - a.1 i).valMinAbs.natAbs ≤ 2 * #γ := by
  have h := exists_potential_of_connected (connected_of_mem_contours hγ)
    (fluxFree_of_mem_contours hγ) hL
  rw [potential, dite_eq_left h]
  exact h.choose_spec

/-- **The indicator of a set with small contours** is a constant plus the sum of the potentials. -/
theorem exists_decomposition (h : ∀ γ ∈ contours X, 2 * #γ ≤ L) :
    ∃ c : ZMod 2, ∀ x, indicator X x = c + ∑ γ ∈ contours X, potential γ x := by
  classical
  set g : TorusSite 3 L → ZMod 2 := fun x ↦ indicator X x + ∑ γ ∈ contours X, potential γ x with hg
  have h2 : ∀ e, grad g e = 0 := fun e ↦ by
    have h3 : grad g e = grad (indicator X) e + ∑ γ ∈ contours X, grad (potential γ) e := by
      simp only [grad, hg, sum_add_distrib]
      ring
    rw [h3, grad_indicator, sum_congr rfl fun γ hγ ↦ congrFun (potential_spec hγ (h γ hγ)).1 e,
      sum_fieldOf_contours, CharTwo.add_self_eq_zero]
  refine ⟨g 0, fun x ↦ ?_⟩
  have h3 : g x = g 0 := eq_of_grad_eq_zero h2 x 0
  rw [← h3, hg]
  linear_combination -CharTwo.add_self_eq_zero (∑ γ ∈ contours X, potential γ x)

end Contours

end LGT.ContourField

end
