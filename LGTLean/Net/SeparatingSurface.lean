/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination

/-!
# A connected surface between two times

Let `P` be a set with a symmetric and reflexive relation `near`, and let the cells be the points of
`P × {0, …, n}`. Two cells are neighbours if their points are near and their times differ by at most
one (`LGT.Surface.Adj`). Let some of the cells be *good*.

* `LGT.Surface.Below`: the cells that are joined with the time `0` by a chain of neighbours that are
  not good.
* `LGT.Surface.Above`: the cells that are joined with the time `n` by a chain outside of `Below`.
* `LGT.Surface.Mem`: the surface, the cells of `Above` with a neighbour in `Below`.

If no cell at the time `n` is in `Below`, this surface separates the two times:

* `LGT.Surface.Mem.isGood`: its cells are good.
* `LGT.Surface.mem_of_adj`: a cell of `Above` with a neighbour outside of `Above` is in it.
* `LGT.Surface.eq_of_locally_constant`: **if every two points of `P` are joined by a chain, a
  function on the surface with the same value on neighbours is constant.** So the surface is
  connected.

Nothing is assumed on loops in `P`. For a torus `P` a loop that winds around it can be moved to the
time `0`, where it does not meet the surface.

*Proof.* Let `S₁` be the part of the surface where the function has one value. For neighbours `a`,
`b` let `φ(a, b) = 1` if one of them is in `S₁` and the other one is not in `Above`, and `0`
otherwise, mod 2. The sum of `φ` over the sides of a triangle is zero: if `a`, `b` are in `Above`
and `c` is not, then `a` and `b` are neighbours on the surface. Also `φ = 0` at the time `0`. So
`φ(a, b) = g(a) + g(b)`, where `g(p, t)` is the sum of `φ` along the column of `p` up to `t`. As `φ`
is zero inside of `Above` and outside of it, `g` is constant on each of the two; so `φ` has one
value between them.

For the connectivity of boundaries in general graphs see Á. Timár, *Boundary-connectivity via graph
theory*, arXiv:0711.1713v2; it is not used here.
-/

namespace LGT.Surface

variable {P : Type*} {n : ℕ} (near : P → P → Prop) (good : P × Fin (n + 1) → Prop)

/-- **Neighbours**: the points are near, and the times differ by at most one. -/
def Adj (a b : P × Fin (n + 1)) : Prop :=
  near a.1 b.1 ∧ (a.2 : ℕ) ≤ b.2 + 1 ∧ (b.2 : ℕ) ≤ a.2 + 1

/-- The cells that are joined with the time `0` by a chain of cells that are not good. The cells at
the time `0` are included. -/
inductive Below : P × Fin (n + 1) → Prop
  | start (p : P) : Below (p, 0)
  | step {a b : P × Fin (n + 1)} : Below a → Adj near a b → ¬ good b → Below b

/-- The cells that are joined with the last time by a chain outside of `Below`. -/
inductive Above : P × Fin (n + 1) → Prop
  | start (p : P) : ¬ Below near good (p, Fin.last n) → Above (p, Fin.last n)
  | step {a b : P × Fin (n + 1)} : Above a → Adj near a b → ¬ Below near good b → Above b

/-- **The surface**: the cells above that have a neighbour below. -/
def Mem (a : P × Fin (n + 1)) : Prop :=
  Above near good a ∧ ∃ b, Adj near a b ∧ Below near good b

variable {near good}

theorem Above.not_below {a : P × Fin (n + 1)} (h : Above near good a) : ¬ Below near good a := by
  cases h <;> assumption

theorem Adj.symm (hs : ∀ p q, near p q → near q p) {a b : P × Fin (n + 1)} (h : Adj near a b) :
    Adj near b a := ⟨hs _ _ h.1, h.2.2, h.2.1⟩

/-- **The cells of the surface are good.** -/
theorem Mem.isGood (hs : ∀ p q, near p q → near q p) {a : P × Fin (n + 1)} (h : Mem near good a) :
    good a := by
  obtain ⟨h1, b, h2, h3⟩ := h
  by_contra h4
  exact h1.not_below (h3.step (h2.symm hs) h4)

/-- **The surface separates**: a cell above with a neighbour that is not above is on the surface. -/
theorem mem_of_adj {a b : P × Fin (n + 1)} (ha : Above near good a) (hab : Adj near a b)
    (hb : ¬ Above near good b) : Mem near good a :=
  ⟨ha, b, hab, by_contra fun h ↦ hb (ha.step hab h)⟩

/-! ### The cochain -/

open scoped Classical in
/-- One, if one of the cells is in `S₁` and the other one is not above. -/
noncomputable def cochain (near : P → P → Prop) (good S₁ : P × Fin (n + 1) → Prop)
    (a b : P × Fin (n + 1)) : ZMod 2 :=
  if (S₁ a ∧ ¬ Above near good b) ∨ (S₁ b ∧ ¬ Above near good a) then 1 else 0

variable {S₁ : P × Fin (n + 1) → Prop}

theorem cochain_comm (a b : P × Fin (n + 1)) :
    cochain near good S₁ a b = cochain near good S₁ b a := by
  unfold cochain
  congr 1
  exact propext or_comm

/-- **The cochain is closed**: its sum over the sides of a triangle is zero. -/
theorem cochain_add (hS : ∀ a, S₁ a → Mem near good a)
    (hc : ∀ a b, S₁ a → Mem near good b → Adj near a b → S₁ b) (hs : ∀ p q, near p q → near q p)
    {a b c : P × Fin (n + 1)} (hab : Adj near a b) (hbc : Adj near b c) (hac : Adj near a c) :
    cochain near good S₁ a c = cochain near good S₁ a b + cochain near good S₁ b c := by
  classical
  -- two neighbours above with a common neighbour that is not above
  have key : ∀ a b c : P × Fin (n + 1), Adj near a b → Adj near a c → Adj near b c →
      Above near good a → Above near good b → ¬ Above near good c → (S₁ a ↔ S₁ b) :=
    fun a b c h1 h2 h3 h4 h5 h6 ↦
      ⟨fun h ↦ hc a b h (mem_of_adj h5 h3 h6) h1,
        fun h ↦ hc b a h (mem_of_adj h4 h2 h6) (h1.symm hs)⟩
  have hn : ∀ a, ¬ Above near good a → ¬ S₁ a := fun a h1 h2 ↦ h1 (hS a h2).1
  unfold cochain
  by_cases ha : Above near good a <;> by_cases hb : Above near good b <;>
    by_cases hc' : Above near good c
  · simp [ha, hb, hc']
  · simp [ha, hb, hc', hn c hc', key a b c hab hac hbc ha hb hc']
  · have := key a c b hac hab (hbc.symm hs) ha hc' hb
    by_cases h : S₁ c <;> simp [ha, hb, hc', hn b hb, this, h, CharTwo.add_self_eq_zero]
  · simp [ha, hb, hc', hn b hb, hn c hc']
  · have := key b c a hbc (hab.symm hs) (hac.symm hs) hb hc' ha
    by_cases h : S₁ c <;> simp [ha, hb, hc', hn a ha, this, h]
  · by_cases h : S₁ b <;> simp [ha, hb, hc', hn a ha, hn c hc', h, CharTwo.add_self_eq_zero]
  · simp [ha, hb, hc', hn a ha, hn b hb]
  · simp [ha, hb, hc', hn a ha, hn b hb, hn c hc']

/-- The sum of a function of two cells along the column of `p` up to the time `t`. -/
def column (φ : P × Fin (n + 1) → P × Fin (n + 1) → ZMod 2) (p : P) : ℕ → ZMod 2
  | 0 => 0
  | t + 1 => column φ p t + if h : t + 1 < n + 1 then φ (p, ⟨t, by omega⟩) (p, ⟨t + 1, h⟩) else 0

/-- **A closed cochain that vanishes at the time `0` is exact.** -/
theorem eq_column_add (hr : ∀ p, near p p) (hsym : ∀ p q, near p q → near q p)
    {φ : P × Fin (n + 1) → P × Fin (n + 1) → ZMod 2}
    (hφ : ∀ a b, φ a b = φ b a)
    (hadd : ∀ a b c, Adj near a b → Adj near b c → Adj near a c → φ a c = φ a b + φ b c)
    (h0 : ∀ p q, φ (p, 0) (q, 0) = 0) :
    ∀ a b, Adj near a b → φ a b = column φ a.1 a.2 + column φ b.1 b.2 := by
  have h2 : ∀ x : ZMod 2, x + x = 0 := by decide
  -- the step in a column
  have hcol : ∀ p t (h : t + 1 < n + 1), column φ p (t + 1) =
      column φ p t + φ (p, ⟨t, by omega⟩) (p, ⟨t + 1, h⟩) := fun p t h ↦ by
    rw [column, dite_eq_left h]
  have hA : ∀ p q s t (hs : s < n + 1) (ht : t < n + 1), near p q → s ≤ t + 1 → t ≤ s + 1 →
      Adj near (p, ⟨s, hs⟩) (q, ⟨t, ht⟩) := fun _ _ _ _ _ _ h1 h3 h4 ↦ ⟨h1, h3, h4⟩
  -- neighbours at the same time
  have hsame : ∀ t (h : t < n + 1) p q, near p q →
      φ (p, ⟨t, h⟩) (q, ⟨t, h⟩) = column φ p t + column φ q t := fun t ↦ by
    induction t with
    | zero => exact fun h p q _ ↦ (h0 p q).trans (by simp [column])
    | succ t ih =>
      intro h p q hpq
      have h1 := ih (by omega) p q hpq
      have h3 := hadd (p, ⟨t, by omega⟩) (p, ⟨t + 1, h⟩) (q, ⟨t + 1, h⟩)
        (hA _ _ _ _ _ _ (hr p) (by omega) (by omega))
        (hA _ _ _ _ _ _ hpq (by omega) (by omega)) (hA _ _ _ _ _ _ hpq (by omega) (by omega))
      have h4 := hadd (p, ⟨t, by omega⟩) (q, ⟨t, by omega⟩) (q, ⟨t + 1, h⟩)
        (hA _ _ _ _ _ _ hpq (by omega) (by omega))
        (hA _ _ _ _ _ _ (hr q) (by omega) (by omega)) (hA _ _ _ _ _ _ hpq (by omega) (by omega))
      rw [hcol p t h, hcol q t h]
      linear_combination h4 - h3 + h1 - h2 (φ (p, ⟨t, by omega⟩) (p, ⟨t + 1, h⟩))
  -- neighbours at different times
  have hdiff : ∀ t (h : t + 1 < n + 1) p q, near p q →
      φ (p, ⟨t, by omega⟩) (q, ⟨t + 1, h⟩) = column φ p t + column φ q (t + 1) :=
    fun t h p q hpq ↦ by
      rw [hadd (p, ⟨t, by omega⟩) (q, ⟨t, by omega⟩) (q, ⟨t + 1, h⟩)
        (hA _ _ _ _ _ _ hpq (by omega) (by omega))
        (hA _ _ _ _ _ _ (hr q) (by omega) (by omega)) (hA _ _ _ _ _ _ hpq (by omega) (by omega)),
        hsame t (by omega) p q hpq, hcol q t h, add_assoc]
  rintro ⟨p, s, hs'⟩ ⟨q, t, ht⟩ ⟨hpq, h3, h4⟩
  simp only at hpq h3 h4
  obtain h5 | h5 | h5 : s = t ∨ t = s + 1 ∨ s = t + 1 := by omega
  · subst h5
    exact hsame s hs' p q hpq
  · subst h5
    exact hdiff s ht p q hpq
  · subst h5
    rw [hφ, hdiff t hs' q p (hsym _ _ hpq), add_comm]

/-! ### The surface is connected -/

/-- **A part of the surface that contains the neighbours of its cells is empty or everything.** -/
theorem subset_of_closed (hr : ∀ p, near p p) (hs : ∀ p q, near p q → near q p)
    (hP : ∀ p q, Relation.ReflTransGen near p q)
    (hn : ∀ p, ¬ Below near good (p, Fin.last n)) (hS : ∀ a, S₁ a → Mem near good a)
    (hc : ∀ a b, S₁ a → Mem near good b → Adj near a b → S₁ b) {a₀ : P × Fin (n + 1)}
    (ha₀ : S₁ a₀) {a : P × Fin (n + 1)} (ha : Mem near good a) : S₁ a := by
  set φ := cochain near good S₁ with hφ
  have hnot : ∀ b, Below near good b → ¬ Above near good b := fun b h1 h2 ↦ h2.not_below h1
  -- the cochain vanishes inside and outside of `Above`
  have hin : ∀ a b, Above near good a → Above near good b → φ a b = 0 := fun a b h1 h2 ↦ by
    simp [hφ, cochain, h1, h2]
  have hout : ∀ a b, ¬ Above near good a → ¬ Above near good b → φ a b = 0 := fun a b h1 h2 ↦ by
    have h3 : ¬ S₁ a := fun h ↦ h1 (hS a h).1
    have h4 : ¬ S₁ b := fun h ↦ h2 (hS b h).1
    simp [hφ, cochain, h3, h4]
  have hex := eq_column_add hr hs cochain_comm
    (fun a b c h1 h2 h3 ↦ cochain_add hS hc hs h1 h2 h3)
    (fun p q ↦ hout _ _ (hnot _ (.start p)) (hnot _ (.start q)))
  rw [← hφ] at hex
  have h2 : ∀ x y : ZMod 2, 0 = x + y → x = y := by decide
  -- the sum along a column is constant above
  have htop : ∀ b, Above near good b → column φ b.1 b.2 = column φ a₀.1 (Fin.last n) := by
    have h3 : ∀ p, column φ p (Fin.last n) = column φ a₀.1 (Fin.last n) := fun p ↦ by
      induction hP a₀.1 p with
      | refl => rfl
      | tail _ hqr ih =>
        rw [← ih]
        refine (h2 _ _ ?_).symm
        rw [← hex (_, Fin.last n) (_, Fin.last n) ⟨hqr, Nat.le_succ _, Nat.le_succ _⟩]
        exact (hin _ _ (.start _ (hn _)) (.start _ (hn _))).symm
    intro b hb
    induction hb with
    | start p _ => exact h3 p
    | step hb hbc hcB ih =>
      rw [← ih]
      refine (h2 _ _ ?_).symm
      rw [← hex _ _ hbc]
      exact (hin _ _ hb (hb.step hbc hcB)).symm
  -- and zero below
  have hbot : ∀ b, Below near good b → column φ b.1 b.2 = 0 := by
    intro b hb
    induction hb with
    | start p => rfl
    | step hb hbc hcg ih =>
      rw [← ih]
      refine (h2 _ _ ?_).symm
      rw [← hex _ _ hbc]
      exact (hout _ _ (hnot _ hb) (hnot _ (hb.step hbc hcg))).symm
  -- so the cochain has one value between them
  have key : ∀ a b, Above near good a → Adj near a b → Below near good b →
      φ a b = column φ a₀.1 (Fin.last n) := fun a b h1 h3 h4 ↦ by
    rw [hex a b h3, htop a h1, hbot b h4, add_zero]
  obtain ⟨h1, b₀, h3, h4⟩ := hS a₀ ha₀
  obtain ⟨h5, b, h6, h7⟩ := ha
  have h8 : φ a₀ b₀ = 1 := by simp [hφ, cochain, ha₀, hnot b₀ h4]
  have h9 : φ a b = 1 := by rw [key a b h5 h6 h7, ← key a₀ b₀ h1 h3 h4, h8]
  by_contra h10
  have h11 : φ a b = 0 := by simp [hφ, cochain, h10, h5]
  rw [h11] at h9
  exact absurd h9 (by decide)

/-- **The surface is connected**: a function on it with the same value on neighbours is constant. -/
theorem eq_of_locally_constant (hr : ∀ p, near p p) (hs : ∀ p q, near p q → near q p)
    (hP : ∀ p q, Relation.ReflTransGen near p q)
    (hn : ∀ p, ¬ Below near good (p, Fin.last n)) {κ : Type*} (k : P × Fin (n + 1) → κ)
    (hk : ∀ a b, Mem near good a → Mem near good b → Adj near a b → k a = k b)
    {a b : P × Fin (n + 1)} (ha : Mem near good a) (hb : Mem near good b) : k a = k b :=
  (subset_of_closed (S₁ := fun c ↦ Mem near good c ∧ k c = k a) hr hs hP hn (fun _ h ↦ h.1)
    (fun c d h1 h2 h3 ↦ ⟨h2, (hk c d h1.1 h2 h3).symm.trans h1.2⟩) ⟨ha, rfl⟩ hb).2.symm

end LGT.Surface
