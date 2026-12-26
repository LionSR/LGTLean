/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Function
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Annihilation of two monomers along a triangular strip

Let `t 0, …, t k` be consecutive vertices of a path with edges of weight `a`, and let `t i` be
joined to the vertices `u i` and `u (i + 1)` by edges of weight `b`, as in a strip of the triangular
lattice. Let `F W` be the partition function of the dimer coverings of the set `W` of vertices of a
graph in which the vertices `t i` have no other edges, except at the two ends of the path. If `t 0`
and `t k` are missing, then adding them does not decrease the partition function, up to the factor
`a`.

The hypotheses are the bounds for `F` that follow from its expansion at one vertex. The
induction moves the missing vertex `t 0` along the path.

The statements mention no gauge theory; they move to QICLean with its next pin.

## Main results

* `DimerStrip.mul_le_of_expansion` — **two missing vertices at the ends of a strip can be added.**
-/

noncomputable section

namespace DimerStrip

attribute [local instance] Classical.propDecidable

variable {V : Type*}

/-- The vertices `t i` with `m ≤ i < n`. -/
def seg (t : ℕ → V) (m n : ℕ) : Set V := t '' {i | m ≤ i ∧ i < n}

/-- The term of the expansion at a vertex joined to `u i`. -/
def lowerTerm (F : Set V → ℝ) (u : ℕ → V) (i : ℕ) (X Y : Set V) : ℝ :=
  if u i ∈ X then F ((X \ {u i}) ∪ Y) else 0

/-- The expansion of `F` at the vertex `t m` of the segment from `t m` to `t (n - 1)`. -/
def expansion (F : Set V → ℝ) (t u : ℕ → V) (a b : ℝ) (m n : ℕ) (X : Set V) : ℝ :=
  b * lowerTerm F u m X (seg t (m + 1) n) + b * lowerTerm F u (m + 1) X (seg t (m + 1) n) +
    if m + 1 < n then a * F (X ∪ seg t (m + 2) n) else 0

theorem seg_self (t : ℕ → V) (m : ℕ) : seg t m m = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨i, ⟨h1, h2⟩, -⟩
  omega

variable {F : Set V → ℝ} {t u : ℕ → V} {a b : ℝ} {k : ℕ}

theorem lowerTerm_nonneg (hF : ∀ W, 0 ≤ F W) (i : ℕ) (X Y : Set V) :
    0 ≤ lowerTerm F u i X Y := by
  unfold lowerTerm
  split_ifs
  · exact hF _
  · exact le_rfl

/-- The bound that is proved by induction on `k - m`: the vertices from `t m` on are present on the
right, and on the left `t k` is missing, together with `u m` or with `t m`. -/
def Bound (F : Set V → ℝ) (t u : ℕ → V) (a b : ℝ) (k m : ℕ) : Prop :=
  ∀ X, (∀ i ≤ k, t i ∉ X) →
    b * lowerTerm F u m X (seg t m k) + (if m < k then a * F (X ∪ seg t (m + 1) k) else 0) ≤
      F (X ∪ seg t m (k + 1))

theorem Bound.second (hb : 0 ≤ b) (hF : ∀ W, 0 ≤ F W) {m : ℕ} (h : Bound F t u a b k m)
    (hm : m < k) {X : Set V} (hX : ∀ i ≤ k, t i ∉ X) :
    a * F (X ∪ seg t (m + 1) k) ≤ F (X ∪ seg t m (k + 1)) := by
  have h1 := h X hX
  rw [ite_eq_left hm] at h1
  exact (le_add_of_nonneg_left (mul_nonneg hb (lowerTerm_nonneg hF _ _ _))).trans h1

/-- The step for the missing vertex `t m`. -/
theorem step_missing (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : ∀ W, 0 ≤ F W)
    (hup : ∀ X, (∀ i ≤ k, t i ∉ X) → ∀ m, 1 ≤ m → m < k →
      F (X ∪ seg t m k) ≤ expansion F t u a b m k X) {m : ℕ} (hm : m < k)
    (h1 : Bound F t u a b k (m + 1)) (h2 : m + 1 < k → Bound F t u a b k (m + 2)) {X : Set V}
    (hX : ∀ i ≤ k, t i ∉ X) : a * F (X ∪ seg t (m + 1) k) ≤
      b * lowerTerm F u (m + 1) X (seg t (m + 1) (k + 1)) + a * F (X ∪ seg t (m + 2) (k + 1)) := by
  have h0 := mul_nonneg hb (lowerTerm_nonneg (u := u) hF (m + 1) X (seg t (m + 1) (k + 1)))
  rcases Nat.lt_or_ge (m + 1) k with hlt | hge
  · have h3 := hup X hX (m + 1) (by omega) hlt
    rw [expansion] at h3
    have h4 := h2 hlt X hX
    have h5 : a * lowerTerm F u (m + 1) X (seg t (m + 2) k) ≤
        lowerTerm F u (m + 1) X (seg t (m + 1) (k + 1)) := by
      unfold lowerTerm
      split_ifs
      · exact h1.second hb hF hlt fun i hi h ↦ hX i hi h.1
      · rw [mul_zero]
    have h6 := mul_le_mul_of_nonneg_left h3 ha
    have h7 := mul_le_mul_of_nonneg_left h4 ha
    have h8 := mul_le_mul_of_nonneg_left h5 hb
    simp only [Nat.add_assoc, Nat.reduceAdd] at h6 h7 h8 ⊢
    linarith
  · have hk : k = m + 1 := by omega
    subst hk
    rw [seg_self, seg_self]
    linarith

theorem bound_of_expansion (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : ∀ W, 0 ≤ F W)
    (hup : ∀ X, (∀ i ≤ k, t i ∉ X) → ∀ m, 1 ≤ m → m < k →
      F (X ∪ seg t m k) ≤ expansion F t u a b m k X)
    (hlow : ∀ X, (∀ i ≤ k, t i ∉ X) → ∀ m ≤ k,
      expansion F t u a b m (k + 1) X ≤ F (X ∪ seg t m (k + 1))) (j : ℕ) :
    ∀ m, 1 ≤ m → m + j = k → Bound F t u a b k m := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro m hm1 hmj X hX
    have h1 := hlow X hX m (by omega)
    rw [expansion] at h1
    rcases Nat.lt_or_ge m k with hlt | hge
    · have hB1 := ih (j - 1) (by omega) (m + 1) (by omega) (by omega)
      have hB2 : m + 1 < k → Bound F t u a b k (m + 2) := fun h ↦
        ih (j - 2) (by omega) (m + 2) (by omega) (by omega)
      have h2 := step_missing ha hb hF hup hlt hB1 hB2 hX
      have h3 : lowerTerm F u m X (seg t m k) ≤ lowerTerm F u m X (seg t (m + 1) (k + 1)) := by
        unfold lowerTerm
        split_ifs
        · have hX' : ∀ i ≤ k, t i ∉ X \ {u m} := fun i hi h ↦ hX i hi h.1
          refine (hup _ hX' m hm1 hlt).trans (le_trans (le_of_eq ?_) (hB1 _ hX'))
          rw [expansion, lowerTerm, ite_eq_right (fun h ↦ h.2 rfl), mul_zero, zero_add]
        · exact le_rfl
      have h4 := mul_le_mul_of_nonneg_left h3 hb
      rw [ite_eq_left (by omega)] at h1
      rw [ite_eq_left hlt]
      linarith
    · have hk : m = k := by omega
      subst hk
      have h2 := mul_nonneg hb (lowerTerm_nonneg (u := u) hF (m + 1) X (seg t (m + 1) (m + 1)))
      rw [seg_self] at h1 h2
      rw [seg_self, ite_eq_right (lt_irrefl m)]
      rw [ite_eq_right (lt_irrefl (m + 1))] at h1
      linarith

/-- **Two missing vertices at the ends of a strip can be added.** -/
theorem mul_le_of_expansion (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : ∀ W, 0 ≤ F W)
    (hup : ∀ X, (∀ i ≤ k, t i ∉ X) → ∀ m, 1 ≤ m → m < k →
      F (X ∪ seg t m k) ≤ expansion F t u a b m k X)
    (hlow : ∀ X, (∀ i ≤ k, t i ∉ X) → ∀ m ≤ k,
      expansion F t u a b m (k + 1) X ≤ F (X ∪ seg t m (k + 1)))
    (hk : 1 ≤ k) {X : Set V} (hX : ∀ i ≤ k, t i ∉ X) :
    a * F (X ∪ seg t 1 k) ≤ F (X ∪ seg t 0 (k + 1)) := by
  have hB := bound_of_expansion ha hb hF hup hlow
  have h1 := hlow X hX 0 (Nat.zero_le k)
  have h2 := step_missing ha hb hF hup (m := 0) (by omega) (hB (k - 1) 1 le_rfl (by omega))
    (fun h ↦ hB (k - 2) 2 (by omega) (by omega)) hX
  have h3 := mul_nonneg hb (lowerTerm_nonneg (u := u) hF 0 X (seg t 1 (k + 1)))
  rw [expansion, ite_eq_left (by omega)] at h1
  simp only [Nat.zero_add] at h1 h2
  linarith

end DimerStrip
