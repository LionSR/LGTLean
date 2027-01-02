/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SeparatingSurface

/-!
# Disjoint surfaces of good cells

The cells are pairs of a point of a graph `P` and a time `0, …, n`, as in
`LGTLean/Net/SeparatingSurface.lean`, and some of them are good. `LGT.Surface.Within k` are the
cells that are reached from the time `0` by a chain of neighbours with at most `k` good cells after
the first one. Let `LGT.Surface.IsLayer k` be the cells of the surface (`LGT.Surface.Mem`) for the
predicate "not within `k`": they are joined with the last time outside of `Within k` and have a
neighbour in it.

* `LGT.Surface.IsLayer.isGood`: **the cells of a layer are good.**
* `LGT.Surface.IsLayer.eq`: **the layers are disjoint**, and `LGT.Surface.IsLayer.not_above`: the
  layer `j` is below the layer `k > j`.
* `LGT.Surface.exists_isLayer`: **every column meets each layer**, if its last cell is not within
  `k`.

Since a layer is a surface in the sense of `LGTLean/Net/SeparatingSurface.lean`, it is connected.
-/

namespace LGT.Surface

variable {P : Type*} {n : ℕ} (near : P → P → Prop) (good : P × Fin (n + 1) → Prop)

/-- **The cells that are reached with at most `k` good cells** after the first one. -/
inductive Within : ℕ → P × Fin (n + 1) → Prop
  | start (k : ℕ) (p : P) : Within k (p, 0)
  | step {k : ℕ} {a b : P × Fin (n + 1)} : Within k a → Adj near a b → ¬ good b → Within k b
  | pass {k : ℕ} {a b : P × Fin (n + 1)} : Within k a → Adj near a b → Within (k + 1) b

/-- The cells that are not within `k`. -/
def Beyond (k : ℕ) (a : P × Fin (n + 1)) : Prop := ¬ Within near good k a

/-- **The layer `k`.** -/
def IsLayer (k : ℕ) (a : P × Fin (n + 1)) : Prop := Mem near (Beyond near good k) a

variable {near good} {j k : ℕ} {a b : P × Fin (n + 1)}

theorem Within.mono (h : Within near good j a) : ∀ {k}, j ≤ k → Within near good k a := by
  induction h with
  | start j p => exact fun _ ↦ .start _ p
  | step _ hab hb ih => exact fun hk ↦ .step (ih hk) hab hb
  | @pass j a b _ hab ih =>
    intro k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact .pass (ih (by omega)) hab

/-- **The cells within `k` are those below the layer `k`.** -/
theorem below_beyond_iff : Below near (Beyond near good k) a ↔ Within near good k a := by
  constructor
  · intro h
    induction h with
    | start p => exact .start k p
    | step _ _ hb _ => exact not_not.1 hb
  · intro h
    have key : ∀ {j a}, Within near good j a → j ≤ k → Below near (Beyond near good k) a := by
      intro j a h
      induction h with
      | start j p => exact fun _ ↦ .start p
      | @step j a b ha hab hb ih =>
        exact fun hj ↦ .step (ih hj) hab (not_not.2 ((ha.step hab hb).mono hj))
      | @pass j a b ha hab ih =>
        exact fun hj ↦ .step (ih (by omega)) hab (not_not.2 ((ha.pass hab).mono hj))
    exact key h le_rfl

/-- **The cells of a layer are good.** -/
theorem IsLayer.isGood (hs : ∀ p q, near p q → near q p) (h : IsLayer near good k a) : good a := by
  obtain ⟨h1, b, h2, h3⟩ := h
  by_contra h4
  exact h1.not_below (below_beyond_iff.2 ((below_beyond_iff.1 h3).step (h2.symm hs) h4))

theorem IsLayer.beyond (h : IsLayer near good k a) : ¬ Within near good k a := fun h1 ↦
  h.1.not_below (below_beyond_iff.2 h1)

theorem IsLayer.within_succ (hs : ∀ p q, near p q → near q p) (h : IsLayer near good k a) :
    Within near good (k + 1) a := by
  obtain ⟨-, b, h2, h3⟩ := h
  exact (below_beyond_iff.1 h3).pass (h2.symm hs)

/-- **The layers are disjoint.** -/
theorem IsLayer.eq (hs : ∀ p q, near p q → near q p) (h : IsLayer near good j a)
    (h' : IsLayer near good k a) : j = k := by
  rcases lt_trichotomy j k with h1 | h1 | h1
  · exact (h'.beyond ((h.within_succ hs).mono h1)).elim
  · exact h1
  · exact (h.beyond ((h'.within_succ hs).mono h1)).elim

/-- **A layer is below the next ones.** -/
theorem IsLayer.not_above (hs : ∀ p q, near p q → near q p) (h : IsLayer near good j a)
    (hjk : j < k) : ¬ Above near (Beyond near good k) a := fun h1 ↦
  h1.not_below (below_beyond_iff.2 ((h.within_succ hs).mono hjk))

/-- **Every column meets the layer.** -/
theorem exists_isLayer (hr : ∀ p, near p p) {p : P} (hn : ¬ Within near good k (p, Fin.last n)) :
    ∃ t, IsLayer near good k (p, t) := by
  by_contra! hno
  have key : ∀ i : ℕ, ∀ hi : i ≤ n, Above near (Beyond near good k) (p, ⟨n - i, by omega⟩) :=
    fun i ↦ by
      induction i with
      | zero => exact fun _ ↦ .start p fun h ↦ hn (below_beyond_iff.1 h)
      | succ i ih =>
        intro hi
        by_contra h1
        refine hno _ (mem_of_adj (ih (by omega)) ⟨hr p, ?_, ?_⟩ h1) <;> simp only <;> omega
  have h1 := key n le_rfl
  have h2 : (⟨n - n, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (Nat.sub_self n)
  rw [h2] at h1
  exact h1.not_below (.start p)

end LGT.Surface
