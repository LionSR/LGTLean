/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairGram

/-!
# Five orbits of two oriented pairs

An ordered pair of distinct vertices is a directed edge. The orbits
of two directed edges under relabelling vertices and reversing both
edges are determined by two integers. Count equal ends and opposite
ends. Their possible values are (2,0), (0,2), (1,0), (0,1) and (0,0).
This combinatorial result belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I : Type*}

/-- Two tuples with the same equality pattern are related by a permutation. -/
theorem exists_perm_of_kernel {J : Type*} [Finite J] (f g : J → I)
    (h : ∀ i j, f i = f j ↔ g i = g j) :
    ∃ σ : Equiv.Perm I, ∀ i, σ (f i) = g i := by
  classical
  choose k hk using fun x : Set.range f ↦ x.property
  have hg : Function.Injective fun x : Set.range f ↦ g (k x) := by
    intro x y he
    exact Subtype.ext ((hk x).symm.trans (((h _ _).mpr he).trans (hk y)))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair (fun x : Set.range f ↦ x.val)
    (fun x ↦ g (k x)) Subtype.val_injective hg
  exact ⟨σ, fun j ↦ (hσ ⟨f j, j, rfl⟩).trans ((h _ _).mp (hk _))⟩

theorem exists_perm_of_two_edges {a b c d a' b' c' d' : I}
    (hab : a ≠ b) (hcd : c ≠ d) (hab' : a' ≠ b') (hcd' : c' ≠ d')
    (h₁ : a = c ↔ a' = c') (h₂ : a = d ↔ a' = d') (h₃ : b = c ↔ b' = c')
    (h₄ : b = d ↔ b' = d') :
    ∃ σ : Equiv.Perm I, σ a = a' ∧ σ b = b' ∧ σ c = c' ∧ σ d = d' := by
  obtain ⟨σ, hσ⟩ := exists_perm_of_kernel ![a, b, c, d] ![a', b', c', d'] (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> grind)
  exact ⟨σ, hσ 0, hσ 1, hσ 2, hσ 3⟩

variable [LinearOrder I]

/-- Directed edges in an ordered vertex set. -/
abbrev ArrowPair (I : Type*) [LinearOrder I] := PairIndex I × Bool

namespace ArrowPair

def src (p : ArrowPair I) : I := if p.2 then p.1.val.2 else p.1.val.1

def dst (p : ArrowPair I) : I := if p.2 then p.1.val.1 else p.1.val.2

def reverse (p : ArrowPair I) : ArrowPair I := (p.1, !p.2)

theorem src_ne_dst (p : ArrowPair I) : src p ≠ dst p := by
  unfold src dst
  split
  · exact p.1.property.ne'
  · exact p.1.property.ne

@[simp] theorem src_reverse (p : ArrowPair I) : src (reverse p) = dst p := by
  cases h : p.2 <;> simp [src, dst, reverse, h]

@[simp] theorem dst_reverse (p : ArrowPair I) : dst (reverse p) = src p := by
  cases h : p.2 <;> simp [src, dst, reverse, h]

theorem ext {p q : ArrowPair I} (h : src p = src q) (h' : dst p = dst q) : p = q := by
  obtain ⟨⟨⟨a, b⟩, ha⟩, s⟩ := p
  obtain ⟨⟨⟨c, d⟩, hc⟩, t⟩ := q
  change a < b at ha
  change c < d at hc
  cases s <;> cases t <;> simp [src, dst] at * <;> grind

/-- Number of initial-initial and terminal-terminal coincidences. -/
def same (p q : ArrowPair I) : ℕ :=
  (if src p = src q then 1 else 0) + if dst p = dst q then 1 else 0

/-- Number of initial-terminal coincidences. -/
def opposite (p q : ArrowPair I) : ℕ :=
  (if src p = dst q then 1 else 0) + if dst p = src q then 1 else 0

theorem same_comm (p q : ArrowPair I) : same p q = same q p := by simp [same, eq_comm]

theorem opposite_comm (p q : ArrowPair I) : opposite p q = opposite q p := by
  simp [opposite, eq_comm, add_comm]

theorem pattern {p q u v : ArrowPair I} (hs : same p q = same u v)
    (ho : opposite p q = opposite u v) :
    ((src p = src q ↔ src u = src v) ∧ (src p = dst q ↔ src u = dst v) ∧
      (dst p = src q ↔ dst u = src v) ∧ (dst p = dst q ↔ dst u = dst v)) ∨
    ((src p = src q ↔ dst u = dst v) ∧ (src p = dst q ↔ dst u = src v) ∧
      (dst p = src q ↔ src u = dst v) ∧ (dst p = dst q ↔ src u = src v)) := by
  have hp := src_ne_dst p
  have hq := src_ne_dst q
  have hu := src_ne_dst u
  have hv := src_ne_dst v
  unfold same at hs
  unfold opposite at ho
  grind

theorem eq_of_pattern {X : Type*} {A : ArrowPair I → ArrowPair I → X}
    (ha : ∀ (σ : Equiv.Perm I) p q u v, σ (src p) = src u → σ (dst p) = dst u →
      σ (src q) = src v → σ (dst q) = dst v → A p q = A u v)
    (hr : ∀ p q, A (reverse p) (reverse q) = A p q)
    {p q u v : ArrowPair I} (hs : same p q = same u v) (ho : opposite p q = opposite u v) :
    A p q = A u v := by
  rcases pattern hs ho with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4⟩
  · obtain ⟨σ, h1, h2, h3, h4⟩ := exists_perm_of_two_edges (src_ne_dst p) (src_ne_dst q)
      (src_ne_dst u) (src_ne_dst v) e1 e2 e3 e4
    exact ha σ p q u v h1 h2 h3 h4
  · obtain ⟨σ, h1, h2, h3, h4⟩ := exists_perm_of_two_edges (src_ne_dst p) (src_ne_dst q)
      (src_ne_dst u).symm (src_ne_dst v).symm e1 e2 e3 e4
    rw [← hr u v]
    apply ha σ <;> simp [h1, h2, h3, h4]

/-- Sample one real entry of a fixed type. An absent type is set to zero.
The chosen index is independent of the matrix. -/
def sample (A : Matrix (ArrowPair I) (ArrowPair I) ℂ) (a b : ℕ) : ℝ := by
  classical
  exact if h : ∃ x : ArrowPair I × ArrowPair I, same x.1 x.2 = a ∧ opposite x.1 x.2 = b
    then (A h.choose.1 h.choose.2).re else 0

/-- **Every invariant Hermitian matrix has at most five distinct entries**.
This factors the entries over a pair of small natural numbers. -/
theorem eq_sample {A : Matrix (ArrowPair I) (ArrowPair I) ℂ} (hA : A.IsHermitian)
    (ha : ∀ (σ : Equiv.Perm I) p q u v, σ (src p) = src u → σ (dst p) = dst u →
      σ (src q) = src v → σ (dst q) = dst v → A p q = A u v)
    (hr : ∀ p q, A (reverse p) (reverse q) = A p q) :
    ∀ p q, A p q = (sample A (same p q) (opposite p q) : ℂ) := by
  classical
  have he {p q u v} : same p q = same u v → opposite p q = opposite u v → A p q = A u v :=
    eq_of_pattern (A := fun i j ↦ A i j) ha hr
  intro p q
  unfold sample
  have hx : ∃ x : ArrowPair I × ArrowPair I, same x.1 x.2 = same p q ∧
      opposite x.1 x.2 = opposite p q := ⟨(p, q), rfl, rfl⟩
  simp only [dite_eq_left hx]
  rw [he hx.choose_spec.1 hx.choose_spec.2]
  have hc : star (A p q) = A p q := (hA.apply q p).trans (he (same_comm _ _) (opposite_comm _ _))
  exact (Complex.conj_eq_iff_re.mp hc).symm

end ArrowPair

end ManyBody

end
