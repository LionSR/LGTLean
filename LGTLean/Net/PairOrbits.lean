/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairGram

/-!
# Two ordered pairs up to permutation and reversal

Let `I` be an ordered set. An ordered pair of distinct elements with source `src p` and target
`dst p` is stored as the pair `a < b` of its elements together with a Boolean for the direction
(`ArrowPair I`). For two ordered pairs `p, q` let `same p q` be the number of the equalities
`src p = src q` and `dst p = dst q` that hold, and `opposite p q` the number of the equalities
`src p = dst q` and `dst p = src q`.

Two such configurations `(p, q)` and `(u, v)` are related by a permutation of `I`, possibly combined
with the reversal of both pairs, if the two numbers agree. The possible values are `(2, 0)`,
`(0, 2)`, `(1, 0)`, `(0, 1)` and `(0, 0)`. Hence a matrix on the ordered pairs that is invariant
under permutations and under simultaneous reversal depends only on the two numbers, and has at most
five different entries; if it is Hermitian, they are real.

## Main definitions

* `ManyBody.ArrowPair`, with `src`, `dst`, `reverse`, `same` and `opposite` in its namespace.
* `ManyBody.ArrowPair.sample`: the entry of a matrix for given values of the two numbers.

## Main results

* `ManyBody.ArrowPair.eq_of_pattern`: an invariant function depends only on the two numbers.
* `ManyBody.ArrowPair.eq_sample`: the entries of an invariant Hermitian matrix.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I : Type*}

/-- Let `f, g : J → I` be families indexed by a finite set with `f i = f j ↔ g i = g j` for all `i`
and `j`. Then a permutation `σ` of `I` satisfies `σ (f i) = g i` for all `i`. -/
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

/-- Two quadruples `(a, b, c, d)` and `(a', b', c', d')` with `a ≠ b`, `c ≠ d` and the same for the
primed elements, which have the same coincidences between the first and the second pair, are related
by a permutation. -/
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

/-- The ordered pairs of distinct elements of `I`: a pair `a < b` with a Boolean, `false` for
`(a, b)` and `true` for `(b, a)`. -/
abbrev ArrowPair (I : Type*) [LinearOrder I] := PairIndex I × Bool

namespace ArrowPair

/-- The first element, or source, of an ordered pair. -/
def src (p : ArrowPair I) : I := if p.2 then p.1.val.2 else p.1.val.1

/-- The second element, or target, of an ordered pair. -/
def dst (p : ArrowPair I) : I := if p.2 then p.1.val.1 else p.1.val.2

/-- The ordered pair with source and target exchanged. -/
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

/-- An ordered pair is determined by its source and its target. -/
theorem ext {p q : ArrowPair I} (h : src p = src q) (h' : dst p = dst q) : p = q := by
  obtain ⟨⟨⟨a, b⟩, ha⟩, s⟩ := p
  obtain ⟨⟨⟨c, d⟩, hc⟩, t⟩ := q
  change a < b at ha
  change c < d at hc
  cases s <;> cases t <;> simp [src, dst] at * <;> grind

/-- The number of the equalities `src p = src q` and `dst p = dst q` that hold. -/
def same (p q : ArrowPair I) : ℕ :=
  (if src p = src q then 1 else 0) + if dst p = dst q then 1 else 0

/-- The number of the equalities `src p = dst q` and `dst p = src q` that hold. -/
def opposite (p q : ArrowPair I) : ℕ :=
  (if src p = dst q then 1 else 0) + if dst p = src q then 1 else 0

theorem same_comm (p q : ArrowPair I) : same p q = same q p := by simp [same, eq_comm]

theorem opposite_comm (p q : ArrowPair I) : opposite p q = opposite q p := by
  simp [opposite, eq_comm, add_comm]

/-- If `(p, q)` and `(u, v)` have the same numbers `same` and `opposite`, then the coincidences
between `p` and `q` are those between `u` and `v`, or those between the reversed pairs of `u` and
`v`. -/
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

/-- Let `A` be a function of two ordered pairs that is invariant under the permutations of `I` and
under the simultaneous reversal of both pairs. Then `A p q = A u v` if `same p q = same u v` and
`opposite p q = opposite u v`. -/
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

/-- The real part of the entry of `A` at a chosen pair of ordered pairs with `same = a` and
`opposite = b`, or zero if there is none. The choice does not depend on `A`. -/
def sample (A : Matrix (ArrowPair I) (ArrowPair I) ℂ) (a b : ℕ) : ℝ := by
  classical
  exact if h : ∃ x : ArrowPair I × ArrowPair I, same x.1 x.2 = a ∧ opposite x.1 x.2 = b
    then (A h.choose.1 h.choose.2).re else 0

/-- **The entries of an invariant Hermitian matrix.** If `A` is Hermitian and invariant under the
permutations of `I` and under the simultaneous reversal of both pairs, then the entry `A p q` is the
real number `sample A (same p q) (opposite p q)`. -/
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
