/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairOrbits
import LGTLean.Net.ParityLift
import LGTLean.Net.AffineGram
import LGTLean.Net.PairPoincare

/-!
# Permutation-invariant matrices on ordered pairs

Let `I` be a finite ordered set. An ordered pair of distinct elements, written as an element of
`ManyBody.ArrowPair I`, is a pair `a < b` with a Boolean that exchanges source and target. This file
classifies the Hermitian matrices on the ordered pairs that are invariant under all permutations of
`I` and under the simultaneous reversal of both pairs: they form a family with five real parameters.

The reversal splits such a matrix into a block on the even functions and one on the odd functions,
both indexed by the pairs `a < b`. Let `M` be the incidence matrix with `(M v)(a, b) = v a + v b`,
and `N` the one with `(N v)(a, b) = v a - v b` (`ManyBody.pairFactor (-1) 1`), and let `J` have all
entries `1`. The even block is `x + y M Mᴴ + z J` and the odd block is `u + v N Nᴴ`. The entry of an
invariant matrix at `(p, q)` depends only on the number `same p q` of equalities source–source and
target–target and the number `opposite p q` of equalities source–target and target–source.

## Main definitions

* `ManyBody.PairCoefficients`: the five parameters.
* `ManyBody.pairEven`, `ManyBody.pairOdd`, `ManyBody.pairOperator`: the blocks and the full matrix.
* `ManyBody.pairCoefficientsOfEntries`: the parameters as functions of the entries.

## Main results

* `ManyBody.eq_pairOperator`: every invariant Hermitian matrix is a `pairOperator`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

/-- The five real parameters of an invariant matrix on the ordered pairs: the even block is
`x + y M Mᴴ + z J` and the odd block `u + v N Nᴴ`, with the incidence matrices `M` of sums and `N`
of differences and the matrix `J` of ones. -/
structure PairCoefficients where
  /-- The coefficient of the identity in the even block. -/
  x : ℝ
  /-- The coefficient of `M Mᴴ` in the even block. -/
  y : ℝ
  /-- The coefficient of the matrix of ones in the even block. -/
  z : ℝ
  /-- The coefficient of the identity in the odd block. -/
  u : ℝ
  /-- The coefficient of `N Nᴴ` in the odd block. -/
  v : ℝ

variable (I : Type*) [LinearOrder I] [Fintype I]

/-- The even block `x + y M Mᴴ + z J` on the pairs `a < b`, where `M` has the entries `1` at both
elements of a pair and `J` is the matrix of ones. -/
def pairEven (x y z : ℝ) : Matrix (PairIndex I) (PairIndex I) ℂ :=
  affineGram x y (pairIncidence I) + Matrix.of fun _ _ ↦ (z : ℂ)

/-- The odd block `u + v N Nᴴ` on the pairs `a < b`, where `N` has the entries `1` and `-1` at the
two elements of a pair. -/
def pairOdd (u v : ℝ) : Matrix (PairIndex I) (PairIndex I) ℂ :=
  affineGram u v (pairFactor (-1) fun _ ↦ 1)

/-- The matrix on the ordered pairs with the even block `pairEven` and the odd block `pairOdd`. -/
def pairOperator (c : PairCoefficients) : Matrix (ArrowPair I) (ArrowPair I) ℂ :=
  parityLift (pairEven I c.x c.y c.z) (pairOdd I c.u c.v)

variable {I}
open ArrowPair

private theorem gram_entry {s : ℂ} (hs : s = 1 ∨ s = -1) (p q : PairIndex I) :
    (pairFactor s (fun _ : I ↦ 1) * (pairFactor s (fun _ : I ↦ 1))ᴴ) p q =
      (same (p, false) (q, false) : ℂ) + s * opposite (p, false) (q, false) := by
  rcases hs with rfl | rfl <;>
    simp [Matrix.mul_apply, pairFactor, add_mul, sum_add_distrib, ite_mul, same, opposite, src, dst]
    <;> split_ifs <;> norm_num

/-- The entries of the even block: `x δ_{pq} + y (same p q + opposite p q) + z`. -/
theorem pairEven_apply (x y z : ℝ) (p q : PairIndex I) :
    pairEven I x y z p q = (if p = q then (x : ℂ) else 0) +
      y * ((same (p, false) (q, false) : ℂ) + opposite (p, false) (q, false)) + z := by
  simp only [pairEven, affineGram, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, pairIncidence, gram_entry (Or.inl rfl), one_mul, Matrix.one_apply]
  split <;> simp

/-- The entries of the odd block: `u δ_{pq} + v (same p q - opposite p q)`. -/
theorem pairOdd_apply (u v : ℝ) (p q : PairIndex I) :
    pairOdd I u v p q = (if p = q then (u : ℂ) else 0) +
      v * ((same (p, false) (q, false) : ℂ) - opposite (p, false) (q, false)) := by
  simp only [pairOdd, affineGram, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    gram_entry (Or.inr rfl), neg_one_mul, Matrix.one_apply, sub_eq_add_neg]
  split <;> simp

omit [Fintype I] in
private theorem counts (p q : PairIndex I) :
    (p = q ∧ same (p, false) (q, false) = 2 ∧ opposite (p, false) (q, false) = 0) ∨
      (p ≠ q ∧ ((same (p, false) (q, false) = 1 ∧ opposite (p, false) (q, false) = 0) ∨
        (same (p, false) (q, false) = 0 ∧ opposite (p, false) (q, false) = 1) ∨
        (same (p, false) (q, false) = 0 ∧ opposite (p, false) (q, false) = 0))) := by
  obtain ⟨⟨a, b⟩, hab⟩ := p
  obtain ⟨⟨c, d⟩, hcd⟩ := q
  change a < b at hab
  change c < d at hcd
  simp only [same, opposite, src, dst, Bool.false_eq_true, ite_false]
  grind

/-- The parameters of the matrix whose entry at two pairs with `a` coincidences source–source and
target–target and `b` coincidences source–target and target–source is `f a b`. -/
def pairCoefficientsOfEntries (f : ℕ → ℕ → ℝ) : PairCoefficients :=
  ⟨f 2 0 + f 0 2 - 2 * (f 1 0 + f 0 1) + 2 * f 0 0,
    f 1 0 + f 0 1 - 2 * f 0 0, 2 * f 0 0, f 2 0 - f 0 2 - 2 * (f 1 0 - f 0 1), f 1 0 - f 0 1⟩

private theorem entries_blocks (f : ℕ → ℕ → ℝ) (p q : PairIndex I) :
    let c := pairCoefficientsOfEntries f
    let n := same (p, false) (q, false)
    let m := opposite (p, false) (q, false)
    pairEven I c.x c.y c.z p q = (f n m : ℂ) + f m n ∧
      pairOdd I c.u c.v p q = (f n m : ℂ) - f m n := by
  simp only [pairEven_apply, pairOdd_apply, pairCoefficientsOfEntries]
  rcases counts p q with ⟨h, hn, hm⟩ | ⟨h, ⟨hn, hm⟩ | ⟨hn, hm⟩ | ⟨hn, hm⟩⟩ <;>
    rw [hn, hm] <;> simp only [h, ↓reduceIte] <;>
    push_cast <;> constructor <;> ring

/-- The matrix with the parameters `pairCoefficientsOfEntries f` has the entry
`f (same p q) (opposite p q)` at `(p, q)`. -/
theorem pairOperator_entries (f : ℕ → ℕ → ℝ) (p q : ArrowPair I) :
    pairOperator I (pairCoefficientsOfEntries f) p q = (f (same p q) (opposite p q) : ℂ) := by
  obtain ⟨p, s⟩ := p
  obtain ⟨q, t⟩ := q
  simp only [pairOperator, parityLift, Matrix.of_apply, parityMix,
    (entries_blocks f p q).1, (entries_blocks f p q).2]
  cases s <;> cases t <;> simp [same, opposite, src, dst, add_comm] <;> ring

/-- **Classification with five parameters.** A Hermitian matrix on the ordered pairs of distinct
elements of `I` that is invariant under all permutations of `I` and under the simultaneous reversal
of both pairs is `pairOperator I c`, where `c` is computed from the entries of the matrix. -/
theorem eq_pairOperator {A : Matrix (ArrowPair I) (ArrowPair I) ℂ} (hA : A.IsHermitian)
    (ha : ∀ (σ : Equiv.Perm I) p q u v, σ (src p) = src u → σ (dst p) = dst u →
      σ (src q) = src v → σ (dst q) = dst v → A p q = A u v)
    (hr : ∀ p q, A (reverse p) (reverse q) = A p q) :
    A = pairOperator I (pairCoefficientsOfEntries (sample A)) := by
  exact Matrix.ext fun i j ↦
    (ArrowPair.eq_sample hA ha hr i j).trans (pairOperator_entries _ i j).symm

end ManyBody

end
