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
# The algebra of permutation-invariant oriented pairs

A simultaneous reversal symmetry splits the matrix into an even
and an odd block. The even block uses the identity, the unsigned
incidence Gram matrix and the matrix of ones. The odd block uses
the identity and the signed incidence Gram matrix. All coefficients
are real for a Hermitian matrix. This file belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

/-- The five real coefficients in the incidence basis. -/
structure PairCoefficients where
  x : ℝ
  y : ℝ
  z : ℝ
  u : ℝ
  v : ℝ

variable (I : Type*) [LinearOrder I] [Fintype I]

/-- Even block in the commutant of the vertex permutations. -/
def pairEven (x y z : ℝ) : Matrix (PairIndex I) (PairIndex I) ℂ :=
  affineGram x y (pairIncidence I) + Matrix.of fun _ _ ↦ (z : ℂ)

/-- Odd block in the commutant of the vertex permutations. -/
def pairOdd (u v : ℝ) : Matrix (PairIndex I) (PairIndex I) ℂ :=
  affineGram u v (pairFactor (-1) fun _ ↦ 1)

/-- The full matrix in the oriented basis. -/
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

theorem pairEven_apply (x y z : ℝ) (p q : PairIndex I) :
    pairEven I x y z p q = (if p = q then (x : ℂ) else 0) +
      y * ((same (p, false) (q, false) : ℂ) + opposite (p, false) (q, false)) + z := by
  simp only [pairEven, affineGram, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    smul_eq_mul, pairIncidence, gram_entry (Or.inl rfl), one_mul, Matrix.one_apply]
  split <;> simp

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

/-- Convert the five possible entries into the two incidence blocks. -/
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

theorem pairOperator_entries (f : ℕ → ℕ → ℝ) (p q : ArrowPair I) :
    pairOperator I (pairCoefficientsOfEntries f) p q = (f (same p q) (opposite p q) : ℂ) := by
  obtain ⟨p, s⟩ := p
  obtain ⟨q, t⟩ := q
  simp only [pairOperator, parityLift, Matrix.of_apply, parityMix,
    (entries_blocks f p q).1, (entries_blocks f p q).2]
  cases s <;> cases t <;> simp [same, opposite, src, dst, add_comm] <;> ring

/-- **Five-parameter classification** of invariant Hermitian matrices. -/
theorem eq_pairOperator {A : Matrix (ArrowPair I) (ArrowPair I) ℂ} (hA : A.IsHermitian)
    (ha : ∀ (σ : Equiv.Perm I) p q u v, σ (src p) = src u → σ (dst p) = dst u →
      σ (src q) = src v → σ (dst q) = dst v → A p q = A u v)
    (hr : ∀ p q, A (reverse p) (reverse q) = A p q) :
    A = pairOperator I (pairCoefficientsOfEntries (sample A)) := by
  exact Matrix.ext fun i j ↦
    (ArrowPair.eq_sample hA ha hr i j).trans (pairOperator_entries _ i j).symm

end ManyBody

end
