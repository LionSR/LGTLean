/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.EnergyTrace
import LGTLean.Examples.AbelianFlow.ExcitationStream
import LGTLean.Net.Syndrome.Signs

/-!
# The multiplicities of the energies at zero field

Let `G` be a finite abelian group. The links of the `L × L` torus are the pairs `(v, b)` of a base
point `v ∈ ℤ_L × ℤ_L` and a direction, horizontal (`false`) or vertical (`true`). The Hilbert space
has the orthonormal basis of all configurations `g : TorusLink L L → G`; no gauge constraint is
imposed. Let `q = |G|` and `n = L ^ 2`. The Hamiltonian at zero fields,
`twoFieldMatrix G L 0 b J 0 = b ∑ v, (1 - Q_v) + J ∑ v, (1 - R_v)` with real `b`, `J` of any sign,
has the eigenvalues `k b + l J`, where `k` is the number of nontrivial fluxes and `l` the number of
nontrivial charges. The dimension of its eigenspace at a real number `e` is

    ∑ {(k, l) | k b + l J = e}, ways q n k · ways q n l,    0 ≤ k, l ≤ n,

with the natural numbers `ways q n k = (n choose k) ((q - 1) ^ k + (-1) ^ k (q - 1))`. These satisfy
`∑ k, ways q n k = q ^ n`, so that all dimensions add up to `q ^ (2 n)`.

## Main results

* `LGT.AbelianFields.FourierTree.sum_ways`: the sum of the weights.
* `LGT.AbelianFields.FourierTree.multiplicity`: the dimension of an eigenspace.
-/

open Finset Matrix ManyBody

namespace LGT.AbelianFields.FourierTree

/-- For `q ≥ 1`, the natural number `pattern q k` is `(q - 1) ^ k + (q - 1) (-1) ^ k`. -/
theorem pattern_cast {q : ℕ} (hq : 0 < q) (k : ℕ) :
    (pattern q k : ℂ) = patternCount q k :=
  Syndrome.pattern_formula hq k

/-- For `q ≥ 1`, the natural number `ways q n k` is the complex number `count q n k`. -/
theorem ways_cast {q : ℕ} (hq : 0 < q) (n k : ℕ) : (ways q n k : ℂ) = count q n k := by
  rw [ways, Nat.cast_mul, pattern_cast hq, count]

/-- For `q, n ≥ 1`, `∑ k ≤ n, ways q n k = q ^ n`. -/
theorem sum_ways {q n : ℕ} (hq : 0 < q) (hn : 0 < n) :
    ∑ k ∈ range (n + 1), ways q n k = q ^ n := by
  apply Nat.cast_injective (R := ℂ)
  simp only [Nat.cast_sum, ways_cast hq, Nat.cast_pow, count, patternCount]
  have h (x : ℂ) : ∑ k ∈ range (n + 1), (n.choose k : ℂ) * x ^ k = (x + 1) ^ n := by
    rw [add_pow]
    exact sum_congr rfl fun _ _ ↦ by rw [one_pow, mul_one, mul_comm]
  simp only [mul_add, sum_add_distrib, h, sub_add_cancel]
  have he : ∑ k ∈ range (n + 1), (n.choose k : ℂ) * ((q - 1) * (-1) ^ k) =
      (q - 1) * ∑ k ∈ range (n + 1), (n.choose k : ℂ) * (-1) ^ k := by
    rw [Finset.mul_sum]
    exact sum_congr rfl fun _ _ ↦ mul_left_comm ..
  rw [he, h, neg_add_cancel, zero_pow hn.ne', mul_zero, add_zero]

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]

/-- **The dimension of an eigenspace at zero fields.** For real `b`, `J`, `e`, the eigenspace of
`twoFieldMatrix G L 0 b J 0` at `e` has the dimension
`∑ k, l ≤ L ^ 2, ways |G| (L ^ 2) k · ways |G| (L ^ 2) l`, where the sum is over the pairs with
`k b + l J = e`. -/
theorem multiplicity (b J e : ℝ) :
    Module.finrank ℂ (groundSpace (twoFieldMatrix G L 0 b J 0) e) =
      ∑ k ∈ range (L ^ 2 + 1), ∑ l ∈ range (L ^ 2 + 1),
        if k * b + l * J = e then ways (Fintype.card G) (L ^ 2) k *
          ways (Fintype.card G) (L ^ 2) l else 0 := by
  rw [← weighted_const]
  apply Nat.cast_injective (R := ℂ)
  rw [multiplicity_sum]
  have h := sum_counts (G := G) (L := L) b J (fun a ↦ if a = e then 1 else 0)
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_mul,
    ways_cast Fintype.card_pos, mul_ite, mul_one, mul_zero] using h

end LGT.AbelianFields.FourierTree
