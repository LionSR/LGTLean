/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.EnergyTrace
import LGTLean.Examples.AbelianFlow.ExcitationStream
import LGTLean.Net.Syndrome.Signs

/-!
# Exact integer multiplicities for the full link space

There are at most (n + 1)² possible pairs of excitation counts, with
n = L². The formula counts every contribution at an energy, for real
couplings of any sign. The single-species counts add to |G|^n.
-/

open Finset Matrix ManyBody

namespace LGT.AbelianFields.FourierTree

theorem pattern_cast {q : ℕ} (hq : 0 < q) (k : ℕ) :
    (pattern q k : ℂ) = patternCount q k :=
  Syndrome.pattern_formula hq k

theorem ways_cast {q : ℕ} (hq : 0 < q) (n k : ℕ) : (ways q n k : ℂ) = count q n k := by
  rw [ways, Nat.cast_mul, pattern_cast hq, count]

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

/-- **Full exact energy multiplicity.** Sign and accidental coincidences between
the two contributions are unrestricted. -/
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
