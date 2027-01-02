/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IncidentPairs
import LGTLean.Net.AffineGram

/-!
# Gram reduction on pairs

For an amplitude `u` on each of `n` endpoints, form a rectangular
matrix with two entries per unordered pair, equal to the amplitudes
at the opposite endpoints. The second entry can be taken with either
sign. Its right Gram matrix is diagonal plus rank one, and in the
antisymmetric case even the diagonal is scalar.

This identity is independent of gauge theory and belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I : Type*} [Fintype I] [LinearOrder I]

/-- Ordered representatives of the unordered pairs of distinct elements. -/
abbrev PairIndex (I : Type*) [LinearOrder I] := {p : I × I // p.1 < p.2}

omit [Fintype I] in
/-- Pair sums (`s = 1`) and exterior multiplication up to sign (`s = -1`). -/
def pairFactor (s : ℂ) (u : I → ℂ) : Matrix (PairIndex I) I ℂ := Matrix.of fun q i ↦
  (if i = q.val.1 then u q.val.2 else 0) + if i = q.val.2 then s * u q.val.1 else 0

omit [Fintype I] in
private theorem pair_product {s : ℂ} (hs : s = 1 ∨ s = -1) (u : I → ℂ)
    (i j : I) (q : PairIndex I) :
    star (pairFactor s u q i) * pairFactor s u q j =
      if i = q.val.1 ∨ i = q.val.2 then
        (fun k ↦ if i = j then ((‖u k‖ ^ 2 : ℝ) : ℂ) else
          if j = k then s * u i * star (u j) else 0)
          (if i = q.val.1 then q.val.2 else q.val.1)
      else 0 := by
  obtain ⟨⟨a, b⟩, hab⟩ := q
  change a < b at hab
  simp only [pairFactor, Matrix.of_apply]
  by_cases hi : i = a
  · subst i
    by_cases hj : j = a
    · subst j
      simp [hab.ne, Complex.conj_mul']
    · by_cases hj' : j = b
      · subst j
        simp [hab.ne, hab.ne', mul_comm]
      · simp [hj, hj', Ne.symm hj]
  · by_cases hi' : i = b
    · subst i
      by_cases hj : j = b
      · subst j
        rcases hs with rfl | rfl <;> simp [hi, Complex.conj_mul']
      · by_cases hj' : j = a
        · subst j
          rcases hs with rfl | rfl <;> simp [hi, hab.ne, mul_comm]
        · simp [hi, hj, hj', Ne.symm hj]
    · simp [hi, hi']

/-- **Compression to a diagonal plus rank one**. For `s = -1`, the
right side is the scalar `‖u‖²` times the identity minus `u u†`. -/
theorem pairFactor_gram {s : ℂ} (hs : s = 1 ∨ s = -1) (u : I → ℂ) :
    (pairFactor s u)ᴴ * pairFactor s u =
      diagonal (fun i ↦ (normSqSum u : ℂ) - (1 + s) * ((‖u i‖ ^ 2 : ℝ) : ℂ)) +
        vecMulVec (fun i ↦ s * u i) (star u) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, pair_product hs, ← sum_filter]
  rw [sum_incident_pairs i (fun k ↦ if i = j then ((‖u k‖ ^ 2 : ℝ) : ℂ) else
    if j = k then s * u i * star (u j) else 0)]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, sum_erase_eq_sub (mem_univ i), Matrix.add_apply, diagonal_apply_eq,
      normSqSum, Complex.ofReal_sum, vecMulVec, Matrix.of_apply, Pi.star_apply, Complex.star_def,
      mul_assoc, Complex.mul_conj', Complex.ofReal_pow]
    ring
  · simp [hij, Ne.symm hij, diagonal_apply_ne, vecMulVec]

end ManyBody

end
