/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairCommutant
import LGTLean.Net.PairPolynomial

/-!
# Dimension reduction for the permutation-invariant even block

For `D` vertices, adding a constant matrix to the unsigned Gram matrix
does not increase its factor width. Absorb the constant in one factor,
use the rectangular determinant identity and take a rank-one determinant
in dimension `D`. This file belongs in QICLean.
-/

open Matrix Finset Polynomial

noncomputable section

namespace ManyBody

variable {I : Type*} [LinearOrder I] [Fintype I]

theorem card_pairIndex (I : Type*) [LinearOrder I] [Fintype I] :
    Fintype.card (PairIndex I) = (Fintype.card I).choose 2 := by
  let f (i : I) (p : PairIndex I) : ℕ := if i = p.val.1 ∨ i = p.val.2 then 1 else 0
  have hc (i : I) : ∑ p, f i p = Fintype.card I - 1 := by
    simp only [f, ← sum_filter]
    simpa [card_erase_of_mem] using sum_incident_pairs i (fun _ ↦ (1 : ℕ))
  have hr (p : PairIndex I) : ∑ i, f i p = 2 := by
    have h (i : I) : f i p = (if i = p.val.1 then 1 else 0) + if i = p.val.2 then 1 else 0 := by
      by_cases hi : i = p.val.1
      · simp [f, hi, p.property.ne]
      · simp [f, hi]
    simp [h, sum_add_distrib]
  have h : ∑ p, ∑ i, f i p = ∑ i, ∑ p, f i p := sum_comm
  simp only [hr, hc, sum_const, card_univ, smul_eq_mul] at h
  rw [Nat.choose_two_right, ← h]
  omega

variable (I) in
private def pairRight (y z : ℝ) : Matrix I (PairIndex I) ℂ :=
  (y : ℂ) • (pairIncidence I)ᴴ + Matrix.of fun _ _ ↦ (z : ℂ) / 2

private theorem pairEven_factor (x y z : ℝ) :
    pairEven I x y z = (x : ℂ) • 1 + pairIncidence I * pairRight I y z := by
  rw [pairEven, affineGram, pairRight, Matrix.mul_add, Matrix.mul_smul, ← add_assoc]
  congr 1
  ext p q
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, ← sum_mul]
  have h := congrFun (pairIncidence_rows (I := I)) p
  simp only [mulVec, dotProduct, mul_one] at h
  rw [h]
  ring

private theorem pair_dual (x y z : ℝ) :
    (x : ℂ) • 1 + pairRight I y z * pairIncidence I =
      ((x + (Fintype.card I - 2) * y : ℝ) : ℂ) • 1 +
        vecMulVec (fun _ : I ↦ (y : ℂ) + z / 2 * (Fintype.card I - 1)) (fun _ : I ↦ 1) := by
  rw [pairRight, Matrix.add_mul, Matrix.smul_mul]
  have he : (Matrix.of fun (_ : I) (_ : PairIndex I) ↦ (z : ℂ) / 2) * pairIncidence I =
      Matrix.of fun _ _ ↦ (z : ℂ) / 2 * (Fintype.card I - 1) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, ← mul_sum]
    have : Nonempty I := ⟨i⟩
    have h := congrFun (pairIncidence_cols (I := I)) j
    simpa [mulVec, dotProduct, pairIncidence, pairFactor] using congrArg ((z : ℂ) / 2 * ·) h
  rw [he, pairIncidence, pairFactor_gram (Or.inl rfl)]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [normSqSum, vecMulVec]
    ring
  · simp [hij, normSqSum, vecMulVec]

omit [LinearOrder I] in
theorem charpoly_constant_shift [DecidableEq I] (w a : ℂ) (h : 1 ≤ Fintype.card I) :
    (w • (1 : Matrix I I ℂ) + vecMulVec (fun _ ↦ a) (fun _ ↦ 1)).charpoly =
      (X - C (w + Fintype.card I * a)) * (X - C w) ^ (Fintype.card I - 1) := by
  have h1 : (X : ℂ[X]) ^ Fintype.card I = X * X ^ (Fintype.card I - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel h]
  have h2 : (fun _ : I ↦ a) ⬝ᵥ (fun _ ↦ (1 : ℂ)) = Fintype.card I * a := by simp [dotProduct]
  rw [charpoly_shift, Matrix.charpoly_vecMulVec, h2, h1, Polynomial.smul_eq_C_mul,
    Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.C_mul_comp, Polynomial.X_comp,
    Polynomial.X_pow_comp, map_add]
  ring

/-- A polynomial identity that is also valid when there are fewer
pairs than vertices. -/
theorem charpoly_pairEven_dual (x y z : ℝ) (h : 1 ≤ Fintype.card I) :
    let d := Fintype.card I
    (X - C (x : ℂ)) ^ d * (pairEven I x y z).charpoly =
      (X - C (x : ℂ)) ^ (d.choose 2) *
        ((X - C ((x + 2 * (d - 1) * y + d * (d - 1) / 2 * z : ℝ) : ℂ)) *
          (X - C ((x + (d - 2) * y : ℝ) : ℂ)) ^ (d - 1)) := by
  have h1 := congrArg (fun p : ℂ[X] ↦ p.comp (X - C (x : ℂ)))
    (Matrix.charpoly_mul_comm' (pairIncidence I) (pairRight I y z))
  simp only [mul_comp, pow_comp, X_comp, card_pairIndex] at h1
  have h2 : ((x + (Fintype.card I - 2) * y : ℝ) : ℂ) + Fintype.card I *
      ((y : ℂ) + z / 2 * (Fintype.card I - 1)) =
      ((x + 2 * (Fintype.card I - 1) * y + Fintype.card I * (Fintype.card I - 1) / 2 * z :
        ℝ) : ℂ) := by push_cast; ring
  dsimp only
  rw [pairEven_factor, charpoly_shift, h1, ← charpoly_shift, pair_dual,
    charpoly_constant_shift _ _ h, h2]

end ManyBody

end
