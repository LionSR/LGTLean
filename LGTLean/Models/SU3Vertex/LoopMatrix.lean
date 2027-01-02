/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.LoopChain
import LGTLean.Models.SU3Vertex.FactorSigns
import LGTLean.Net.InversePositive.FiveBand
import LGTLean.Net.InversePositive.LocalSigns

/-!
# Five-diagonal integer matrices on loop chains

The scalar clearing all columns is evaluated once per block.
The matrix entries can then be formed directly in the integers.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.InversePositive

theorem rates_const {R : Type*} [CommRing R] (s : Bool) (x y : Fin 3 → ℕ)
    (t n j : ℕ) (hj : j ≤ n) :
    rates (R := R) s (rise x j) (rise y (n - j)) t = rates s x y (t + 2 * n) := by
  have h : (↑(n - j) : R) = n - j := Nat.cast_sub hj
  funext i
  fin_cases i <;> simp [rates, factors, counts, rise, h] <;> ring

namespace LoopChain

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

/-- One common denominator for the chain. -/
def scale {R : Type*} [CommRing R] : R := denominator s Q.x Q.y (t + 2 * n)

theorem scale_pos : (0 : ℝ) < Q.scale s n t := denominator_pos _ _ _ _

theorem scale_eq {R : Type*} [CommRing R] {j : ℕ} (h : j ≤ n) :
    Q.scale s n t = (denominator s (rise Q.x j) (rise Q.y (n - j)) t : R) := by
  rw [scale, denominator, denominator, rates_const _ _ _ _ _ _ h]

/-- The denominator-cleared matrix in the signed basis. -/
def mat {R : Type*} [CommRing R] : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦
    let x := rise Q.x j.val
    let y := rise Q.y (n - j.val)
    fiveBand (center s x y t) (firstEntry s x y t) (secondSize x)
      (firstEntry s y x t) (secondSize y) i j

theorem map_scale {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f (Q.scale s n t) = Q.scale s n t := map_denominator f _ _ _ _

theorem map_mat {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    (Q.mat s n t).map f = Q.mat s n t := by
  ext i j
  simp only [Matrix.map_apply, mat, Matrix.of_apply, fiveBand, map_sub, map_add, apply_ite f,
    map_center, map_firstEntry, map_secondSize, map_zero]

theorem fiveZ : FiveZ (Q.mat s n t) := by
  constructor
  · intro i j hij
    rw [mat, Matrix.of_apply]
    dsimp only [fiveBand]
    rw [ite_eq_right (show i.val ≠ j.val from fun h ↦ hij (Fin.ext h))]
    refine sub_nonpos.mpr (le_trans (b := 0) ?_ ?_)
    · apply sub_nonpos.mpr
      exact add_nonneg (ite_nonneg (firstEntry_nonneg _ _ _ _) le_rfl)
        (ite_nonneg (secondSize_nonneg _) le_rfl)
    · exact add_nonneg (ite_nonneg (firstEntry_nonneg _ _ _ _) le_rfl)
        (ite_nonneg (secondSize_nonneg _) le_rfl)
  · intro i j hij
    rw [mat, Matrix.of_apply]
    dsimp only [fiveBand]
    rcases hij with h | h
    · rw [ite_eq_right (by omega), ite_eq_left h, ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]
      simpa using firstEntry_pos s (rise Q.x j.val) (rise Q.y (n - j.val)) t
        (rise_pos _ (by omega))
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left h, ite_eq_right (by omega)]
      simpa using firstEntry_pos s (rise Q.y (n - j.val)) (rise Q.x j.val) t
        (rise_pos _ (by omega))
  · intro i j hij
    simp only [mat, Matrix.of_apply, fiveBand]
    split_ifs <;> first | omega | ring

theorem connected : ConnectedZ (Q.mat s n t) := (Q.fiveZ s n t).connected

end LoopChain

end LGT.SU3Vertex.LoopChart

end
