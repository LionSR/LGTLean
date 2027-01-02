/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.SymmetricRow
import LGTLean.Net.Krylov.ContinuantBound

/-!
# An input-size bound on every integer row

If B is four plus the total of the six counts on the
short chain and the excess, each of the four entries
is bounded by B⁶. This scale is constant along the chain.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

section

namespace LGT.SU3Vertex.LoopChart

open ManyBody.FourTerm

/-- The common size parameter at a single row. -/
def breadth (x y : Fin 3 → ℕ) (t : ℕ) :=
  perimeter x + perimeter y + t + 4

theorem breadth_symm (x y : Fin 3 → ℕ) (t : ℕ) :
    breadth x y t = breadth y x t := by rw [breadth,breadth,add_comm (perimeter x)]

theorem edgeNear_le (x y : Fin 3 → ℕ) (t : ℕ) :
    edgeNear x y t ≤ (breadth x y t : ℝ) ^ 3 := by
  rw [edgeNear_symmetric, ← sub_nonneg]
  simp only [intercept,faceTotal,perimeter,second,volume,counts,breadth]
  push_cast
  ring_nf
  positivity

private theorem unit_le (x y : Fin 3 → ℕ) (t : ℕ) {i : ℕ} (hi : i ≤ 2) :
    (volume (counts (rise x i)) : ℝ) ≤ (breadth x y t : ℝ) ^ 3 := by
  have h (j : Fin 3) : (counts (rise x i) j : ℝ) ≤ breadth x y t := by
    simp only [counts,rise]
    exact_mod_cast (show x j + i ≤ breadth x y t by
      unfold breadth perimeter
      fin_cases j <;> simp <;> omega)
  rw [volume,pow_succ,sq]
  exact mul_le_mul (mul_le_mul (h 0) (h 1) (counts_nonneg _ 1) (by positivity)) (h 2)
    (counts_nonneg _ 2) (by positivity)

namespace LoopChain

variable (Q : LoopChain) (n t : ℕ)

def rowScale := breadth Q.x Q.y t + 3*n

theorem rowScale_eq {i : ℕ} (hi : i ≤ n) :
    breadth (rise Q.x i) (rise Q.y (n - i)) t = Q.rowScale n t := by
  simp only [rowScale,breadth,perimeter,rise]
  omega

private theorem inner_le (x y : Fin 3 → ℕ) (t : ℕ) :
    (innerSlot t x y : ℝ) ≤ (breadth x y t : ℝ) ^ 6 := by
  have h := unit_le x y t (by decide : 1 ≤ 2)
  rw [rise_succ,rise_zero] at h
  rw [innerSlot,show 6 = 3 + 3 by decide,pow_add]
  exact mul_le_mul h (edgeNear_le _ _ _) (edgeNear_pos _ _ _).le (by positivity)

private theorem outer_le (x y : Fin 3 → ℕ) (t : ℕ) :
    (outerSlot x : ℝ) ≤ (breadth x y t : ℝ) ^ 6 := by
  have h := unit_le x y t (by decide : 1 ≤ 2)
  have h' := unit_le x y t (by decide : 2 ≤ 2)
  rw [rise_succ,rise_zero] at h
  rw [rise_succ,rise_succ,rise_zero] at h'
  rw [outerSlot,show 6 = 3 + 3 by decide,pow_add]
  exact mul_le_mul h h' (volume_nonneg _) (by positivity)

/-- Uniform in the site, including both boundary rows. -/
theorem row_bound_real {i : ℕ} (hi : i ≤ n) :
    (Q.zeroRow n t i).Bound ((Q.rowScale n t : ℝ) ^ 6) := by
  have hg := Q.dominates_real n t
  constructor
  · rw [abs_of_nonneg (hg.a i (by omega)),← Q.rowScale_eq n t hi,breadth_symm]
    simp only [zeroRow]
    split
    · positivity
    · exact outer_le _ _ _
  · rw [abs_of_pos (hg.b i (by omega)),← Q.rowScale_eq n t hi,breadth_symm]
    exact inner_le _ _ _
  · rw [abs_of_pos (hg.c i (by omega)),← Q.rowScale_eq n t hi]
    exact inner_le _ _ _
  · rw [abs_of_nonneg (hg.d i (by omega)),← Q.rowScale_eq n t hi]
    simp only [zeroRow]
    split
    · positivity
    · exact outer_le _ _ _

theorem row_bound {i : ℕ} (hi : i ≤ n) :
    (Q.zeroRow n t i).Bound ((Q.rowScale n t : ℤ) ^ 6) := by
  obtain ⟨ha,hb,hc,hd⟩ := Q.row_bound_real n t hi
  rw [← Q.map_row_a n t (Int.castRingHom ℝ),Int.coe_castRingHom] at ha
  rw [← Q.map_row_b n t (Int.castRingHom ℝ),Int.coe_castRingHom] at hb
  rw [← Q.map_row_c n t (Int.castRingHom ℝ),Int.coe_castRingHom] at hc
  rw [← Q.map_row_d n t (Int.castRingHom ℝ),Int.coe_castRingHom] at hd
  dsimp only at ha hb hc hd
  exact ⟨by exact_mod_cast ha,by exact_mod_cast hb,by exact_mod_cast hc,by exact_mod_cast hd⟩

end LoopChain

end LGT.SU3Vertex.LoopChart

end
