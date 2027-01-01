/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU3Vertex.EdgeDescent
import LGTLean.Net.Krylov.PositiveContinuants

/-!
# Four consecutive positions for single-triple annihilation

One row is indexed by a pair of short-chain triples `x,y`.
In the longer chain its two central entries come from removing
a reverse or forward triangle respectively. At the ends the
outer coefficients are suppressed.
-/

open MvPolynomial
open scoped MvPolynomial.Fock InnerProductSpace

noncomputable section

namespace LGT.SU3Vertex.LoopChart.LoopChain

open Matrix ManyBody.InversePositive

variable (Q : LoopChain) (s : Bool) (n t : ℕ)

open ManyBody.FourTerm

/-- Magnitude on the nearest position, and on the next. -/
def innerSlot {R : Type*} [CommRing R] (x y : Fin 3 → ℕ) :=
  volume (counts (x + 1)) * (edgeNear x y t : R)

def outerSlot {R : Type*} [CommRing R] (x : Fin 3 → ℕ) :=
  (volume (counts (x + 1)) : R) * volume (counts (x + 1 + 1))

def zeroRow {R : Type*} [CommRing R] (i : ℕ) : Row R :=
  let x := rise Q.x i
  let y := rise Q.y (n - i)
  ⟨if i = 0 then 0 else outerSlot y, innerSlot t y x, innerSlot t x y,
    if i = n then 0 else outerSlot x⟩

theorem row_left {R : Type*} [CommRing R] : (Q.zeroRow n t 0 : Row R).a = 0 := by simp [zeroRow]

theorem row_right {R : Type*} [CommRing R] :
    (Q.zeroRow n t (n + 1 - 1) : Row R).d = 0 := by simp [zeroRow]

theorem slot_pos (x y : Fin 3 → ℕ) : (0 : ℝ) < innerSlot t x y :=
  mul_pos (volume_pos _ fun _ ↦ Nat.succ_pos _) (edgeNear_pos _ _ _)

theorem outer_nonneg (x : Fin 3 → ℕ) : (0 : ℝ) ≤ outerSlot x :=
  mul_nonneg (volume_nonneg _) (volume_nonneg _)

theorem outer_lt_next (x y : Fin 3 → ℕ) :
    (outerSlot x : ℝ) < innerSlot t (x + 1) y := by
  have hx := add_nonneg (counts_nonneg (x + 1)) (zero_le_one : (0 : Fin 3 → ℝ) ≤ 1)
  have hy := counts_nonneg y
  have h : Controls (rates true (x + 1) y t) (counts (x + 1) + 1) (counts y) := by
    simp only [rates,ite_true,← factors_left]
    exact controls_factors hx hy (Nat.cast_nonneg t)
  rw [outerSlot,innerSlot,mul_comm]
  apply mul_lt_mul_of_pos_left _ (volume_pos _ fun _ ↦ Nat.succ_pos _)
  exact (volume_mono (counts_nonneg _) (le_add_of_nonneg_right zero_le_one)).trans_lt
    ((h.volume_lt hx hy).trans (h.lt_near hx hy))

theorem dominates_real : Dominates (Q.zeroRow n t (R := ℝ)) (n + 1) where
  a i _ := by simp only [zeroRow]; split <;> [exact le_rfl; exact outer_nonneg _]
  b _ _ := slot_pos _ _ _
  c _ _ := slot_pos _ _ _
  d i _ := by simp only [zeroRow]; split <;> [exact le_rfl; exact outer_nonneg _]
  gap i hi := by
    simp only [zeroRow, Nat.succ_ne_zero, ite_false, show i ≠ n by omega]
    rw [mul_comm (innerSlot _ _ _),show n - i = n - (i + 1) + 1 by omega,
      rise_succ Q.y, rise_succ Q.x]
    exact (mul_le_mul_of_nonneg_right (outer_lt_next _ _ _).le (outer_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left (outer_lt_next _ _ _) (slot_pos _ _ _))

theorem map_row_a {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : ℕ) :
    f (Q.zeroRow n t i).a = (Q.zeroRow n t i).a := by
  simp only [zeroRow,outerSlot,apply_ite f,map_mul,map_zero,map_volume,map_counts]

theorem map_row_b {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : ℕ) :
    f (Q.zeroRow n t i).b = (Q.zeroRow n t i).b := by
  simp only [zeroRow,innerSlot,map_mul,map_volume,map_counts,map_edgeNear]

theorem map_row_c {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : ℕ) :
    f (Q.zeroRow n t i).c = (Q.zeroRow n t i).c := by
  simp only [zeroRow,innerSlot,map_mul,map_volume,map_counts,map_edgeNear]

theorem map_row_d {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : ℕ) :
    f (Q.zeroRow n t i).d = (Q.zeroRow n t i).d := by
  simp only [zeroRow,outerSlot,apply_ite f,map_mul,map_zero,map_volume,map_counts]

theorem dominates : Dominates (Q.zeroRow n t (R := ℤ)) (n + 1) where
  a i h := by
    have hh := (Q.dominates_real n t).a i h
    rw [← map_row_a _ _ _ (Int.castRingHom ℝ),Int.coe_castRingHom] at hh
    dsimp only at hh
    exact_mod_cast hh
  b i h := by
    have hh := (Q.dominates_real n t).b i h
    rw [← map_row_b _ _ _ (Int.castRingHom ℝ),Int.coe_castRingHom] at hh
    dsimp only at hh
    exact_mod_cast hh
  c i h := by
    have hh := (Q.dominates_real n t).c i h
    rw [← map_row_c _ _ _ (Int.castRingHom ℝ),Int.coe_castRingHom] at hh
    dsimp only at hh
    exact_mod_cast hh
  d i h := by
    have hh := (Q.dominates_real n t).d i h
    rw [← map_row_d _ _ _ (Int.castRingHom ℝ),Int.coe_castRingHom] at hh
    dsimp only at hh
    exact_mod_cast hh
  gap i h := by
    have hh := (Q.dominates_real n t).gap i h
    rw [← map_row_a _ _ _ (Int.castRingHom ℝ), ← map_row_b _ _ _ (Int.castRingHom ℝ),
      ← map_row_c _ _ _ (Int.castRingHom ℝ), ← map_row_d _ _ _ (Int.castRingHom ℝ),
      Int.coe_castRingHom] at hh
    dsimp only at hh
    exact_mod_cast hh

end LGT.SU3Vertex.LoopChart.LoopChain

end
