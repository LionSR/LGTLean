/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.Forest
import LGTLean.Gauge.QuadraticFlux
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Real and integer electric energies

For a fixed divergence the least square-sum of an integer flow is at
least the Coulomb cost, with no factor of one half in either convention.
The difference is at most one quarter of the size of a single cut of
the graph. Indeed the dual potential of Frank and Murota,
arXiv:2007.03507v3, Theorem 5.2, (5.12), divided by two is an admissible
test for the real problem. Each link whose endpoints have different
parities then incurs a rounding cost of one quarter.

Both costs change by the same amount under translation by an integer
gradient. In particular their difference depends only on the class of
the prescribed divergence modulo integer Laplacians.
-/

open Finset

noncomputable section

namespace LGT.Lattice

variable {V E : Type*} (Λ : Lattice V E) [Fintype V] [Fintype E]

/-- The dual objective for the minimum of the sum of squares over real
fluxes of divergence `q`, evaluated at the real potential `p`. -/
def coulombTest (q : V → ℤ) (p : V → ℝ) : ℝ :=
  2 * (∑ v, p v * q v) - ∑ e, (p (Λ.src e) - p (Λ.dst e)) ^ 2

/-- Twice the electrostatic energy, with the coupling set to one.
The intended domain consists of divergences of integer fluxes. -/
def coulombCost (q : V → ℤ) : ℝ := sSup (Set.range (Λ.coulombTest q))

variable [DecidableEq V]

/-- The loss in a dual test is exactly the squared distance to its gradient. -/
theorem sum_sq_sub_coulombTest (u : E → ℤ) (p : V → ℝ) :
    (∑ e, (u e : ℝ) ^ 2) - Λ.coulombTest (Λ.divergence u) p =
      ∑ e, ((u e : ℝ) - (p (Λ.src e) - p (Λ.dst e))) ^ 2 := by
  have h := Λ.sum_divergence_zsmul u p
  simp only [zsmul_eq_mul'] at h
  rw [coulombTest, h, Finset.mul_sum, ← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun e _ ↦ by ring

/-- Thomson's bound for every integer flux. -/
theorem coulombTest_le_sum_sq (u : E → ℤ) (p : V → ℝ) :
    Λ.coulombTest (Λ.divergence u) p ≤ ∑ e, (u e : ℝ) ^ 2 := by
  rw [← sub_nonneg, sum_sq_sub_coulombTest]
  exact sum_nonneg fun _ _ ↦ sq_nonneg _

theorem coulombTest_le (u : E → ℤ) (p : V → ℝ) :
    Λ.coulombTest (Λ.divergence u) p ≤ Λ.coulombCost (Λ.divergence u) := by
  refine le_csSup ⟨∑ e, (u e : ℝ) ^ 2, ?_⟩ ⟨p, rfl⟩
  rintro _ ⟨x, rfl⟩
  exact Λ.coulombTest_le_sum_sq u x

theorem coulombCost_le_sum_sq (u : E → ℤ) :
    Λ.coulombCost (Λ.divergence u) ≤ ∑ e, (u e : ℝ) ^ 2 := by
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  exact Λ.coulombTest_le_sum_sq u p

/-- The difference between electric and Coulomb energy is unchanged when
one adds an integer gradient to the electric field. -/
theorem sum_sq_sub_coulombCost_add_gradient (u : E → ℤ) (φ : V → ℤ) :
    (∑ e, ((u + Λ.intGradient φ) e : ℝ) ^ 2) -
        Λ.coulombCost (Λ.divergence (u + Λ.intGradient φ)) =
      (∑ e, (u e : ℝ) ^ 2) - Λ.coulombCost (Λ.divergence u) := by
  let z := u + Λ.intGradient φ
  have he (p : V → ℝ) :
      (∑ e, (z e : ℝ) ^ 2) - Λ.coulombTest (Λ.divergence z) (fun v ↦ p v + φ v) =
        (∑ e, (u e : ℝ) ^ 2) - Λ.coulombTest (Λ.divergence u) p := by
    rw [sum_sq_sub_coulombTest, sum_sq_sub_coulombTest]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [z, Pi.add_apply, intGradient, Int.cast_add, Int.cast_sub]
    ring
  apply le_antisymm
  · rw [le_sub_comm]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    have h := Λ.coulombTest_le z (fun v ↦ p v + φ v)
    dsimp only [z] at h he
    linarith only [h, he p]
  · rw [le_sub_comm]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    have h := he (fun v ↦ p v - φ v)
    simp only [sub_add_cancel, z] at h
    linarith only [h, Λ.coulombTest_le u (fun v ↦ p v - φ v)]

/-- The cut on which the integer potential has odd drop. -/
def parityCut (φ : V → ℤ) : Finset E :=
  univ.filter fun e ↦ φ (Λ.src e) % 2 ≠ φ (Λ.dst e) % 2

/-- Evaluating the real dual at half the integer potential loses exactly
one quarter per link of the parity cut. -/
theorem sum_sq_sub_test_half {z : E → ℤ} {φ : V → ℤ}
    (h : ∀ i, |2 * z i - Λ.intGradient φ i| ≤ 1) :
    (∑ e, (z e : ℝ) ^ 2) - Λ.coulombTest (Λ.divergence z) (fun v ↦ φ v / 2) =
      (Λ.parityCut φ).card / 4 := by
  rw [sum_sq_sub_coulombTest, parityCut]
  have hc : ((univ.filter fun e ↦ φ (Λ.src e) % 2 ≠ φ (Λ.dst e) % 2).card : ℝ) / 4 =
      ∑ e, if φ (Λ.src e) % 2 ≠ φ (Λ.dst e) % 2 then (1 / 4 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    ring
  rw [hc]
  refine sum_congr rfl fun e _ ↦ ?_
  have he := h e
  rw [abs_le, intGradient] at he
  split_ifs with hpar
  · have hs : 2 * z e - (φ (Λ.src e) - φ (Λ.dst e)) = 1 ∨
        2 * z e - (φ (Λ.src e) - φ (Λ.dst e)) = -1 := by omega
    rcases hs with hs | hs
    · have h' : (2 : ℝ) * z e - (φ (Λ.src e) - φ (Λ.dst e) : ℝ) = 1 := by exact_mod_cast hs
      rw [show (z e : ℝ) - (φ (Λ.src e) / 2 - φ (Λ.dst e) / 2) = 1 / 2 by linarith]
      norm_num
    · have h' : (2 : ℝ) * z e - (φ (Λ.src e) - φ (Λ.dst e) : ℝ) = -1 := by exact_mod_cast hs
      rw [show (z e : ℝ) - (φ (Λ.src e) / 2 - φ (Λ.dst e) / 2) = -1 / 2 by linarith]
      norm_num
  · have hs : 2 * z e - (φ (Λ.src e) - φ (Λ.dst e)) = 0 := by omega
    have h' : (2 : ℝ) * z e - (φ (Λ.src e) - φ (Λ.dst e) : ℝ) = 0 := by exact_mod_cast hs
    rw [show (z e : ℝ) - (φ (Λ.src e) / 2 - φ (Λ.dst e) / 2) = 0 by linarith]
    norm_num

/-- At every feasible divergence there is an integer minimizer.
Its excess over the real minimum is at most one quarter of the size
of the parity cut of an integral dual potential. -/
theorem exists_minimizer_le_cut {q : V → ℤ} (hq : ∃ u : E → ℤ, Λ.divergence u = q) :
    ∃ (z : E → ℤ) (φ : V → ℤ), Λ.divergence z = q ∧
      (∀ y : E → ℤ, Λ.divergence y = q → ∑ e, z e ^ 2 ≤ ∑ e, y e ^ 2) ∧
      (∑ e, (z e : ℝ) ^ 2) - Λ.coulombCost q ∈
        Set.Icc (0 : ℝ) ((Λ.parityCut φ).card / 4) := by
  obtain ⟨u, rfl⟩ := hq
  obtain ⟨z, φ, hz, hφ⟩ := Λ.exists_nearest_flux u
  refine ⟨z, φ, funext hz, fun y hy ↦ ?_, ?_⟩
  · rw [← Λ.fluxDual_eq_of_nearest hφ, funext hz, ← hy]
    exact Λ.fluxDual_le y φ
  · rw [← funext hz, ← Λ.sum_sq_sub_test_half hφ]
    exact ⟨sub_nonneg.mpr (Λ.coulombCost_le_sum_sq z),
      sub_le_sub_left (Λ.coulombTest_le z _) _⟩

/-- If twice the charge is an integer Laplacian, the potential divided
by two solves the real problem. -/
theorem coulombCost_eq_test_half (z : E → ℤ) (φ : V → ℤ)
    (hd : ∀ v, Λ.divergence (Λ.intGradient φ) v = 2 * Λ.divergence z v) :
    Λ.coulombCost (Λ.divergence z) =
      Λ.coulombTest (Λ.divergence z) (fun v ↦ φ v / 2) := by
  refine le_antisymm (csSup_le (Set.range_nonempty _) ?_) (Λ.coulombTest_le z _)
  rintro _ ⟨p, rfl⟩
  have he (t : V → ℝ) : Λ.coulombTest (Λ.divergence z) t =
      ∑ e, ((t (Λ.src e) - t (Λ.dst e)) * (Λ.intGradient φ e : ℝ) -
        (t (Λ.src e) - t (Λ.dst e)) ^ 2) := by
    have h := Λ.sum_divergence_zsmul (Λ.intGradient φ) t
    simp only [zsmul_eq_mul', hd, Int.cast_mul, Int.cast_ofNat] at h
    rw [coulombTest, sum_sub_distrib, ← h, Finset.mul_sum]
    exact congrArg (· - _) (sum_congr rfl fun e _ ↦ by ring)
  rw [he, he]
  refine sum_le_sum fun e _ ↦ ?_
  simp only [intGradient, Int.cast_sub]
  nlinarith only [sq_nonneg ((p (Λ.src e) - p (Λ.dst e)) -
    ((φ (Λ.src e) : ℝ) / 2 - (φ (Λ.dst e) : ℝ) / 2))]

/-- Sharpness criterion for the parity cut estimate. It is an equality
if the dual integer potential divided by two also solves the real problem. -/
theorem sum_sq_sub_coulombCost_eq_quarter {z : E → ℤ} {φ : V → ℤ}
    (h : ∀ i, |2 * z i - Λ.intGradient φ i| ≤ 1)
    (hd : ∀ v, Λ.divergence (Λ.intGradient φ) v = 2 * Λ.divergence z v) :
    (∑ e, (z e : ℝ) ^ 2) - Λ.coulombCost (Λ.divergence z) =
      (Λ.parityCut φ).card / 4 := by
  rw [Λ.coulombCost_eq_test_half z φ hd]
  exact Λ.sum_sq_sub_test_half h

end LGT.Lattice
