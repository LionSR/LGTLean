/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.TransportMeasurements

/-!
# Geometric estimate for the propagation of measurements

The function `d` grows by at most one across the support of a generator.
A weight `exp (1 - d)` bounds the initial commutant distances. Two
overlapping supports have weights in ratio at most `exp 2` at their
anchors. This is the weighted Lieb–Robinson argument in the setting of
arXiv:1102.0842, Theorem 4.5.
-/

open Matrix ManyBody Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

variable {V : Type*} [Fintype V] [DecidableEq V]
  {σ : V → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]
  {S : V → Finset V} {d : V → ℕ} {b : ℝ} {a : ℕ}

local notation "Mat" => Matrix (Config σ) (Config σ) ℂ

omit [Fintype V] [DecidableEq V] in
theorem weighted_near_sum_le [Finite V] (hS : ∀ i, i ∈ S i)
    (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, d x ≤ d y + 1)
    (ha : ∀ i, (near S i).card ≤ a) (hb : 0 ≤ b) (i : V) :
    ∑ j ∈ near S i, b * Real.exp (1 - d j) ≤
      a * b * Real.exp 2 * Real.exp (1 - d i) := by
  have he (j : V) (hj : j ∈ near S i) :
      b * Real.exp (1 - d j) ≤ b * (Real.exp 2 * Real.exp (1 - d i)) := by
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp (mem_near.mp hj)
    rw [← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ hb
    apply Real.exp_le_exp.mpr
    have h : (d i : ℝ) ≤ d j + 2 := by
      exact_mod_cast show d i ≤ d j + 2 by
        have := hd i i (hS i) x hx
        have := hd j x hx' j (hS j)
        omega
    linarith
  refine (sum_le_sum he).trans ?_
  rw [sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_assoc]
  gcongr
  exact ha i

/-- Distinguishability at the end of a circuit of local transfers.
The radius `r` is measured in units of the enlarged supports. -/
theorem distinguishability_le_of_transport_distance
    {N r : ℕ} {ε η : ℝ} {X Y : Finset V}
    {W : ℕ → Submodule ℂ (EuclideanSpace ℂ (Config σ))}
    (hε : 0 ≤ ε) (hsmall : N * ε < 1)
    (hS : ∀ i, i ∈ S i) (hd : ∀ i, ∀ x ∈ S i, ∀ y ∈ S i, d x ≤ d y + 1)
    (ha : ∀ i, (near S i).card ≤ a) (hb : 0 ≤ b)
    (hX : ∀ i ∈ X, d i = 0) (hY : ∀ i, d i ≤ r → i ∈ Y)
    (hstep : ∀ j < N, ∃ D : V → Mat, (∀ i, (D i).IsHermitian) ∧
      (∀ i, D i ∈ supportedOperators σ (S i)) ∧ (∀ i, ‖D i‖ ≤ b) ∧
      Transfers (hermitianUnitaryPath (∑ i, D i) 1) (W j) (W (j + 1)) ε)
    (hvis : HasDistinguishabilityLE (W N) (supportedOperators σ Y) η) :
    HasDistinguishabilityLE (W 0) (supportedOperators σ X)
      (η + 2 * Fintype.card V * Real.exp (2 * (a * b * Real.exp 2) * N - r) +
        4 * (N * ε)) := by
  rw [sub_eq_add_neg, Real.exp_add]
  refine distinguishability_le_of_transfers (ω := fun i ↦ Real.exp (1 - d i))
    hε hsmall hS (fun i ↦ (Real.exp_pos _).le) ?_ (Real.exp_pos _).le ?_
    (weighted_near_sum_le hS hd ha hb) hstep hvis
  · intro i hi
    obtain ⟨x, hx, hx'⟩ := not_disjoint_iff.mp hi
    apply Real.one_le_exp_iff.mpr
    apply sub_nonneg.mpr
    have hm := hd i i (hS i) x hx
    rw [hX x hx', zero_add] at hm
    exact_mod_cast hm
  · intro i hi
    apply Real.exp_le_exp.mpr
    have h : (r : ℝ) + 1 ≤ d i := by
      exact_mod_cast Nat.succ_le_of_lt (lt_of_not_ge (mt (hY i) hi))
    linarith

end LGT
