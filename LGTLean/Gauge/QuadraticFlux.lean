/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.BinaryFlux
import LGTLean.Gauge.FluxTube

/-!
# The least electric energy of an integer flow

For a fixed divergence, the minimum of the sum of squares admits an
integer potential as a dual certificate. This is the unrestricted flow
case of Frank and Murota, arXiv:2007.03507v3, Theorem 5.2, (5.12)
(lines 2778–2783). Their incidence matrix is positive at the head. We
reverse each edge so that its head in their convention is `Λ.src e`.

The proof below works directly with currents. Start with twice any
feasible flow. On the nonzero links orient each link according to the
sign of its current. When a current exceeds one in absolute value, we
can subtract either twice a compatible unit circulation or an integer
gradient. For a cut, previously zero links can acquire a current of one.
Thus the sum of the excesses above one decreases in either case.
-/

open Finset

namespace LGT.Lattice

variable {V E : Type*} (Λ : Lattice V E) [Fintype E] [DecidableEq V] [Finite V]

private def overload (r : E → ℤ) : ℕ :=
  ∑ e, ((-1 - r e).toNat + (r e - 1).toNat)

private theorem exists_unit_residual (r : E → ℤ) :
    ∃ (k : E → ℤ) (φ : V → ℤ), (∀ v, Λ.divergence k v = 0) ∧
      ∀ i, |r i - 2 * k i - Λ.intGradient φ i| ≤ 1 := by
  classical
  by_cases h : ∀ i, |r i| ≤ 1
  · exact ⟨0, 0, fun v ↦ divergence_zero v, by simpa [intGradient] using h⟩
  push Not at h
  obtain ⟨e, he⟩ := h
  rw [lt_abs] at he
  let f := fun i ↦ decide (0 < r i)
  let A := {i | r i ≠ 0}
  obtain ⟨c, hc, ⟨hs, hd⟩ | ⟨hs, ψ, rfl⟩⟩ :=
    Orientation.exists_step_on Λ f A e (show r e ≠ 0 by omega)
  · let r' := fun i ↦ r i - 2 * c i
    have hlt : overload r' < overload r := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨e, mem_univ _, ?_⟩
      · rcases hs i with hi | ⟨hi, hdir⟩
        · simp [r', hi]
        · change r i ≠ 0 at hi
          simp only [r', hdir, Orientation.direction, f, decide_eq_true_eq]
          split_ifs <;> omega
      · simp only [r', hc, Orientation.direction, f, decide_eq_true_eq]
        split_ifs <;> omega
    obtain ⟨k, φ, hk, hr⟩ := exists_unit_residual r'
    refine ⟨k + c, φ, fun v ↦ by rw [divergence_add, hk, hd, add_zero], fun i ↦ ?_⟩
    have hi := hr i
    simp only [r', Pi.add_apply, abs_le] at hi ⊢
    omega
  · let r' := fun i ↦ r i - Λ.intGradient ψ i
    have hlt : overload r' < overload r := by
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨e, mem_univ _, ?_⟩
      · rcases hs i with hi | hi | ⟨hz, hi⟩
        · simp [r', hi]
        · simp only [r', hi, Orientation.direction, f, decide_eq_true_eq]
          split_ifs <;> omega
        · have hz' : r i = 0 := not_ne_iff.mp hz
          simp [r', hi, Orientation.direction, f, hz']
      · simp only [r', hc, Orientation.direction, f, decide_eq_true_eq]
        split_ifs <;> omega
    obtain ⟨k, φ, hk, hr⟩ := exists_unit_residual r'
    refine ⟨k, φ + ψ, hk, fun i ↦ ?_⟩
    have hi := hr i
    simp only [r', intGradient, Pi.add_apply, abs_le] at hi ⊢
    omega
termination_by overload r

/-- An optimal integral flow and a dual potential, as in
arXiv:2007.03507v3, Theorem 5.1, applied to the signed flows of (5.12).
Each link current is a nearest integer to half the potential drop. -/
theorem exists_nearest_flux (u : E → ℤ) :
    ∃ (z : E → ℤ) (φ : V → ℤ), (∀ v, Λ.divergence z v = Λ.divergence u v) ∧
      ∀ i, |2 * z i - Λ.intGradient φ i| ≤ 1 := by
  obtain ⟨k, φ, hk, hr⟩ := Λ.exists_unit_residual (fun i ↦ 2 * u i)
  exact ⟨u - k, φ, fun v ↦ by rw [divergence_sub, hk, sub_zero],
    fun i ↦ by rw [Pi.sub_apply, mul_sub]; exact hr i⟩

private theorem pair_bound (d x : ℤ) :
    x * d - d / 2 * ((d + 1) / 2) ≤ x ^ 2 := by
  have h : d = d / 2 + (d + 1) / 2 := by omega
  have hp : 0 ≤ (x - d / 2) * (x - (d + 1) / 2) := by
    rcases le_or_gt x (d / 2) with hx | hx
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  nlinarith only [hp, congrArg (x * ·) h]

private theorem pair_eq (d x : ℤ) (hx : |2 * x - d| ≤ 1) :
    x * d - d / 2 * ((d + 1) / 2) = x ^ 2 := by
  rw [abs_le] at hx
  have h : d = d / 2 + (d + 1) / 2 := by omega
  have hp : (x - d / 2) * (x - (d + 1) / 2) = 0 := by
    rw [mul_eq_zero]
    omega
  nlinarith only [hp, congrArg (x * ·) h]

variable [Fintype V]

/-- The objective in the signed flow formula (5.12) of
arXiv:2007.03507v3. Integer division rounds down also on negative inputs. -/
def fluxDual (q φ : V → ℤ) : ℤ :=
  (∑ v, φ v * q v) - ∑ e, Λ.intGradient φ e / 2 * ((Λ.intGradient φ e + 1) / 2)

omit [Finite V] in
theorem fluxDual_eq_sum (z : E → ℤ) (φ : V → ℤ) :
    Λ.fluxDual (Λ.divergence z) φ = ∑ e, (z e * Λ.intGradient φ e -
      Λ.intGradient φ e / 2 * ((Λ.intGradient φ e + 1) / 2)) := by
  rw [fluxDual, sum_sub_distrib]
  exact congrArg (· - _) (Λ.sum_potential_mul_div z φ)

omit [Finite V] in
/-- Each potential gives a lower bound for all flows of the prescribed divergence. -/
theorem fluxDual_le (z : E → ℤ) (φ : V → ℤ) :
    Λ.fluxDual (Λ.divergence z) φ ≤ ∑ e, z e ^ 2 := by
  rw [fluxDual_eq_sum]
  exact sum_le_sum fun e _ ↦ pair_bound _ _

omit [Finite V] in
/-- A potential for which every link current is nearest to half the
potential drop certifies optimality. -/
theorem fluxDual_eq_of_nearest {z : E → ℤ} {φ : V → ℤ}
    (h : ∀ i, |2 * z i - Λ.intGradient φ i| ≤ 1) :
    Λ.fluxDual (Λ.divergence z) φ = ∑ e, z e ^ 2 := by
  rw [fluxDual_eq_sum]
  exact sum_congr rfl fun e _ ↦ pair_eq _ _ (h e)

omit [Finite V] in
/-- Frank and Murota, arXiv:2007.03507v3, Theorem 5.2, (5.12).
For every feasible charge, the minimum square-sum of an integral flow
is the maximum of the dual expression over nonnegative integer potentials.
The equality exhibits optimizers for both problems. The orientation is
reversed to match the divergence convention of this library. -/
theorem min_square_eq_max_fluxDual {q : V → ℤ} (hq : ∃ u : E → ℤ, Λ.divergence u = q) :
    ∃ a : ℤ, IsLeast {x | ∃ z, Λ.divergence z = q ∧ (∑ e, z e ^ 2) = x} a ∧
      IsGreatest {x | ∃ φ, (∀ v, 0 ≤ φ v) ∧ Λ.fluxDual q φ = x} a := by
  obtain ⟨u, rfl⟩ := hq
  obtain ⟨z, φ, hz, hφ⟩ := Λ.exists_nearest_flux u
  let ψ := fun v ↦ φ v + ∑ w, |φ w|
  have hn : ∀ v, 0 ≤ ψ v := by
    intro v
    exact neg_le_iff_add_nonneg'.mp ((neg_le_abs _).trans
      (single_le_sum (f := fun w ↦ |φ w|) (fun w _ ↦ abs_nonneg _) (mem_univ v)))
  have he : Λ.fluxDual (Λ.divergence u) ψ = ∑ e, z e ^ 2 := by
    rw [← funext hz]
    exact Λ.fluxDual_eq_of_nearest (fun e ↦ by
      simpa only [intGradient, ψ, add_sub_add_right_eq_sub] using hφ e)
  refine ⟨_, ⟨⟨z, funext hz, rfl⟩, ?_⟩, ⟨⟨ψ, hn, he⟩, ?_⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← he, ← hx]
    exact Λ.fluxDual_le x ψ
  · rintro _ ⟨p, _, rfl⟩
    rw [← funext hz]
    exact Λ.fluxDual_le z p

end LGT.Lattice
