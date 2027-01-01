/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisAdjoint
import Mathlib.Algebra.Algebra.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

/-!
# Operators that raise a number operator by a definite amount

An operator `A` carries the charge `l` of an operator `N` if `[N, A] = l A`
(`ManyBody.HasCharge`). On eigenvectors of `N` it raises the eigenvalue by `l`. Charges add under
products. This is the infinitesimal form of a phase, `u(θ) A u(θ)⁻¹ = e^{i l θ} A` for
`u(θ) = e^{i θ N}`. For a link of `SU(2)` and `N = 2 L_z` the entries of the link variable carry
charges `±1`.

This file mentions no gauge theory and belongs in QICLean.

## Main definitions

* `ManyBody.HasCharge` — `[N, A] = l A`.
-/

namespace ManyBody

variable {𝕜 𝒜 : Type*} [CommRing 𝕜] [Ring 𝒜] [Algebra 𝕜 𝒜]

/-- **The operator `A` carries the charge `l` of `N`**: `[N, A] = l A`. -/
def HasCharge (N : 𝒜) (l : 𝕜) (A : 𝒜) : Prop :=
  ⁅N, A⁆ = l • A

namespace HasCharge

variable {N A B : 𝒜} {l l' : 𝕜}

/-- The relation without the commutator. -/
theorem iff_mul_eq : HasCharge N l A ↔ N * A = A * N + l • A := by
  rw [HasCharge, Ring.lie_def, sub_eq_iff_eq_add']

theorem of_commute (h : Commute N A) : HasCharge N (0 : 𝕜) A := by
  rw [HasCharge, zero_smul, Ring.lie_def, h.eq, sub_self]

theorem commute (h : HasCharge N (0 : 𝕜) A) : Commute N A := by
  rw [HasCharge, zero_smul, Ring.lie_def, sub_eq_zero] at h
  exact h

protected theorem mul (hA : HasCharge N l A) (hB : HasCharge N l' B) :
    HasCharge N (l + l') (A * B) := by
  rw [HasCharge, Ring.lie_def] at *
  calc N * (A * B) - A * B * N = (N * A - A * N) * B + A * (N * B - B * N) := by noncomm_ring
    _ = _ := by rw [hA, hB, smul_mul_assoc, mul_smul_comm, add_smul]

protected theorem sub (hA : HasCharge N l A) (hB : HasCharge N l B) : HasCharge N l (A - B) := by
  rw [HasCharge, Ring.lie_def] at *
  rw [smul_sub, ← hA, ← hB]
  noncomm_ring

protected theorem smul (hA : HasCharge N l A) (z : 𝕜) : HasCharge N l (z • A) := by
  rw [HasCharge, Ring.lie_def] at *
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hA, smul_comm]

protected theorem lie (hA : HasCharge N l A) (hB : HasCharge N l' B) :
    HasCharge N (l + l') ⁅A, B⁆ := by
  rw [Ring.lie_def]
  exact (hA.mul hB).sub (add_comm l' l ▸ hB.mul hA)

theorem sum {ι : Type*} (s : Finset ι) {A : ι → 𝒜} (h : ∀ i ∈ s, HasCharge N l (A i)) :
    HasCharge N l (∑ i ∈ s, A i) := by
  rw [iff_mul_eq, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i hi ↦ iff_mul_eq.1 (h i hi)

theorem zero : HasCharge N l (0 : 𝒜) := by
  simp [iff_mul_eq]

theorem map {ℬ : Type*} [Ring ℬ] [Algebra 𝕜 ℬ] (h : HasCharge N l A) (φ : 𝒜 →ₐ[𝕜] ℬ) :
    HasCharge (φ N) l (φ A) := by
  rw [iff_mul_eq] at *
  rw [← map_mul, h, map_add, map_mul, map_smul]

/-- `A` raises an eigenvalue of `N` by `l`. -/
theorem smul_apply {M : Type*} [AddCommGroup M] [Module 𝕜 M] {N A : Module.End 𝕜 M}
    (h : HasCharge N l A) {v : M} {z : 𝕜} (hv : N v = z • v) : N (A v) = (z + l) • A v := by
  have := congrArg (fun T : Module.End 𝕜 M ↦ T v) (iff_mul_eq.1 h)
  simp only [mul_apply_eq_comp, LinearMap.add_apply, LinearMap.smul_apply, hv, map_smul] at this
  rw [this, add_smul]

/-- **The adjoint of an operator of charge `l` carries the charge `-l`**, for a self-adjoint `N` and
real `l`. -/
theorem adjoint {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
    {N A A' : Module.End ℂ M} {l : ℂ} (h : HasCharge N l A) (hl : star l = l)
    (hN : IsAdjoint b N N) (hA : IsAdjoint b A A') : HasCharge N (-l) A' := by
  have h1 := hN.mul hA
  rw [iff_mul_eq.1 h] at h1
  have h2 := h1.unique ((hA.mul hN).add (hA.smul l))
  rw [iff_mul_eq, h2, hl, neg_smul]
  abel

end HasCharge

end ManyBody
