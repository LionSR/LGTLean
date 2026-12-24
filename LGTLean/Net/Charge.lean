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

/-- **The operator `A` carries the charge `l` of `N`**: `N A = A N + l A`. -/
def HasCharge (N : 𝒜) (l : 𝕜) (A : 𝒜) : Prop :=
  N * A = A * N + l • A

namespace HasCharge

variable {N A B : 𝒜} {l l' : 𝕜}

theorem of_commute (h : Commute N A) : HasCharge N (0 : 𝕜) A := by
  rw [HasCharge, zero_smul, add_zero, h.eq]

theorem mul (hA : HasCharge N l A) (hB : HasCharge N l' B) : HasCharge N (l + l') (A * B) := by
  rw [HasCharge] at *
  rw [← mul_assoc, hA, add_mul, mul_assoc, hB, mul_add, smul_mul_assoc, mul_smul_comm, add_smul,
    mul_assoc]
  abel

theorem smul (z : 𝕜) (hA : HasCharge N l A) : HasCharge N l (z • A) := by
  rw [HasCharge] at *
  rw [mul_smul_comm, hA, smul_mul_assoc, smul_add, smul_comm]

theorem sum {ι : Type*} (s : Finset ι) {A : ι → 𝒜} (h : ∀ i ∈ s, HasCharge N l (A i)) :
    HasCharge N l (∑ i ∈ s, A i) := by
  rw [HasCharge, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl h

theorem zero : HasCharge N l (0 : 𝒜) := by
  simp [HasCharge]

theorem map {ℬ : Type*} [Ring ℬ] [Algebra 𝕜 ℬ] (h : HasCharge N l A) (φ : 𝒜 →ₐ[𝕜] ℬ) :
    HasCharge (φ N) l (φ A) := by
  rw [HasCharge, ← map_mul, h, map_add, map_mul, map_smul]

/-- `A` raises an eigenvalue of `N` by `l`. -/
theorem smul_apply {M : Type*} [AddCommGroup M] [Module 𝕜 M] {N A : Module.End 𝕜 M}
    (h : HasCharge N l A) {v : M} {z : 𝕜} (hv : N v = z • v) : N (A v) = (z + l) • A v := by
  have := congrArg (fun T : Module.End 𝕜 M ↦ T v) h
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, hv, map_smul] at this
  rw [this, add_smul]

/-- **The adjoint of an operator of charge `l` carries the charge `-l`**, for a self-adjoint `N` and
real `l`. -/
theorem adjoint {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
    {N A A' : Module.End ℂ M} {l : ℂ} (h : HasCharge N l A) (hl : star l = l)
    (hN : IsAdjoint b N N) (hA : IsAdjoint b A A') : HasCharge N (-l) A' := by
  have h1 := hN.mul hA
  rw [show N * A = A * N + l • A from h] at h1
  have h2 := h1.unique ((hA.mul hN).add (hA.smul l))
  rw [HasCharge, h2, hl, neg_smul]
  abel

end HasCharge

end ManyBody
