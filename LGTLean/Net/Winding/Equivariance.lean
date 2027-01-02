/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.JointSpectrum

/-!
# Relabelling spin configurations

A simultaneous symmetry of the two matrix indices preserves each
momentum. A second symmetry commuting with a twisted translation
takes one family of observables satisfying the orbit estimates to
another.
-/

open Matrix Finset

noncomputable section

namespace LGT.Winding

/-- A matrix unchanged by a simultaneous permutation of its indices
preserves each translation sector. -/
theorem matrix_translation_sector {Ω : Type*} [Fintype Ω] [DecidableEq Ω] {T : Equiv.Perm Ω}
    {H : Matrix Ω Ω ℂ} (h : ∀ x y, H (T x) (T y) = H x y)
    (z : ℂ) (v : EuclideanSpace ℂ Ω) (hv : ∀ x, v (T x) = z * v x) (x) :
    toEuclideanLin H v (T x) = z * toEuclideanLin H v x := by
  change (H *ᵥ v.ofLp) (T x) = z * (H *ᵥ v.ofLp) x
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Equiv.sum_comp T, mul_sum]
  exact sum_congr rfl fun y _ ↦ by rw [h, hv, mul_left_comm]

variable {N L : ℕ} [NeZero N] {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  {ψ : EuclideanSpace ℂ Ω} {U : Ω → Ω} {T : Equiv.Perm Ω}
  {B : ZMod N → Ω → ℂ} {τ : ι → Ω → Ω} {r e e' s d : ℝ}

/-- The orbit estimates are invariant under a relabeling commuting
with translation, preserving the ground state and permuting the flips. -/
theorem TwistedOrbit.reindex (P : TwistedOrbit ψ T U B τ L r e e' s d)
    {S : Ω → Ω} (hS : Function.Bijective S) (hi : ∀ x, ψ (S x) = ψ x)
    (hc : Function.Commute S T) (π : Equiv.Perm ι)
    (hf : ∀ x a, S (τ (π a) x) = τ a (S x)) :
    TwistedOrbit ψ T U (fun j x ↦ B j (S x)) τ L r e e' s d := by
  refine ⟨P.unit, P.invariant, P.twist, ?_, ?_, fun j x ↦ P.bounded j (S x),
    ?_, fun j x ↦ P.step j (S x), P.flips, P.ratio, ?_, ?_⟩
  · intro j x
    rw [hc x, P.translate]
  · intro j x
    rw [← P.twist, hc.iterate_right L x, P.twist, P.odd]
  · refine P.ordered.trans_eq ?_
    rw [norm_trial_sq, norm_trial_sq]
    exact (Fintype.sum_bijective S hS _ _ (fun x ↦ by rw [hi])).symm
  · intro j x
    rw [← Equiv.sum_comp π]
    simp_rw [hf]
    exact P.variation j (S x)
  intro x
  rw [← Equiv.sum_comp π]
  simp_rw [hf]
  exact P.average_variation (S x)

omit [Fintype Ω] in
theorem iterate_periodic_shift {S : Equiv.Perm Ω} (hs : ∀ x, S^[N] x = x)
    (k : ZMod N) (x : Ω) : S^[k.val] (S x) = S^[(k + 1).val] x := by
  rw [← Function.iterate_succ_apply, show k + 1 = ((k.val + 1 : ℕ) : ZMod N) by simp]
  by_cases h : k.val + 1 = N
  · rw [h, show k.val.succ = N from h, ZMod.natCast_self, ZMod.val_zero, hs]
    rfl
  rw [ZMod.val_natCast_of_lt (by have := k.val_lt; omega)]

end LGT.Winding
