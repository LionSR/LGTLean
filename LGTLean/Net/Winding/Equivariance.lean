/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.JointSpectrum

/-!
# Symmetries of a twisted orbit

Three elementary facts on permutations of a finite set `Ω` of spin configurations.

* A matrix `H` on `ℓ²(Ω)` with `H(T x, T y) = H(x, y)` for a permutation `T` maps each eigenspace
  `{v : v ∘ T = z v}` into itself.
* Let `ψ`, `T` and functions `B_j` satisfy the estimates collected in `LGT.Winding.TwistedOrbit`.
  If a bijection `S` of `Ω` commutes with `T`, preserves `ψ` and permutes the single spin flips,
  then the functions `B_j ∘ S` satisfy the same estimates.
* If `S^N = 1`, then `S^k`, `k ∈ ℤ/N`, is well defined through representatives, and
  `S^k S = S^{k+1}`.

## Main results

* `LGT.Winding.matrix_translation_sector`, `LGT.Winding.TwistedOrbit.reindex`.
-/

open Matrix Finset

noncomputable section

namespace LGT.Winding

/-- If the entries of `H` are invariant under the simultaneous permutation `T` of both indices,
`H` maps a vector `v` with `v ∘ T = z v` to a vector with the same property. -/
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

/-- Let `S` be a bijection of the configurations that commutes with `T`, preserves `ψ` and
permutes the flips. If `B_j` is a twisted orbit, so is `B_j ∘ S`, with the same constants. -/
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

/-- If `S^N` is the identity, the powers of `S` indexed by representatives of `k ∈ ℤ/N` satisfy
`S^k ∘ S = S^{k+1}`. -/
omit [Fintype Ω] in
theorem iterate_periodic_shift {S : Equiv.Perm Ω} (hs : ∀ x, S^[N] x = x)
    (k : ZMod N) (x : Ω) : S^[k.val] (S x) = S^[(k + 1).val] x := by
  rw [← Function.iterate_succ_apply, show k + 1 = ((k.val + 1 : ℕ) : ZMod N) by simp]
  by_cases h : k.val + 1 = N
  · rw [h, show k.val.succ = N from h, ZMod.natCast_self, ZMod.val_zero, hs]
    rfl
  rw [ZMod.val_natCast_of_lt (by have := k.val_lt; omega)]

end LGT.Winding
