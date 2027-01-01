/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.GroupProjection
import LGTLean.Net.ReflectionTransfer

/-!
# The invariant states of a system that is embedded in two halves

Let a system be embedded in two halves by an isometry `W`, and let a group act on one half by
unitary matrices `Γ g`. If `Γ(g) ⊗ Γ(h)‾` acts on the system as `Δ(g, h)`, then the projection onto
the vectors of the system that all `Δ(g, h)` fix is `P ⊗ P̄` with a projection `P` of one half
(`LGT.exists_reflected_projection`). In reflection positivity this is the projection onto the
gauge-invariant states.

This file mentions no gauge theory and belongs in QICLean.
-/

open Matrix
open scoped Kronecker

noncomputable section

namespace LGT

/-- **The projection onto the invariant states is reflection positive.** -/
theorem exists_reflected_projection {H X Y : Type*} [Group H] [Fintype X] [DecidableEq X]
    [Fintype Y] [DecidableEq Y] {Γ : H → Matrix X X ℂ} (hΓ1 : Γ 1 = 1)
    (hΓm : ∀ g h, Γ (g * h) = Γ g * Γ h) (hΓ : ∀ g, (Γ g)ᴴ = Γ g⁻¹) {W : Matrix (X × X) Y ℂ}
    (hW : Wᴴ * W = 1) {Δ : H → H → Matrix Y Y ℂ}
    (hΔ : ∀ g h, (Γ g ⊗ₖ conjMatrix (Γ h)) * W = W * Δ g h) {F : Matrix X X ℂ}
    (hF : ∀ g, Commute F (Γ g)) :
    ∃ (PL : Matrix X X ℂ) (P : Matrix Y Y ℂ), Commute F PL ∧
      (PL ⊗ₖ conjMatrix PL) * W = W * P ∧ Pᴴ = P ∧ P * P = P ∧ (∀ g h, Δ g h * P = P) ∧
      (∀ N, (∀ g h, Commute (Δ g h) N) → Commute P N) ∧
      ∀ x, (∀ g h, Δ g h *ᵥ x = x) → P *ᵥ x = x := by
  have hcancel : ∀ A B : Matrix Y Y ℂ, W * A = W * B → A = B := fun A B h ↦ by
    rw [← Matrix.one_mul A, ← Matrix.one_mul B, ← hW, Matrix.mul_assoc, h, Matrix.mul_assoc]
  let Γ' : H →* Matrix X X ℂ := { toFun := Γ, map_one' := hΓ1, map_mul' := hΓm }
  obtain ⟨c, hc1, hc⟩ := exists_invariant_projection Γ' hΓ
  obtain ⟨hPLh, hPL2, hPLf⟩ := hc _ rfl
  set PL := c.sum fun g z ↦ z • Γ' g with hPLdef
  have hcs : ∑ g ∈ c.support, c g = 1 := hc1
  let P := ∑ g ∈ c.support, ∑ h ∈ c.support, (c g * star (c h)) • Δ g h
  -- the projection in the two halves
  have hQ : (PL ⊗ₖ conjMatrix PL) * W = W * P := by
    have h1 : PL ⊗ₖ conjMatrix PL = ∑ g ∈ c.support, ∑ h ∈ c.support, (c g * star (c h)) •
        (Γ g ⊗ₖ conjMatrix (Γ h)) := by
      ext x y
      simp only [hPLdef, Finsupp.sum, kroneckerMap_apply, conjMatrix_apply, Matrix.sum_apply,
        Matrix.smul_apply, smul_eq_mul, star_sum, star_mul', Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ by
        change c g * Γ g _ _ * (star (c h) * star (Γ h _ _)) = _
        ring
    rw [h1, Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, hΔ]
  have hconjP : ∀ A B : Matrix X X ℂ, A * PL = PL → B * PL = PL →
      (A ⊗ₖ conjMatrix B) * (PL ⊗ₖ conjMatrix PL) = PL ⊗ₖ conjMatrix PL :=
    fun A B hA hB ↦ by rw [← mul_kronecker_mul, ← conjMatrix_mul, hA, hB]
  have hherm : (PL ⊗ₖ conjMatrix PL)ᴴ = PL ⊗ₖ conjMatrix PL := by
    have h1 : (conjMatrix PL)ᴴ = conjMatrix PLᴴ := rfl
    rw [conjTranspose_kronecker, h1, hPLh]
  refine ⟨PL, P, ?_, hQ, ?_, ?_, fun g h ↦ ?_, fun N hN ↦ ?_, fun x hx ↦ ?_⟩
  · exact Commute.sum_right _ _ _ fun g _ ↦ (hF g).smul_right _
  · have h1 : P = Wᴴ * (PL ⊗ₖ conjMatrix PL) * W := by
      rw [Matrix.mul_assoc, hQ, ← Matrix.mul_assoc, hW, Matrix.one_mul]
    rw [h1, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hherm,
      Matrix.mul_assoc]
  · refine hcancel _ _ ?_
    rw [← Matrix.mul_assoc, ← hQ, Matrix.mul_assoc, ← hQ, ← Matrix.mul_assoc,
      hconjP PL PL hPL2 hPL2]
  · refine hcancel _ _ ?_
    rw [← Matrix.mul_assoc, ← hΔ, Matrix.mul_assoc, ← hQ, ← Matrix.mul_assoc,
      hconjP (Γ g) (Γ h) (hPLf g) (hPLf h)]
  · exact Commute.sum_left _ _ _ fun g _ ↦ Commute.sum_left _ _ _ fun h _ ↦
      (hN g h).smul_left _
  · simp only [P, Matrix.sum_mulVec, Matrix.smul_mulVec, hx, ← Finset.sum_smul, ← Finset.mul_sum]
    rw [← star_sum, hcs, star_one]
    simp only [mul_one, hcs, one_smul]

end LGT

end
