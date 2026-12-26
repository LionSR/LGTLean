/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.LocalDynamics
import LGTLean.Reduction.ProductVacuum.FermionNet

/-!
# Propagation in the net of the even operators of fermions

The regions of the net of the even operators (`LGT.ProductVacuum.fermionNet`) are commutants
(`LGT.FluxTail.isCommutantNet_fermionNet`), and a sum of functions of single sites is on-site for it
(`LGT.FluxTail.isOnSite_fermionNet`), whether the functions are bounded or not. So the bounds of
`LGTLean/Reduction/LocalDynamics.lean` hold for canonical fermions with their Jordan–Wigner strings,
and the evolution of an even operator with the terms in a region is an even operator of that region.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.UniformTrotter LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace FluxTail

/-- An operator commutes with the phases of `d` if it has matrix elements between configurations
with the same `d` only. -/
theorem commute_phase_of_apply_ne_zero {X : Type*} {C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {d : X → ℝ}
    (h : ∀ x y, C (ketL2 y) x ≠ 0 → d x = d y) (s : ℝ) : Commute C (phase d s) := by
  classical
  refine ext_ketL2_apply fun x y ↦ ?_
  have h1 : phase d s (ketL2 y) = Complex.exp (((-(s * d y) : ℝ) : ℂ) * Complex.I) • ketL2 y := by
    refine lp.ext (funext fun z ↦ ?_)
    rw [phase_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ketL2_apply]
    by_cases hz : z = y
    · rw [hz]
    · rw [ite_eq_right hz, mul_zero, mul_zero]
  change C (phase d s (ketL2 y)) x = phase d s (C (ketL2 y)) x
  rw [h1, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, phase_apply]
  by_cases h0 : C (ketL2 y) x = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [h x y h0]

/-- An operator commutes with the phases of `d` if it commutes with the restrictions to the level
sets of `d`. -/
theorem commute_phase_of_cut_comm {X : Type*} {C : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {d : X → ℝ}
    (h : ∀ c ψ, cut {x | d x = c} (C ψ) = C (cut {x | d x = c} ψ)) (s : ℝ) :
    Commute C (phase d s) := by
  classical
  refine commute_phase_of_apply_ne_zero (fun x y hxy ↦ by_contra fun hne ↦ hxy ?_) s
  have h1 : cut {x | d x = d y} (ketL2 y) = ketL2 y := by
    refine lp.ext (funext fun z ↦ ?_)
    by_cases hz : z ∈ {x | d x = d y}
    · rw [cut_apply_of_mem hz]
    · rw [cut_apply_of_notMem hz, ketL2_apply, ite_eq_right]
      rintro rfl
      exact hz rfl
  rw [← h1, ← h, cut_apply_of_notMem hne]

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] {p : 𝔼 → κ → ZMod 2} {r : 𝔼 → 𝔼 → Prop}
  [DecidableRel r]

/-- **The regions of the net of the even operators are commutants**, closed under the adjoint. -/
theorem isCommutantNet_fermionNet (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r) :
    (fermionNet hr).IsCommutantNet where
  star_mem _ _ := star_mem_fermionRegion
  mem_of_commute S A hA := by
    set σ := signOp (cutExponent p r S) with hσ
    have hσσ : σ * σ = 1 := signOp_mul_self _
    refine mem_fermionRegion.2 ⟨?_, ?_⟩
    · refine (Subalgebra.mem_centralizer_iff ℂ).2 fun T hT ↦ ?_
      have h1 : Commute (σ * T * σ) A := hA _ fun B hB ↦ by
        have h2 : T * (σ * B * σ) = σ * B * σ * T :=
          (Subalgebra.mem_centralizer_iff ℂ).1 (mem_fermionRegion.1 hB).1 T hT
        calc σ * T * σ * B = σ * (T * (σ * B * σ)) * σ := by
              simp only [mul_assoc, hσσ, mul_one]
          _ = σ * (σ * B * σ * T) * σ := by rw [h2]
          _ = B * (σ * T * σ) := by
              simp only [← mul_assoc, hσσ, one_mul]
      calc T * (σ * A * σ) = σ * (σ * T * σ * A) * σ := by
            simp only [← mul_assoc, hσσ, one_mul]
        _ = σ * (A * (σ * T * σ)) * σ := by rw [h1.eq]
        _ = σ * A * σ * T := by simp only [mul_assoc, hσσ, mul_one]
    · exact (hA _ fun B hB ↦ (mem_fermionRegion.1 hB).2.symm).symm

/-- **A sum of functions of single sites is on-site** for the net of the even operators. The
functions may be unbounded. -/
theorem isOnSite_fermionNet (hr : IsOddOrder (X := fun _ : 𝔼 ↦ κ) p r) (u : 𝔼 → κ → ℝ) :
    IsOnSite (fermionNet hr) fun k ↦ ∑ e, u e (k e) :=
  .of_add fun Y ↦ by
    refine ⟨fun k ↦ ∑ e ∈ Y, u e (k e), fun k ↦ ∑ e ∈ Yᶜ, u e (k e),
      fun k ↦ (Finset.sum_add_sum_compl Y _).symm, fun θ hθ ↦ ?_, fun θ hθ A hA ↦ ?_⟩
    · exact mulOp_mem_fermionRegion _ fun x x' h ↦
        congrArg θ (Finset.sum_congr rfl fun e he ↦ by rw [h e he])
    · refine (fermionNet hr).commute_of_disjoint (D := Yᶜ) (D' := Y) disjoint_compl_left ?_ hA
      exact mulOp_mem_fermionRegion _ fun x x' h ↦
        congrArg θ (Finset.sum_congr rfl fun e he ↦ by rw [h e he])

end FluxTail

end LGT

end
