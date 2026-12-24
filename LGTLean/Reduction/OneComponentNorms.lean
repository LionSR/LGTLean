/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonLineAdjoint
import LGTLean.Reduction.Digital.Hermitian

/-!
# The norms of the terms of an abelian theory with one component

For a one-dimensional representation of the gauge group, if the link variables and the annihilation
operators have norm at most one, with the reverse link variables and the creation operators as
adjoints, then every Wilson loop and every hopping term `ψ†_x W(p) ψ_y` has norm at most one. The
link variable need not be unitary, so this holds for the truncated link of `U(1)` and for the
links of a quantum link model.

Terms of the Hamiltonian: Zohar and Burrello, arXiv:1409.3085v2, `Hint` (lines 343–351), `mag`
(lines 387–390), and the truncated link, lines 569–573.

## Main results

* `LGT.GaugeSystem.norm_wilsonLine_apply_le_one`, `LGT.GaugeSystem.norm_wilsonLoop_le_one`.
* `LGT.GaugeSystem.norm_fermionHopping_le_one`.
-/

open Matrix

namespace LGT

namespace GaugeSystem

section Norm

variable {G : Type*} [Group G] {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix Unit Unit ℂ}
  {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)]
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] [CStarAlgebra 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}

theorem norm_one_le_one {A : Type*} [CStarAlgebra A] : ‖(1 : A)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial A with h | h
  · rw [Subsingleton.elim (1 : A) 0, norm_zero]
    exact zero_le_one
  · exact CStarRing.norm_one.le

private theorem norm_mul_le_one {A : Type*} [CStarAlgebra A] {a b : A} (ha : ‖a‖ ≤ 1)
    (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

variable (hS : S.IsAdjointLink) (hU : ∀ e, ‖S.U e () ()‖ ≤ 1)
include hS hU

/-- **A Wilson line of one component has norm at most one** if the link variables do. -/
theorem norm_wilsonLine_apply_le_one : ∀ {x y : V} (p : Λ.Path x y),
    ‖S.wilsonLine p () ()‖ ≤ 1
  | _, _, .nil _ => by
    rw [wilsonLine_nil, Matrix.one_apply_eq]
    exact norm_one_le_one
  | _, _, .forward e p => by
    rw [wilsonLine_forward, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
    exact norm_mul_le_one (hU e) (norm_wilsonLine_apply_le_one p)
  | _, _, .backward e p => by
    rw [wilsonLine_backward, Matrix.mul_apply, Finset.univ_unique, Finset.sum_singleton]
    refine norm_mul_le_one ?_ (norm_wilsonLine_apply_le_one p)
    rw [← hS, norm_star]
    exact hU e

theorem norm_wilsonLoop_le_one {x : V} (p : Λ.Path x x) : ‖S.wilsonLoop p‖ ≤ 1 := by
  rw [wilsonLoop, Matrix.trace, Finset.univ_unique, Finset.sum_singleton]
  exact norm_wilsonLine_apply_le_one hS hU p

variable [LinearOrder V] [Fintype V] {τ : ∀ v, AM v} (hτ : ∀ v, τ v * τ v = 1)
  (hτs : IsSelfAdjointString S τ)
  (hψ : ∀ v, ‖S.matterEmb v ((S.matter v).ψ ())‖ ≤ 1)
  (hψ' : IsAdjointMatter S)
include hτ hτs hψ hψ'

/-- **A hop of one component has norm at most one** if the link variables and the matter operators
do. -/
theorem norm_fermionHopping_le_one {x y : V} (p : Λ.Path x y) : ‖S.fermionHopping τ p‖ ≤ 1 := by
  have hs : ∀ x, ‖S.jwString τ x‖ ≤ 1 := fun x ↦ by
    have h1 : ‖S.jwString τ x‖ * ‖S.jwString τ x‖ ≤ 1 := by
      rw [← CStarRing.norm_star_mul_self, star_jwString hτs, S.jwString_mul_self τ hτ]
      exact norm_one_le_one
    nlinarith [norm_nonneg (S.jwString τ x)]
  rw [fermionHopping, dotProduct, Finset.univ_unique, Finset.sum_singleton, mulVec, dotProduct,
    Finset.univ_unique, Finset.sum_singleton]
  exact norm_mul_le_one (norm_mul_le_one (hs x)
      ((congrArg norm (hψ' x ())).symm.trans_le ((norm_star _).trans_le (hψ x))))
    (norm_mul_le_one (norm_wilsonLine_apply_le_one hS hU p) (norm_mul_le_one (hs y) (hψ y)))

end Norm

end GaugeSystem

end LGT
