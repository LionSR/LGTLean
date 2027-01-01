/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Digital.UnitaryBond

/-!
# The norms of the terms of a Kogut–Susskind Hamiltonian of a finite group

For links in the group-element basis and a unitary representation of dimension `d_U`, a Wilson
loop has norm at most `d_U`, since it is the diagonal matrix of the traces `Tr D(hol)` of unitary
matrices, and a hop `ψ†_x U_e ψ_y` along a link has norm at most `d_U`, being half the sum of the
bonds `ψ†_x U_e ψ_y ± h.c.` of norm at most `d_U` (`LGT.GaugeSystem.norm_dressedBond_le`).

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, lines 1099–1182.

## Main results

* `LGT.Digital.norm_wilsonLoop_le`.
* `LGT.Digital.norm_fermionHopping_forward_le`, `LGT.Digital.norm_fermionHopping_backward_le`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

namespace LGT.Digital

open GaugeSystem

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {n : Type*} [Fintype n]
  [DecidableEq n] {D : G →* Matrix n n ℂ} {V E : Type*} [Fintype E] [DecidableEq E]
  {Λ : Lattice V E} {AL : E → Type*} {AM : V → Type*} [∀ e, Ring (AL e)]
  [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)] {M : Type*} [Fintype M]
  [DecidableEq M] {S : GaugeSystem Λ D AL AM (Matrix ((E → G) × M) ((E → G) × M) ℂ)}
  {Q : ∀ e, G → AL e} (hQ : ∀ e, (S.link e).IsGroupElementBasis (Q e))
  (hdiag : IsLinkDiagonal S Q) (hD : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ)
include hQ hdiag hD

/-- **A Wilson loop has norm at most `d_U`**, `|Tr D(h)| ≤ d_U` for a unitary matrix. -/
theorem norm_wilsonLoop_le {x : V} (p : Λ.Path x x) : ‖S.wilsonLoop p‖ ≤ Fintype.card n := by
  rw [wilsonLoop_eq_diagonal hQ hdiag, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr fun q ↦ ?_
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun a _ ↦
    entry_norm_bound_of_unitary (hD _) a a).trans ?_)
  simp

variable [LinearOrder V] [Fintype V] {τ : ∀ v, AM v} (hτ : ∀ v, (S.matter v).IsJWString (τ v))
  (hc : ∀ v, (S.matter v).IsCAR) (hs : IsSelfAdjointString S τ) (hψ : IsAdjointMatter S)
include hτ hc hs hψ

/-- **A hop along a link has norm at most `d_U`**: `‖ψ†_x U_e ψ_y‖ ≤ d_U` for `x ≠ y`. -/
theorem norm_fermionHopping_forward_le {e : E} (he : Λ.src e ≠ Λ.dst e) :
    ‖S.fermionHopping τ (.forward e (.nil (Λ.dst e)))‖ ≤ Fintype.card n := by
  have hstar : ∀ x a, star (S.jwAnnihilation τ x a) = S.jwCreation τ x a :=
    fun x a ↦ star_jwAnnihilation hs hψ x a
  have hu : (S.U e)ᴴ * S.U e = 1 := by
    rw [conjTranspose_U hQ hdiag hD, S.Urev_mul_U e (hQ e).isInvertible]
  have h1 := norm_dressedBond_le (t := 1) (t' := 1) hτ hc hstar
    (isCoefficientAlgebra_linkDiagonalAlgebra hdiag) (U_apply_mem_linkDiagonalAlgebra hQ hdiag e)
    hu he (.inl (by simp))
  have h2 := norm_dressedBond_le (t := 1) (t' := -1) hτ hc hstar
    (isCoefficientAlgebra_linkDiagonalAlgebra hdiag) (U_apply_mem_linkDiagonalAlgebra hQ hdiag e)
    hu he (.inr (by simp))
  have h3 : (2 : ℂ) • S.fermionHopping τ (.forward e (.nil (Λ.dst e))) =
      S.dressedBond τ 1 1 (Λ.src e) (S.U e) (S.U e)ᴴ (Λ.dst e) +
        S.dressedBond τ 1 (-1) (Λ.src e) (S.U e) (S.U e)ᴴ (Λ.dst e) := by
    rw [fermionHopping_eq_dressedHop, wilsonLine_forward, wilsonLine_nil, Matrix.mul_one,
      dressedBond, dressedBond, one_smul, one_smul, neg_smul, one_smul, two_smul]
    abel
  have h4 := (congrArg norm h3).trans_le (norm_add_le _ _)
  rw [norm_smul, Complex.norm_ofNat] at h4
  rw [norm_one, one_mul] at h1 h2
  linarith

/-- **A hop back along a link has norm at most `d_U`.** -/
theorem norm_fermionHopping_backward_le {e : E} (he : Λ.src e ≠ Λ.dst e) :
    ‖S.fermionHopping τ (.backward e (.nil (Λ.src e)))‖ ≤ Fintype.card n := by
  rw [← conjTranspose_fermionHopping_link hQ hdiag hD hs hψ e, ← star_eq_conjTranspose, norm_star]
  exact norm_fermionHopping_forward_le hQ hdiag hD hτ hc hs hψ he

end LGT.Digital
