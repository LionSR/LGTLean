/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.TruncationSymmetry
import LGTLean.Reduction.WeakCouplingGroundState

/-!
# Product symmetries without a cutoff and the truncated expansion

The sites `e ∈ 𝔼` have the states `κ`, a finite or infinite set. An operator `W` of `ℓ²(𝔼 → κ)` is a
**product symmetry** of a weakly coupled system (`LGT.LocalCutoff.IsProductSymmetry`) if its matrix
elements are the products of those of matrices `w_e` on the states of the sites, which fix the
vacuum state `o`, map excited states to excited states, and preserve the energies of the sites and
the exchange factor of the excitations. For fermions the last condition holds if the `w_e` preserve
the parities.

If a finite set `s` of states is a union of blocks of the matrices `w_e`, then `W` commutes with the
restriction to the box `s^𝔼`, on which it acts as the product of the finite matrices
(`LGT.LocalCutoff.IsProductSymmetry.compressMatrix_eq`). So if `W` commutes with the terms, **the
truncation of the dressed vacuum of the box to clusters of bounded order is fixed by `W`**
(`LGT.LocalCutoff.IsProductSymmetry.apply_truncatedVacuum`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open ManyBody Matrix LGT.ProductVacuum LGT.FluxTail
open scoped lp

noncomputable section

namespace LGT

/-- The exchange factor of fermions is preserved by matrices that preserve the parity. -/
theorem ProductVacuum.ExchangeFactor.isPreservedBy_fermionic {E : Type*} [Fintype E]
    [DecidableEq E] {X : E → Type*} [∀ e, DecidableEq (X e)] {o : Config X}
    {w : ∀ e, Matrix (X e) (X e) ℂ} {p : ∀ e, X e → ZMod 2} {r : E → E → Prop} [DecidableRel r]
    {hp : ∀ e, p e (o e) = 0} (hw : ∀ e a b, w e a b ≠ 0 → p e a = p e b) :
    (ExchangeFactor.fermionic p r hp).IsPreservedBy w := fun x x' y y' hx hy ↦ by
  have h1 : exchangeExponent p r x' y' = exchangeExponent p r x y := by
    simp only [exchangeExponent, hw _ _ _ (hx _), hw _ _ _ (hy _)]
  exact congrArg paritySign h1

namespace LocalCutoff

variable {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼] [DecidableEq κ] {o : κ}

/-- **A product symmetry** of a system with the vacuum state `o`, the energies `u` of the sites and
the exchange factor `σ` of the excitations: an operator `W` with the matrix elements
`∏_e w_e(x_e, y_e)`. -/
structure IsProductSymmetry (σ : ExchangeFactor fun _ : 𝔼 ↦ o) (u : 𝔼 → κ → ℝ)
    (W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) (w : 𝔼 → Matrix κ κ ℂ) : Prop where
  /-- The matrix elements are products. -/
  product : ∀ x y : 𝔼 → κ, W (ketL2 y) x = ∏ e, w e (x e) (y e)
  /-- The vacuum state of every site is fixed, and excited states are mapped to excited states. -/
  fixesVacuum : FixesVacuum (X := fun _ : 𝔼 ↦ κ) (fun _ ↦ o) w
  /-- The energies are preserved. -/
  energy : ∀ e a b, w e a b ≠ 0 → u e a = u e b
  /-- The exchange factor is preserved. -/
  isPreservedBy : σ.IsPreservedBy w

namespace IsProductSymmetry

variable {σ : ExchangeFactor fun _ : 𝔼 ↦ o} {u : 𝔼 → κ → ℝ}
  {W : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {w : 𝔼 → Matrix κ κ ℂ}
  (h : IsProductSymmetry σ u W w)

include h

/-- The matrix on a box. -/
theorem compressMatrix_eq (s : 𝔼 → Finset κ) : compressMatrix (boxConfig s) W =
    piKronecker fun e ↦ (w e).submatrix (Subtype.val : s e → κ) Subtype.val := by
  ext x y
  rw [compressMatrix_apply, h.product, piKronecker_apply]
  rfl

/-- **A product symmetry commutes with the restriction to a box** of blocks of its matrices. -/
theorem cut_apply {s : 𝔼 → Finset κ} (hs : ∀ e a b, w e a b ≠ 0 → (a ∈ s e ↔ b ∈ s e))
    (ψ : ConfigL2 𝔼 κ) :
    cut (Set.range (boxConfig s)) (W ψ) = W (cut (Set.range (boxConfig s)) ψ) := by
  have hrange : ∀ x : 𝔼 → κ, x ∈ Set.range (boxConfig s) ↔ ∀ e, x e ∈ s e := fun x ↦
    ⟨by rintro ⟨y, rfl⟩ e; exact (y e).property, fun hx ↦ ⟨fun e ↦ ⟨x e, hx e⟩, rfl⟩⟩
  have h1 : (cut (Set.range (boxConfig s))).comp W = W.comp (cut (Set.range (boxConfig s))) := by
    refine ext_ketL2 fun y ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have h0 : ∀ x, W (ketL2 y) x ≠ 0 →
        (x ∈ Set.range (boxConfig s) ↔ y ∈ Set.range (boxConfig s)) := fun x hx ↦ by
      rw [h.product, Finset.prod_ne_zero_iff] at hx
      rw [hrange, hrange]
      exact forall_congr' fun e ↦ hs e _ _ (hx e (Finset.mem_univ e))
    by_cases hy : y ∈ Set.range (boxConfig s)
    · have h2 : cut (Set.range (boxConfig s)) (ketL2 y) = ketL2 y := lp.ext <| funext fun x ↦ by
        by_cases hx : x ∈ Set.range (boxConfig s)
        · rw [cut_apply_of_mem hx]
        · rw [cut_apply_of_notMem hx, ketL2_apply, ite_eq_right fun h3 ↦ hx (by rwa [h3])]
      rw [h2]
      refine lp.ext <| funext fun x ↦ ?_
      by_cases hx : x ∈ Set.range (boxConfig s)
      · rw [cut_apply_of_mem hx]
      · rw [cut_apply_of_notMem hx]
        exact (not_not.1 fun h3 ↦ hx ((h0 x h3).2 hy)).symm
    · have h2 : cut (Set.range (boxConfig s)) (ketL2 y) = 0 := lp.ext <| funext fun x ↦ by
        by_cases hx : x ∈ Set.range (boxConfig s)
        · rw [cut_apply_of_mem hx, ketL2_apply, ite_eq_right fun h3 ↦ hy (by rwa [← h3])]
          rfl
        · rw [cut_apply_of_notMem hx]
          rfl
      rw [h2, map_zero]
      refine lp.ext <| funext fun x ↦ ?_
      by_cases hx : x ∈ Set.range (boxConfig s)
      · rw [cut_apply_of_mem hx]
        exact not_not.1 fun h3 ↦ hy ((h0 x h3).1 hx)
      · rw [cut_apply_of_notMem hx]
        rfl
  exact congrArg (fun F : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ ↦ F ψ) h1

variable {P : Type*} [Fintype P] [DecidableEq P] {S : P → Finset 𝔼}
  {T : P → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {Q : Type*} [AddCommGroup Q]
  {χ : Config (fun _ : 𝔼 ↦ κ) → Q} {Δ v ρ : ℝ} {k d : ℕ} {c : P → ℂ} {M : ℕ}

/-- **The truncated dressed vacuum of a box is invariant** under the product symmetries that
commute with the terms, if the box consists of blocks of their matrices. -/
theorem apply_truncatedVacuum (hT : ∀ i, Commute W (T i)) (hσ : IsLocalFor σ χ S T) (hρ0 : 0 < ρ)
    (hρ : ρ < 1) (hw : IsWeakCoupling (fun _ : 𝔼 ↦ o) u S Δ (√2 ^ k * v) k d)
    (hTv : ∀ i, ‖T i‖ ≤ ρ * v) {s : Finset κ}
    (hs : ∀ e a b, w e a b ≠ 0 → (a ∈ insert o s ↔ b ∈ insert o s)) (hc : ‖c‖ ≤ 1) :
    W (boxIncl (boxConfig fun _ : 𝔼 ↦ insert o s) (WithLp.toLp 2
      (truncatedVacuum S (σ.restrict (fun _ ↦ insert o s) (incl_boxVacuum o s))
        (fun e (a : (insert o s : Finset κ)) ↦ u e a) (boxTerm T ρ o s) c ρ M))) =
      boxIncl (boxConfig fun _ : 𝔼 ↦ insert o s) (WithLp.toLp 2
        (truncatedVacuum S (σ.restrict (fun _ ↦ insert o s) (incl_boxVacuum o s))
          (fun e (a : (insert o s : Finset κ)) ↦ u e a) (boxTerm T ρ o s) c ρ M)) := by
  have hcut := h.cut_apply (s := fun _ ↦ insert o s) hs
  rw [apply_boxIncl_of_cut hcut, h.compressMatrix_eq]
  set w' : ∀ _ : 𝔼, Matrix (insert o s : Finset κ) (insert o s : Finset κ) ℂ :=
    fun e ↦ (w e).submatrix Subtype.val Subtype.val with hw'
  have ho : ∀ (e : 𝔼) (a : (insert o s : Finset κ)), (a : κ) = o ↔ a = boxVacuum o s e :=
    fun _ _ ↦ ⟨fun h0 ↦ Subtype.ext h0, congrArg _⟩
  have h1 : FixesVacuum (boxVacuum (𝔼 := 𝔼) o s) w' :=
    ⟨fun e a ↦ (h.fixesVacuum.apply_right e a).trans (if_congr (ho e a) rfl rfl),
      fun e a ↦ (h.fixesVacuum.apply_left e a).trans (if_congr (ho e a) rfl rfl)⟩
  have h2 : (σ.restrict (fun _ ↦ insert o s) (incl_boxVacuum o s)).IsPreservedBy w' :=
    fun _ _ _ _ hx hy ↦ h.isPreservedBy _ _ _ _ hx hy
  have h3 : ∀ i, Commute (piKronecker w') (boxTerm T ρ o s i) := fun i ↦ by
    have h4 := commute_compressMatrix hcut (hT i)
    rw [h.compressMatrix_eq] at h4
    exact h4.smul_right _
  exact congrArg (fun φ ↦ boxIncl (boxConfig fun _ : 𝔼 ↦ insert o s) (WithLp.toLp 2 φ))
    ((hσ.isWeakPerturbationIn hρ0 hw hTv s).mulVec_truncatedVacuum h1 h2
      (fun e a b hab ↦ h.energy e _ _ hab) h3 (hσ.isCentralCharge s) hc hρ0.le hρ)

end IsProductSymmetry

end LocalCutoff

end LGT

end
