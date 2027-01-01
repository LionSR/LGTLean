/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.SiteNet

/-!
# A net of local algebras with two more operators

Let `𝔄` be a net of local algebras, and let `B` and `X` be two operators that commute, with `B`
commuting with the regions disjoint from `Y`, and `X` with the regions disjoint from `Z`. Then `B`
can be added to the regions that contain `Y`, and `X` to those that contain `Z`
(`LGT.FluxTail.extendNet`). If the operators of `𝔄`, `B` and `X` leave the sites outside their
regions unchanged, so do those of the larger net (`LGT.FluxTail.IsSiteNet.extendNet`).

This is for the odd operators of fermions. They are not in the net of the even operators, and two of
them anticommute at a distance. But `B` commutes with `X Π`, `Π` the total parity, so the net can be
extended by this pair, and bounds for nets apply to `B` and `X Π`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.ProductVacuum
open scoped lp

noncomputable section

namespace LGT

namespace FluxTail

section Net

variable {V 𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (𝔄 : LocalNet ℂ V 𝒜) {B X : 𝒜} {Y Z : Finset V}

/-- **The net with `B` added in the regions that contain `Y`, and `X` in those that contain `Z`.**
-/
def extendNet (hB : ∀ S, Disjoint Y S → ∀ O ∈ 𝔄.region S, Commute B O)
    (hX : ∀ S, Disjoint Z S → ∀ O ∈ 𝔄.region S, Commute X O) (hBX : Commute B X) :
    LocalNet ℂ V 𝒜 where
  region S := Algebra.adjoin ℂ
    {O | O ∈ 𝔄.region S ∨ (O = B ∧ Y ⊆ S) ∨ (O = X ∧ Z ⊆ S)}
  mono _ _ h := Algebra.adjoin_mono fun _ hO ↦ hO.imp (fun h' ↦ 𝔄.mono h h')
    (Or.imp (And.imp_right fun h' ↦ h'.trans h) (And.imp_right fun h' ↦ h'.trans h))
  commute_of_disjoint S S' h a ha b hb := by
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hb fun O' hO' ↦ ?_
    refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute ha fun O hO ↦ ?_).symm
    rcases hO with hO | ⟨rfl, hO⟩ | ⟨rfl, hO⟩ <;> rcases hO' with hO' | ⟨rfl, hO'⟩ | ⟨rfl, hO'⟩
    · exact (𝔄.commute_of_disjoint h hO hO').symm
    · exact hB S (h.symm.mono_left hO') O hO
    · exact hX S (h.symm.mono_left hO') O hO
    · exact (hB S' (h.mono_left hO) O' hO').symm
    · exact Commute.refl _
    · exact hBX.symm
    · exact (hX S' (h.mono_left hO) O' hO').symm
    · exact hBX
    · exact Commute.refl _

variable {𝔄} {hB : ∀ S, Disjoint Y S → ∀ O ∈ 𝔄.region S, Commute B O}
  {hX : ∀ S, Disjoint Z S → ∀ O ∈ 𝔄.region S, Commute X O} {hBX : Commute B X}

theorem region_le_extendNet (S : Finset V) : 𝔄.region S ≤ (extendNet 𝔄 hB hX hBX).region S :=
  fun _ hO ↦ Algebra.subset_adjoin (.inl hO)

theorem left_mem_extendNet : B ∈ (extendNet 𝔄 hB hX hBX).region Y :=
  Algebra.subset_adjoin (.inr (.inl ⟨rfl, subset_rfl⟩))

theorem right_mem_extendNet : X ∈ (extendNet 𝔄 hB hX hBX).region Z :=
  Algebra.subset_adjoin (.inr (.inr ⟨rfl, subset_rfl⟩))

end Net

variable {𝔼 κ : Type*}

/-- The operators that leave the sites outside `A` unchanged are closed under products. -/
theorem mul_apply_eq_zero_of_outside {A : Finset 𝔼} {O O' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hO : ∀ {x y : 𝔼 → κ}, (∃ e ∉ A, x e ≠ y e) → O (ketL2 y) x = 0)
    (hO' : ∀ {x y : 𝔼 → κ}, (∃ e ∉ A, x e ≠ y e) → O' (ketL2 y) x = 0) {x y : 𝔼 → κ}
    (h : ∃ e ∉ A, x e ≠ y e) : (O * O') (ketL2 y) x = 0 := by
  obtain ⟨e, he, hne⟩ := h
  have h1 := ((hasSum_smul_ketL2 (O' (ketL2 y))).mapL O).mapL (innerSL ℂ (ketL2 x))
  simp only [innerSL_apply_apply, inner_ketL2, map_smul, smul_eq_mul] at h1
  refine h1.unique (hasSum_zero.congr_fun fun z ↦ ?_)
  by_cases hz : z e = y e
  · rw [hO ⟨e, he, fun h ↦ hne (h.trans hz)⟩, mul_zero]
  · rw [hO' ⟨e, he, hz⟩, zero_mul]

/-- The larger net leaves the other sites unchanged, if the two operators do. -/
theorem IsSiteNet.extendNet {𝔄 : LocalNet ℂ 𝔼 (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
    (h : IsSiteNet 𝔄) {B X : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {Y Z : Finset 𝔼}
    {hB : ∀ S, Disjoint Y S → ∀ O ∈ 𝔄.region S, Commute B O}
    {hX : ∀ S, Disjoint Z S → ∀ O ∈ 𝔄.region S, Commute X O} {hBX : Commute B X}
    (hB0 : ∀ {x y : 𝔼 → κ}, (∃ e ∉ Y, x e ≠ y e) → B (ketL2 y) x = 0)
    (hX0 : ∀ {x y : 𝔼 → κ}, (∃ e ∉ Z, x e ≠ y e) → X (ketL2 y) x = 0) :
    IsSiteNet (FluxTail.extendNet 𝔄 hB hX hBX) where
  mulOp_mem e _ _ hg h' := region_le_extendNet _ (h.mulOp_mem e hg h')
  apply_eq_zero {A O} hmem := by
    classical
    refine Algebra.adjoin_induction (p := fun O _ ↦ ∀ {x y : 𝔼 → κ}, (∃ e ∉ A, x e ≠ y e) →
      O (ketL2 y) x = 0) ?_ ?_ ?_ ?_ hmem
    · rintro O (hO | ⟨rfl, hA⟩ | ⟨rfl, hA⟩) x y ⟨e, he, hne⟩
      · exact h.apply_eq_zero hO ⟨e, he, hne⟩
      · exact hB0 ⟨e, fun h' ↦ he (hA h'), hne⟩
      · exact hX0 ⟨e, fun h' ↦ he (hA h'), hne⟩
    · intro c x y hxy
      exact h.apply_eq_zero (Subalgebra.algebraMap_mem _ c) hxy
    · intro O O' _ _ h1 h2 x y hxy
      rw [_root_.add_apply, lp.coeFn_add, Pi.add_apply, h1 hxy, h2 hxy, add_zero]
    · intro O O' _ _ h1 h2 x y hxy
      exact mul_apply_eq_zero_of_outside h1 h2 hxy

end FluxTail

end LGT

end
