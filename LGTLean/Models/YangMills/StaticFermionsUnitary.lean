/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.EliminationUnitary
import LGTLean.Models.YangMills.StaticFermions
import LGTLean.Realization.FermionFockMinors
import LGTLean.Realization.SpinDecouplingUnitary
import LGTLean.Realization.UnitaryLinkHaar

/-!
# Unitary fermions, and the decoupling of two static charges

The second quantizations `Λ(M)` and `Λ(M†)` are adjoint to each other in the occupation-number
basis (`LGT.FermionFock.isAdjointPair_secondQ`), so the gauge transformations of the fermions of a
unitary representation are unitary (`LGT.FermionFock.isAdjointPair_charge`). This is the hypothesis
of `LGTLean.Models.YangMills.EliminationUnitary` on the matter; the elimination of the gauge field
from a theory of fermions is unitary.

For fermions of spin `1/2` with two static spins `1/2`, the transformations `V₁` and `V₂` that
decouple the static spins are unitary (`LGT.YangMills.basisInner_V₁_staticSpins`,
`LGT.YangMills.basisInner_V₂_staticSpins`).

Source: arXiv:1805.05190v2, lines 227–241 and 347–444.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

namespace FermionFock

variable {n : Type*} [Fintype n] [LinearOrder n]

/-- **The adjoint of a second quantization** `Λ(M)` is `Λ(M†)`. -/
theorem isAdjointPair_secondQ (M : Matrix n n ℂ) :
    IsAdjointPair (basis n) (secondQ M) (secondQ Mᴴ) := by
  have key : ∀ (M : Matrix n n ℂ) (S T : Finset n), (basis n).repr (secondQ M (basis n S)) T =
      if h : T.card = S.card then
        (M.submatrix (T.orderEmbOfFin h) (S.orderEmbOfFin rfl)).det else 0 := fun M S T ↦ by
    rw [secondQ_basis, map_sum, Finsupp.finsetSum_apply]
    split_ifs with h
    · rw [Finset.sum_eq_single (⟨T, h⟩ : Set.powersetCard n S.card)]
      · simp
      · intro T' _ hT'
        have : T'.1 ≠ T := fun h' ↦ hT' (Subtype.ext h')
        simp [this]
      · simp
    · refine Finset.sum_eq_zero fun T' _ ↦ ?_
      have : T'.1 ≠ T := fun h' ↦ h (h' ▸ T'.2)
      simp [this]
  refine isAdjointPair_iff.2 fun S T ↦ ?_
  rw [key, key]
  by_cases h : T.card = S.card
  · rw [dite_eq_left h, dite_eq_left h.symm, ← Matrix.det_conjTranspose]
    have h1 : ∀ {k l : ℕ} (hk : T.card = k) (hl : S.card = k) (hk' : T.card = l) (hl' : S.card = l),
        ((M.submatrix (T.orderEmbOfFin hk) (S.orderEmbOfFin hl))ᴴ).det =
          (Mᴴ.submatrix (S.orderEmbOfFin hl') (T.orderEmbOfFin hk')).det := by
      intro k l hk hl hk' hl'
      obtain rfl : k = l := hk.symm.trans hk'
      rfl
    exact h1 h rfl rfl h.symm
  · rw [dite_eq_right h, dite_eq_right (Ne.symm h), star_zero]

/-- **The gauge transformations of fermions in a unitary representation are unitary.** -/
theorem isAdjointPair_charge {G : Type*} [Group G] {D : G →* Matrix n n ℂ}
    (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (g : G) :
    IsAdjointPair (basis n) ((matter D).charge g : Module.End ℂ (Fock n))
      ((matter D).charge g⁻¹ : Module.End ℂ (Fock n)) := by
  have h : (D g)ᴴ = D g⁻¹ := by
    have h1 : (D g)ᴴ * D g = 1 := mem_unitaryGroup_iff'.1 (hU g)
    have h2 : D g * D g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    calc (D g)ᴴ = (D g)ᴴ * (D g * D g⁻¹) := by rw [h2, mul_one]
      _ = D g⁻¹ := by rw [← mul_assoc, h1, one_mul]
  have h1 := isAdjointPair_secondQ (D g)
  rw [h] at h1
  exact h1

end FermionFock

end LGT

namespace ManyBody

variable {M N κ η : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {b : Module.Basis κ ℂ M} {c : Module.Basis η ℂ N}

/-- The tensor products of adjoint operators are adjoint. -/
theorem IsAdjointPair.tensorMap {A A' : Module.End ℂ M} {B B' : Module.End ℂ N}
    (hA : IsAdjointPair b A A') (hB : IsAdjointPair c B B') :
    IsAdjointPair (b.tensorProduct c) (TensorProduct.map A B) (TensorProduct.map A' B') := by
  refine isAdjointPair_iff.2 fun ⟨k, k'⟩ ⟨l, l'⟩ ↦ ?_
  simp only [Module.Basis.tensorProduct_apply', TensorProduct.map_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul]
  rw [star_mul', isAdjointPair_iff.1 hA, isAdjointPair_iff.1 hB]

end ManyBody

namespace LGT

namespace YangMills

open RepFunctions

variable {V : Type*} [DecidableEq V] [Fintype V] {W : V → Type*} [∀ v, AddCommGroup (W v)]
  [∀ v, Module ℂ (W v)] {v₁ v₂ : V} {s₁ : Mat2 →ₐ[ℂ] Module.End ℂ (W v₁)}
  {s₂ : Mat2 →ₐ[ℂ] Module.End ℂ (W v₂)} {κW : V → Type*}
  (bW : ∀ v, Module.Basis (κW v) ℂ (W v))

/-- The orthonormal basis of the fermions and of the static charges. -/
def staticBasis : Module.Basis (∀ v, Finset (Fin 2) × κW v) ℂ (⨂[ℂ] v, SiteSpace W v) :=
  Basis.piTensorProduct fun v ↦ (FermionFock.basis (Fin 2)).tensorProduct (bW v)

section

variable (h₁ : ∀ a, IsAdjointPair (bW v₁) (s₁ a) (s₁ aᴴ))
  (h₂ : ∀ a, IsAdjointPair (bW v₂) (s₂ a) (s₂ aᴴ))

omit [Fintype V] in
include h₁ h₂ in
theorem isAdjointPair_staticRep (v : V) (g : specialUnitaryGroup (Fin 2) ℂ) :
    IsAdjointPair (bW v) (staticRep s₁ s₂ v g) (staticRep s₁ s₂ v g⁻¹) := by
  rw [staticRep]
  by_cases h : v = v₂
  · subst h
    rw [Function.update_self]
    exact h₂ g
  · rw [Function.update_of_ne h]
    by_cases h' : v = v₁
    · subst h'
      rw [Function.update_self]
      exact h₁ g
    · rw [Function.update_of_ne h']
      exact .one

omit [Fintype V] in
include h₁ h₂ in
/-- **The gauge transformations of the fermions with two static spins are unitary.** -/
theorem isAdjointPair_staticMatter (v : V) (g : specialUnitaryGroup (Fin 2) ℂ) :
    IsAdjointPair ((FermionFock.basis (Fin 2)).tensorProduct (bW v))
      ((staticMatter s₁ s₂ v).charge g : Module.End ℂ (SiteSpace W v))
      ((staticMatter s₁ s₂ v).charge g⁻¹ : Module.End ℂ (SiteSpace W v)) :=
  (FermionFock.isAdjointPair_charge specialUnitaryHom_mem_unitaryGroup g).tensorMap
    (isAdjointPair_staticRep bW h₁ h₂ v g)

variable (hv : v₁ ≠ v₂)

include h₁ h₂

private theorem staticSpins_isometries :
    (∀ g u v, basisInner (staticBasis bW) ((staticSpins s₁ s₂ hv).U g u)
        ((staticSpins s₁ s₂ hv).U g v) = basisInner (staticBasis bW) u v) ∧
      (∀ u v, basisInner (staticBasis bW) ((staticSpins s₁ s₂ hv).N u)
        ((staticSpins s₁ s₂ hv).N v) = basisInner (staticBasis bW) u v) ∧
      (∀ a, IsAdjointPair (staticBasis bW) ((staticSpins s₁ s₂ hv).σ₁ a)
        ((staticSpins s₁ s₂ hv).σ₁ aᴴ)) ∧
      ∀ a, IsAdjointPair (staticBasis bW) ((staticSpins s₁ s₂ hv).σ₂ a)
        ((staticSpins s₁ s₂ hv).σ₂ aᴴ) := by
  have hsite : ∀ (v : V) (K K' : Module.End ℂ (SiteSpace W v)),
      IsAdjointPair ((FermionFock.basis (Fin 2)).tensorProduct (bW v)) K K' →
        IsAdjointPair (staticBasis bW) (siteEnd v K) (siteEnd v K') := fun v K K' h ↦ by
    change IsAdjointPair _ (PiTensorProduct.map (Pi.mulSingle v K))
      (PiTensorProduct.map (Pi.mulSingle v K'))
    refine .piTensorMap fun w ↦ ?_
    by_cases hw : w = v
    · subst hw
      rwa [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hw, Pi.mulSingle_eq_of_ne hw]
      exact .one
  refine ⟨fun g u v ↦ basisInner_gauge_gauge (isAdjointPair_staticMatter bW h₁ h₂) _ u v,
    fun u v ↦ ?_, fun a ↦ hsite _ _ _ (IsAdjointPair.one.tensorMap (h₁ a)),
    fun a ↦ hsite _ _ _ (IsAdjointPair.one.tensorMap (h₂ a))⟩
  have h : IsAdjointPair (staticBasis bW) (numberPhase W) (PiTensorProduct.map fun v ↦
      siteMap (FermionFock.secondQ (Complex.I • (1 : Mat2))ᴴ) (1 : Module.End ℂ (W v))) := by
    rw [numberPhase_eq]
    exact .piTensorMap fun v ↦ (FermionFock.isAdjointPair_secondQ _).tensorMap .one
  change basisInner _ (numberPhase W u) (numberPhase W v) = _
  rw [h, numberPhase_eq, ← Module.End.mul_apply, ← PiTensorProduct.map_mul]
  have h1 : (Complex.I • (1 : Mat2))ᴴ * (Complex.I • (1 : Mat2)) = 1 := by
    rw [conjTranspose_smul, conjTranspose_one, smul_mul_smul_comm]
    simp
  have h2 : ∀ v, (siteMap (FermionFock.secondQ (Complex.I • (1 : Mat2))ᴴ) 1 *
      siteMap (FermionFock.secondQ (Complex.I • (1 : Mat2))) (1 : Module.End ℂ (W v)) :
        Module.End ℂ (SiteSpace W v)) = 1 := fun v ↦ by
    rw [siteMap_mul_siteMap, ← FermionFock.secondQ_mul, h1, FermionFock.secondQ_one, one_mul]
    exact TensorProduct.map_one
  simp only [h2]
  rw [PiTensorProduct.map_one, Module.End.one_apply]

/-- **The transformation `V₁` of two static spins `1/2` in a system of fermions is unitary.**
Source: arXiv:1805.05190v2, lines 370–373. -/
theorem basisInner_V₁_staticSpins (x y : ⨂[ℂ] v, SiteSpace W v) :
    basisInner (staticBasis bW) ((staticSpins s₁ s₂ hv).V₁.1 x)
        ((staticSpins s₁ s₂ hv).V₁.1 y) = basisInner (staticBasis bW) x y :=
  have ⟨hU, hN, k₁, k₂⟩ := staticSpins_isometries bW h₁ h₂ hv
  TwoSpins.basisInner_V₁ _ hU hN k₁ k₂ x y

/-- **The transformation `V₂` of two static spins `1/2` in a system of fermions is unitary.**
Source: arXiv:1805.05190v2, lines 408–411. -/
theorem basisInner_V₂_staticSpins (x y : ⨂[ℂ] v, SiteSpace W v) :
    basisInner (staticBasis bW) ((staticSpins s₁ s₂ hv).V₂.1 x)
        ((staticSpins s₁ s₂ hv).V₂.1 y) = basisInner (staticBasis bW) x y :=
  have ⟨hU, hN, k₁, k₂⟩ := staticSpins_isometries bW h₁ h₂ hv
  TwoSpins.basisInner_V₂ _ hU hN k₁ k₂ x y

end

end YangMills

end LGT

end
