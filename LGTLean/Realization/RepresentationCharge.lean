/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.StaticCharge
import LGTLean.Realization.FermionBilinear
import LGTLean.Realization.FermionFockBasis
import LGTLean.Realization.HolonomyDerivative

/-!
# The charges of fermions and of static charges

The matter of a gauge theory with the matrix group `D` enters the elimination of the gauge field
through its representation `ρ` of the group, whose matrix elements must be representative
functions, and through the charge `Q`, its derivative (`LGT.RepFunctions.IsCharge`). This file
verifies both, algebraically, for

* the fermions with the colours of `D`: `ρ(g) = Λ(D(g))` on the Fock space, with the colour charge
  `Q(X) = ψ† X ψ` (`LGT.FermionFock.isCharge_chargeHom`);
* a static charge in the representation `D`: `Q(X) = X` (`LGT.RepFunctions.isCharge_toLin'`);
* a site without matter, `Q = 0` (`LGT.RepFunctions.isCharge_one`);
* the tensor product of two representations: `Q ⊗ 1 + 1 ⊗ Q'`
  (`LGT.RepFunctions.IsCharge.tensor`), for a site with dynamical and with static charges.

The Fock space of finitely many modes has finite dimension (`LGT.FermionFock.finite_fock`).

Source: arXiv:1805.05190, lines 152–181 for the charges of the fermions, lines 347–360 for the
static charges.
-/

open Matrix CliffordAlgebra
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {M M' : Type*} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup M']
  [Module 𝕜 M']

/-- A representation has the charge `Q` when every matrix element is a representative function with
the derivative given by `Q`. -/
theorem IsCharge.of_exists {ρ : G →* Module.End 𝕜 M} {Q : lieAlgebra D →ₗ[𝕜] Module.End 𝕜 M}
    (h : ∀ m (φ : Module.Dual 𝕜 M), ∃ f : Space D, (∀ g, f.1 g = φ (ρ g m)) ∧
      ∀ X g, (leftGen D X f).1 g = -φ (Q X (ρ g m))) : IsCharge ρ Q := by
  have h1 : IsRegularRep D ρ := fun m φ ↦ by
    obtain ⟨f, hf, -⟩ := h m φ
    rw [← funext hf]
    exact f.2
  refine ⟨h1, fun X m φ g ↦ ?_⟩
  obtain ⟨f, hf, hf'⟩ := h m φ
  rw [← hf' X g, show h1.matrixElement m φ = f from ext fun g ↦ (hf g).symm]

/-- The trivial representation has no charge. -/
theorem isCharge_one : IsCharge (D := D) (1 : G →* Module.End 𝕜 M) 0 :=
  .of_exists fun m φ ↦ ⟨algebraMap 𝕜 _ (φ m), fun _ ↦ rfl, fun X g ↦ by
    rw [leftGen_algebraMap]
    simp⟩

/-- **The defining representation has the charge `Q(X) = X`.** -/
theorem isCharge_toLin' :
    IsCharge ((Matrix.toLinAlgEquiv' : Matrix n n 𝕜 ≃ₐ[𝕜] _).toRingEquiv.toMonoidHom.comp D)
      ((Matrix.toLin' : Matrix n n 𝕜 ≃ₗ[𝕜] _).toLinearMap ∘ₗ
        (lieAlgebra D).toSubmodule.subtype) := by
  have hφ : ∀ (φ : Module.Dual 𝕜 (n → 𝕜)) (w : n → 𝕜), φ w = ∑ a, w a * φ (Pi.single a 1) :=
    fun φ w ↦ by
      conv_lhs => rw [pi_eq_sum_univ' w]
      simp
  refine .of_exists fun w φ ↦ ⟨∑ a, ∑ b, (φ (Pi.single a 1) * w b) • coeff D a b, fun g ↦ ?_,
    fun X g ↦ ?_⟩
  · refine Eq.trans ?_ (hφ φ (D g *ᵥ w)).symm
    simp only [sum_apply, smul_apply, coeff_apply, mulVec, dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  · refine Eq.trans ?_ (congrArg Neg.neg (hφ φ (X.1 *ᵥ (D g *ᵥ w))).symm)
    rw [mulVec_mulVec]
    simp only [map_sum, map_smul, sum_apply, smul_apply, leftGen_coeff_apply, mulVec, dotProduct,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- **The charge of a tensor product of representations** is `Q ⊗ 1 + 1 ⊗ Q'`. -/
theorem IsCharge.tensor [Module.Finite 𝕜 M'] {ρ : G →* Module.End 𝕜 M}
    {Q : lieAlgebra D →ₗ[𝕜] Module.End 𝕜 M} (hρ : IsCharge ρ Q) {ρ' : G →* Module.End 𝕜 M'}
    {Q' : lieAlgebra D →ₗ[𝕜] Module.End 𝕜 M'} (hρ' : IsCharge ρ' Q')
    {σ : G →* Module.End 𝕜 (M ⊗[𝕜] M')} (hσ : ∀ g, σ g = TensorProduct.map (ρ g) (ρ' g)) :
    IsCharge σ ((Module.End.rTensorAlgHom 𝕜 M M').toLinearMap ∘ₗ Q +
      (Module.End.lTensorAlgHom 𝕜 M' M).toLinearMap ∘ₗ Q') := by
  refine .of_exists fun z φ ↦ ?_
  let b := Module.finBasis 𝕜 M'
  induction z with
  | add z z' hz hz' =>
    obtain ⟨f, hf, hf'⟩ := hz
    obtain ⟨k, hk, hk'⟩ := hz'
    exact ⟨f + k, fun g ↦ by rw [add_apply, hf, hk, map_add, map_add], fun X g ↦ by
      rw [map_add, add_apply, hf', hk', map_add, map_add, map_add, neg_add]⟩
  | tmul m m' =>
    let φ₁ : Fin _ → Module.Dual 𝕜 M := fun i ↦ φ ∘ₗ (TensorProduct.mk 𝕜 M M').flip (b i)
    have hφ : ∀ x y, φ (x ⊗ₜ[𝕜] y) = ∑ i, φ₁ i x * b.coord i y := fun x y ↦ by
      conv_lhs => rw [← b.sum_repr y, TensorProduct.tmul_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [TensorProduct.tmul_smul, map_smul, smul_eq_mul, mul_comm]
        rfl
    refine ⟨∑ i, hρ.isRegularRep.matrixElement m (φ₁ i) *
      hρ'.isRegularRep.matrixElement m' (b.coord i), fun g ↦ ?_, fun X g ↦ ?_⟩
    · rw [hσ, TensorProduct.map_tmul, hφ, sum_apply]
      rfl
    · rw [hσ, TensorProduct.map_tmul, map_sum, sum_apply]
      change _ = -φ ((Q X (ρ g m)) ⊗ₜ[𝕜] ρ' g m' + ρ g m ⊗ₜ[𝕜] (Q' X (ρ' g m')))
      rw [map_add, hφ, hφ, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [leftGen_mul, add_apply, mul_apply, mul_apply, hρ.leftGen_matrixElement,
        hρ'.leftGen_matrixElement]
      change φ₁ i (ρ g m) * _ + b.coord i (ρ' g m') * _ = _
      ring

end RepFunctions

namespace FermionFock

open RepFunctions

variable {n : Type*} [Fintype n]

/-- The Fock space of finitely many modes has finite dimension. -/
instance finite_fock : Module.Finite ℂ (Fock n) := by
  classical
  let _ : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  exact Module.Finite.of_basis (basis n)

variable [DecidableEq n] {G : Type*} [Group G] (D : G →* Matrix n n ℂ)

/-- **The charge of the fermions** in the representation `D` is the colour charge
`Q(X) = Σ_{ab} ψ†_a X_{ab} ψ_b`. Source: arXiv:1805.05190, lines 152–181. -/
theorem isCharge_chargeHom :
    IsCharge (chargeHom D) (oneBody ∘ₗ (lieAlgebra D).toSubmodule.subtype) := by
  refine .of_exists fun x ↦ ?_
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h1 : ∀ g, chargeHom D g (algebraMap ℂ (Fock n) r) = algebraMap ℂ (Fock n) r := fun g ↦
      AlgHom.commutes (ExteriorAlgebra.map (Matrix.toLin' (D g))) r
    have h2 : ∀ X : Matrix n n ℂ, oneBody X (algebraMap ℂ (Fock n) r) = 0 := fun X ↦ by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, oneBody_apply_one, smul_zero]
    refine fun φ ↦ ⟨algebraMap ℂ _ (φ (algebraMap ℂ (Fock n) r)), fun g ↦ (congrArg φ (h1 g)).symm,
      fun X g ↦ ?_⟩
    refine Eq.trans ?_ (congrArg (fun x ↦ -φ (oneBody X.1 x)) (h1 g)).symm
    rw [leftGen_algebraMap, h2, map_zero, neg_zero]
    rfl
  | add x y hx hy =>
    intro φ
    obtain ⟨f, hf, hf'⟩ := hx φ
    obtain ⟨k, hk, hk'⟩ := hy φ
    exact ⟨f + k, fun g ↦ by rw [RepFunctions.add_apply, hf, hk, map_add, map_add], fun X g ↦ by
      rw [map_add, RepFunctions.add_apply, hf', hk', map_add, map_add, map_add, neg_add]⟩
  | ι_mul x w hx =>
    intro φ
    choose f hf hf' using fun b ↦ hx (φ ∘ₗ cdag b)
    have h1 : ∀ g, chargeHom D g (CliffordAlgebra.ι _ w * x) =
        ∑ b, (D g *ᵥ w) b • cdag b (chargeHom D g x) := fun g ↦ by
      rw [← ι_mul_eq_sum_cdag]
      change ExteriorAlgebra.map _ (ExteriorAlgebra.ι ℂ w * x) = _
      rw [map_mul, ExteriorAlgebra.map_apply_ι]
      rfl
    refine ⟨∑ b, (∑ a, w a • coeff D b a) * f b, fun g ↦ ?_, fun X g ↦ ?_⟩
    · rw [h1, map_sum, RepFunctions.sum_apply]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [RepFunctions.mul_apply, hf, map_smul, sum_smul_apply, smul_eq_mul]
      simp [mulVec, dotProduct, mul_comm]
    · have h2 : ∀ b y, oneBody X.1 (cdag b y) =
          cdag b (oneBody X.1 y) + ∑ c, X.1 c b • cdag c y := fun b y ↦ by
        have := LinearMap.congr_fun (oneBody_mul_cdag X.1 b) y
        simpa [LinearMap.sum_apply] using this
      have h3 : ∀ b, (∑ a, w a • coeff D b a : Space D).1 g = (D g *ᵥ w) b := fun b ↦ by
        rw [sum_smul_apply]
        simp [mulVec, dotProduct, mul_comm]
      have h4 : ∀ b, (leftGen D X (∑ a, w a • coeff D b a)).1 g = -(X.1 *ᵥ (D g *ᵥ w)) b :=
        fun b ↦ by
          rw [map_sum, RepFunctions.sum_apply, mulVec_mulVec]
          simp [mulVec, dotProduct, mul_comm, RepFunctions.smul_apply, leftGen_coeff_apply]
      have h5 : ∀ b, (leftGen D X ((∑ a, w a • coeff D b a) * f b)).1 g =
          -((D g *ᵥ w) b * φ (cdag b (oneBody X.1 (chargeHom D g x)))) -
            (X.1 *ᵥ (D g *ᵥ w)) b * φ (cdag b (chargeHom D g x)) := fun b ↦ by
        rw [leftGen_mul, RepFunctions.add_apply, RepFunctions.mul_apply, RepFunctions.mul_apply,
          h3, h4, hf, hf']
        change (D g *ᵥ w) b * -φ (cdag b (oneBody X.1 (chargeHom D g x))) +
          φ (cdag b (chargeHom D g x)) * -(X.1 *ᵥ (D g *ᵥ w)) b = _
        ring
      rw [h1, map_sum, RepFunctions.sum_apply]
      simp only [h5, map_sum, map_smul, smul_eq_mul]
      change _ = -∑ b, (D g *ᵥ w) b * φ (oneBody X.1 (cdag b (chargeHom D g x)))
      simp only [h2, map_add, map_sum, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        neg_add, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun b c ↦ (D g *ᵥ w) b * (X.1 c b * φ (cdag c (chargeHom D g x))))]
      rw [sub_eq_add_neg]
      congr 2
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change (∑ b, X.1 c b * (D g *ᵥ w) b) * _ = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring

end FermionFock

end LGT

end
