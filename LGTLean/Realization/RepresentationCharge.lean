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
through its representation `ρ` of the group, whose orbit maps must be representative functions, and
through the charge `Q`, its derivative (`LGT.RepFunctions.IsCharge`). This file
verifies both, algebraically, for

* the fermions with the colours of `D`: `ρ(g) = Λ(D(g))` on the Fock space, with the colour charge
  `Q(X) = ψ† X ψ` (`LGT.FermionFock.isCharge_chargeHom`);
* a static charge in the representation `D`: `Q(X) = X` (`LGT.RepFunctions.isCharge_algHom`);
* a site without matter, `Q = 0` (`LGT.RepFunctions.isCharge_one`);
* the tensor product of two representations: `Q ⊗ 1 + 1 ⊗ Q'`
  (`LGT.RepFunctions.IsCharge.tensor`), for a site with dynamical and with static charges.

For a representation of finite dimension it is enough to know the matrix elements
(`LGT.RepFunctions.IsCharge.of_exists`). The Fock space of finitely many modes has finite dimension
(`LGT.FermionFock.finite_fock`).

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

/-- A representation of finite dimension has the charge `Q` when every matrix element is a
representative function with the derivative given by `Q`. -/
theorem IsCharge.of_exists [Module.Finite 𝕜 M] {ρ : G →* Module.End 𝕜 M}
    {Q : lieAlgebra D →ₗ[𝕜] Module.End 𝕜 M}
    (h : ∀ m (φ : Module.Dual 𝕜 M), ∃ f : Space D, (∀ g, f.val g = φ (ρ g m)) ∧
      ∀ X g, (leftGen D X f).val g = -φ (Q X (ρ g m))) : IsCharge ρ Q := by
  intro m
  let b := Module.finBasis 𝕜 M
  choose f hf hf' using fun i ↦ h m (b.coord i)
  refine ⟨∑ i, b i ⊗ₜ[𝕜] f i, fun g ↦ ?_, fun X g ↦ ?_⟩
  · simp only [map_sum, siteValue_tmul, hf]
    exact b.sum_repr _
  · simp only [map_sum, LinearMap.lTensor_tmul, siteValue_tmul, hf', neg_smul,
      Finset.sum_neg_distrib]
    exact congrArg Neg.neg (b.sum_repr _)

/-- The trivial representation has no charge. -/
theorem isCharge_one : IsCharge (D := D) (1 : G →* Module.End 𝕜 M) 0 :=
  fun m ↦ ⟨m ⊗ₜ[𝕜] 1, fun g ↦ by simp, fun X g ↦ by simp [leftGen_one]⟩

/-- **A static charge has the charge `Q(X) = X`**: here the matrices act through a homomorphism `s`,
for instance on `𝕜^n` by multiplication. -/
theorem isCharge_algHom (s : Matrix n n 𝕜 →ₐ[𝕜] Module.End 𝕜 M) :
    IsCharge ((s : Matrix n n 𝕜 →* Module.End 𝕜 M).comp D)
      (s.toLinearMap ∘ₗ (lieAlgebra D).toSubmodule.subtype) := by
  have h : ∀ (A : Matrix n n 𝕜) (m : M), s A m = ∑ a, ∑ b, A a b • s (Matrix.single a b 1) m :=
    fun A m ↦ by
      conv_lhs => rw [Matrix.matrix_eq_sum_single A]
      simp only [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← LinearMap.smul_apply, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  refine fun m ↦ ⟨∑ a, ∑ b, s (Matrix.single a b 1) m ⊗ₜ[𝕜] coeff D a b, fun g ↦ ?_, fun X g ↦ ?_⟩
  · simp only [map_sum, siteValue_tmul, coeff_apply]
    exact (h (D g) m).symm
  · have h1 : s X.val (s (D g) m) = s (X.val * D g) m := by rw [map_mul, mul_apply_eq_comp]
    simp only [map_sum, LinearMap.lTensor_tmul, siteValue_tmul, leftGen_coeff_apply, neg_smul,
      Finset.sum_neg_distrib]
    exact congrArg Neg.neg ((h (X.val * D g) m).symm.trans h1.symm)

/-- **The charge of a tensor product of representations** is `Q ⊗ 1 + 1 ⊗ Q'`. -/
theorem IsCharge.tensor {ρ : G →* Module.End 𝕜 M} {Q : lieAlgebra D →ₗ[𝕜] Module.End 𝕜 M}
    (hρ : IsCharge ρ Q) {ρ' : G →* Module.End 𝕜 M'} {Q' : lieAlgebra D →ₗ[𝕜] Module.End 𝕜 M'}
    (hρ' : IsCharge ρ' Q') {σ : G →* Module.End 𝕜 (M ⊗[𝕜] M')}
    (hσ : ∀ g, σ g = TensorProduct.map (ρ g) (ρ' g)) :
    IsCharge σ ((Module.End.rTensorAlgHom 𝕜 M M').toLinearMap ∘ₗ Q +
      (Module.End.lTensorAlgHom 𝕜 M' M).toLinearMap ∘ₗ Q') := by
  have key : ∀ (x : M ⊗[𝕜] Space D) (y : M' ⊗[𝕜] Space D), ∃ z : (M ⊗[𝕜] M') ⊗[𝕜] Space D,
      (∀ g, siteValue g z = siteValue g x ⊗ₜ[𝕜] siteValue g y) ∧ ∀ X g,
        siteValue g ((leftGen D X).lTensor _ z) =
          siteValue g ((leftGen D X).lTensor M x) ⊗ₜ[𝕜] siteValue g y +
            siteValue g x ⊗ₜ[𝕜] siteValue g ((leftGen D X).lTensor M' y) := by
    intro x y
    induction x with
    | add x x' h h' =>
      obtain ⟨z, hz, hz'⟩ := h
      obtain ⟨w, hw, hw'⟩ := h'
      refine ⟨z + w, fun g ↦ ?_, fun X g ↦ ?_⟩
      · rw [map_add, map_add, hz, hw, TensorProduct.add_tmul]
      · simp only [map_add, hz', hw', TensorProduct.add_tmul]
        abel
    | tmul m f =>
      induction y with
      | add y y' h h' =>
        obtain ⟨z, hz, hz'⟩ := h
        obtain ⟨w, hw, hw'⟩ := h'
        refine ⟨z + w, fun g ↦ ?_, fun X g ↦ ?_⟩
        · rw [map_add, map_add, hz, hw, TensorProduct.tmul_add]
        · simp only [map_add, hz', hw', TensorProduct.tmul_add]
          abel
      | tmul m' f' =>
        refine ⟨(m ⊗ₜ[𝕜] m') ⊗ₜ[𝕜] (f * f'), fun g ↦ ?_, fun X g ↦ ?_⟩
        · simp only [siteValue_tmul, mul_apply, TensorProduct.smul_tmul_smul]
        · simp only [LinearMap.lTensor_tmul, siteValue_tmul, leftGen_mul, add_apply,
            mul_apply, TensorProduct.smul_tmul_smul, ← add_smul]
          congr 1
          ring
  intro z
  induction z with
  | add z z' hz hz' =>
    obtain ⟨x, hx, hx'⟩ := hz
    obtain ⟨y, hy, hy'⟩ := hz'
    exact ⟨x + y, fun g ↦ by rw [map_add, map_add, hx, hy], fun X g ↦ by
      rw [map_add, map_add, hx', hy', map_add, map_add, neg_add]⟩
  | tmul m m' =>
    obtain ⟨x, hx, hx'⟩ := hρ m
    obtain ⟨y, hy, hy'⟩ := hρ' m'
    obtain ⟨z, hz, hz'⟩ := key x y
    refine ⟨z, fun g ↦ by rw [hz, hx, hy, hσ, TensorProduct.map_tmul], fun X g ↦ ?_⟩
    rw [hz', hx, hy, hx', hy', hσ, TensorProduct.map_tmul, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg, ← neg_add]
    rfl

end RepFunctions

namespace FermionFock

open RepFunctions

variable {n : Type*}

/-- The Fock space of finitely many modes has finite dimension. -/
instance finite_fock [Finite n] : Module.Finite ℂ (Fock n) := by
  classical
  cases nonempty_fintype n
  let _ : LinearOrder n := LinearOrder.lift' (Fintype.equivFin n) (Fintype.equivFin n).injective
  exact Module.Finite.of_basis (basis n)

variable [Fintype n] [DecidableEq n] {G : Type*} [Group G] (D : G →* Matrix n n ℂ)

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
    refine Eq.trans ?_ (congrArg (fun x ↦ -φ (oneBody X.val x)) (h1 g)).symm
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
    · have h2 : ∀ b y, oneBody X.val (cdag b y) =
          cdag b (oneBody X.val y) + ∑ c, X.val c b • cdag c y := fun b y ↦ by
        have := LinearMap.congr_fun (oneBody_mul_cdag X.val b) y
        simpa [LinearMap.sum_apply] using this
      have h3 : ∀ b, (∑ a, w a • coeff D b a : Space D).val g = (D g *ᵥ w) b := fun b ↦ by
        rw [sum_smul_apply]
        simp [mulVec, dotProduct, mul_comm]
      have h4 : ∀ b, (leftGen D X (∑ a, w a • coeff D b a)).val g = -(X.val *ᵥ (D g *ᵥ w)) b :=
        fun b ↦ by
          rw [map_sum, RepFunctions.sum_apply, mulVec_mulVec]
          simp [mulVec, dotProduct, mul_comm, RepFunctions.smul_apply, leftGen_coeff_apply]
      have h5 : ∀ b, (leftGen D X ((∑ a, w a • coeff D b a) * f b)).val g =
          -((D g *ᵥ w) b * φ (cdag b (oneBody X.val (chargeHom D g x)))) -
            (X.val *ᵥ (D g *ᵥ w)) b * φ (cdag b (chargeHom D g x)) := fun b ↦ by
        rw [leftGen_mul, RepFunctions.add_apply, RepFunctions.mul_apply, RepFunctions.mul_apply,
          h3, h4, hf, hf']
        change (D g *ᵥ w) b * -φ (cdag b (oneBody X.val (chargeHom D g x))) +
          φ (cdag b (chargeHom D g x)) * -(X.val *ᵥ (D g *ᵥ w)) b = _
        ring
      rw [h1, map_sum, RepFunctions.sum_apply]
      simp only [h5, map_sum, map_smul, smul_eq_mul]
      change _ = -∑ b, (D g *ᵥ w) b * φ (oneBody X.val (cdag b (chargeHom D g x)))
      simp only [h2, map_add, map_sum, map_smul, smul_eq_mul, mul_add, Finset.sum_add_distrib,
        neg_add, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun b c ↦ (D g *ᵥ w) b * (X.val c b * φ (cdag c (chargeHom D g x))))]
      rw [sub_eq_add_neg]
      congr 2
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change (∑ b, X.val c b * (D g *ᵥ w) b) * _ = _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ by ring

end FermionFock

end LGT

end
