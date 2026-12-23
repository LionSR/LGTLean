/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TensorSystem
import LGTLean.Realization.FinsuppOperator
import LGTLean.Rep.Basic
import LGTLean.States.PEPS.GaugeInvariance

/-!
# Gauge-invariant projected entangled pair states as vectors

The coefficients of a projected entangled pair state form a function on the configurations of the
matter and the links (`LGT.PEPS.gpeps`). For infinite physical index sets such a function is a
formal state. It is a vector of the state space of the lattice,
`(⨂ v, P v →₀ ℂ) ⊗ (⨂ e, K e →₀ ℂ)`, exactly when finitely many of its values are nonzero. This
file makes the identification, and shows that the gauge transformations of the gauge system on
this space (`LGT.GaugeSystem.tensor`) act on the coefficients by the matrices of
`LGT.PEPS.rowGaugeOp`. The statements about coefficients are therefore statements about the
physical subspace of the gauge system.

The state has finitely many nonzero coefficients when the vertex tensors take finitely supported
values and every link tensor has finitely many nonzero entries over all link states together. For
the link tensor `B^{j m n} = β^j |n)(m|` of a compact group (arXiv:1511.08426, `eqBten2`, lines
434–437) the second condition says that finitely many `β^j` are nonzero; the vertex tensors, the
virtual spaces and the link space are not truncated.

**Scope restriction (finitely many nonzero coefficients):** a state with infinitely many nonzero
coefficients is a vector of the Hilbert space of the lattice only if it is normalizable, which
arXiv:1511.08426 does not discuss. Here such a state has coefficients, which are gauge invariant
by `LGT.PEPS.rowGaugeOp_gpeps`, but no vector. See `docs/paper-gaps/zb15_finite_alphabets.tex`.

Source: Zohar and Burrello, arXiv:1511.08426, lines 341–345 (`Lsym`) and 382–432.

## Main definitions

* `LGT.opMatrix` — the matrix of an operator on finitely supported wave functions.
* `LGT.PEPS.toState` — the vector with given coefficients.

## Main results

* `LGT.PEPS.finite_support_gpeps` — conditions on the tensors under which the state has finitely
  many nonzero coefficients.
* `LGT.PEPS.repr_gauge_toState` — gauge transformations act on the coefficients by
  `LGT.PEPS.rowGaugeOp`.
* `LGT.PEPS.toState_mem_physical_iff` — a vector is physical exactly when its coefficients are
  invariant under every `LGT.PEPS.rowGaugeOp`.
-/

open scoped TensorProduct
open Function ManyBody TNLean.Network.DependentBondNetwork

namespace LGT

/-! ### Matrices of operators on finitely supported wave functions -/

section OpMatrix

variable {X : Type*}

/-- The matrix of an operator on finitely supported wave functions: the entry at `(x, y)` is the
coefficient of `|x⟩` in the image of `|y⟩`. -/
noncomputable def opMatrix (T : Module.End ℂ (X →₀ ℂ)) : Matrix X X ℂ :=
  fun x y ↦ T (Finsupp.single y 1) x

/-- The matrix of an operator on finitely supported wave functions is column finite. -/
theorem rowFinite_transpose_opMatrix (T : Module.End ℂ (X →₀ ℂ)) :
    RowFinite (opMatrix T).transpose :=
  fun y ↦ (T (Finsupp.single y 1)).support.finite_toSet.subset fun _ hx ↦
    Finsupp.mem_support_iff.mpr hx

theorem apply_eq_finsum_opMatrix (T : Module.End ℂ (X →₀ ℂ)) (ψ : X →₀ ℂ) (x : X) :
    T ψ x = ∑ᶠ y, opMatrix T x y * ψ y := by
  have h : T ψ = ψ.sum fun y c ↦ c • T (Finsupp.single y 1) := by
    conv_lhs => rw [← ψ.sum_single]
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun y _ ↦ by rw [← map_smul, Finsupp.smul_single_one]
  rw [h, Finsupp.sum_apply, Finsupp.sum, finsum_eq_sum_of_support_subset]
  · exact Finset.sum_congr rfl fun y _ ↦ by
      rw [Finsupp.smul_apply, smul_eq_mul, mul_comm]
      rfl
  · intro y hy
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hy)

/-- The matrix of a product of operators is the product of the matrices. -/
theorem opMatrix_mul (S T : Module.End ℂ (X →₀ ℂ)) :
    opMatrix (S * T) = finMul (opMatrix S) (opMatrix T) := by
  ext x y
  exact apply_eq_finsum_opMatrix S (T (Finsupp.single y 1)) x

theorem opMatrix_diagEnd [DecidableEq X] (f : X → ℂ) :
    opMatrix (diagEnd f) = Matrix.diagonal f := by
  ext x y
  rw [opMatrix, diagEnd_single, mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases h : x = y
  · simp [h]
  · simp [h, Ne.symm h]

end OpMatrix

namespace PEPS

/-! ### States with finitely many nonzero coefficients -/

section Support

variable {V E : Type*} [Fintype V] [Fintype E] (Λ : Lattice V E) (D : E → Type*)
  {P : V → Type*} {K : E → Type*}

/-- **Finitely many nonzero coefficients.** If the vertex tensors take finitely supported values
and every link tensor has finitely many nonzero entries over all link states together, the state
has finitely many nonzero coefficients. -/
theorem finite_support_gpeps {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (hA : ∀ v η, (support (A v η)).Finite)
    (hB : ∀ e, {q : K e × D e × D e | B e q.1 q.2.1 q.2.2 ≠ 0}.Finite) :
    (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦ gpeps Λ D A B q.1 q.2).Finite := by
  -- the link and virtual configurations with nonzero link weight
  have h1 : {r : ((e : E) → K e) × EndpointConfig D |
      bondProd D (fun e ↦ B e (r.1 e)) r.2 ≠ 0}.Finite :=
    (finite_support_prod (f := fun e (q : K e × D e × D e) ↦ B e q.1 q.2.1 q.2.2) hB).preimage
      (f := fun r e ↦ (r.1 e, endpointPairEquiv D r.2 e)) (Function.Injective.injOn
        fun r r' h ↦ Prod.ext (funext fun e ↦ (Prod.ext_iff.mp (congrFun h e)).1)
          ((endpointPairEquiv D).injective (funext fun e ↦ (Prod.ext_iff.mp (congrFun h e)).2)))
  refine ((finite_pairs h1 fun r _ ↦ Set.Finite.pi fun v ↦
    hA v (endpointSiteEquiv Λ.src Λ.dst D r.2 v)).image fun p ↦ (p.2, p.1.1)).subset
      fun q hq ↦ ?_
  obtain ⟨β, hβ⟩ : ∃ β, bondProd D (fun e ↦ B e (q.2 e)) β *
      ∏ v, A v (endpointSiteEquiv Λ.src Λ.dst D β v) (q.1 v) ≠ 0 := by
    by_contra! h
    exact hq ((finsum_congr h).trans finsum_zero)
  exact ⟨((q.2, β), q.1), ⟨left_ne_zero_of_mul hβ, fun v _ hv ↦
    right_ne_zero_of_mul hβ (Finset.prod_eq_zero (Finset.mem_univ v) hv)⟩, rfl⟩

/-- The vector of the state space of the lattice whose coefficients in the basis of product states
are the values of `Ψ`, for `Ψ` with finitely many nonzero values. -/
noncomputable def toState (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ)
    (h : (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2).Finite) :
    (⨂[ℂ] v, (P v →₀ ℂ)) ⊗[ℂ] (⨂[ℂ] e, (K e →₀ ℂ)) :=
  (tensorBasisBasis ℂ P K).repr.symm (Finsupp.ofSupportFinite (fun q ↦ Ψ q.1 q.2) h)

variable {Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ}
  (h : (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2).Finite)

@[simp]
theorem repr_toState (σ : (v : V) → P v) (τ : (e : E) → K e) :
    (tensorBasisBasis ℂ P K).repr (toState Ψ h) (σ, τ) = Ψ σ τ := by
  rw [toState, LinearEquiv.apply_symm_apply]
  rfl

theorem toState_eq_zero_iff : toState Ψ h = 0 ↔ Ψ = 0 := by
  refine ⟨fun h0 ↦ funext fun σ ↦ funext fun τ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← repr_toState h, h0, map_zero]
    rfl
  · refine (tensorBasisBasis ℂ P K).repr.injective (Finsupp.ext fun q ↦ ?_)
    rw [repr_toState h, h0, map_zero]
    rfl

end Support

/-! ### The gauge transformations of the lattice -/

section Gauge

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)
  {P : V → Type*} {K : E → Type*} {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {ρ : G →* Matrix n n ℂ} (link : ∀ e, GaugeLink ρ (Module.End ℂ (K e →₀ ℂ)))
  (matter : ∀ v, Matter ρ (Module.End ℂ (P v →₀ ℂ)))

/-- The coefficients of the image of a product basis state under a gauge transformation. -/
theorem repr_gauge_tensorBasis (k : V → G) (σ σ' : (v : V) → P v) (τ τ' : (e : E) → K e) :
    (tensorBasisBasis ℂ P K).repr
        (((GaugeSystem.tensor Λ link matter).gauge k : Module.End ℂ _) (tensorBasis ℂ σ' τ'))
        (σ, τ) =
      (∏ v, opMatrix ((matter v).charge (k v) : Module.End ℂ (P v →₀ ℂ)) (σ v) (σ' v)) *
        ∏ e, finMul (opMatrix ((link e).left (k (Λ.src e)) : Module.End ℂ (K e →₀ ℂ)))
          (opMatrix ((link e).right (k (Λ.dst e)) : Module.End ℂ (K e →₀ ℂ))) (τ e) (τ' e) := by
  rw [tensorBasis, basisVec, basisVec, GaugeSystem.tensor_gauge_tprod, tensorBasisBasis,
    Module.Basis.tensorProduct_repr_tmul_apply, basisVecBasis, basisVecBasis,
    Basis.piTensorProduct_repr_tprod_apply, Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul,
    mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← opMatrix_mul]
  rfl

/-- **Gauge transformations act on the coefficients** by the matrices of the charges and of the
left and right translations. Source: arXiv:1511.08426, `GaussOp`, lines 393–400. -/
theorem repr_gauge_toState {Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ}
    (h : (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2).Finite) (k : V → G)
    (σ : (v : V) → P v) (τ : (e : E) → K e) :
    (tensorBasisBasis ℂ P K).repr
        (((GaugeSystem.tensor Λ link matter).gauge k : Module.End ℂ _) (toState Ψ h)) (σ, τ) =
      rowGaugeOp Λ (fun v g ↦ opMatrix ((matter v).charge g : Module.End ℂ (P v →₀ ℂ)))
        (fun e g ↦ opMatrix ((link e).left g : Module.End ℂ (K e →₀ ℂ)))
        (fun e g ↦ opMatrix ((link e).right g : Module.End ℂ (K e →₀ ℂ))) k Ψ σ τ := by
  rw [toState, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, map_finsuppSum,
    map_finsuppSum, Finsupp.sum_apply, Finsupp.sum, Finsupp.ofSupportFinite_support,
    rowGaugeOp, applyProduct, ← finsum_curry (fun q : ((v : V) → P v) × ((e : E) → K e) ↦
      (∏ v, opMatrix ((matter v).charge (k v) : Module.End ℂ (P v →₀ ℂ)) (σ v) (q.1 v)) *
        (∏ e, finMul (opMatrix ((link e).left (k (Λ.src e)) : Module.End ℂ (K e →₀ ℂ)))
          (opMatrix ((link e).right (k (Λ.dst e)) : Module.End ℂ (K e →₀ ℂ))) (τ e) (q.2 e)) *
        Ψ q.1 q.2) (h.subset fun q hq ↦ right_ne_zero_of_mul hq),
    finsum_eq_sum_of_support_subset _ (s := h.toFinset)
      fun q hq ↦ h.mem_toFinset.mpr (right_ne_zero_of_mul hq)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [tensorBasisBasis_apply, map_smul, map_smul, Finsupp.smul_apply,
    repr_gauge_tensorBasis Λ link matter, smul_eq_mul, mul_comm]
  rfl

/-- **The physical states with given coefficients**: the vector with the coefficients `Ψ` is
gauge invariant exactly when `Ψ` is invariant under every gauge transformation of the
coefficients. Source: arXiv:1511.08426, `Lsym`, lines 341–345. -/
theorem toState_mem_physical_iff {Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ}
    (h : (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2).Finite) :
    toState Ψ h ∈ (GaugeSystem.tensor Λ link matter).physical ↔
      ∀ k : V → G, rowGaugeOp Λ
        (fun v g ↦ opMatrix ((matter v).charge g : Module.End ℂ (P v →₀ ℂ)))
        (fun e g ↦ opMatrix ((link e).left g : Module.End ℂ (K e →₀ ℂ)))
        (fun e g ↦ opMatrix ((link e).right g : Module.End ℂ (K e →₀ ℂ))) k Ψ = Ψ := by
  rw [GaugeSystem.mem_physical_iff]
  refine forall_congr' fun k ↦ ⟨fun hk ↦ funext fun σ ↦ funext fun τ ↦ ?_, fun hk ↦ ?_⟩
  · rw [← repr_gauge_toState Λ link matter h, hk, repr_toState]
  · refine (tensorBasisBasis ℂ P K).repr.injective (Finsupp.ext fun q ↦ ?_)
    rw [repr_gauge_toState Λ link matter h, hk, repr_toState]

end Gauge

end PEPS

end LGT
