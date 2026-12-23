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

Everything is stated for arbitrary matter and link spaces `MM v` and `ML e` with a basis indexed by
`P v` and `K e` (`LGT.PEPS.basisState`), such as the link space of `SU(2)` in the representation
basis with its orthonormal basis `|j m n⟩`; finitely supported wave functions with the states
`|x⟩` as basis are the case `LGT.PEPS.toState`.

The state has finitely many nonzero coefficients when the vertex tensors take finitely supported
values and every link tensor has finitely many nonzero entries over all link states together. For
the link tensor `B^{j m n} = β^j |n)(m|` of a compact group (arXiv:1511.08426, `eqBten2`, lines
434–437) the second condition says that finitely many `β^j` are nonzero; the vertex tensors, the
virtual spaces and the link space are not truncated.

**Scope restriction (finitely many nonzero coefficients):** a state with infinitely many nonzero
coefficients is a vector of the Hilbert space of the lattice only if it is normalizable, which
arXiv:1511.08426 does not discuss. In this module such a state has coefficients, which are gauge
invariant by `LGT.PEPS.rowGaugeOp_gpeps`, but no vector; the vectors of the normalizable ones are in
`LGTLean/States/PEPS/SquareSummable.lean`. See `docs/paper-gaps/zb15_finite_alphabets.tex`.

Source: Zohar and Burrello, arXiv:1511.08426, lines 341–345 (`Lsym`) and 382–432.

## Main definitions

* `LGT.basisMatrix`, `LGT.opMatrix` — the matrix of an operator in a basis of any size, and of an
  operator on finitely supported wave functions.
* `LGT.PEPS.basisState`, `LGT.PEPS.toState` — the vector with given coefficients.

## Main results

* `LGT.PEPS.finite_support_gpeps` — conditions on the tensors under which the state has finitely
  many nonzero coefficients.
* `LGT.PEPS.repr_gauge_basisState`, `LGT.PEPS.repr_gauge_toState` — gauge transformations act on
  the coefficients by `LGT.PEPS.rowGaugeOp`.
* `LGT.PEPS.basisState_mem_physical_iff`, `LGT.PEPS.toState_mem_physical_iff` — a vector is
  physical exactly when its coefficients are invariant under every `LGT.PEPS.rowGaugeOp`.
-/

open scoped TensorProduct
open Function ManyBody TNLean.Network.DependentBondNetwork

namespace LGT

/-! ### Matrices of operators in a basis -/

section BasisMatrix

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis X ℂ M)

/-- The matrix of an operator in a basis of any size: the entry at `(x, y)` is the coefficient of
the basis vector `x` in the image of the basis vector `y`. -/
noncomputable def basisMatrix (T : Module.End ℂ M) : Matrix X X ℂ :=
  fun x y ↦ b.repr (T (b y)) x

/-- The matrix of an operator in a basis is column finite. -/
theorem rowFinite_transpose_basisMatrix (T : Module.End ℂ M) :
    RowFinite (basisMatrix b T).transpose :=
  fun y ↦ (b.repr (T (b y))).support.finite_toSet.subset fun _ hx ↦
    Finsupp.mem_support_iff.mpr hx

theorem repr_apply_eq_finsum_basisMatrix (T : Module.End ℂ M) (ψ : M) (x : X) :
    b.repr (T ψ) x = ∑ᶠ y, basisMatrix b T x y * b.repr ψ y := by
  have h : T ψ = (b.repr ψ).sum fun y c ↦ c • T (b y) := by
    conv_lhs => rw [← b.linearCombination_repr ψ, Finsupp.linearCombination_apply]
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun y _ ↦ map_smul _ _ _
  rw [h, map_finsuppSum, Finsupp.sum_apply, Finsupp.sum, finsum_eq_sum_of_support_subset]
  · exact Finset.sum_congr rfl fun y _ ↦ by
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      rfl
  · intro y hy
    exact Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hy)

/-- The matrix of a product of operators is the product of the matrices. -/
theorem basisMatrix_mul (S T : Module.End ℂ M) :
    basisMatrix b (S * T) = finMul (basisMatrix b S) (basisMatrix b T) := by
  ext x y
  exact repr_apply_eq_finsum_basisMatrix b S (T (b y)) x

end BasisMatrix

section OpMatrix

variable {X : Type*}

/-- The matrix of an operator on finitely supported wave functions, in the basis of the states
`|x⟩`: the entry at `(x, y)` is the coefficient of `|x⟩` in the image of `|y⟩`. -/
noncomputable def opMatrix (T : Module.End ℂ (X →₀ ℂ)) : Matrix X X ℂ :=
  basisMatrix Finsupp.basisSingleOne T

theorem opMatrix_apply (T : Module.End ℂ (X →₀ ℂ)) (x y : X) :
    opMatrix T x y = T (Finsupp.single y 1) x := by
  simp [opMatrix, basisMatrix]

theorem opMatrix_diagEnd [DecidableEq X] (f : X → ℂ) :
    opMatrix (diagEnd f) = Matrix.diagonal f := by
  ext x y
  rw [opMatrix_apply, diagEnd_single, mul_one, Finsupp.single_apply, Matrix.diagonal_apply]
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

variable {MM : V → Type*} {ML : E → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)] (bM : (v : V) → Module.Basis (P v) ℂ (MM v))
  (bL : (e : E) → Module.Basis (K e) ℂ (ML e))

/-- The basis of product states of `(⨂ v, MM v) ⊗ (⨂ e, ML e)`, for a basis of every matter space
and of every link space, of any size. -/
noncomputable def productBasis : Module.Basis (((v : V) → P v) × ((e : E) → K e)) ℂ
    ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :=
  (Basis.piTensorProduct bM).tensorProduct (Basis.piTensorProduct bL)

theorem productBasis_apply (q : ((v : V) → P v) × ((e : E) → K e)) :
    productBasis bM bL q =
      PiTensorProduct.tprod ℂ (fun v ↦ bM v (q.1 v)) ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ fun e ↦ bL e (q.2 e) := by
  rw [productBasis, Module.Basis.tensorProduct_apply', Basis.piTensorProduct_apply,
    Basis.piTensorProduct_apply]

/-- The vector of the state space `(⨂ v, MM v) ⊗ (⨂ e, ML e)` whose coefficients in the basis of
product states are the values of `Ψ`, for `Ψ` with finitely many nonzero values. -/
noncomputable def basisState (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ)
    (h : (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2).Finite) :
    (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e) :=
  (productBasis bM bL).repr.symm (Finsupp.ofSupportFinite (fun q ↦ Ψ q.1 q.2) h)

/-- The vector of the state space `(⨂ v, P v →₀ ℂ) ⊗ (⨂ e, K e →₀ ℂ)` with the coefficients `Ψ` in
the basis of the states `|σ, τ⟩`. -/
noncomputable def toState (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ)
    (h : (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2).Finite) :
    (⨂[ℂ] v, (P v →₀ ℂ)) ⊗[ℂ] (⨂[ℂ] e, (K e →₀ ℂ)) :=
  basisState (fun _ ↦ Finsupp.basisSingleOne) (fun _ ↦ Finsupp.basisSingleOne) Ψ h

variable {Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ}
  (h : (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2).Finite)

@[simp]
theorem repr_basisState (σ : (v : V) → P v) (τ : (e : E) → K e) :
    (productBasis bM bL).repr (basisState bM bL Ψ h) (σ, τ) = Ψ σ τ := by
  rw [basisState, LinearEquiv.apply_symm_apply]
  rfl

theorem basisState_eq_zero_iff : basisState bM bL Ψ h = 0 ↔ Ψ = 0 := by
  refine ⟨fun h0 ↦ funext fun σ ↦ funext fun τ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [← repr_basisState bM bL h, h0, map_zero]
    rfl
  · refine (productBasis bM bL).repr.injective (Finsupp.ext fun q ↦ ?_)
    rw [repr_basisState bM bL h, h0, map_zero]
    rfl

@[simp]
theorem repr_toState (σ : (v : V) → P v) (τ : (e : E) → K e) :
    (tensorBasisBasis ℂ P K).repr (toState Ψ h) (σ, τ) = Ψ σ τ :=
  repr_basisState _ _ h σ τ

theorem toState_eq_zero_iff : toState Ψ h = 0 ↔ Ψ = 0 :=
  basisState_eq_zero_iff _ _ h

end Support

/-! ### The gauge transformations of the lattice -/

section Gauge

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)
  {P : V → Type*} {K : E → Type*} {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {ρ : G →* Matrix n n ℂ}

section Bases

variable {MM : V → Type*} {ML : E → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)] (bM : (v : V) → Module.Basis (P v) ℂ (MM v))
  (bL : (e : E) → Module.Basis (K e) ℂ (ML e)) (link : ∀ e, GaugeLink ρ (Module.End ℂ (ML e)))
  (matter : ∀ v, Matter ρ (Module.End ℂ (MM v)))

/-- The coefficients of the image of a product basis state under a gauge transformation. -/
theorem repr_gauge_productBasis (k : V → G) (σ : (v : V) → P v) (τ : (e : E) → K e)
    (q : ((v : V) → P v) × ((e : E) → K e)) :
    (productBasis bM bL).repr
        (((GaugeSystem.tensor Λ link matter).gauge k : Module.End ℂ _) (productBasis bM bL q))
        (σ, τ) =
      (∏ v, basisMatrix (bM v) ((matter v).charge (k v) : Module.End ℂ (MM v)) (σ v) (q.1 v)) *
        ∏ e, finMul (basisMatrix (bL e) ((link e).left (k (Λ.src e)) : Module.End ℂ (ML e)))
          (basisMatrix (bL e) ((link e).right (k (Λ.dst e)) : Module.End ℂ (ML e)))
          (τ e) (q.2 e) := by
  rw [productBasis_apply, GaugeSystem.tensor_gauge_tprod, productBasis,
    Module.Basis.tensorProduct_repr_tmul_apply, Basis.piTensorProduct_repr_tprod_apply,
    Basis.piTensorProduct_repr_tprod_apply, smul_eq_mul, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [← basisMatrix_mul]
  rfl

/-- **Gauge transformations act on the coefficients** by the matrices of the charges and of the
left and right translations in the given bases. Source: arXiv:1511.08426, `GaussOp`, lines
393–400. -/
theorem repr_gauge_basisState {Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ}
    (h : (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2).Finite) (k : V → G)
    (σ : (v : V) → P v) (τ : (e : E) → K e) :
    (productBasis bM bL).repr
        (((GaugeSystem.tensor Λ link matter).gauge k : Module.End ℂ _) (basisState bM bL Ψ h))
        (σ, τ) =
      rowGaugeOp Λ (fun v g ↦ basisMatrix (bM v) ((matter v).charge g : Module.End ℂ (MM v)))
        (fun e g ↦ basisMatrix (bL e) ((link e).left g : Module.End ℂ (ML e)))
        (fun e g ↦ basisMatrix (bL e) ((link e).right g : Module.End ℂ (ML e))) k Ψ σ τ := by
  rw [basisState, Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply, map_finsuppSum,
    map_finsuppSum, Finsupp.sum_apply, Finsupp.sum, Finsupp.ofSupportFinite_support,
    rowGaugeOp, applyProduct, ← finsum_curry (fun q : ((v : V) → P v) × ((e : E) → K e) ↦
      (∏ v, basisMatrix (bM v) ((matter v).charge (k v) : Module.End ℂ (MM v)) (σ v) (q.1 v)) *
        (∏ e, finMul (basisMatrix (bL e) ((link e).left (k (Λ.src e)) : Module.End ℂ (ML e)))
          (basisMatrix (bL e) ((link e).right (k (Λ.dst e)) : Module.End ℂ (ML e))) (τ e) (q.2 e)) *
        Ψ q.1 q.2) (h.subset fun q hq ↦ right_ne_zero_of_mul hq),
    finsum_eq_sum_of_support_subset _ (s := h.toFinset)
      fun q hq ↦ h.mem_toFinset.mpr (right_ne_zero_of_mul hq)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, repr_gauge_productBasis Λ bM bL link matter,
    smul_eq_mul, mul_comm]
  rfl

/-- **The physical states with given coefficients in a basis**: the vector with the coefficients
`Ψ` is gauge invariant exactly when `Ψ` is invariant under every gauge transformation of the
coefficients. Source: arXiv:1511.08426, `Lsym`, lines 341–345. -/
theorem basisState_mem_physical_iff {Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ}
    (h : (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2).Finite) :
    basisState bM bL Ψ h ∈ (GaugeSystem.tensor Λ link matter).physical ↔
      ∀ k : V → G, rowGaugeOp Λ
        (fun v g ↦ basisMatrix (bM v) ((matter v).charge g : Module.End ℂ (MM v)))
        (fun e g ↦ basisMatrix (bL e) ((link e).left g : Module.End ℂ (ML e)))
        (fun e g ↦ basisMatrix (bL e) ((link e).right g : Module.End ℂ (ML e))) k Ψ = Ψ := by
  rw [GaugeSystem.mem_physical_iff]
  refine forall_congr' fun k ↦ ⟨fun hk ↦ funext fun σ ↦ funext fun τ ↦ ?_, fun hk ↦ ?_⟩
  · rw [← repr_gauge_basisState Λ bM bL link matter h, hk, repr_basisState]
  · refine (productBasis bM bL).repr.injective (Finsupp.ext fun q ↦ ?_)
    rw [repr_gauge_basisState Λ bM bL link matter h, hk, repr_basisState]

end Bases

variable (link : ∀ e, GaugeLink ρ (Module.End ℂ (K e →₀ ℂ)))
  (matter : ∀ v, Matter ρ (Module.End ℂ (P v →₀ ℂ)))

/-- **Gauge transformations act on the coefficients** of a vector of finitely supported wave
functions by the matrices of the charges and of the left and right translations. Source:
arXiv:1511.08426, `GaussOp`, lines 393–400. -/
theorem repr_gauge_toState {Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ}
    (h : (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2).Finite) (k : V → G)
    (σ : (v : V) → P v) (τ : (e : E) → K e) :
    (tensorBasisBasis ℂ P K).repr
        (((GaugeSystem.tensor Λ link matter).gauge k : Module.End ℂ _) (toState Ψ h)) (σ, τ) =
      rowGaugeOp Λ (fun v g ↦ opMatrix ((matter v).charge g : Module.End ℂ (P v →₀ ℂ)))
        (fun e g ↦ opMatrix ((link e).left g : Module.End ℂ (K e →₀ ℂ)))
        (fun e g ↦ opMatrix ((link e).right g : Module.End ℂ (K e →₀ ℂ))) k Ψ σ τ :=
  repr_gauge_basisState Λ _ _ link matter h k σ τ

/-- **The physical states with given coefficients**: the vector with the coefficients `Ψ` is
gauge invariant exactly when `Ψ` is invariant under every gauge transformation of the
coefficients. Source: arXiv:1511.08426, `Lsym`, lines 341–345. -/
theorem toState_mem_physical_iff {Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ}
    (h : (support fun q : ((v : V) → P v) × ((e : E) → K e) ↦ Ψ q.1 q.2).Finite) :
    toState Ψ h ∈ (GaugeSystem.tensor Λ link matter).physical ↔
      ∀ k : V → G, rowGaugeOp Λ
        (fun v g ↦ opMatrix ((matter v).charge g : Module.End ℂ (P v →₀ ℂ)))
        (fun e g ↦ opMatrix ((link e).left g : Module.End ℂ (K e →₀ ℂ)))
        (fun e g ↦ opMatrix ((link e).right g : Module.End ℂ (K e →₀ ℂ))) k Ψ = Ψ :=
  basisState_mem_physical_iff Λ _ _ link matter h

end Gauge

end PEPS

end LGT
