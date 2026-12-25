/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Gauge.FluxTruncation
import LGTLean.Gauge.SiteIntertwiner
import LGTLean.Gauge.StaticCharge
import LGTLean.Net.TrialTransfer
import LGTLean.Rep.Basic
import Mathlib.RepresentationTheory.Basic

/-!
# Screening of static charges by dynamical fermions

Let `R` be a representation of the gauge group on `W` and let fermions live on the space `M` of a
vertex. A static charge `R` at the vertex is *screened by the fermions of the vertex* if there are
finitely many maps `S_i : M → M ⊗ W` which

* commute with the gauge action, `(Θ_g ⊗ R(g)) S_i = S_i Θ_g`,
* are even or odd for the fermion parity,
* satisfy `Σ_i S_i† S_i = 1`

(`LGT.Matter.Screening`). They turn every state of the vertex without the charge into states with
the charge, with the same behaviour under gauge transformations. This is a condition on the
representation `R`: every irreducible part of `M` must occur in `M ⊗ W`. It holds for a charge in
the representation of the fermions if the determinant of the representation is one
(`LGTLean/Realization/FermionScreening.lean`). It fails if a central element of the group acts on
`M` by a scalar and on `W` by a scalar `≠ 1` (`LGT.Matter.Screening.isEmpty_of_charge_eq_smul`).

If all static charges of a lattice gauge theory are screened in this way, their energy is bounded by
a constant that does not depend on the distances between them
(`LGT.GaugeSystem.minMaxValueOn_withStatic_le`): with `E₀` the lowest energy of the gauge-invariant
states without static charges and `E` the lowest energy with static charges at the vertices of a set
`X`,

  `E ≤ E₀ + Σ_{v ∈ X} (h_v - l_v) + 2 N Σ_h |t_h|`,

where the on-site energy at `v` lies in `[l_v, h_v]` and the last sum runs over the hopping terms
with an end in `X`. The electric energies and the plaquettes do not enter, since the trial states
`⨂_v S_{i_v} Ψ` do not change the links. No condition of strong coupling is used, and no ground
state: `E` and `E₀` are infima, and the trial states are built from any gauge-invariant `Ψ`.

The result holds for every lattice and every realization of the links with an invertible link
variable, such as the functions on a compact group or on a finite group, the unbounded fluxes of
`U(1)`, or the representation basis of `SU(2)`.

## Main definitions

* `LGT.Matter.Screening` — a static charge screened by the matter of its vertex.
* `LGT.Matter.Screening.neutral` — the trivial case of a vertex without a charge.
* `LGT.Matter.Screening.comp` — several charges at one vertex.
* `LGT.GaugeSystem.KogutSusskind.withStatic` — the Hamiltonian in the presence of static charges.

## Main results

* `LGT.Matter.Screening.isEmpty_of_charge_eq_smul` — charges that are not screened.
* `LGT.GaugeSystem.minMaxValueOn_withStatic_le` — the energy of screened charges is bounded.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

namespace LGT

/-! ### Screened charges -/

namespace Matter

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {M W : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]

/-- **A static charge screened by the matter of its vertex**: finitely many maps `S_i : M → M ⊗ W`
that commute with the gauge action, have a definite parity for the string `τ`, and satisfy
`Σ_i S_i† S_i = 1` for the inner products in which `b` and `bW` are orthonormal. -/
structure Screening (m : Matter D (Module.End ℂ M)) {κ κW : Type*} (b : Module.Basis κ ℂ M)
    (τ : Module.End ℂ M) (bW : Module.Basis κW ℂ W) (R : G →* Module.End ℂ W) where
  /-- The index of the maps. -/
  Index : Type
  /-- There are finitely many maps. -/
  [fintype : Fintype Index]
  /-- The maps. -/
  map : Index → M →ₗ[ℂ] M ⊗[ℂ] W
  /-- The parities of the maps. -/
  sign : Index → ℤˣ
  /-- The maps commute with the gauge action. -/
  equivariant : ∀ i g, ((m.withStatic R).charge g : Module.End ℂ (M ⊗[ℂ] W)) ∘ₗ map i =
    map i ∘ₗ (m.charge g : Module.End ℂ M)
  /-- The maps are even or odd. -/
  string : ∀ i, τ.rTensor W ∘ₗ map i = signScalar ℂ (sign i) • (map i ∘ₗ τ)
  /-- The maps form a column isometry. -/
  sum_inner : ∀ x y, ∑ i, basisInner (b.tensorProduct bW) (map i x) (map i y) = basisInner b x y

attribute [instance] Screening.fintype

namespace Screening

variable {m : Matter D (Module.End ℂ M)} {κ κW : Type*} {b : Module.Basis κ ℂ M}
  {τ : Module.End ℂ M} {bW : Module.Basis κW ℂ W} {R : G →* Module.End ℂ W}

/-- The maps commute with all operators of the matter: there is nothing to screen. -/
structure IsNeutral (S : m.Screening b τ bW R) : Prop where
  sign : ∀ i, S.sign i = 1
  comp : ∀ i (A : Module.End ℂ M), A.rTensor W ∘ₗ S.map i = S.map i ∘ₗ A

/-- **No charge**: for a unit vector `w` that `R` fixes, the map `x ↦ x ⊗ w`. -/
def neutral (m : Matter D (Module.End ℂ M)) (b : Module.Basis κ ℂ M) (τ : Module.End ℂ M) {w : W}
    (hw : basisInner bW w w = 1) (hR : ∀ g, R g w = w) : m.Screening b τ bW R where
  Index := Unit
  map _ := (TensorProduct.mk ℂ M W).flip w
  sign _ := 1
  equivariant _ g := LinearMap.ext fun x ↦ by
    change TensorProduct.map _ _ (x ⊗ₜ w) = _ ⊗ₜ w
    rw [TensorProduct.map_tmul, hR]
  string _ := LinearMap.ext fun x ↦ by simp [signScalar]
  sum_inner x y := by simp [basisInner_tensorProduct_tmul, hw]

theorem isNeutral_neutral (m : Matter D (Module.End ℂ M)) (b : Module.Basis κ ℂ M)
    (τ : Module.End ℂ M) {w : W} (hw : basisInner bW w w = 1) (hR : ∀ g, R g w = w) :
    (neutral m b τ hw hR).IsNeutral where
  sign _ := rfl
  comp _ A := LinearMap.ext fun x ↦ by simp [neutral]

/-- **A charge of another class under the centre is not screened**: if an element `z` of the group
acts on the matter of the vertex by a scalar and on the charge by a scalar `ω ≠ 1`, there are no
maps as in `LGT.Matter.Screening`. For `SU(N)` and matter of trivial `N`-ality this excludes every
charge of nontrivial `N`-ality, such as a quark. -/
theorem isEmpty_of_charge_eq_smul [Nontrivial M] {z : G} {χ ω : ℂ}
    (hχ : ∀ x, (m.charge z : Module.End ℂ M) x = χ • x) (hω : ∀ w, R z w = ω • w) (hne : ω ≠ 1) :
    IsEmpty (m.Screening b τ bW R) := by
  refine ⟨fun S ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  have hχ0 : χ ≠ 0 := fun h ↦ hx <| by
    have h1 := LinearMap.congr_fun (m.charge z).inv_mul x
    rw [mul_apply_eq_comp, hχ, h, zero_smul, map_zero, one_apply_eq_self] at h1
    exact h1.symm
  have hS : ∀ i, S.map i x = 0 := fun i ↦ by
    have h1 := LinearMap.congr_fun (S.equivariant i z) x
    have h2 : ((m.withStatic R).charge z : Module.End ℂ (M ⊗[ℂ] W)) = (χ * ω) • LinearMap.id := by
      refine TensorProduct.ext' fun u v ↦ ?_
      rw [coe_charge_withStatic, TensorProduct.map_tmul, hχ, hω, TensorProduct.smul_tmul_smul]
      rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h2, hχ, map_smul, LinearMap.smul_apply,
      LinearMap.id_apply, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h1
    refine h1.resolve_left fun h ↦ hne ?_
    have h3 : χ * (ω - 1) = 0 := by linear_combination h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hχ0)
  have h := S.sum_inner x x
  simp only [hS, map_zero, Finset.sum_const_zero] at h
  exact hx ((basisInner_self_eq_zero_iff b).1 h.symm)

/-- `Σ_i ⟨(S_i ⊗ 1) x, (S_i ⊗ 1) y⟩ = ⟨x, y⟩`. -/
theorem sum_basisInner_rTensor (S : m.Screening b τ bW R) {W' κ' : Type*} [AddCommGroup W']
    [Module ℂ W'] (b' : Module.Basis κ' ℂ W') (x y : M ⊗[ℂ] W') :
    ∑ i, basisInner ((b.tensorProduct bW).tensorProduct b') ((S.map i).rTensor W' x)
      ((S.map i).rTensor W' y) = basisInner (b.tensorProduct b') x y := by
  have h : ∑ i, ((basisInner ((b.tensorProduct bW).tensorProduct b')).comp
      ((S.map i).rTensor W')).compl₂ ((S.map i).rTensor W') = basisInner (b.tensorProduct b') := by
    refine LinearMap.ext_basis (b.tensorProduct b') (b.tensorProduct b') fun p q ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      Module.Basis.tensorProduct_apply', LinearMap.rTensor_tmul, basisInner_tensorProduct_tmul,
      ← Finset.sum_mul, S.sum_inner]
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h x) y
  simpa only [LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply] using h1

omit [Fintype n] [DecidableEq n] in
/-- The associativity of the tensor product preserves the inner products. -/
theorem _root_.ManyBody.basisInner_assoc {κ₁ κ₂ κ₃ M₁ M₂ M₃ : Type*} [AddCommGroup M₁]
    [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂] [AddCommGroup M₃] [Module ℂ M₃]
    (b₁ : Module.Basis κ₁ ℂ M₁) (b₂ : Module.Basis κ₂ ℂ M₂) (b₃ : Module.Basis κ₃ ℂ M₃)
    (x y : (M₁ ⊗[ℂ] M₂) ⊗[ℂ] M₃) :
    basisInner (b₁.tensorProduct (b₂.tensorProduct b₃)) (TensorProduct.assoc ℂ M₁ M₂ M₃ x)
      (TensorProduct.assoc ℂ M₁ M₂ M₃ y) =
        basisInner ((b₁.tensorProduct b₂).tensorProduct b₃) x y := by
  have h : ((basisInner (b₁.tensorProduct (b₂.tensorProduct b₃))).comp
      (TensorProduct.assoc ℂ M₁ M₂ M₃).toLinearMap).compl₂
        (TensorProduct.assoc ℂ M₁ M₂ M₃).toLinearMap =
          basisInner ((b₁.tensorProduct b₂).tensorProduct b₃) := by
    refine LinearMap.ext_basis ((b₁.tensorProduct b₂).tensorProduct b₃)
      ((b₁.tensorProduct b₂).tensorProduct b₃) fun p q ↦ ?_
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      Module.Basis.tensorProduct_apply', TensorProduct.assoc_tmul, basisInner_tensorProduct_tmul,
      mul_assoc]
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- **Several charges at one vertex**: if `R₁` and `R₂` are screened by the matter of a vertex, so
is the charge `R₁ ⊗ R₂`. By iteration this covers any number of quarks and antiquarks. -/
def comp {W₁ W₂ κ₁ κ₂ : Type*} [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
    {b₁ : Module.Basis κ₁ ℂ W₁} {b₂ : Module.Basis κ₂ ℂ W₂} {R₁ : G →* Module.End ℂ W₁}
    {R₂ : G →* Module.End ℂ W₂} (S₁ : m.Screening b τ b₁ R₁) (S₂ : m.Screening b τ b₂ R₂) :
    m.Screening b τ (b₁.tensorProduct b₂) (Representation.tprod R₁ R₂) where
  Index := S₁.Index × S₂.Index
  map i := (TensorProduct.assoc ℂ M W₁ W₂).toLinearMap ∘ₗ (S₁.map i.1).rTensor W₂ ∘ₗ S₂.map i.2
  sign i := S₁.sign i.1 * S₂.sign i.2
  equivariant i g := by
    have h1 : ((m.withStatic (Representation.tprod R₁ R₂)).charge g : Module.End ℂ _) ∘ₗ
        (TensorProduct.assoc ℂ M W₁ W₂).toLinearMap = (TensorProduct.assoc ℂ M W₁ W₂).toLinearMap ∘ₗ
          TensorProduct.map ((m.withStatic R₁).charge g : Module.End ℂ _) (R₂ g) :=
      TensorProduct.ext_threefold fun x y z ↦ rfl
    have h2 : TensorProduct.map ((m.withStatic R₁).charge g : Module.End ℂ _) (R₂ g) ∘ₗ
        (S₁.map i.1).rTensor W₂ = (S₁.map i.1).rTensor W₂ ∘ₗ
          ((m.withStatic R₂).charge g : Module.End ℂ _) := by
      refine TensorProduct.ext' fun x y ↦ ?_
      have h := LinearMap.congr_fun (S₁.equivariant i.1 g) x
      exact congrArg (· ⊗ₜ[ℂ] R₂ g y) h
    rw [← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _
      (TensorProduct.map _ _), h2, LinearMap.comp_assoc, S₂.equivariant]
    rfl
  string i := by
    have h1 : τ.rTensor (W₁ ⊗[ℂ] W₂) ∘ₗ (TensorProduct.assoc ℂ M W₁ W₂).toLinearMap =
        (TensorProduct.assoc ℂ M W₁ W₂).toLinearMap ∘ₗ (τ.rTensor W₁).rTensor W₂ :=
      TensorProduct.ext_threefold fun x y z ↦ rfl
    have h2 : (τ.rTensor W₁).rTensor W₂ ∘ₗ (S₁.map i.1).rTensor W₂ =
        signScalar ℂ (S₁.sign i.1) • ((S₁.map i.1).rTensor W₂ ∘ₗ τ.rTensor W₂) := by
      rw [← LinearMap.rTensor_comp, S₁.string, LinearMap.rTensor_smul, LinearMap.rTensor_comp]
    have h3 : signScalar ℂ (S₁.sign i.1 * S₂.sign i.2) =
        signScalar ℂ (S₁.sign i.1) * signScalar ℂ (S₂.sign i.2) := by
      simp [signScalar]
    rw [← LinearMap.comp_assoc, h1, LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _
      ((τ.rTensor W₁).rTensor W₂), h2, LinearMap.smul_comp, LinearMap.comp_assoc, S₂.string, h3,
      mul_smul]
    simp only [LinearMap.comp_smul]
    rfl
  sum_inner x y := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, basisInner_assoc]
    rw [Fintype.sum_prod_type_right]
    simp only [sum_basisInner_rTensor, S₂.sum_inner]

end Screening

/-! ### Fermions with a static charge -/

/-- The parity operator of the fermions is a string of the vertex with a static charge. -/
theorem IsJWString.withStatic {m : Matter D (Module.End ℂ M)} {τ : Module.End ℂ M}
    (h : m.IsJWString τ) (R : G →* Module.End ℂ W) :
    (m.withStatic R).IsJWString (τ.rTensor W) where
  mul_self := by
    rw [← LinearMap.rTensor_mul, h.mul_self]
    exact LinearMap.rTensor_id _ _
  mem_invariants := rTensor_mem_invariants_withStatic _ _ h.mem_invariants
  anticomm_ψ a := by
    change τ.rTensor W * (m.ψ a).rTensor W = -((m.ψ a).rTensor W * τ.rTensor W)
    rw [← LinearMap.rTensor_mul, ← LinearMap.rTensor_mul, h.anticomm_ψ, LinearMap.rTensor_neg]
  anticomm_ψdag a := by
    change τ.rTensor W * (m.ψdag a).rTensor W = -((m.ψdag a).rTensor W * τ.rTensor W)
    rw [← LinearMap.rTensor_mul, ← LinearMap.rTensor_mul, h.anticomm_ψdag, LinearMap.rTensor_neg]

/-- The fermions of a vertex with a static charge satisfy the canonical anticommutation
relations. -/
theorem IsCAR.withStatic {m : Matter D (Module.End ℂ M)} (h : m.IsCAR)
    (R : G →* Module.End ℂ W) : (m.withStatic R).IsCAR where
  ψ_ψ a b := by
    change (m.ψ a).rTensor W * (m.ψ b).rTensor W + (m.ψ b).rTensor W * (m.ψ a).rTensor W = 0
    rw [← LinearMap.rTensor_mul, ← LinearMap.rTensor_mul, ← LinearMap.rTensor_add, h.ψ_ψ,
      LinearMap.rTensor_zero]
  ψdag_ψdag a b := by
    change (m.ψdag a).rTensor W * (m.ψdag b).rTensor W +
      (m.ψdag b).rTensor W * (m.ψdag a).rTensor W = 0
    rw [← LinearMap.rTensor_mul, ← LinearMap.rTensor_mul, ← LinearMap.rTensor_add, h.ψdag_ψdag,
      LinearMap.rTensor_zero]
  ψ_ψdag a b := by
    change (m.ψ a).rTensor W * (m.ψdag b).rTensor W +
      (m.ψdag b).rTensor W * (m.ψ a).rTensor W = _
    rw [← LinearMap.rTensor_mul, ← LinearMap.rTensor_mul, ← LinearMap.rTensor_add, h.ψ_ψdag]
    split_ifs
    · exact LinearMap.rTensor_id _ _
    · exact LinearMap.rTensor_zero _

end Matter

/-- The adjoint of `A ⊗ 1` is `A† ⊗ 1`. -/
theorem _root_.ManyBody.IsAdjoint.rTensor {κ κ' M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {b : Module.Basis κ ℂ M} {A B : Module.End ℂ M}
    (h : IsAdjoint b A B) (b' : Module.Basis κ' ℂ N) :
    IsAdjoint (b.tensorProduct b') (A.rTensor N) (B.rTensor N) := by
  have h1 : (basisInner (b.tensorProduct b')).comp (A.rTensor N) =
      (basisInner (b.tensorProduct b')).compl₂ (B.rTensor N) := by
    refine LinearMap.ext_basis (b.tensorProduct b') (b.tensorProduct b') fun p q ↦ ?_
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, Module.Basis.tensorProduct_apply',
      LinearMap.rTensor_tmul, basisInner_tensorProduct_tmul, h (b p.1) (b q.1)]
  exact fun x y ↦ LinearMap.congr_fun (LinearMap.congr_fun h1 x) y

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {D : G →* Matrix n n ℂ} {ML : E → Type*} {MM W : V → Type*}
  [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)] [∀ v, AddCommGroup (MM v)]
  [∀ v, Module ℂ (MM v)] [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]

section Couplings

variable [DecidableEq V] [DecidableEq E] {Λ : Lattice V E}
  {link : ∀ e, GaugeLink D (Module.End ℂ (ML e))} {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  {P H : Type*}

/-- **The couplings in the presence of static charges** `R_v` at the vertices: the electric
energies, the plaquettes and the hopping terms are unchanged, and the on-site energies act on the
matter only. -/
def KogutSusskind.withStatic (K : (tensor Λ link matter).KogutSusskind P H)
    (R : ∀ v, G →* Module.End ℂ (W v)) :
    (tensor Λ link fun v ↦ (matter v).withStatic (R v)).KogutSusskind P H where
  electric := K.electric
  electric_mem := K.electric_mem
  mass v := (K.mass v).rTensor (W v)
  mass_mem v := Matter.rTensor_mem_invariants_withStatic _ _ (K.mass_mem v)
  plaquette := K.plaquette
  plaquetteCoupling := K.plaquetteCoupling
  hop := K.hop
  hopCoupling := K.hopCoupling

end Couplings

/-! ### The trial states -/

variable [LinearOrder V] [Fintype V] [DecidableEq E] [Finite E] {Λ : Lattice V E}
  {link : ∀ e, GaugeLink D (Module.End ℂ (ML e))} {matter : ∀ v, Matter D (Module.End ℂ (MM v))}
  {κM κW : V → Type*} {κL : E → Type*} {bM : ∀ v, Module.Basis (κM v) ℂ (MM v)}
  {bW : ∀ v, Module.Basis (κW v) ℂ (W v)} {bL : ∀ e, Module.Basis (κL e) ℂ (ML e)}
  {τ : ∀ v, Module.End ℂ (MM v)} {R : ∀ v, G →* Module.End ℂ (W v)}
  (S : ∀ v, (matter v).Screening (bM v) (τ v) (bW v) (R v))

section Energy

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {ML : E → Type*}
  {MM : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)] [∀ v, AddCommGroup (MM v)]
  [∀ v, Module ℂ (MM v)] {κM : V → Type*} {κL : E → Type*} [Finite V] [Finite E]
  (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End ℂ (ML e)))
  (matter : ∀ v, Matter D (Module.End ℂ (MM v))) (bM : ∀ v, Module.Basis (κM v) ℂ (MM v))
  (bL : ∀ e, Module.Basis (κL e) ℂ (ML e)) (v : V) {A : Module.End ℂ (MM v)} {w : κM v → ℝ}
  (hA : ∀ k, A (bM v k) = (w k : ℂ) • bM v k)

include hA

/-- An on-site energy is diagonal in the product basis. -/
theorem matterEmb_productBasis (p : (∀ v, κM v) × (∀ e, κL e)) :
    (tensor Λ link matter).matterEmb v A (productBasis bM bL p) =
      (w (p.1 v) : ℂ) • productBasis bM bL p :=
  (isFactorAction_matterEmb Λ link matter bM bL v).apply_of_eigen hA p

/-- An on-site energy is bounded below by its lowest eigenvalue. -/
theorem mul_le_re_matterEmb {l : ℝ} (hl : ∀ k, l ≤ w k)
    (Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    l * (basisInner (productBasis bM bL) Ψ Ψ).re ≤
      (basisInner (productBasis bM bL) Ψ ((tensor Λ link matter).matterEmb v A Ψ)).re :=
  mul_le_re_basisInner_of_eigenbasis (matterEmb_productBasis Λ link matter bM bL v hA)
    (fun _ ↦ hl _) Ψ

/-- An on-site energy is bounded above by its highest eigenvalue. -/
theorem re_matterEmb_le_mul {h : ℝ} (hh : ∀ k, w k ≤ h)
    (Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    (basisInner (productBasis bM bL) Ψ ((tensor Λ link matter).matterEmb v A Ψ)).re ≤
      h * (basisInner (productBasis bM bL) Ψ Ψ).re :=
  re_basisInner_le_mul_of_eigenbasis (matterEmb_productBasis Λ link matter bM bL v hA)
    (fun _ ↦ hh _) Ψ

end Energy

/-- The map of the states for a choice of a map at every vertex. -/
def screeningMap (ML : E → Type*) [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]
    (i : ∀ v, (S v).Index) : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e) →ₗ[ℂ]
      (⨂[ℂ] v, (MM v ⊗[ℂ] W v)) ⊗[ℂ] (⨂[ℂ] e, ML e) :=
  siteMap ML (dressedSite τ (fun v ↦ (S v).sign (i v)) fun v ↦ (S v).map (i v))

/-- The dressing of a map does not change the inner products. -/
theorem basisInner_dressedSite {v : V} (hτ : IsAdjoint (bM v) (τ v) (τ v))
    (hτ2 : τ v * τ v = 1) (i : ∀ v, (S v).Index) (x y : MM v) :
    basisInner ((bM v).tensorProduct (bW v))
        (dressedSite τ (fun v ↦ (S v).sign (i v)) (fun v ↦ (S v).map (i v)) v x)
        (dressedSite τ (fun v ↦ (S v).sign (i v)) (fun v ↦ (S v).map (i v)) v y) =
      basisInner ((bM v).tensorProduct (bW v)) ((S v).map (i v) x) ((S v).map (i v) y) := by
  rcases ite_eq_or_eq (∏ l with v < l, (S l).sign (i l) = 1) 1 (τ v) with h0 | h0
  · rw [dressedSite, signString, h0]
    rfl
  · rw [dressedSite, signString, h0, LinearMap.comp_apply, LinearMap.comp_apply]
    have h1 : ∀ z, (S v).map (i v) (τ v z) = signScalar ℂ ((S v).sign (i v)) •
        (τ v).rTensor (W v) ((S v).map (i v) z) := fun z ↦ by
      have h := LinearMap.congr_fun ((S v).string (i v)) z
      rw [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply] at h
      rw [h, smul_smul, signScalar_mul_self, one_smul]
    have h2 : star (signScalar ℂ ((S v).sign (i v))) * signScalar ℂ ((S v).sign (i v)) = 1 := by
      rcases Int.units_eq_one_or ((S v).sign (i v)) with h | h <;> simp [h, signScalar]
    have h3 : (τ v).rTensor (W v) * (τ v).rTensor (W v) = 1 := by
      rw [← LinearMap.rTensor_mul, hτ2]
      exact LinearMap.rTensor_id _ _
    rw [h1, h1, map_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
      mul_comm (signScalar ℂ _), starRingEnd_apply, h2, one_mul, hτ.rTensor (bW v),
      ← mul_apply_eq_comp, h3, one_apply_eq_self]

omit [DecidableEq E] in
/-- **The maps form a column isometry**: `Σ_i ⟨J_i Ψ, J_i Φ⟩ = ⟨Ψ, Φ⟩`. -/
theorem sum_basisInner_screeningMap (hτ : ∀ v, IsAdjoint (bM v) (τ v) (τ v))
    (hτ2 : ∀ v, τ v * τ v = 1) (Ψ Φ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    ∑ i, basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL)
      (screeningMap S ML i Ψ) (screeningMap S ML i Φ) = basisInner (productBasis bM bL) Ψ Φ := by
  have : Fintype E := Fintype.ofFinite E
  have h : ∑ i, ((basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL)).comp
      (screeningMap S ML i)).compl₂ (screeningMap S ML i) = basisInner (productBasis bM bL) := by
    refine LinearMap.ext_basis (productBasis bM bL) (productBasis bM bL) fun p q ↦ ?_
    simp only [LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
      productBasis_apply, screeningMap, siteMap_tprod]
    simp only [productBasis, basisInner_tensorProduct_tmul, basisInner_piTensorProduct_tprod,
      basisInner_dressedSite S (hτ _) (hτ2 _)]
    rw [← Finset.sum_mul]
    refine congrArg (· * _) ?_
    rw [← Finset.prod_congr rfl fun v _ ↦ (S v).sum_inner (bM v (p.1 v)) (bM v (q.1 v)),
      Finset.prod_univ_sum, Fintype.piFinset_univ]
  have h1 := LinearMap.congr_fun (LinearMap.congr_fun h Ψ) Φ
  simpa only [LinearMap.sum_apply, LinearMap.compl₂_apply, LinearMap.comp_apply] using h1

/-! ### The energy of the trial states -/

variable {P H : Type*} (K : (tensor Λ link matter).KogutSusskind P H)

omit [Finite E] in
/-- The maps send gauge-invariant states to gauge-invariant states. -/
theorem screeningMap_mem_physical [Fintype E] (hτ : ∀ v, τ v ∈ (matter v).invariants)
    (i : ∀ v, (S v).Index)
    {Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)} (hΨ : Ψ ∈ (tensor Λ link matter).physical) :
    screeningMap S ML i Ψ ∈ (tensor Λ link fun v ↦ (matter v).withStatic (R v)).physical := by
  rw [mem_physical_iff] at hΨ ⊢
  intro g
  have h1 := gauge_comp_siteMap Λ link (matter := matter)
    (matter' := fun v ↦ (matter v).withStatic (R v)) (g := g) fun v ↦
      comp_dressedSite (σ := fun v ↦ (S v).sign (i v)) (s := fun v ↦ (S v).map (i v))
        (((matter v).mem_invariants_iff.1 (hτ v) (g v)).symm) ((S v).equivariant (i v) (g v))
  have h2 := LinearMap.congr_fun h1 Ψ
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, hΨ] at h2

omit [DecidableEq E] in
/-- An operator that the maps intertwine has the same energy in the trial states. -/
theorem sum_re_basisInner_of_comp_eq (hτ : ∀ v, IsAdjoint (bM v) (τ v) (τ v))
    (hτ2 : ∀ v, τ v * τ v = 1) {A : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))}
    {A' : Module.End ℂ ((⨂[ℂ] v, (MM v ⊗[ℂ] W v)) ⊗[ℂ] (⨂[ℂ] e, ML e))}
    (h : ∀ i, A' ∘ₗ screeningMap S ML i = screeningMap S ML i ∘ₗ A)
    (Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    ∑ i, (basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL)
      (screeningMap S ML i Ψ) (A' (screeningMap S ML i Ψ))).re =
        (basisInner (productBasis bM bL) Ψ (A Ψ)).re := by
  rw [← sum_basisInner_screeningMap S hτ hτ2, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := LinearMap.congr_fun (h i) Ψ
  rw [LinearMap.comp_apply, LinearMap.comp_apply] at h1
  rw [h1]

omit [DecidableEq E] in
/-- The energy of the trial states for an operator between two bounds. -/
theorem sum_re_basisInner_le (hτ : ∀ v, IsAdjoint (bM v) (τ v) (τ v))
    (hτ2 : ∀ v, τ v * τ v = 1) {A : Module.End ℂ ((⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e))}
    {A' : Module.End ℂ ((⨂[ℂ] v, (MM v ⊗[ℂ] W v)) ⊗[ℂ] (⨂[ℂ] e, ML e))} {l h : ℝ}
    (hA : ∀ Ψ, l * (basisInner (productBasis bM bL) Ψ Ψ).re ≤
      (basisInner (productBasis bM bL) Ψ (A Ψ)).re)
    (hA' : ∀ Φ, (basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL) Φ (A' Φ)).re ≤
      h * (basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL) Φ Φ).re)
    (Ψ : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e)) :
    ∑ i, (basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL)
      (screeningMap S ML i Ψ) (A' (screeningMap S ML i Ψ))).re ≤
        (basisInner (productBasis bM bL) Ψ (A Ψ)).re +
          (h - l) * (basisInner (productBasis bM bL) Ψ Ψ).re := by
  refine (Finset.sum_le_sum fun i _ ↦ hA' (screeningMap S ML i Ψ)).trans ?_
  rw [← Finset.mul_sum, ← Complex.re_sum, sum_basisInner_screeningMap S hτ hτ2]
  linarith [hA Ψ]

omit [Finite E] in
variable {S} in
/-- The terms of the Hamiltonian that do not touch a charge are intertwined by the maps. -/
theorem fermionicTerm_comp_screeningMap (hτ : ∀ v, (matter v).IsJWString (τ v))
    (hm : ∀ v, Commute (τ v) (K.mass v)) {t : E ⊕ V ⊕ P ⊕ H}
    (ht : ∀ v, Sum.inl v ∈ K.support t → (S v).IsNeutral)
    (i : ∀ v, (S v).Index) :
    (K.withStatic R).fermionicTerm (fun v ↦ (τ v).rTensor (W v)) t ∘ₗ screeningMap S ML i =
      screeningMap S ML i ∘ₗ K.fermionicTerm τ t := by
  rcases t with e | v | p | h
  · exact linkEmb_comp_siteMap Λ link matter _ _ e _
  · have hv := ht v (by simp [KogutSusskind.support])
    have h1 := matterEmb_comp_siteMap Λ link matter (fun v ↦ (matter v).withStatic (R v))
      (c := 1) (s := dressedSite τ (fun v ↦ (S v).sign (i v)) fun v ↦ (S v).map (i v))
      (A := K.mass v) (A' := (K.mass v).rTensor (W v)) (v := v) (by
        rw [one_smul]
        exact comp_dressedSite (σ := fun v ↦ (S v).sign (i v)) (s := fun v ↦ (S v).map (i v))
          (hm v) (hv.comp (i v) (K.mass v)))
    rwa [one_smul] at h1
  · change (K.plaquetteCoupling p • _) ∘ₗ _ = _ ∘ₗ (K.plaquetteCoupling p • _)
    rw [LinearMap.smul_comp, LinearMap.comp_smul]
    exact congrArg _ (wilsonLoop_comp_siteMap Λ link matter _ _ _)
  · change (K.hopCoupling h • _) ∘ₗ _ = _ ∘ₗ (K.hopCoupling h • _)
    rw [LinearMap.smul_comp, LinearMap.comp_smul]
    have hx := ht (K.hop h).1 (by simp [KogutSusskind.support])
    have hy := ht (K.hop h).2.1 (by simp [KogutSusskind.support])
    exact congrArg _ (fermionHopping_comp_dressedSiteMap Λ link
      (fun v ↦ (S v).string (i v)) (hx.sign _) (hy.sign _) ((hτ _).anticomm_ψdag)
      ((hτ _).anticomm_ψ) (fun a ↦ hx.comp _ _) (fun a ↦ hy.comp _ _) _)

/-- **The energy of screened static charges is bounded, whatever their distances.** Let the static
charges `R_v` be screened by the matter at the vertices of `X`, with no charge at the other
vertices, and let `E₀` and `E` be the lowest min–max values of the Hamiltonian on the
gauge-invariant states without and with the static charges. If the on-site energy at `v ∈ X` lies in
`[l_v, h_v]`, then

  `E ≤ E₀ + Σ_{v ∈ X} (h_v - l_v) + 2 N Σ_h |t_h|`,

the last sum over the hopping terms with an end in `X`; a term between two vertices of `X` is
counted once. The lattice, the couplings of the links and of the plaquettes and the hopping
amplitudes are arbitrary. -/
theorem minMaxValueOn_withStatic_le [Fintype E] [Fintype P] [Fintype H]
    (hS : (tensor Λ link matter).IsUnitary τ (productBasis bM bL))
    (hS' : (tensor Λ link fun v ↦ (matter v).withStatic (R v)).IsUnitary
      (fun v ↦ (τ v).rTensor (W v)) (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL))
    (hτ : ∀ v, IsAdjoint (bM v) (τ v) (τ v)) (hm : ∀ v, Commute (τ v) (K.mass v)) {X : Finset V}
    (hX : ∀ v ∉ X, (S v).IsNeutral) {l h : V → ℝ}
    (hl : ∀ v ∈ X, ∀ Ψ, l v * (basisInner (productBasis bM bL) Ψ Ψ).re ≤
      (basisInner (productBasis bM bL) Ψ ((tensor Λ link matter).matterEmb v (K.mass v) Ψ)).re)
    (hh : ∀ v ∈ X, ∀ Φ, (basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL) Φ
      ((tensor Λ link fun v ↦ (matter v).withStatic (R v)).matterEmb v
        ((K.mass v).rTensor (W v)) Φ)).re ≤
      h v * (basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL) Φ Φ).re) {c : ℝ}
    (hc : ∀ Φ ∈ (tensor Λ link fun v ↦ (matter v).withStatic (R v)).physical,
      c * (basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL) Φ Φ).re ≤
        (basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL) Φ
          ((K.withStatic R).fermionicHamiltonian (fun v ↦ (τ v).rTensor (W v)) Φ)).re)
    (hne : (minMaxBoundsOn (productBasis bM bL) (K.fermionicHamiltonian τ)
      (tensor Λ link matter).physical 0).Nonempty) :
    minMaxValueOn (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL)
        ((K.withStatic R).fermionicHamiltonian fun v ↦ (τ v).rTensor (W v))
        (tensor Λ link fun v ↦ (matter v).withStatic (R v)).physical 0 ≤
      minMaxValueOn (productBasis bM bL) (K.fermionicHamiltonian τ)
        (tensor Λ link matter).physical 0 + (∑ v ∈ X, (h v - l v) + 2 *
          Fintype.card n * ∑ i with (K.hop i).1 ∈ X ∨ (K.hop i).2.1 ∈ X, ‖K.hopCoupling i‖) := by
  classical
  have hJ : ∀ v, (matter v).IsJWString (τ v) := hS.string
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hJ v).mul_self
  refine minMaxValueOn_zero_le_add_of_sum_isometry (J := screeningMap S ML)
    (fun Ψ ↦ sum_basisInner_screeningMap S hτ hτ2 Ψ Ψ)
    (fun i Ψ hΨ ↦ screeningMap_mem_physical S (fun v ↦ (hJ v).mem_invariants) i hΨ) hc
    (fun Ψ _ ↦ ?_) hne
  let C : E ⊕ V ⊕ P ⊕ H → ℝ := Sum.elim (fun _ ↦ 0) (Sum.elim
    (fun v ↦ if v ∈ X then h v - l v else 0) (Sum.elim (fun _ ↦ 0) fun i ↦
      if (K.hop i).1 ∈ X ∨ (K.hop i).2.1 ∈ X then 2 * Fintype.card n * ‖K.hopCoupling i‖ else 0))
  have key : ∀ t, ∑ i, (basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL)
      (screeningMap S ML i Ψ) ((K.withStatic R).fermionicTerm (fun v ↦ (τ v).rTensor (W v)) t
        (screeningMap S ML i Ψ))).re ≤ (basisInner (productBasis bM bL) Ψ
          (K.fermionicTerm τ t Ψ)).re + C t * (basisInner (productBasis bM bL) Ψ Ψ).re := by
    have hfree : ∀ t, C t = 0 → (∀ v, Sum.inl v ∈ K.support t → (S v).IsNeutral) →
        ∑ i, (basisInner (productBasis (fun v ↦ (bM v).tensorProduct (bW v)) bL)
          (screeningMap S ML i Ψ) ((K.withStatic R).fermionicTerm (fun v ↦ (τ v).rTensor (W v)) t
            (screeningMap S ML i Ψ))).re ≤ (basisInner (productBasis bM bL) Ψ
              (K.fermionicTerm τ t Ψ)).re + C t * (basisInner (productBasis bM bL) Ψ Ψ).re :=
      fun t h0 ht ↦ by
        rw [h0, zero_mul, add_zero]
        exact (sum_re_basisInner_of_comp_eq S hτ hτ2
          (fermionicTerm_comp_screeningMap K hJ hm ht) Ψ).le
    rintro (e | v | p | i)
    · exact hfree _ rfl (by simp [KogutSusskind.support])
    · by_cases hv : v ∈ X
      · have h1 : C (.inr (.inl v)) = h v - l v := ite_eq_left hv
        rw [h1]
        exact sum_re_basisInner_le S hτ hτ2 (hl v hv) (hh v hv) Ψ
      · exact hfree _ (ite_eq_right hv) (by simpa [KogutSusskind.support] using hX v hv)
    · exact hfree _ rfl (by simp [KogutSusskind.support])
    · by_cases hi : (K.hop i).1 ∈ X ∨ (K.hop i).2.1 ∈ X
      · have h1 : C (.inr (.inr (.inr i))) = ‖K.hopCoupling i‖ * Fintype.card n -
            -(‖K.hopCoupling i‖ * Fintype.card n) := by
          refine (ite_eq_left hi).trans ?_
          ring
        have h2 := (hS.isL2Bounded_fermionHopping (K.hop i).2.2).smul (K.hopCoupling i)
        have h3 := (hS'.isL2Bounded_fermionHopping (K.hop i).2.2).smul (K.hopCoupling i)
        rw [h1]
        exact sum_re_basisInner_le S hτ hτ2
          (fun Ψ ↦ by have := (abs_le.1 (h2.abs_re_basisInner_le Ψ)).1; rwa [neg_mul])
          (fun Φ ↦ (abs_le.1 (h3.abs_re_basisInner_le Φ)).2) Ψ
      · rw [not_or] at hi
        refine hfree _ (ite_eq_right (not_or.2 hi)) fun v hv ↦ ?_
        rcases (by simpa [KogutSusskind.support] using hv : v = _ ∨ v = _) with rfl | rfl
        · exact hX _ hi.1
        · exact hX _ hi.2
  have hsum : ∑ t, C t = ∑ v ∈ X, (h v - l v) +
      2 * Fintype.card n * ∑ i with (K.hop i).1 ∈ X ∨ (K.hop i).2.1 ∈ X, ‖K.hopCoupling i‖ := by
    simp only [C, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const_zero, zero_add,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum, Finset.sum_filter,
      mul_ite, mul_zero]
  rw [← hsum, Finset.sum_mul]
  simp only [KogutSusskind.fermionicHamiltonian, LinearMap.sum_apply, map_sum, Complex.re_sum]
  rw [Finset.sum_comm, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun t _ ↦ key t

end GaugeSystem

end LGT

end
