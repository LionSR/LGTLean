/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.StaticCharge
import LGTLean.Models.YangMills.OpenChain
import LGTLean.Models.YangMills.DecoupledCharges
import LGTLean.Realization.UnitaryLink

/-!
# Fermions of `SU(2)` with two static charges

Every vertex carries fermions of spin `1/2`, and two different vertices `v₁`, `v₂` carry in addition
a static charge of spin `1/2`: a space `W v` on which the `2 × 2` matrices act through `s₁` and
`s₂`. The other vertices may carry any space on which the gauge group acts trivially.

On a tree the gauge field is eliminated and the transformations `V₁`, `V₂` of
arXiv:1805.05190 decouple the static charges. The operators `P_a` of the source are obtained with
the phase `i^𝒩`, and the Hamiltonian in the new frame has the form `HSU2dec` of the source: the
static charges enter through `σ₁^x` and `σ₂^z` alone. The open chain is the case in which the
distance on the tree is `|v - w|`.

The conservation of `σ₂^z` and the final form need an even number `𝒩` of fermions, as the source
says of `P₂`. States without total charge have an even number of fermions, since `-1` acts on them
by `(-1)^𝒩`.

Source: arXiv:1805.05190v2, Section "Decoupling the static charges", lines 347–444.

## Main definitions

* `LGT.YangMills.staticMatter`, `LGT.YangMills.staticCouplings` — the matter and the Hamiltonian.
* `LGT.YangMills.numberPhase` — the operator `i^𝒩`.
* `LGT.YangMills.staticSpins` — the two static charges.
* `LGT.YangMills.staticDecoupled` — the Hamiltonian in the new frame.

## Main results

* `LGT.YangMills.parity_staticSpins` — the operators `P_a` rotate every fermion by `-σ^a`.
* `LGT.YangMills.commute_staticDecoupled_σ₁`, `LGT.YangMills.staticDecoupled_σ₂` — the conserved
  quantities.
* `LGT.YangMills.staticDecoupled_apply` — the final form of the Hamiltonian.
-/

open Matrix ManyBody SpinCover
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace YangMills

open RepFunctions

section Hop

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {V : Type*} [LinearOrder V] [Fintype V] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)] (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))
  {τ : ∀ v, Module.End 𝕜 (MM v)}

/-- A hopping term without link variables is invariant under the constant gauge transformations. -/
theorem commute_gauge_jw_dotProduct (hτ : ∀ v, τ v ∈ (matter v).invariants) (g : G) (x y : V) :
    Commute ((matterSystem matter).gauge fun _ ↦ g : Module.End 𝕜 (⨂[𝕜] v, MM v))
      ((matterSystem matter).jwCreation τ x ⬝ᵥ (matterSystem matter).jwAnnihilation τ y) := by
  refine commute_of_conjAlgEquiv_apply_eq (𝕜 := 𝕜) ?_
  have h := conj_gauge_dotProduct matter
    (fun g ↦ (matterSystem matter).conj_gauge_jwCreation hτ g x)
    (fun g ↦ (matterSystem matter).conj_gauge_jwAnnihilation hτ g y) (fun _ ↦ g) 1
  simpa using h

end Hop

/-- The matrices acting on a spin `1/2`. -/
abbrev Mat2 := Matrix (Fin 2) (Fin 2) ℂ

/-! ### The operators at a vertex -/

section Site

variable {V : Type*} {W : V → Type*} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]

variable (W) in
/-- The space of the fermions and of the static charge at the vertex `v`. -/
def SiteSpace (v : V) : Type _ :=
  FermionFock.Fock (Fin 2) ⊗[ℂ] W v

instance (v : V) : AddCommGroup (SiteSpace W v) :=
  inferInstanceAs (AddCommGroup (FermionFock.Fock (Fin 2) ⊗[ℂ] W v))

instance (v : V) : Module ℂ (SiteSpace W v) :=
  inferInstanceAs (Module ℂ (FermionFock.Fock (Fin 2) ⊗[ℂ] W v))

/-- The operator `A ⊗ B` at a vertex, `A` acting on the fermions and `B` on the static charge. -/
def siteMap {v : V} (A : Module.End ℂ (FermionFock.Fock (Fin 2))) (B : Module.End ℂ (W v)) :
    Module.End ℂ (SiteSpace W v) :=
  TensorProduct.map A B

theorem siteMap_mul_siteMap {v : V} (A A' : Module.End ℂ (FermionFock.Fock (Fin 2)))
    (B B' : Module.End ℂ (W v)) :
    siteMap A B * siteMap A' B' = (siteMap (A * A') (B * B') : Module.End ℂ (SiteSpace W v)) :=
  (TensorProduct.map_mul A A' B B').symm

theorem siteMap_neg {v : V} (A : Module.End ℂ (FermionFock.Fock (Fin 2)))
    (B : Module.End ℂ (W v)) :
    (siteMap (-A) B : Module.End ℂ (SiteSpace W v)) = -siteMap A B :=
  TensorProduct.ext' fun x w ↦ TensorProduct.neg_tmul (A x) (B w)

/-- The multiples of the unit matrix, as a representation of the nonzero numbers. -/
def scalarHom : ℂˣ →* Mat2 :=
  ((Matrix.scalar (Fin 2) : ℂ →+* Mat2) : ℂ →* Mat2).comp (Units.coeHom ℂ)

variable (W) in
/-- The fermions with the group of the numbers `z`, which acts by `z^𝒩`. -/
def numberMatter (v : V) :
    Matter scalarHom (Module.End ℂ (SiteSpace W v)) :=
  (FermionFock.matter scalarHom).withStatic 1

theorem lTensor_mem_invariants (v : V) (B : Module.End ℂ (W v)) :
    siteMap 1 B ∈ (numberMatter W v).invariants := by
  refine (Matter.mem_invariants_iff _).2 fun z ↦ ?_
  change siteMap _ (1 : Module.End ℂ (W v)) * siteMap 1 B = siteMap 1 B * siteMap _ 1
  rw [siteMap_mul_siteMap, siteMap_mul_siteMap, one_mul, mul_one, one_mul, mul_one]

theorem oneBody_mem_invariants (X : Mat2) :
    FermionFock.oneBody X ∈ (FermionFock.matter scalarHom).invariants := by
  refine (Matter.mem_invariants_iff _).2 fun z ↦ ?_
  have h : scalarHom z⁻¹ * scalarHom z = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have h1 := FermionFock.secondQ_mul_oneBody h X
  have h2 : scalarHom z * X * scalarHom z⁻¹ = X := by
    have h3 : scalarHom z * X = X * scalarHom z :=
      (Matrix.scalar_commute (z : ℂ) (fun _ ↦ Commute.all _ _) X).eq
    rw [h3, mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
  rw [h2] at h1
  exact h1

end Site

/-! ### The static charges -/

variable {V : Type*} [DecidableEq V] {W : V → Type*} [∀ v, AddCommGroup (W v)]
  [∀ v, Module ℂ (W v)] {v₁ v₂ : V} (s₁ : Mat2 →ₐ[ℂ] Module.End ℂ (W v₁))
  (s₂ : Mat2 →ₐ[ℂ] Module.End ℂ (W v₂))

/-- The representations of the static charges: spin `1/2` at `v₁` and at `v₂`, trivial elsewhere. -/
def staticRep : ∀ v, specialUnitaryGroup (Fin 2) ℂ →* Module.End ℂ (W v) :=
  Function.update (Function.update (fun _ ↦ 1) v₁
    ((s₁ : Mat2 →* Module.End ℂ (W v₁)).comp (specialUnitaryHom (Fin 2)))) v₂
    ((s₂ : Mat2 →* Module.End ℂ (W v₂)).comp (specialUnitaryHom (Fin 2)))

/-- The static charges `q_n^a = (δ_{n,v₁} σ₁^a + δ_{n,v₂} σ₂^a)/2`.
Source: arXiv:1805.05190v2, lines 348–352. -/
def staticCharge : ∀ v, lieAlgebra (specialUnitaryHom (Fin 2)) →ₗ[ℂ] Module.End ℂ (W v) :=
  Function.update (Function.update (fun _ ↦ 0) v₁
    (s₁.toLinearMap ∘ₗ (lieAlgebra (specialUnitaryHom (Fin 2))).toSubmodule.subtype)) v₂
    (s₂.toLinearMap ∘ₗ (lieAlgebra (specialUnitaryHom (Fin 2))).toSubmodule.subtype)

theorem isCharge_static (v : V) : IsCharge (staticRep s₁ s₂ v) (staticCharge s₁ s₂ v) := by
  rw [staticRep, staticCharge]
  by_cases h₂ : v = v₂
  · subst h₂
    rw [Function.update_self, Function.update_self]
    exact isCharge_algHom s₂
  · rw [Function.update_of_ne h₂, Function.update_of_ne h₂]
    by_cases h₁ : v = v₁
    · subst h₁
      rw [Function.update_self, Function.update_self]
      exact isCharge_algHom s₁
    · rw [Function.update_of_ne h₁, Function.update_of_ne h₁]
      exact isCharge_one

/-- **Fermions of spin `1/2` at every vertex with two static charges.** -/
def staticMatter (v : V) : Matter (specialUnitaryHom (Fin 2))
    (Module.End ℂ (SiteSpace W v)) :=
  (FermionFock.matter (specialUnitaryHom (Fin 2))).withStatic (staticRep s₁ s₂ v)

/-- The total charge at a vertex, `𝒬_n = Q_n + q_n`. -/
def totalCharge (v : V) : lieAlgebra (specialUnitaryHom (Fin 2)) →ₗ[ℂ]
    Module.End ℂ (SiteSpace W v) :=
  (Module.End.rTensorAlgHom ℂ _ (W v)).toLinearMap ∘ₗ
      colourCharge V (specialUnitaryHom (Fin 2)) v +
    (Module.End.lTensorAlgHom ℂ (W v) (FermionFock.Fock (Fin 2))).toLinearMap ∘ₗ
      staticCharge s₁ s₂ v

theorem isCharge_staticMatter (v : V) :
    IsCharge (staticMatter s₁ s₂ v).representation (totalCharge s₁ s₂ v) :=
  (isCharge_fermions v).tensor (isCharge_static s₁ s₂ v) fun _ ↦ rfl

/-- The operators of the static charge at a vertex. -/
def onStatic (v : V) (s : Mat2 →ₐ[ℂ] Module.End ℂ (W v)) :
    Mat2 →ₐ[ℂ] Module.End ℂ (SiteSpace W v) :=
  (Module.End.lTensorAlgHom ℂ (W v) (FermionFock.Fock (Fin 2))).comp s

theorem isSpin_onStatic {v : V} {s : Mat2 →ₐ[ℂ] Module.End ℂ (W v)}
    (h : staticRep s₁ s₂ v = (s : Mat2 →* Module.End ℂ (W v)).comp (specialUnitaryHom (Fin 2))) :
    IsSpin (staticMatter s₁ s₂ v) (onStatic v s) := by
  intro g a
  have h1 : (staticMatter s₁ s₂ v).representation g =
      TensorProduct.map (FermionFock.chargeHom (specialUnitaryHom (Fin 2)) g) (s g) := by
    change TensorProduct.map _ (staticRep s₁ s₂ v g) = _
    rw [h]
    rfl
  have h2 : (g * a * (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Mat2) * g = g * a := by
    have : ((g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Mat2) * g = 1 :=
      congrArg Subtype.val (inv_mul_cancel g)
    rw [mul_assoc, this, mul_one]
  have h3 : s g * s a = s (g * a * (g⁻¹ : specialUnitaryGroup (Fin 2) ℂ)) * s g := by
    rw [← map_mul, ← map_mul, h2]
  rw [h1]
  refine TensorProduct.ext' fun x w ↦ ?_
  exact congrArg (_ ⊗ₜ[ℂ] ·) (LinearMap.congr_fun h3 w)

theorem staticRep_left (hv : v₁ ≠ v₂) : staticRep s₁ s₂ v₁ =
    (s₁ : Mat2 →* Module.End ℂ (W v₁)).comp (specialUnitaryHom (Fin 2)) := by
  rw [staticRep, Function.update_of_ne hv, Function.update_self]

theorem staticRep_right : staticRep s₁ s₂ v₂ =
    (s₂ : Mat2 →* Module.End ℂ (W v₂)).comp (specialUnitaryHom (Fin 2)) := by
  rw [staticRep, Function.update_self]

/-! ### The number of fermions -/

variable [Fintype V]

variable (W) in
/-- **The operator `i^𝒩`**, with `𝒩` the number of fermions. -/
def numberPhase : Module.End ℂ (⨂[ℂ] v, SiteSpace W v) :=
  ((matterSystem (numberMatter W)).gauge fun _ ↦ Units.mk0 Complex.I Complex.I_ne_zero).val

theorem numberPhase_eq : numberPhase W = PiTensorProduct.map fun v ↦
    siteMap (FermionFock.secondQ (Complex.I • (1 : Mat2))) (1 : Module.End ℂ (W v)) := by
  refine (coe_gauge_matterSystem (numberMatter W) _).trans (congrArg _ (funext fun v ↦ ?_))
  have h : (Matrix.scalar (Fin 2) Complex.I : Mat2) = Complex.I • 1 :=
    (Matrix.smul_one_eq_diagonal _).symm
  rw [← h]
  rfl

theorem constantGauge_static (g : specialUnitaryGroup (Fin 2) ℂ) :
    constantGauge (staticMatter s₁ s₂) g = PiTensorProduct.map fun v ↦
      siteMap (FermionFock.secondQ (g : Mat2)) (staticRep s₁ s₂ v g) :=
  coe_gauge_matterSystem (staticMatter s₁ s₂) _

theorem commute_numberPhase_constantGauge (g : specialUnitaryGroup (Fin 2) ℂ) :
    Commute (numberPhase W) (constantGauge (staticMatter s₁ s₂) g) := by
  rw [Commute, SemiconjBy, numberPhase_eq, constantGauge_static, ← PiTensorProduct.map_mul,
    ← PiTensorProduct.map_mul]
  refine congrArg _ (funext fun v ↦ ?_)
  rw [siteMap_mul_siteMap, siteMap_mul_siteMap, ← FermionFock.secondQ_mul,
    ← FermionFock.secondQ_mul, one_mul, mul_one, smul_one_mul, mul_smul_one]

/-- `(i^𝒩)² = (-1)^𝒩` is the constant gauge transformation `-1`: the two static charges contribute
`(-1)² = 1`. -/
theorem numberPhase_mul_self (hv : v₁ ≠ v₂) :
    numberPhase W * numberPhase W = constantGauge (staticMatter s₁ s₂) fullTurn := by
  let c : V → ℂ := fun v ↦ (if v = v₁ then -1 else 1) * if v = v₂ then -1 else 1
  have hc : ∏ v, c v = 1 := by
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  have h1 : ∀ v, staticRep s₁ s₂ v fullTurn = c v • 1 := fun v ↦ by
    have h (v) (s : Mat2 →ₐ[ℂ] Module.End ℂ (W v)) :
        (s : Mat2 →* Module.End ℂ (W v)).comp (specialUnitaryHom (Fin 2)) fullTurn = -1 := by
      change s (fullTurn : Mat2) = -1
      rw [coe_fullTurn, map_neg, map_one]
    by_cases h₂ : v = v₂
    · subst h₂
      rw [staticRep_right, h]
      simp [c, hv.symm]
    · by_cases h₁ : v = v₁
      · subst h₁
        rw [staticRep_left _ _ hv, h]
        simp [c, hv]
      · rw [staticRep, Function.update_of_ne h₂, Function.update_of_ne h₁]
        simp [c, h₁, h₂]
  have h2 : (Complex.I • (1 : Mat2)) * (Complex.I • (1 : Mat2)) = (fullTurn : Mat2) := by
    rw [smul_mul_smul_comm, Complex.I_mul_I, one_mul, coe_fullTurn, neg_one_smul]
  rw [numberPhase_eq, constantGauge_static, ← PiTensorProduct.map_mul]
  refine PiTensorProduct.ext (MultilinearMap.ext fun m ↦ ?_)
  have h3 : ∀ (v : V) (A : Module.End ℂ (FermionFock.Fock (Fin 2))),
      (siteMap A (c v • 1 : Module.End ℂ (W v)) : Module.End ℂ (SiteSpace W v)) =
        c v • siteMap A 1 := fun v A ↦ TensorProduct.map_smul_right _ _ _
  simp only [LinearMap.compMultilinearMap_apply, PiTensorProduct.map_tprod, h1, h3,
    LinearMap.smul_apply, MultilinearMap.map_smul_univ, RingHom.id_apply, hc, one_smul]
  refine congrArg _ (funext fun v ↦ ?_)
  rw [siteMap_mul_siteMap, ← FermionFock.secondQ_mul, h2, one_mul]

/-- An operator at a vertex that conserves the number of fermions there commutes with `i^𝒩`. -/
theorem commute_numberPhase_siteEnd {v : V}
    {K : Module.End ℂ (SiteSpace W v)}
    (hK : K ∈ (numberMatter W v).invariants) : Commute (numberPhase W) (siteEnd v K) :=
  commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
    ((matterSystem (numberMatter W)).conj_gauge_matterEmb_of_mem_invariants _ v hK)

/-- **The two static charges**, with `N = i^𝒩`. The operators `P_a` are then those of the source,
`P_a = exp(i (π/2) Σ_n φ†_n (σ^a + 1) φ_n)` (`LGT.YangMills.parity_staticSpins`). -/
def staticSpins (hv : v₁ ≠ v₂) :
    TwoSpins (Module.End ℂ (⨂[ℂ] v, SiteSpace W v)) :=
  twoSpins hv (isSpin_onStatic s₁ s₂ (staticRep_left s₁ s₂ hv))
    (isSpin_onStatic s₁ s₂ (staticRep_right s₁ s₂)) (numberPhase_mul_self s₁ s₂ hv)
    (commute_numberPhase_constantGauge s₁ s₂)
    (fun _ ↦ commute_numberPhase_siteEnd (lTensor_mem_invariants _ _))
    fun _ ↦ commute_numberPhase_siteEnd (lTensor_mem_invariants _ _)

/-! ### The operators `P_a` -/

section Parity

variable (hv : v₁ ≠ v₂)

omit [Fintype V] in
include hv in
private theorem staticRep_map (g : specialUnitaryGroup (Fin 2) ℂ) :
    (PiTensorProduct.map fun v ↦
      siteMap (FermionFock.secondQ (g : Mat2)) (staticRep s₁ s₂ v g)) =
      siteEnd (M := SiteSpace W) v₁ (siteMap 1 (s₁ g)) *
        siteEnd (M := SiteSpace W) v₂ (siteMap 1 (s₂ g)) *
          PiTensorProduct.map fun v ↦ siteMap (FermionFock.secondQ (g : Mat2))
            (1 : Module.End ℂ (W v)) := by
  rw [siteEnd_apply, siteEnd_apply, ← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  refine congrArg _ (funext fun v ↦ ?_)
  have h : ∀ (v) (A : Module.End ℂ (FermionFock.Fock (Fin 2))) (B : Module.End ℂ (W v)),
      (siteMap A B : Module.End ℂ (SiteSpace W v)) = siteMap 1 B * siteMap A 1 := fun v A B ↦ by
    rw [siteMap_mul_siteMap, one_mul, mul_one]
  by_cases h₂ : v = v₂
  · subst h₂
    rw [Pi.mulSingle_eq_of_ne hv.symm, Pi.mulSingle_eq_same, one_mul, staticRep_right, h]
    rfl
  · by_cases h₁ : v = v₁
    · subst h₁
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hv, mul_one, staticRep_left _ _ hv, h]
      rfl
    · rw [Pi.mulSingle_eq_of_ne h₁, Pi.mulSingle_eq_of_ne h₂, one_mul, one_mul, staticRep,
        Function.update_of_ne h₂, Function.update_of_ne h₁]
      rfl

theorem rest_staticSpins (g : specialUnitaryGroup (Fin 2) ℂ) :
    (staticSpins s₁ s₂ hv).rest g = PiTensorProduct.map fun v ↦
      siteMap (FermionFock.secondQ (g : Mat2)) (1 : Module.End ℂ (W v)) := by
  have key : (staticSpins s₁ s₂ hv).U g = (staticSpins s₁ s₂ hv).σ₁ g *
      (staticSpins s₁ s₂ hv).σ₂ g * PiTensorProduct.map fun v ↦
        siteMap (FermionFock.secondQ (g : Mat2)) (1 : Module.End ℂ (W v)) := by
    exact (constantGauge_static s₁ s₂ g).trans (staticRep_map s₁ s₂ hv g)
  have h1 : ((g⁻¹ : specialUnitaryGroup (Fin 2) ℂ) : Mat2) * g = 1 :=
    congrArg Subtype.val (inv_mul_cancel g)
  rw [TwoSpins.rest, key, ← mul_assoc, ((staticSpins s₁ s₂ hv).commute_σ _ _).symm.mul_mul_mul_comm,
    ← map_mul, ← map_mul, h1, map_one, map_one, one_mul, one_mul]

/-- **The operators `P_a` rotate every fermion by the matrix `-σ^a = exp(i (π/2) (σ^a + 1))`**,
as in the source: `P_a = exp(i (π/2) Σ_n φ†_n (σ^a + 1) φ_n)`.
Source: arXiv:1805.05190v2, lines 363–367 and 404–407. -/
theorem parity_staticSpins (a : Fin 3) : (staticSpins s₁ s₂ hv).parity a =
    PiTensorProduct.map fun v ↦
      siteMap (FermionFock.secondQ (-pauli a)) (1 : Module.End ℂ (W v)) := by
  have h : (Complex.I • (1 : Mat2)) * (turn a : Mat2) = -pauli a := by
    rw [coe_turn, smul_mul_smul_comm, Complex.I_mul_I, one_mul, neg_one_smul]
  rw [TwoSpins.parity, rest_staticSpins]
  change numberPhase W * _ = _
  rw [numberPhase_eq, ← PiTensorProduct.map_mul]
  refine congrArg _ (funext fun v ↦ ?_)
  rw [siteMap_mul_siteMap, ← FermionFock.secondQ_mul, h, one_mul]

omit [Fintype V] in
/-- A tensor product of operators and an operator at one vertex. -/
theorem map_mul_siteEnd {MM : V → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
    (f : ∀ v, Module.End ℂ (MM v)) {v : V} {K K' : Module.End ℂ (MM v)} (h : f v * K = K' * f v) :
    SemiconjBy (PiTensorProduct.map f) (siteEnd v K) (siteEnd v K') := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun m ↦ ?_)
  change PiTensorProduct.map f (siteEnd v K (PiTensorProduct.tprod ℂ m)) =
    siteEnd v K' (PiTensorProduct.map f (PiTensorProduct.tprod ℂ m))
  rw [siteEnd_tprod, PiTensorProduct.map_tprod, PiTensorProduct.map_tprod, siteEnd_tprod]
  refine congrArg _ (funext fun w ↦ ?_)
  by_cases hw : w = v
  · subst hw
    rw [Function.update_self, Function.update_self]
    exact LinearMap.congr_fun h _
  · rw [Function.update_of_ne hw, Function.update_of_ne hw]

variable (W) in
/-- The colour charges `Q_n^a = φ†_n (σ^a/2) φ_n` of the fermions at the vertex `n`. -/
def spinCharge (v : V) (a : Fin 3) : Module.End ℂ (⨂[ℂ] v, SiteSpace W v) :=
  siteEnd v (siteMap (FermionFock.oneBody ((1 / 2 : ℂ) • pauli a)) (1 : Module.End ℂ (W v)))

omit [Fintype V] in
theorem commute_siteEnd_siteMap (v w : V) (A : Module.End ℂ (FermionFock.Fock (Fin 2)))
    (B : Module.End ℂ (W v)) :
    Commute (siteEnd v (siteMap 1 B)) (siteEnd w (siteMap A (1 : Module.End ℂ (W w)))) := by
  by_cases h : v = w
  · subst h
    refine Commute.map (f := siteEnd v) ?_
    rw [Commute, SemiconjBy, siteMap_mul_siteMap, siteMap_mul_siteMap, one_mul, mul_one, one_mul,
      mul_one]
  · exact commute_siteEnd h _ _

/-- The colour charges of the fermions at one vertex rotate as a vector. -/
theorem isVector_spinCharge (v : V) : (staticSpins s₁ s₂ hv).IsVector (spinCharge W v) := by
  have key : ∀ a (X Y : Mat2), pauli a * X = Y * pauli a →
      SemiconjBy ((staticSpins s₁ s₂ hv).parity a)
        (siteEnd v (siteMap (FermionFock.oneBody X) (1 : Module.End ℂ (W v))))
        (siteEnd v (siteMap (FermionFock.oneBody Y) (1 : Module.End ℂ (W v)))) := fun a X Y h ↦ by
    rw [parity_staticSpins]
    refine map_mul_siteEnd _ ?_
    have h1 : (-pauli a) * (-pauli a) = 1 := by rw [neg_mul_neg, pauli_mul_self]
    have h2 : -pauli a * X * -pauli a = Y := by
      rw [neg_mul, h, neg_mul_neg, mul_assoc, pauli_mul_self, mul_one]
    rw [siteMap_mul_siteMap, siteMap_mul_siteMap, FermionFock.secondQ_mul_oneBody h1, h2]
  refine ⟨fun _ _ ↦ commute_siteEnd_siteMap _ _ _ _, fun _ _ ↦ commute_siteEnd_siteMap _ _ _ _,
    fun a ↦ key a _ _ ?_, fun a b hab ↦ ?_⟩
  · rw [mul_smul_comm, smul_mul_assoc]
  · have h := key a ((1 / 2 : ℂ) • pauli b) (-((1 / 2 : ℂ) • pauli b)) (by
      rw [mul_smul_comm, neg_mul, smul_mul_assoc, pauli_anticommute hab, neg_mul, smul_neg])
    have h1 : siteEnd v (siteMap (FermionFock.oneBody (-((1 / 2 : ℂ) • pauli b)))
        (1 : Module.End ℂ (W v))) = -spinCharge W v b := by
      rw [map_neg, siteMap_neg, map_neg, spinCharge]
    rwa [h1] at h

end Parity

/-! ### The Hamiltonian -/

/-- The generators `σ^a/2` of `SU(2)`. -/
def spinBasis (a : Fin 3) : lieAlgebra (specialUnitaryHom (Fin 2)) :=
  ⟨(1 / 2 : ℂ) • pauli a, (mem_lieAlgebra_specialUnitary _).2 (by
    rw [Matrix.trace_smul, trace_pauli, smul_zero])⟩

theorem isColourBasis_spinBasis : IsColourBasis spinBasis where
  trace_mul a b := by
    change (((1 / 2 : ℂ) • pauli a) * ((1 / 2 : ℂ) • pauli b)).trace = _
    rw [smul_mul_smul_comm, Matrix.trace_smul, pauli_mul_pauli_trace]
    split_ifs <;> norm_num
  span_eq := by
    refine eq_top_iff.2 fun X _ ↦ ?_
    have h : X = ∑ a, (pauli a * X.val).trace • spinBasis a := by
      refine Subtype.ext ?_
      have h1 := pauli_expansion X.val
      rw [(mem_lieAlgebra_specialUnitary _).1 X.property, zero_div, zero_smul, zero_add] at h1
      refine (h1.trans (Finset.sum_congr rfl fun a _ ↦ ?_)).trans
        (map_sum (lieAlgebra (specialUnitaryHom (Fin 2))).toSubmodule.subtype
          (fun a ↦ (pauli a * X.val).trace • spinBasis a) Finset.univ).symm
      change _ = (pauli a * X.val).trace • ((1 / 2 : ℂ) • pauli a)
      rw [smul_smul]
      congr 1
      ring
    rw [h]
    exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

/-- **The interaction of the charges with two of them split off**: for vectors `q_v` of operators
commuting with the spins and a symmetric matrix `d` with vanishing diagonal, the form
`Σ_{v,w} d(v,w) 𝒬_v · 𝒬_w` of `𝒬_v = q_v + (δ_{v,v₁} σ₁ + δ_{v,v₂} σ₂)/2`. -/
theorem sum_charge_split {A V : Type*} [Ring A] [Algebra ℂ A] [Fintype V] [DecidableEq V]
    (S : TwoSpins A) {q : V → Fin 3 → A} (hq : ∀ v, S.IsVector (q v)) {d : V → V → ℂ}
    (hd : ∀ v w, d v w = d w v) (hd0 : ∀ v, d v v = 0) (v₁ v₂ : V) :
    ∑ v, ∑ w, d v w • ∑ a,
        (q v a + ((if v = v₁ then (1 / 2 : ℂ) else 0) • S.σ₁ (pauli a) +
          (if v = v₂ then (1 / 2 : ℂ) else 0) • S.σ₂ (pauli a))) *
        (q w a + ((if w = v₁ then (1 / 2 : ℂ) else 0) • S.σ₁ (pauli a) +
          (if w = v₂ then (1 / 2 : ℂ) else 0) • S.σ₂ (pauli a))) =
      ∑ v, ∑ w, d v w • ∑ a, q v a * q w a +
        ∑ a, S.σ₁ (pauli a) * ∑ w, d v₁ w • q w a + ∑ a, S.σ₂ (pauli a) * ∑ w, d v₂ w • q w a +
        (d v₁ v₂ / 2) • ∑ a, S.σ₁ (pauli a) * S.σ₂ (pauli a) := by
  let z : V → Fin 3 → A := fun v a ↦ (if v = v₁ then (1 / 2 : ℂ) else 0) • S.σ₁ (pauli a) +
    (if v = v₂ then (1 / 2 : ℂ) else 0) • S.σ₂ (pauli a)
  have hz : ∀ (F : V → A) a, ∑ v, z v a * F v =
      (1 / 2 : ℂ) • (S.σ₁ (pauli a) * F v₁) + (1 / 2 : ℂ) • (S.σ₂ (pauli a) * F v₂) := fun F a ↦ by
    simp [z, add_mul, Finset.sum_add_distrib, ite_mul, ite_smul]
  have hz' : ∀ v a, ∑ w, d v w • z w a =
      (d v v₁ / 2) • S.σ₁ (pauli a) + (d v v₂ / 2) • S.σ₂ (pauli a) := fun v a ↦ by
    simp [z, smul_add, Finset.sum_add_distrib, smul_smul, div_eq_mul_inv]
  have hc : ∀ v w a, q v a * z w a = z w a * q v a := fun v w a ↦
    ((((hq v).commute_σ₁ _ a).smul_left _).add_left (((hq v).commute_σ₂ _ a).smul_left _)).symm
  have key : ∀ a, ∑ v, ∑ w, d v w • ((q v a + z v a) * (q w a + z w a)) =
      ∑ v, ∑ w, d v w • (q v a * q w a) + S.σ₁ (pauli a) * ∑ w, d v₁ w • q w a +
        S.σ₂ (pauli a) * ∑ w, d v₂ w • q w a +
        (d v₁ v₂ / 2) • (S.σ₁ (pauli a) * S.σ₂ (pauli a)) := fun a ↦ by
    have h1 : ∑ v, ∑ w, d v w • (z v a * q w a) = (1 / 2 : ℂ) •
        (S.σ₁ (pauli a) * ∑ w, d v₁ w • q w a) +
          (1 / 2 : ℂ) • (S.σ₂ (pauli a) * ∑ w, d v₂ w • q w a) := by
      rw [← hz fun v ↦ ∑ w, d v w • q w a]
      simp only [Finset.mul_sum, mul_smul_comm]
    have h2 : ∑ v, ∑ w, d v w • (q v a * z w a) = ∑ v, ∑ w, d v w • (z v a * q w a) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ by rw [hd, hc]
    have h3 : ∑ v, ∑ w, d v w • (z v a * z w a) =
        (d v₁ v₂ / 2) • (S.σ₁ (pauli a) * S.σ₂ (pauli a)) := by
      have h4 := hz (fun v ↦ ∑ w, d v w • z w a) a
      simp only [Finset.mul_sum, mul_smul_comm] at h4
      rw [h4]
      simp only [← mul_smul_comm, ← Finset.mul_sum, hz', hd0, hd v₂ v₁, zero_div, zero_smul,
        zero_add, add_zero]
      simp only [mul_smul_comm, (S.commute_σ (pauli a) (pauli a)).symm.eq]
      module
    simp only [add_mul, mul_add, smul_add, Finset.sum_add_distrib]
    rw [h2, h3, h1]
    module
  simp only [Finset.smul_sum]
  rw [Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm, Finset.sum_comm,
    Finset.sum_congr rfl fun a _ ↦ key a]
  simp only [Finset.sum_add_distrib]
  congr 3
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_comm

section Hamiltonian

variable {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {W : V → Type*}
  [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)] {v₁ v₂ : V}
  (s₁ : Mat2 →ₐ[ℂ] Module.End ℂ (W v₁)) (s₂ : Mat2 →ₐ[ℂ] Module.End ℂ (W v₂))
  {Λ : Lattice V E} (T : Λ.SpanningTree) {H : Type*} [Fintype H] (g2 : ℂ) (m : V → ℂ)
  (hop : H → Σ x y : V, Λ.Path x y) (ε : H → ℂ)

/-- **The couplings of the fermions with two static charges**: the electric energy
`(g²/2) Σ_e E_e²`, the masses `m_n` and the hopping amplitudes `ε_h` along the paths `h`.
Source: arXiv:1805.05190v2, `HU`, lines 149–189. -/
def staticCouplings :
    (system Λ (staticMatter s₁ s₂)).KogutSusskind Empty H where
  electric _ := (g2 / 2) • casimir spinBasis
  electric_mem _ := Subalgebra.smul_mem _ (casimir_mem_invariants isColourBasis_spinBasis) _
  mass v := m v • siteMap (FermionFock.oneBody 1) 1
  mass_mem _ := Subalgebra.smul_mem _
    (Matter.rTensor_mem_invariants_withStatic _ _ (FermionFock.oneBody_one_mem_invariants _)) _
  plaquette := Empty.elim
  plaquetteCoupling := Empty.elim
  hop := hop
  hopCoupling := ε

variable (W) in
/-- The parity of the fermions at a vertex. -/
def siteParity (v : V) : Module.End ℂ (SiteSpace W v) :=
  siteMap FermionFock.parity 1

omit [Fintype V] in
theorem siteParity_mem_invariants (v : V) :
    siteParity W v ∈ (staticMatter s₁ s₂ v).invariants :=
  Matter.rTensor_mem_invariants_withStatic _ _ (FermionFock.parity_mem_invariants _)

variable (W) in
/-- The hopping term `φ†_x φ_y` of the fermions, with the Jordan–Wigner strings. -/
def freeHop (x y : V) : Module.End ℂ (⨂[ℂ] v, SiteSpace W v) :=
  (matterSystem (numberMatter W)).jwCreation (siteParity W) x ⬝ᵥ
    (matterSystem (numberMatter W)).jwAnnihilation (siteParity W) y

theorem commute_numberPhase_freeHop (x y : V) : Commute (numberPhase W) (freeHop W x y) :=
  commute_gauge_jw_dotProduct (numberMatter W) (fun _ ↦
    Matter.rTensor_mem_invariants_withStatic _ _ (FermionFock.parity_mem_invariants _)) _ x y

theorem commute_constantGauge_freeHop (g : specialUnitaryGroup (Fin 2) ℂ) (x y : V) :
    Commute (constantGauge (staticMatter s₁ s₂) g) (freeHop W x y) :=
  commute_gauge_jw_dotProduct (staticMatter s₁ s₂) (siteParity_mem_invariants s₁ s₂) g x y

theorem commute_siteEnd_freeHop (v : V) (B : Module.End ℂ (W v)) (x y : V) :
    Commute (siteEnd v (siteMap 1 B)) (freeHop W x y) := by
  have h1 : ∀ s, Commute (siteEnd v (siteMap 1 B))
      ((matterSystem (numberMatter W)).jwStringOn (siteParity W) s) := fun s ↦
    ((matterSystem (numberMatter W)).commute_jwStringOn_matterEmb_of_commute _ (by
      rw [siteParity, Commute, SemiconjBy, siteMap_mul_siteMap, siteMap_mul_siteMap, one_mul,
        mul_one, one_mul, mul_one])).symm
  rw [freeHop, dotProduct]
  exact Commute.sum_right _ _ _ fun a _ ↦
    ((h1 _).mul_right (commute_siteEnd_siteMap v x (FermionFock.cdag a) B)).mul_right
      ((h1 _).mul_right (commute_siteEnd_siteMap v y (FermionFock.c a) B))

theorem commute_numberPhase_treeHamiltonian :
    Commute (treeHamiltonian T (staticCouplings s₁ s₂ g2 m hop ε) (siteParity W)
      (totalCharge s₁ s₂) (fun _ ↦ g2 / 2) spinBasis) (numberPhase W) := by
  have hQ : ∀ v a, Commute (numberPhase W) (siteEnd v (totalCharge s₁ s₂ v (spinBasis a))) :=
    fun v a ↦ commute_numberPhase_siteEnd (Subalgebra.add_mem _
      (Matter.rTensor_mem_invariants_withStatic _ _ (oneBody_mem_invariants _))
      (lTensor_mem_invariants v (staticCharge s₁ s₂ v (spinBasis a))))
  have hE : ∀ e a, Commute (numberPhase W)
      (∑ v, ((T.path v).flow e : ℂ) • siteEnd v (totalCharge s₁ s₂ v (spinBasis a))) :=
    fun e a ↦ Commute.sum_right _ _ _ fun v _ ↦ (hQ v a).smul_right _
  refine Commute.symm ?_
  rw [treeHamiltonian, treeElectric]
  refine Commute.add_right (Commute.sum_right _ _ _ fun e _ ↦ (Commute.sum_right _ _ _ fun a _ ↦
    (hE e a).mul_right (hE e a)).smul_right _) (Commute.add_right (Commute.sum_right _ _ _
      fun v _ ↦ commute_numberPhase_siteEnd ?_) (Commute.add_right
        ((Commute.one_right _).smul_right _) (Commute.sum_right _ _ _ fun h _ ↦
          (commute_numberPhase_freeHop _ _).smul_right _)))
  exact Subalgebra.smul_mem _
    (Matter.rTensor_mem_invariants_withStatic _ _ (oneBody_mem_invariants _)) _

variable (hv : v₁ ≠ v₂) (hT : ∀ e, e ∈ T.links)

/-- **The Hamiltonian of the fermions with two static charges in the new frame**,
`V₂ V₁ H_Θ V₁⁻¹ V₂⁻¹`. -/
def staticDecoupled : Module.End ℂ (⨂[ℂ] v, SiteSpace W v) :=
  decoupledHamiltonian T (staticCouplings s₁ s₂ g2 m hop ε) (siteParity W) (totalCharge s₁ s₂)
    (fun _ ↦ g2 / 2) spinBasis (staticSpins s₁ s₂ hv)

include hT in
/-- **`σ₁^x` commutes with the Hamiltonian in the new frame**, for fermions of `SU(2)` on a tree
with two static charges. Source: arXiv:1805.05190v2, lines 374–378. -/
theorem commute_staticDecoupled_σ₁ : Commute (staticDecoupled s₁ s₂ T g2 m hop ε hv)
    (siteEnd v₁ (siteMap 1 (s₁ (pauli 0)))) :=
  commute_decoupled_σ₁ T (fun v ↦ (isCharge_staticMatter s₁ s₂ v).isRegularRep)
    (isCharge_staticMatter s₁ s₂) isColourBasis_spinBasis (fun _ ↦ rfl)
    (siteParity_mem_invariants s₁ s₂) hT (S := staticSpins s₁ s₂ hv) rfl
    (commute_numberPhase_treeHamiltonian s₁ s₂ T g2 m hop ε)

set_option maxRecDepth 2000 in
include hT in
/-- **`σ₂^z` commutes with the Hamiltonian in the new frame** on the states with an even number of
fermions, `(-1)^𝒩 χ = (i^𝒩)² χ = χ`. Source: arXiv:1805.05190v2, lines 403–412. -/
theorem staticDecoupled_σ₂ {χ : ⨂[ℂ] v, SiteSpace W v}
    (hχ : numberPhase W (numberPhase W χ) = χ) :
    staticDecoupled s₁ s₂ T g2 m hop ε hv (siteEnd v₂ (siteMap 1 (s₂ (pauli 2))) χ) =
      siteEnd v₂ (siteMap 1 (s₂ (pauli 2))) (staticDecoupled s₁ s₂ T g2 m hop ε hv χ) := by
  have hS : (staticSpins s₁ s₂ hv).U = constantGauge (staticMatter s₁ s₂) := rfl
  have h : (staticSpins s₁ s₂ hv).U fullTurn χ = χ := by
    rw [hS, ← numberPhase_mul_self s₁ s₂ hv, mul_apply_eq_comp, hχ]
  have h' := decoupled_σ₂ T (fun v ↦ (isCharge_staticMatter s₁ s₂ v).isRegularRep)
    (isCharge_staticMatter s₁ s₂) isColourBasis_spinBasis
    (K := staticCouplings s₁ s₂ g2 m hop ε) (τ := siteParity W) (Q := totalCharge s₁ s₂)
    (t := spinBasis) (c := fun _ ↦ g2 / 2) (fun _ ↦ rfl)
    (siteParity_mem_invariants s₁ s₂) hT hS h
  have hσ : (staticSpins s₁ s₂ hv).σ₂ (pauli 2) = siteEnd v₂ (siteMap 1 (s₂ (pauli 2))) := rfl
  rw [staticDecoupled, ← hσ]
  exact h'

/-! ### The final form of the Hamiltonian -/

/-- The length `Σ_e (flow_v(e) - flow_w(e))²` of the path of the tree from `v` to `w`; on the chain
it is `|v - w|` (`LGT.YangMills.sum_flow_sub_sq_chainTree`). -/
def treeDistance (v w : V) : ℂ :=
  ∑ e, (((T.path v).flow e : ℂ) - ((T.path w).flow e : ℂ)) ^ 2

variable (W) in
/-- The part of the Hamiltonian without the static charges:
`-(g²/4) Σ_{v,w} d(v,w) Q_v · Q_w + Σ_v m_v φ†_v φ_v + Σ_h ε_h φ†_x φ_y`. -/
def dynamicHamiltonian : Module.End ℂ (⨂[ℂ] v, SiteSpace W v) :=
  -(g2 / 4) • ∑ v, ∑ w, treeDistance T v w • ∑ a, spinCharge W v a * spinCharge W w a +
    (∑ v, m v • siteEnd v (siteMap (FermionFock.oneBody 1) 1) +
      ∑ h, ε h • freeHop W (hop h).1 (hop h).2.1)

variable (W) in
/-- The potential `-(g²/4) Σ_w d(v,w) Q_w^a` of the fermions at the vertex `v`. -/
def staticPotential (v : V) (a : Fin 3) : Module.End ℂ (⨂[ℂ] v, SiteSpace W v) :=
  -(g2 / 4) • ∑ w, treeDistance T v w • spinCharge W w a

theorem siteEnd_totalCharge (v : V) (a : Fin 3) :
    siteEnd v (totalCharge s₁ s₂ v (spinBasis a)) = spinCharge W v a +
      ((if v = v₁ then (1 / 2 : ℂ) else 0) • (staticSpins s₁ s₂ hv).σ₁ (pauli a) +
        (if v = v₂ then (1 / 2 : ℂ) else 0) • (staticSpins s₁ s₂ hv).σ₂ (pauli a)) := by
  have h : siteEnd v (totalCharge s₁ s₂ v (spinBasis a)) = spinCharge W v a +
      siteEnd v (siteMap 1 (staticCharge s₁ s₂ v (spinBasis a))) := map_add (siteEnd v) _ _
  rw [h]
  congr 1
  by_cases h₂ : v = v₂
  · subst h₂
    rw [ite_eq_right hv.symm, ite_eq_left rfl, zero_smul, zero_add, staticCharge,
      Function.update_self, ← map_smul]
    rfl
  · rw [ite_eq_right h₂, zero_smul, add_zero]
    by_cases h₁ : v = v₁
    · subst h₁
      rw [ite_eq_left rfl, staticCharge, Function.update_of_ne h₂, Function.update_self, ← map_smul]
      rfl
    · rw [ite_eq_right h₁, zero_smul, staticCharge, Function.update_of_ne h₂,
        Function.update_of_ne h₁]
      exact (congrArg (siteEnd v) (LinearMap.lTensor_zero _)).trans (map_zero _)

omit [LinearOrder V] [Fintype V] in
theorem treeDistance_comm (v w : V) : treeDistance T v w = treeDistance T w v :=
  Finset.sum_congr rfl fun _ _ ↦ by ring

omit [LinearOrder V] [Fintype V] in
theorem treeDistance_self (v : V) : treeDistance T v v = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ by rw [sub_self, zero_pow two_ne_zero]

/-- On the states without total charge the Hamiltonian that remains after the elimination of the
gauge field couples the static charges to the potential of the fermions and to each other. -/
theorem treeHamiltonian_static_apply {χ : ⨂[ℂ] v, SiteSpace W v}
    (hχ : χ ∈ matterInvariants (staticMatter s₁ s₂)) :
    treeHamiltonian T (staticCouplings s₁ s₂ g2 m hop ε) (siteParity W) (totalCharge s₁ s₂)
        (fun _ ↦ g2 / 2) spinBasis χ =
      (dynamicHamiltonian W T g2 m hop ε +
        ∑ a, (staticSpins s₁ s₂ hv).σ₁ (pauli a) * staticPotential W T g2 v₁ a +
        ∑ a, (staticSpins s₁ s₂ hv).σ₂ (pauli a) * staticPotential W T g2 v₂ a +
        (-(g2 / 8) * treeDistance T v₁ v₂) •
          ∑ a, (staticSpins s₁ s₂ hv).σ₁ (pauli a) * (staticSpins s₁ s₂ hv).σ₂ (pauli a)) χ := by
  have h1 : treeElectric T (totalCharge s₁ s₂) (fun _ ↦ g2 / 2) spinBasis χ =
      (-(g2 / 4) • ∑ v, ∑ w, treeDistance T v w •
        ∑ a, siteEnd v (totalCharge s₁ s₂ v (spinBasis a)) *
          siteEnd w (totalCharge s₁ s₂ w (spinBasis a))) χ := by
    rw [treeElectric_apply_eq_coulomb T (isCharge_staticMatter s₁ s₂) _ _ hχ]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply (Finset.univ : Finset V),
      ← Finset.mul_sum, Finset.smul_sum (s := (Finset.univ : Finset V)), smul_smul]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    congr 1
    rw [treeDistance]
    ring
  have h2 := sum_charge_split (staticSpins s₁ s₂ hv) (isVector_spinCharge s₁ s₂ hv)
    (treeDistance_comm T) (treeDistance_self T) v₁ v₂
  simp only [← siteEnd_totalCharge s₁ s₂ hv] at h2
  rw [h2] at h1
  rw [treeHamiltonian, LinearMap.add_apply, h1, ← LinearMap.add_apply]
  refine LinearMap.congr_fun ?_ χ
  have h3 : ∑ v, siteEnd v ((staticCouplings s₁ s₂ g2 m hop ε).mass v) =
      ∑ v, m v • siteEnd v (siteMap (FermionFock.oneBody 1) (1 : Module.End ℂ (W v))) :=
    Finset.sum_congr rfl fun v _ ↦ map_smul (siteEnd v) _ _
  rw [h3, dynamicHamiltonian]
  simp only [staticPotential, mul_smul_comm, ← Finset.smul_sum, Finset.univ_eq_empty,
    Finset.sum_empty, zero_mul, zero_smul, zero_add]
  change _ + (_ + ∑ h, ε h • freeHop W (hop h).1 (hop h).2.1) = _
  module

/-- The operators of the static charges commute with the part of the Hamiltonian without them. -/
theorem commute_siteEnd_dynamicHamiltonian (v : V) (B : Module.End ℂ (W v)) :
    Commute (siteEnd v (siteMap 1 B)) (dynamicHamiltonian W T g2 m hop ε) := by
  rw [dynamicHamiltonian]
  exact ((Commute.sum_right _ _ _ fun x _ ↦ Commute.sum_right _ _ _ fun y _ ↦
    (Commute.sum_right _ _ _ fun a _ ↦ (commute_siteEnd_siteMap v x _ B).mul_right
      (commute_siteEnd_siteMap v y _ B)).smul_right _).smul_right _).add_right
    ((Commute.sum_right _ _ _ fun x _ ↦ (commute_siteEnd_siteMap v x _ B).smul_right _).add_right
      (Commute.sum_right _ _ _ fun h _ ↦ (commute_siteEnd_freeHop v B _ _).smul_right _))

/-- The part of the Hamiltonian without the static charges is invariant under `P_a`. -/
theorem commute_parity_dynamicHamiltonian (a : Fin 3) :
    Commute ((staticSpins s₁ s₂ hv).parity a) (dynamicHamiltonian W T g2 m hop ε) := by
  rw [dynamicHamiltonian]
  refine ((Commute.sum_right _ _ _ fun x _ ↦ Commute.sum_right _ _ _ fun y _ ↦
    ((isVector_spinCharge s₁ s₂ hv x).commute_parity_dot
      (isVector_spinCharge s₁ s₂ hv y) a).smul_right _).smul_right _).add_right
    ((Commute.sum_right _ _ _ fun x _ ↦ Commute.smul_right ?_ _).add_right
      (Commute.sum_right _ _ _ fun h _ ↦ Commute.smul_right ?_ _))
  · refine (staticSpins s₁ s₂ hv).commute_parity ?_ (fun g ↦ ?_)
      (fun _ ↦ commute_siteEnd_siteMap _ _ _ _) (fun _ ↦ commute_siteEnd_siteMap _ _ _ _) a
    · exact commute_numberPhase_siteEnd
        (Matter.rTensor_mem_invariants_withStatic _ _ (oneBody_mem_invariants _))
    · exact commute_of_conjAlgEquiv_apply_eq (𝕜 := ℂ)
        ((matterSystem (staticMatter s₁ s₂)).conj_gauge_matterEmb_of_mem_invariants (fun _ ↦ g) x
          (Matter.rTensor_mem_invariants_withStatic _ _ (FermionFock.oneBody_one_mem_invariants _)))
  · exact (staticSpins s₁ s₂ hv).commute_parity (commute_numberPhase_freeHop _ _)
      (fun g ↦ commute_constantGauge_freeHop s₁ s₂ g _ _) (fun _ ↦ commute_siteEnd_freeHop _ _ _ _)
      (fun _ ↦ commute_siteEnd_freeHop _ _ _ _) a

/-- **The final form of the Hamiltonian** of the fermions of `SU(2)` with two static charges, on
every tree: on the states `V₂ V₁ χ`, with `χ` a state without total charge, the Hamiltonian in the
new frame is `LGT.TwoSpins.decoupledForm`, in which the static charges enter through `σ₁^x` and
`σ₂^z` alone. On the chain the distance `d` is `|v - w|`, that is `V_{v,w} = -d(v,w)/2`.
Source: arXiv:1805.05190v2, `HSU2dec`, lines 413–421. -/
theorem staticDecoupled_apply {χ : ⨂[ℂ] v, SiteSpace W v}
    (hχ : χ ∈ matterInvariants (staticMatter s₁ s₂)) :
    staticDecoupled s₁ s₂ T g2 m hop ε hv ((staticSpins s₁ s₂ hv).decoupling.val χ) =
      (staticSpins s₁ s₂ hv).decoupledForm (dynamicHamiltonian W T g2 m hop ε)
        (staticPotential W T g2 v₁) (staticPotential W T g2 v₂)
        (-(g2 / 8) * treeDistance T v₁ v₂) ((staticSpins s₁ s₂ hv).decoupling.val χ) := by
  set S := staticSpins s₁ s₂ hv with hS
  have key : ∀ B : Module.End ℂ (⨂[ℂ] v, SiteSpace W v),
      conjAlgEquiv ℂ S.decoupling B (S.decoupling.val χ) = S.decoupling.val (B χ) := fun B ↦ by
    rw [conjAlgEquiv_apply, ← mul_apply_eq_comp, Units.inv_mul_cancel_right,
      mul_apply_eq_comp]
  have h1 : S.even (S.decoupling.val χ) = (2 : ℂ) • S.decoupling.val χ := by
    rw [TwoSpins.even, LinearMap.add_apply, one_apply_eq_self,
      U_fullTurn_decoupling_apply (S := S) rfl hχ, two_smul]
  have h2 := LinearMap.congr_fun (S.conj_decoupling_hamiltonian
    (fun _ ↦ commute_siteEnd_dynamicHamiltonian T g2 m hop ε v₁ _)
    (fun _ ↦ commute_siteEnd_dynamicHamiltonian T g2 m hop ε v₂ _)
    (commute_parity_dynamicHamiltonian s₁ s₂ T g2 m hop ε hv)
    (.sum_smul (isVector_spinCharge s₁ s₂ hv) (-(g2 / 4)) (treeDistance T v₁))
    (.sum_smul (isVector_spinCharge s₁ s₂ hv) (-(g2 / 4)) (treeDistance T v₂))
    (-(g2 / 8) * treeDistance T v₁ v₂)) (S.decoupling.val χ)
  rw [mul_apply_eq_comp, mul_apply_eq_comp, h1, map_smul, map_smul] at h2
  refine Eq.trans ?_ (smul_right_injective _ (two_ne_zero (α := ℂ)) h2)
  rw [staticDecoupled, decoupledHamiltonian, key, key,
    treeHamiltonian_static_apply s₁ s₂ T g2 m hop ε hv hχ]
  rfl

/-- On the open chain the distance is `|v - w|`. -/
theorem treeDistance_chainTree {L : ℕ} (v w : Fin (L + 1)) :
    treeDistance (Schwinger.chainTree L) v w = (((v : ℤ) - w).natAbs : ℂ) :=
  sum_flow_sub_sq_chainTree v w

end Hamiltonian

end YangMills

end LGT

end
