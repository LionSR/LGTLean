/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionSites
import LGTLean.Models.YangMills.MatterSitesSymmetry
import LGTLean.Realization.SignExtensionLink

/-!
# Fermions and an auxiliary `ℤ₂` gauge field: the operators of the enlarged theory

Let `G` be a compact group without an element that acts as the parity of the fermions, such as
`SU(3)`. In the theory of `G × ℤ₂` with the link variable `s D(g)` and with matter on which
`(1, -1)` acts as `σ_v τ_v`, `τ_v` the parity of the fermions and `σ_v = ±1` constants
(`LGT.YangMills.MatterSites.signMatter`), the element `(1, -1)` does
(`LGT.YangMills.MatterSites.isFermionic_signMatter`). This is the auxiliary field of
arXiv:1805.05347, see `LGTLean/Gauge/Z2Extension.lean`; here it is used on the configurations of an
eigenbasis of the links.

A configuration of the enlarged theory is one of `G` and a value `ε_s ∈ {0, 1}` at every site, the
state of the qubit of a link; at the vertices it is idle. An operator `A'` of the enlarged theory
**covers** an operator `A` with the shift `δ` of the links and the change `π` of the parities of the
vertices (`LGT.YangMills.MatterSites.Covers`) if `A' |k, ε⟩ = (A |k⟩) ⊗ |ε + δ⟩` and
`P_v A = (-1)^{π_v} A P_v`. This is closed under products and sums, and holds for

* the Wilson lines (`LGT.YangMills.MatterSites.covers_wilsonLine`) and the hopping terms
  (`LGT.YangMills.MatterSites.covers_fermionHopping`), with the links of the path as the shift;
* the gauge transformations by `(g, 1)`, without shift (`LGT.YangMills.MatterSites.covers_gauge`).
-/

open ManyBody LGT.LocalCutoff
open scoped Matrix TensorProduct lp

noncomputable section

namespace LGT

/-- A multiple by a sign of a string element is a string element. -/
theorem Matter.IsJWString.smul_sign {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {A : Type*} [Ring A] [Algebra ℂ A] {m : Matter D A} {τ : A}
    (h : m.IsJWString τ) {c : ℂ} (hc : c * c = 1) : m.IsJWString (c • τ) where
  mul_self := by rw [smul_mul_smul_comm, hc, one_smul, h.mul_self]
  mem_invariants := m.invariants.smul_mem h.mem_invariants c
  anticomm_ψ a := by rw [smul_mul_assoc, h.anticomm_ψ, mul_smul_comm, smul_neg]
  anticomm_ψdag a := by rw [smul_mul_assoc, h.anticomm_ψdag, mul_smul_comm, smul_neg]

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### The signs -/

/-- The sign `(-1)^a`. -/
def bitSign (a : Bool) : ℂ := if a then -1 else 1

theorem bitSign_xor (a a' : Bool) : bitSign (xor a a') = bitSign a * bitSign a' := by
  cases a <;> cases a' <;> simp [bitSign]

theorem bitSign_mul_self (a : Bool) : bitSign a * bitSign a = 1 := by
  cases a <;> simp [bitSign]

/-! ### The matter -/

section Matter

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V : Type*}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm}
  (hτ : ∀ v, (matter v).IsJWString (τ v)) {σ : V → ℂ} (hσ : ∀ v, σ v * σ v = 1)

/-- **The matter of the enlarged theory**: `(g, s)` acts by `Θ_g (σ_v τ_v)^s`. -/
def signMatter (v : V) : Matter (z2Rep D) (Module.End ℂ Mm) :=
  (matter v).z2Extension ((hτ v).smul_sign (hσ v))

theorem signMatter_charge_one (v : V) (g : G) :
    ((signMatter hτ hσ v).charge (g, 1)).val = ((matter v).charge g).val := by
  rw [signMatter, Matter.coe_z2Extension_charge, map_one, Units.val_one, mul_one]

theorem signMatter_charge_neg_one (v : V) :
    ((signMatter hτ hσ v).charge (1, -1)).val = σ v • τ v :=
  Matter.z2Extension_charge_one_neg_one _

theorem isJWString_signMatter (v : V) : (signMatter hτ hσ v).IsJWString (τ v) := by
  have h1 := ((hτ v).smul_sign (hσ v)).z2Extension.smul_sign (hσ v)
  rw [smul_smul, hσ, one_smul] at h1
  exact h1

/-- **The enlarged matter is unitary.** -/
theorem isUnitaryMatter_signMatter {bm : Module.Basis m ℂ Mm}
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) (hτa : ∀ v, IsAdjoint bm (τ v) (τ v))
    (hσr : ∀ v, star (σ v) = σ v) (v : V) : IsUnitaryMatter bm (signMatter hτ hσ v) where
  charge x := by
    have h1 : IsAdjoint bm ((signMatter hτ hσ v).charge (x.1, 1)).val
        ((signMatter hτ hσ v).charge (x.1⁻¹, 1)).val := by
      rw [signMatter_charge_one, signMatter_charge_one]
      exact (hM v).charge x.1
    have h2 : IsAdjoint bm ((signMatter hτ hσ v).charge (1, -1)).val
        ((signMatter hτ hσ v).charge (1, -1)).val := by
      rw [signMatter_charge_neg_one]
      have h3 := (hτa v).smul (σ v)
      rwa [hσr] at h3
    rcases eq_mul_sign x with hx | hx <;> rw [hx]
    · simpa using h1
    · rw [show ((x.1, 1) * (1, -1) : G × ℤˣ)⁻¹ = (1, -1) * (x.1⁻¹, 1) by simp, map_mul, map_mul,
        Units.val_mul, Units.val_mul]
      exact h1.mul h2
  annihilation := (hM v).annihilation
  creation := (hM v).creation

/-- **In the enlarged theory the element `(1, -1)` acts as the parity of the fermions.** -/
theorem isFermionic_signMatter {bm : Module.Basis m ℂ Mm} (hcar : ∀ v, (matter v).IsCAR)
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) (hτa : ∀ v, IsAdjoint bm (τ v) (τ v)) :
    IsFermionic bm (signMatter hτ hσ) τ (1, -1) σ where
  mem_center := Subgroup.mem_center_iff.2 fun x ↦ Prod.ext (by simp) (by simp [mul_comm])
  mul_self := one_neg_one_mul_self
  neg_one := z2Rep_one_neg_one D
  charge := signMatter_charge_neg_one hτ hσ
  sign_mul_self := hσ
  string := isJWString_signMatter hτ hσ
  car v := ⟨(hcar v).ψ_ψ, (hcar v).ψdag_ψdag, (hcar v).ψ_ψdag⟩
  isAdjoint v a := ((hM v).annihilation a).isAdjoint
  isAdjoint_string := hτa

end Matter

/-! ### The configurations -/

section Config

variable {κ m V E : Type*}

/-- The bits of the sites: `ε` on the links and zero at the vertices. -/
def siteBit (V : Type*) (ε : E → Bool) : E ⊕ V → Bool := Sum.elim ε fun _ ↦ false

/-- **The configuration `(k, ε)`** of the enlarged theory. -/
def addSign (ε : E → Bool) : (E ⊕ V → κ × m) ↪ (E ⊕ V → (κ × Bool) × m) where
  toFun k s := (((k s).1, siteBit V ε s), (k s).2)
  inj' k k' h := funext fun s ↦ by
    have h1 := congrFun h s
    simp only [Prod.mk.injEq] at h1
    exact Prod.ext h1.1.1 h1.2

theorem addSign_apply (ε : E → Bool) (k : E ⊕ V → κ × m) (s : E ⊕ V) :
    addSign ε k s = (((k s).1, siteBit V ε s), (k s).2) :=
  rfl

variable (κ m V) in
/-- `|k⟩ ↦ |k, ε⟩` on the finitely supported functions. -/
def addSignEnd (ε : E → Bool) :
    ((E ⊕ V → κ × m) →₀ ℂ) →ₗ[ℂ] ((E ⊕ V → (κ × Bool) × m) →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (addSign ε)

theorem addSignEnd_basis (ε : E → Bool) (k : E ⊕ V → κ × m) :
    addSignEnd κ m V ε (configBasisL2 (E ⊕ V) (κ × m) k) =
      configBasisL2 (E ⊕ V) ((κ × Bool) × m) (addSign ε k) := by
  rw [configBasisL2_apply, configBasisL2_apply]
  exact Finsupp.mapDomain_single

/-- The sum of two sets of links modulo two. -/
def addBits (ε δ : E → Bool) : E → Bool := fun e ↦ xor (ε e) (δ e)

theorem addBits_assoc (ε δ δ' : E → Bool) :
    addBits (addBits ε δ') δ = addBits ε (addBits δ δ') :=
  funext fun e ↦ by simp only [addBits]; cases ε e <;> cases δ e <;> cases δ' e <;> rfl

theorem addBits_zero (ε : E → Bool) : addBits ε (fun _ ↦ false) = ε :=
  funext fun _ ↦ Bool.xor_false _

/-- **`A'` covers `A`** with the shift `δ` of the links and the change `π` of the parities `P_v`. -/
structure Covers (P : V → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))
    (A' : Module.End ℂ ((E ⊕ V → (κ × Bool) × m) →₀ ℂ))
    (A : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) (δ : E → Bool) (π : V → Bool) : Prop where
  /-- `A' |k, ε⟩ = (A |k⟩) ⊗ |ε + δ⟩`. -/
  map : ∀ ε x, A' (addSignEnd κ m V ε x) = addSignEnd κ m V (addBits ε δ) (A x)
  /-- `A` changes the parities by `π`. -/
  parity : ∀ v, P v * A = bitSign (π v) • (A * P v)

namespace Covers

variable {P : V → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
  {A' B' : Module.End ℂ ((E ⊕ V → (κ × Bool) × m) →₀ ℂ)}
  {A B : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {δ δ' : E → Bool} {π π' : V → Bool}

theorem mul (hA : Covers P A' A δ π) (hB : Covers P B' B δ' π') :
    Covers P (A' * B') (A * B) (addBits δ δ') (fun v ↦ xor (π v) (π' v)) where
  map ε x := by
    rw [mul_apply_eq_comp, hB.map, hA.map, addBits_assoc]
    rfl
  parity v := by
    rw [← mul_assoc, hA.parity, smul_mul_assoc, mul_assoc, hB.parity, mul_smul_comm, smul_smul,
      bitSign_xor, mul_assoc]

theorem one : Covers P 1 1 (fun _ ↦ false) (fun _ ↦ false) where
  map ε x := by rw [addBits_zero]; rfl
  parity v := by rw [mul_one, one_mul]; exact (one_smul ℂ _).symm

theorem smul (hA : Covers P A' A δ π) (z : ℂ) : Covers P (z • A') (z • A) δ π where
  map ε x := by rw [LinearMap.smul_apply, hA.map, LinearMap.smul_apply, map_smul]
  parity v := by rw [mul_smul_comm, hA.parity, smul_mul_assoc, smul_comm]

theorem add (hA : Covers P A' A δ π) (hB : Covers P B' B δ π) :
    Covers P (A' + B') (A + B) δ π where
  map ε x := by rw [LinearMap.add_apply, hA.map, hB.map, LinearMap.add_apply, map_add]
  parity v := by rw [mul_add, hA.parity, hB.parity, add_mul, smul_add]

theorem zero : Covers P 0 0 δ π where
  map ε x := by simp
  parity v := by simp

theorem sum {ι : Type*} (s : Finset ι) {A' : ι → Module.End ℂ ((E ⊕ V → (κ × Bool) × m) →₀ ℂ)}
    {A : ι → Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} (h : ∀ i ∈ s, Covers P (A' i) (A i) δ π) :
    Covers P (∑ i ∈ s, A' i) (∑ i ∈ s, A i) δ π := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

end Covers

end Config

/-! ### Products over the sites -/

section Product

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [Fintype V]
  [Fintype E] (h : HasSign D) (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)

/-- An operator `F'` on the states of a site of the enlarged theory covers `F` with the shift
`δ`. -/
def SiteCovers (F' : Module.End ℂ (Space (z2Rep D) ⊗[ℂ] Mm)) (F : Module.End ℂ (Space D ⊗[ℂ] Mm))
    (δ : Bool) : Prop :=
  ∀ (x y : κ × m) (ε ε' : Bool),
    ((signBasis h b).tensorProduct bm).repr
        (F' ((signBasis h b).tensorProduct bm ((x.1, ε), x.2))) ((y.1, ε'), y.2) =
      if ε' = xor ε δ then (b.tensorProduct bm).repr (F (b.tensorProduct bm x)) y else 0

variable {h b bm}

theorem siteCovers_rTensor {A' : Module.End ℂ (Space (z2Rep D))} {A : Module.End ℂ (Space D)}
    {δ : Bool} (hA : IsSignCover h A' A δ) :
    SiteCovers h b bm (A'.rTensor Mm) (A.rTensor Mm) δ := fun x y ε ε' ↦ by
  rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, hA.repr, Module.Basis.tensorProduct_apply,
    LinearMap.rTensor_tmul, Module.Basis.tensorProduct_repr_tmul_apply]
  split_ifs
  · rfl
  · exact smul_zero _

theorem siteCovers_lTensor (B : Module.End ℂ Mm) :
    SiteCovers h b bm (B.lTensor (Space (z2Rep D))) (B.lTensor (Space D)) false :=
  fun x y ε ε' ↦ by
  classical
  rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul,
    Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.tensorProduct_apply,
    LinearMap.lTensor_tmul, Module.Basis.tensorProduct_repr_tmul_apply, Module.Basis.repr_self,
    Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply, Bool.xor_false]
  by_cases h1 : ε' = ε
  · subst h1
    simp
  · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (Prod.mk.inj h2).2.symm)]
    exact smul_zero _

/-- **A product over the sites covers the product** if its factors do. -/
theorem covers_map_of_isSiteProduct {X' : Module.End ℂ ((E ⊕ V → (κ × Bool) × m) →₀ ℂ)}
    {X : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)}
    {F' : E ⊕ V → Module.End ℂ (Space (z2Rep D) ⊗[ℂ] Mm)}
    {F : E ⊕ V → Module.End ℂ (Space D ⊗[ℂ] Mm)}
    (hX' : IsSiteProduct ((signBasis h b).tensorProduct bm) X' F')
    (hX : IsSiteProduct (b.tensorProduct bm) X F) {δ : E → Bool}
    (hF : ∀ s, SiteCovers h b bm (F' s) (F s) (siteBit V δ s)) (ε : E → Bool)
    (x : (E ⊕ V → κ × m) →₀ ℂ) :
    X' (addSignEnd κ m V ε x) = addSignEnd κ m V (addBits ε δ) (X x) := by
  classical
  have h1 : X' ∘ₗ addSignEnd κ m V ε = addSignEnd κ m V (addBits ε δ) ∘ₗ X := by
    refine (configBasisL2 (E ⊕ V) (κ × m)).ext fun k ↦
      (configBasisL2 (E ⊕ V) ((κ × Bool) × m)).repr.injective (Finsupp.ext fun j ↦ ?_)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, addSignEnd_basis, hX']
    -- the coefficients of the right side
    have hb : ∀ s, siteBit V (addBits ε δ) s = xor (siteBit V ε s) (siteBit V δ s) := by
      rintro (e | v) <;> rfl
    have h2 : (configBasisL2 (E ⊕ V) ((κ × Bool) × m)).repr
        (addSignEnd κ m V (addBits ε δ) (X (configBasisL2 (E ⊕ V) (κ × m) k))) j =
        if ∀ s, (j s).1.2 = siteBit V (addBits ε δ) s then
          (configBasisL2 (E ⊕ V) (κ × m)).repr (X (configBasisL2 (E ⊕ V) (κ × m) k))
            (fun s ↦ ((j s).1.1, (j s).2)) else 0 := by
      change (Finsupp.mapDomain (addSign (addBits ε δ))
        (X (configBasisL2 (E ⊕ V) (κ × m) k))) j = _
      split_ifs with h3
      · have h4 : j = addSign (addBits ε δ) (fun s ↦ ((j s).1.1, (j s).2)) := funext fun s ↦ by
          rw [addSign_apply, ← h3 s]
        conv_lhs => rw [h4]
        exact Finsupp.mapDomain_apply_of_injective (addSign _).injective _ _
      · refine Finsupp.mapDomain_of_notMem_range _ _ ?_
        rintro ⟨k', rfl⟩
        exact h3 fun s ↦ rfl
    rw [h2]
    simp only [addSign_apply]
    have h5 : ∀ s, ((signBasis h b).tensorProduct bm).repr (F' s
        (((signBasis h b).tensorProduct bm) (((k s).1, siteBit V ε s), (k s).2))) (j s) =
        if (j s).1.2 = xor (siteBit V ε s) (siteBit V δ s) then
          (b.tensorProduct bm).repr (F s (b.tensorProduct bm (k s))) ((j s).1.1, (j s).2) else 0 :=
      fun s ↦ hF s (k s) ((j s).1.1, (j s).2) _ _
    rw [Finset.prod_congr rfl fun s _ ↦ h5 s]
    split_ifs with h3
    · rw [hX]
      exact Finset.prod_congr rfl fun s _ ↦ ite_eq_left ((h3 s).trans (hb s))
    · obtain ⟨s, hs⟩ := not_forall.1 h3
      exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right (by rwa [← hb]))
  exact LinearMap.congr_fun h1 x

end Product

/-! ### The operators of the theory -/

section Operators

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {h : HasSign D} {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}
  {τ : V → Module.End ℂ Mm} (hτ : ∀ v, (matter v).IsJWString (τ v)) {σ : V → ℂ}
  (hσ : ∀ v, σ v * σ v = 1)

local notation "𝐏" => fun v ↦ matterAlg E b bm v (τ v)

local notation "𝐒" => siteSystem b bm Λ matter

local notation "𝐒'" => siteSystem (signBasis h b) bm Λ (signMatter hτ hσ)

/-- One link as a set of links. -/
def oneBit (e : E) : E → Bool := fun e' ↦ decide (e' = e)

omit [Fintype V] [Fintype E] in
theorem siteCovers_mulSingle {F' : Module.End ℂ (Space (z2Rep D) ⊗[ℂ] Mm)}
    {F : Module.End ℂ (Space D ⊗[ℂ] Mm)} {δ : Bool} (hF : SiteCovers h b bm F' F δ) (s t : E ⊕ V) :
    SiteCovers h b bm ((Pi.mulSingle s F' : E ⊕ V → _) t) ((Pi.mulSingle s F : E ⊕ V → _) t)
      (if t = s then δ else false) := by
  by_cases ht : t = s
  · subst ht
    simpa using hF
  · rw [Pi.mulSingle_eq_of_ne ht, Pi.mulSingle_eq_of_ne ht, ite_eq_right ht]
    have h1 := siteCovers_lTensor (h := h) (b := b) (bm := bm) 1
    rwa [show (1 : Module.End ℂ Mm).lTensor (Space (z2Rep D)) = 1 from LinearMap.lTensor_id _ _,
      show (1 : Module.End ℂ Mm).lTensor (Space D) = 1 from LinearMap.lTensor_id _ _] at h1

omit [Fintype V] [Fintype E] in
theorem linkAlg_eq_siteAction (e : E) (A : Module.End ℂ (Space D)) :
    linkAlg V b bm e A = siteAction (b.tensorProduct bm) (.inl e) (A.rTensor Mm) :=
  rfl

omit [Fintype V] [Fintype E] in
theorem matterAlg_eq_siteAction (v : V) (B : Module.End ℂ Mm) :
    matterAlg E b bm v B = siteAction (b.tensorProduct bm) (.inr v) (B.lTensor (Space D)) :=
  rfl

/-- An operator of a link. -/
theorem covers_linkAlg (e : E) {A' : Module.End ℂ (Space (z2Rep D))} {A : Module.End ℂ (Space D)}
    (hA : IsSignCover h A' A true) :
    Covers 𝐏 (linkAlg V (signBasis h b) bm e A') (linkAlg V b bm e A) (oneBit e)
      fun _ ↦ false where
  map := by
    rw [linkAlg_eq_siteAction, linkAlg_eq_siteAction]
    have h3 := IsSiteProduct.siteAction (B := (signBasis h b).tensorProduct bm) (.inl e : E ⊕ V)
      (A'.rTensor Mm)
    have h4 := IsSiteProduct.siteAction (B := b.tensorProduct bm) (.inl e : E ⊕ V) (A.rTensor Mm)
    refine covers_map_of_isSiteProduct h3 h4 fun s ↦ ?_
    have h1 := siteCovers_mulSingle (siteCovers_rTensor (b := b) (bm := bm) hA) (.inl e : E ⊕ V) s
    have h2 : siteBit V (oneBit e) s = if s = .inl e then true else false := by
      rcases s with e' | v
      · by_cases h2 : e' = e <;> simp [siteBit, oneBit, h2]
      · simp [siteBit]
    rw [h2]
    exact h1
  parity v := by
    rw [(commute_linkAlg_matterAlg b bm e v A (τ v)).eq]
    exact (one_smul ℂ _).symm

/-- An operator of the matter at a vertex. -/
theorem covers_matterAlg (v : V) {B : Module.End ℂ Mm} {a : Bool}
    (hB : τ v * B = bitSign a • (B * τ v)) :
    Covers 𝐏 (matterAlg E (signBasis h b) bm v B) (matterAlg E b bm v B) (fun _ ↦ false)
      fun w ↦ decide (w = v) && a where
  map := by
    rw [matterAlg_eq_siteAction, matterAlg_eq_siteAction]
    have h3 := IsSiteProduct.siteAction (B := (signBasis h b).tensorProduct bm) (.inr v : E ⊕ V)
      (B.lTensor (Space (z2Rep D)))
    have h4 := IsSiteProduct.siteAction (B := b.tensorProduct bm) (.inr v : E ⊕ V)
      (B.lTensor (Space D))
    refine covers_map_of_isSiteProduct h3 h4 fun s ↦ ?_
    have h1 := siteCovers_mulSingle (siteCovers_lTensor (h := h) (b := b) (bm := bm) B)
      (.inr v : E ⊕ V) s
    have h2 : siteBit V (fun _ : E ↦ false) s = if s = .inr v then false else false := by
      rcases s with e' | v <;> simp [siteBit]
    rw [h2]
    exact h1
  parity w := by
    by_cases hw : w = v
    · subst hw
      simp only [decide_true, Bool.true_and]
      rw [← map_mul, hB, map_smul, map_mul]
    · rw [(commute_matterAlg b bm hw (τ w) B).eq]
      simp [hw, bitSign]

/-- **The links of a path**, counted modulo two. -/
def pathBits : ∀ {x y : V}, Λ.Path x y → E → Bool
  | _, _, .nil _ => fun _ ↦ false
  | _, _, .forward e p => addBits (oneBit e) (pathBits p)
  | _, _, .backward e p => addBits (oneBit e) (pathBits p)

/-- **The Wilson lines of the enlarged theory** cover those of `G`, with the links of the path as
the shift. -/
theorem covers_wilsonLine {x y : V} (p : Λ.Path x y) : ∀ i j,
    Covers 𝐏 ((𝐒').wilsonLine p i j) ((𝐒).wilsonLine p i j) (pathBits p) fun _ ↦ false := by
  induction p with
  | nil v =>
    intro i j
    change Covers _ ((1 : Matrix n n _) i j) ((1 : Matrix n n _) i j) _ _
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      exact .one
    · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij]
      exact .zero
  | forward e p ih =>
    intro i j
    rw [GaugeSystem.wilsonLine_forward, GaugeSystem.wilsonLine_forward, Matrix.mul_apply,
      Matrix.mul_apply]
    exact .sum _ fun k _ ↦ (covers_linkAlg e (isSignCover_linkU h i k)).mul (ih k j)
  | backward e p ih =>
    intro i j
    rw [GaugeSystem.wilsonLine_backward, GaugeSystem.wilsonLine_backward, Matrix.mul_apply,
      Matrix.mul_apply]
    exact .sum _ fun k _ ↦ (covers_linkAlg e (isSignCover_linkUrev h i k)).mul (ih k j)

theorem covers_wilsonLoop {x : V} (p : Λ.Path x x) :
    Covers 𝐏 ((𝐒').wilsonLoop p) ((𝐒).wilsonLoop p) (pathBits p) fun _ ↦ false :=
  .sum _ fun i _ ↦ covers_wilsonLine hτ hσ p i i

theorem covers_jwStringOn (s : Finset V) :
    Covers 𝐏 ((𝐒').jwStringOn τ s) ((𝐒).jwStringOn τ s) (fun _ ↦ false) fun _ ↦ false := by
  induction s using Finset.induction_on with
  | empty =>
    rw [jwStringOn_empty, jwStringOn_empty]
    exact .one
  | insert v s hv ih =>
    rw [Finset.insert_eq, (𝐒').jwStringOn_union τ (Finset.disjoint_singleton_left.2 hv),
      (𝐒).jwStringOn_union τ (Finset.disjoint_singleton_left.2 hv), jwStringOn_singleton,
      jwStringOn_singleton]
    have h1 := covers_matterAlg (h := h) (b := b) (bm := bm) (E := E) (τ := τ) v (B := τ v)
      (a := false) (one_smul ℂ _).symm
    have h2 := h1.mul ih
    simp only [Bool.and_false, Bool.xor_false] at h2
    exact h2

/-- **The hopping terms of the enlarged theory** cover those of `G`: they change the parities at the
two ends of the path. -/
theorem covers_fermionHopping [LinearOrder V] {x y : V} (p : Λ.Path x y) :
    Covers 𝐏 ((𝐒').fermionHopping τ p) ((𝐒).fermionHopping τ p) (pathBits p)
      fun v ↦ xor (decide (v = x)) (decide (v = y)) := by
  have h1 : ∀ v a, Covers 𝐏 ((𝐒').jwAnnihilation τ v a) ((𝐒).jwAnnihilation τ v a)
      (fun _ ↦ false) fun w ↦ decide (w = v) := fun v a ↦ by
    have h2 := (covers_jwStringOn (h := h) (b := b) (bm := bm) (Λ := Λ) hτ hσ
      (Finset.univ.filter (· < v))).mul (covers_matterAlg (h := h) (b := b) (bm := bm) (E := E) v
        (B := (matter v).ψ a) (a := true) (by
          rw [(hτ v).anticomm_ψ]
          simp [bitSign]))
    simp only [Bool.false_xor, Bool.and_true] at h2
    exact h2
  have h3 : ∀ v a, Covers 𝐏 ((𝐒').jwCreation τ v a) ((𝐒).jwCreation τ v a)
      (fun _ ↦ false) fun w ↦ decide (w = v) := fun v a ↦ by
    have h2 := (covers_jwStringOn (h := h) (b := b) (bm := bm) (Λ := Λ) hτ hσ
      (Finset.univ.filter (· < v))).mul (covers_matterAlg (h := h) (b := b) (bm := bm) (E := E) v
        (B := (matter v).ψdag a) (a := true) (by
          rw [(hτ v).anticomm_ψdag]
          simp [bitSign]))
    simp only [Bool.false_xor, Bool.and_true] at h2
    exact h2
  refine .sum _ fun a _ ↦ ?_
  have h4 := (h3 x a).mul (Covers.sum Finset.univ fun c _ ↦
    (covers_wilsonLine (h := h) (b := b) (bm := bm) hτ hσ p a c).mul (h1 y c))
  have h5 : addBits (fun _ ↦ false) (addBits (pathBits p) fun _ ↦ false) = pathBits p :=
    funext fun e ↦ by simp [addBits]
  rw [h5] at h4
  simp only [Bool.false_xor] at h4
  exact h4

/-- **The gauge transformations by `(g, 1)`** cover those by `g`. -/
theorem covers_gauge (g : V → G) :
    Covers 𝐏 ((𝐒').gauge fun v ↦ (g v, 1)).val ((𝐒).gauge g).val (fun _ ↦ false)
      fun _ ↦ false where
  map := by
    refine covers_map_of_isSiteProduct (isSiteProduct_gauge _) (isSiteProduct_gauge g) fun s ↦ ?_
    rcases s with e | v
    · refine siteCovers_rTensor (δ := false) fun ε f ↦ ?_
      rw [mul_apply_eq_comp, isSignCover_rightHom h, isSignCover_leftHom h]
      simp only [Bool.xor_false]
      rfl
    · change SiteCovers h b bm
        (((signMatter hτ hσ v).charge (g v, 1)).val.lTensor (Space (z2Rep D))) _ _
      rw [signMatter_charge_one]
      exact siteCovers_lTensor _
  parity v := by
    have h1 := (𝐒).conj_gauge_matterEmb_of_mem_invariants g v (hτ v).mem_invariants
    rw [conjAlgEquiv_apply, Units.mul_inv_eq_iff_eq_mul] at h1
    exact h1.symm.trans (one_smul ℂ _).symm

/-- **The flux of the auxiliary field through a path**, the product of the operators `Z` of its
links, only shifts `ε` by the links of the path. -/
theorem covers_signProduct {x y : V} (p : Λ.Path x y) :
    Covers 𝐏 (p.steps.map fun s ↦ linkAlg V (signBasis h b) bm s.1
      (Algebra.lmul ℂ (Space (z2Rep D)) (signFun h))).prod 1 (pathBits p) fun _ ↦ false := by
  have h1 : ∀ e, Covers 𝐏 (linkAlg V (signBasis h b) bm e
      (Algebra.lmul ℂ (Space (z2Rep D)) (signFun h))) 1 (oneBit e) fun _ ↦ false := fun e ↦ by
    have h2 := covers_linkAlg (b := b) (bm := bm) (τ := τ) e (isSignCover_signFun h)
    rwa [map_one] at h2
  induction p with
  | nil v => exact .one
  | forward e p ih =>
    rw [Lattice.Path.steps, List.map_cons, List.prod_cons, ← one_mul (1 : Module.End ℂ _)]
    exact (h1 e).mul ih
  | backward e p ih =>
    rw [Lattice.Path.steps, List.map_cons, List.prod_cons, ← one_mul (1 : Module.End ℂ _)]
    exact (h1 e).mul ih

end Operators

end MatterSites

end YangMills

end LGT

end
