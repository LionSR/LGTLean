/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.MatterRotation
import LGTLean.Models.YangMills.FermionTranslation
import LGTLean.Models.YangMills.PatternEnergy
import LGTLean.Reduction.TwistedGroundState

/-!
# Position-dependent phases of the quarks with translations of the links by central elements

A lattice gauge theory with fermions, on the sites `E ⊕ V` of
`LGTLean/Models/YangMills/MatterSites.lean`. Let `N μ` be the number of the fermions in the state
`μ` of a vertex: the creation operators raise it by one, the annihilation operators lower it by one
and the gauge transformations preserve it (`LGT.YangMills.MatterSites.IsNumberedMatter`).

For phases `ζ_v` and central elements `z_e` of the gauge group **the twist**
(`LGT.YangMills.MatterSites.twist`) is the product of the operators `ζ_v^{n_v}` at the vertices and
of the translations of the links by `z_e`. As an operator on the square-summable functions
(`LGT.YangMills.MatterSites.twistL2`) it

* is unitary, with the adjoint given by the inverse parameters;
* commutes with the diagonal energy;
* preserves the physical states and the number of the fermions;
* if `z_e` acts as the scalar `χ_e⁻¹`, multiplies the hopping term `ψ†_x U_e ψ_y` by
  `ζ_x ζ_y⁻¹ χ_e` and the loop of a plaquette by the holonomy of `χ`, so that
  `W* T W + W T W* = (ω + ω⁻¹) T` for every term `T` and its phase `ω`
  (`LGT.YangMills.MatterSites.IsFermionMatter.conj_twistL2`).
-/

open ManyBody Matrix LGT.LocalCutoff LGT.FluxTail
open scoped InnerProductSpace TensorProduct lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-! ### The number of the fermions of a vertex -/

section Number

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V : Type*}

/-- **The number of the fermions** in the states of the basis `bm`: `ψ†` raises it by one, `ψ`
lowers it by one, and the gauge group preserves it. -/
structure IsNumberedMatter (bm : Module.Basis m ℂ Mm) (matter : V → Matter D (Module.End ℂ Mm))
    (N : m → ℕ) : Prop where
  creation : ∀ v a μ ν, bm.repr ((matter v).ψdag a (bm ν)) μ ≠ 0 → N μ = N ν + 1
  annihilation : ∀ v a μ ν, bm.repr ((matter v).ψ a (bm ν)) μ ≠ 0 → N ν = N μ + 1
  charge : ∀ v g μ ν, bm.repr (((matter v).charge g).val (bm ν)) μ ≠ 0 → N μ = N ν

variable (bm : Module.Basis m ℂ Mm) (N : m → ℕ)

/-- **The operator `ζ^n`** at a vertex, with the number `n` of the fermions. -/
def numberUnit (ζ : ℂˣ) : (Module.End ℂ Mm)ˣ where
  val := diagonalEnd bm fun μ ↦ (ζ : ℂ) ^ N μ
  inv := diagonalEnd bm fun μ ↦ ((ζ⁻¹ : ℂˣ) : ℂ) ^ N μ
  val_inv := bm.ext fun μ ↦ by
    rw [mul_apply_eq_comp, diagonalEnd_basis, map_smul, diagonalEnd_basis, smul_smul, ← mul_pow,
      Units.inv_mul, one_pow, one_smul]
    rfl
  inv_val := bm.ext fun μ ↦ by
    rw [mul_apply_eq_comp, diagonalEnd_basis, map_smul, diagonalEnd_basis, smul_smul, ← mul_pow,
      Units.mul_inv, one_pow, one_smul]
    rfl

theorem numberUnit_basis (ζ : ℂˣ) (μ : m) :
    (numberUnit bm N ζ).val (bm μ) = (ζ : ℂ) ^ N μ • bm μ :=
  diagonalEnd_basis _ _

theorem numberUnit_mul (ζ ζ' : ℂˣ) :
    numberUnit bm N (ζ * ζ') = numberUnit bm N ζ * numberUnit bm N ζ' :=
  Units.ext <| bm.ext fun μ ↦ by
    rw [Units.val_mul, mul_apply_eq_comp, numberUnit_basis, numberUnit_basis, map_smul,
      numberUnit_basis, smul_smul, Units.val_mul, mul_pow, mul_comm]

theorem numberUnit_one : numberUnit bm N 1 = 1 :=
  Units.ext <| bm.ext fun μ ↦ by
    rw [numberUnit_basis, Units.val_one, one_pow, one_smul]
    rfl

variable {bm N}

theorem isPhased_numberUnit {ζ : ℂˣ} {ω : ℂ} {A : Module.End ℂ Mm}
    (h : ∀ μ ν, bm.repr (A (bm ν)) μ ≠ 0 → (ζ : ℂ) ^ N μ = ω * (ζ : ℂ) ^ N ν) :
    IsPhased (numberUnit bm N ζ).val ω A := by
  refine bm.ext fun ν ↦ bm.repr.injective (Finsupp.ext fun μ ↦ ?_)
  change bm.repr (diagonalEnd bm _ (A (bm ν))) μ =
    bm.repr (ω • A ((numberUnit bm N ζ).val (bm ν))) μ
  rw [repr_diagonalEnd, numberUnit_basis, map_smul, map_smul, map_smul, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  by_cases h0 : bm.repr (A (bm ν)) μ = 0
  · rw [h0, mul_zero, mul_zero]
  · rw [h μ ν h0]

theorem isAdjoint_numberUnit {ζ : ℂˣ} (hζ : ‖(ζ : ℂ)‖ = 1) :
    IsAdjoint bm (numberUnit bm N ζ).val (numberUnit bm N ζ⁻¹).val := by
  classical
  refine isAdjoint_iff.2 fun x y ↦ ?_
  have h1 : star ((ζ : ℂ)) = ((ζ⁻¹ : ℂˣ) : ℂ) := by
    rw [Units.val_inv_eq_inv_val]
    exact (Complex.inv_eq_conj hζ).symm
  rw [numberUnit_basis, numberUnit_basis, map_smul, map_smul, Finsupp.smul_apply,
    Finsupp.smul_apply, Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply,
    Finsupp.single_apply]
  by_cases h : x = y
  · subst h
    simp only [ite_true, smul_eq_mul, mul_one, star_pow, h1]
  · simp [h, Ne.symm h]

namespace IsNumberedMatter

variable {matter : V → Matter D (Module.End ℂ Mm)} (h : IsNumberedMatter bm matter N)

include h

theorem isPhased_creation (ζ : ℂˣ) (v : V) (a : n) :
    IsPhased (numberUnit bm N ζ).val (ζ : ℂ) ((matter v).ψdag a) :=
  isPhased_numberUnit fun μ ν h0 ↦ by rw [h.creation v a μ ν h0, pow_succ']

theorem isPhased_annihilation (ζ : ℂˣ) (v : V) (a : n) :
    IsPhased (numberUnit bm N ζ).val ((ζ⁻¹ : ℂˣ) : ℂ) ((matter v).ψ a) :=
  isPhased_numberUnit fun μ ν h0 ↦ by
    rw [h.annihilation v a μ ν h0, pow_succ', ← mul_assoc, Units.inv_mul, one_mul]

theorem commute_charge (ζ : ℂˣ) (v : V) (g : G) :
    Commute (numberUnit bm N ζ).val ((matter v).charge g).val :=
  (isPhased_numberUnit (ω := 1) fun μ ν h0 ↦ by rw [h.charge v g μ ν h0, one_mul]).commute

end IsNumberedMatter

theorem commute_numberUnit {ζ : ℂˣ} {τ : Module.End ℂ Mm} {q : m → ℂ}
    (hτ : ∀ μ, τ (bm μ) = q μ • bm μ) : Commute (numberUnit bm N ζ).val τ :=
  bm.ext fun μ ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hτ, numberUnit_basis, map_smul, map_smul, hτ,
      numberUnit_basis, smul_smul, smul_smul, mul_comm]

end Number

/-! ### The twist -/

section Twist

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*}

variable (bm : Module.Basis m ℂ Mm) (N : m → ℕ) in
/-- The factor of the twist at a site: the translation by `z_e` on a link and `ζ_v^n` at a
vertex. -/
def twistFactor (z : E → G) (ζ : V → ℂˣ) : E ⊕ V → Module.End ℂ (Space D ⊗[ℂ] Mm) :=
  Sum.elim (fun e ↦ (leftHom D (z e)).rTensor Mm)
    fun v ↦ (numberUnit bm N (ζ v)).val.lTensor (Space D)

variable {bm : Module.Basis m ℂ Mm} {N : m → ℕ}

theorem twistFactor_mul (z z' : E → G) (ζ ζ' : V → ℂˣ) :
    twistFactor (D := D) bm N (z * z') (ζ * ζ') =
      twistFactor bm N z ζ * twistFactor bm N z' ζ' := by
  funext s
  rcases s with e | v
  · change (leftHom D (z e * z' e)).rTensor Mm = (_ : Module.End ℂ _).rTensor Mm * _
    rw [map_mul, LinearMap.rTensor_mul]
    rfl
  · change (numberUnit bm N (ζ v * ζ' v)).val.lTensor (Space D) = _
    rw [numberUnit_mul, Units.val_mul, LinearMap.lTensor_mul]
    rfl

theorem twistFactor_one : twistFactor (D := D) (E := E) (V := V) bm N 1 1 = 1 := by
  funext s
  rcases s with e | v
  · change (leftHom D 1).rTensor Mm = 1
    rw [map_one]
    exact LinearMap.rTensor_id _ _
  · change (numberUnit bm N 1).val.lTensor (Space D) = 1
    rw [numberUnit_one, Units.val_one]
    exact LinearMap.lTensor_id _ _

variable [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

variable (b bm Λ matter N) in
/-- **The twist**: the product of the operators `ζ_v^{n_v}` at the vertices and of the left
translations of the links by `z_e`. -/
def twist (z : E → G) (ζ : V → ℂˣ) : (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ))ˣ :=
  (𝐒).matterRotation (fun v ↦ numberUnit bm N (ζ v)) * (𝐒).linkTranslation z

theorem isSiteProduct_twist (z : E → G) (ζ : V → ℂˣ) :
    IsSiteProduct (b.tensorProduct bm) (twist bm N b Λ matter z ζ).val
      (twistFactor bm N z ζ) := by
  have h1 : twistFactor (D := D) bm N z ζ =
      Sum.elim (fun _ ↦ 1) (fun v ↦ twistFactor (D := D) bm N z ζ (.inr v)) *
        Sum.elim (fun e ↦ twistFactor (D := D) bm N z ζ (.inl e)) (fun _ ↦ 1) := by
    funext s
    rcases s with e | v
    exacts [(one_mul _).symm, (mul_one _).symm]
  have h2 : ((𝐒).matterRotation (fun v ↦ numberUnit bm N (ζ v))).val =
      Finset.univ.noncommProd (fun v ↦ matterAlg E b bm v (numberUnit bm N (ζ v)).val)
        fun _ _ _ _ h ↦ commute_matterAlg b bm h _ _ :=
    Finset.map_noncommProd _ _ _ (Units.coeHom _)
  have h3 : ((𝐒).linkTranslation z).val =
      Finset.univ.noncommProd (fun e ↦ linkAlg V b bm e (leftHom D (z e)))
        fun _ _ _ _ h ↦ commute_linkAlg b bm h _ _ :=
    Finset.map_noncommProd _ _ _ (Units.coeHom _)
  rw [twist, Units.val_mul, h2, h3, h1]
  refine .mul ?_ ?_
  · exact IsSiteProduct.noncommProd (B := b.tensorProduct bm) Sum.inr Sum.inr_injective
      (fun v ↦ twistFactor bm N z ζ (.inr v)) _ (fun _ ↦ rfl) Finset.univ _ _ (fun _ _ ↦ rfl)
      fun s hs ↦ by
        rcases s with e | v
        exacts [rfl, (hs v (Finset.mem_univ v) rfl).elim]
  · exact IsSiteProduct.noncommProd (B := b.tensorProduct bm) Sum.inl Sum.inl_injective
      (fun e ↦ twistFactor bm N z ζ (.inl e)) _ (fun _ ↦ rfl) Finset.univ _ _ (fun _ _ ↦ rfl)
      fun s hs ↦ by
        rcases s with e | v
        exacts [(hs e (Finset.mem_univ e) rfl).elim, rfl]

theorem twist_mul (z z' : E → G) (ζ ζ' : V → ℂˣ) :
    twist bm N b Λ matter (z * z') (ζ * ζ') =
      twist bm N b Λ matter z ζ * twist bm N b Λ matter z' ζ' :=
  Units.ext <| (isSiteProduct_twist _ _).unique <| by
    rw [twistFactor_mul]
    exact (isSiteProduct_twist z ζ).mul (isSiteProduct_twist z' ζ')

theorem twist_one : twist bm N b Λ matter 1 1 = 1 :=
  Units.ext <| (isSiteProduct_twist _ _).unique <| by
    rw [twistFactor_one]
    exact .one

/-- **The matrix elements of the twist**: it changes only the states of the gauge field on the
links. -/
theorem twist_ne_zero {z : E → G} {ζ : V → ℂˣ} {k k' : E ⊕ V → κ × m}
    (h : (𝐁).repr ((twist bm N b Λ matter z ζ).val (𝐁 k)) k' ≠ 0) :
    (∀ s, (k' s).2 = (k s).2) ∧ (∀ v, (k' (.inr v)).1 = (k (.inr v)).1) ∧
      ∀ e, b.repr (leftHom D (z e) (b (k (.inl e)).1)) (k' (.inl e)).1 ≠ 0 := by
  classical
  rw [isSiteProduct_twist z ζ, Finset.prod_ne_zero_iff] at h
  have h1 : ∀ e, (k' (.inl e)).2 = (k (.inl e)).2 ∧
      b.repr (leftHom D (z e) (b (k (.inl e)).1)) (k' (.inl e)).1 ≠ 0 := fun e ↦ by
    have h2 := h (.inl e) (Finset.mem_univ _)
    change (b.tensorProduct bm).repr ((leftHom D (z e)).rTensor Mm _) _ ≠ 0 at h2
    rw [Module.Basis.tensorProduct_apply, LinearMap.rTensor_tmul,
      Module.Basis.tensorProduct_repr_tmul_apply, bm.repr_self, Finsupp.single_apply] at h2
    exact ⟨(ite_ne_right_iff.1 (left_ne_zero_of_smul h2)).1, right_ne_zero_of_smul h2⟩
  have h3 : ∀ v, (k' (.inr v)).2 = (k (.inr v)).2 ∧ (k' (.inr v)).1 = (k (.inr v)).1 := fun v ↦ by
    have h2 := h (.inr v) (Finset.mem_univ _)
    change (b.tensorProduct bm).repr ((numberUnit bm N (ζ v)).val.lTensor (Space D) _) _ ≠ 0 at h2
    rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul,
      Module.Basis.tensorProduct_repr_tmul_apply, b.repr_self, Finsupp.single_apply,
      numberUnit_basis, map_smul, _root_.smul_apply, bm.repr_self, Finsupp.single_apply] at h2
    exact ⟨(ite_ne_right_iff.1 (right_ne_zero_of_smul (left_ne_zero_of_smul h2))).1,
      (ite_ne_right_iff.1 (right_ne_zero_of_smul h2)).1⟩
  refine ⟨fun s ↦ ?_, fun v ↦ (h3 v).2, fun e ↦ (h1 e).2⟩
  rcases s with e | v
  exacts [(h1 e).1, (h3 v).1]

/-- The twist with the same phase at all vertices and no translations is the phase to the power of
the number of the fermions. -/
theorem twist_one_left_basis (ζ : V → ℂˣ) (k : E ⊕ V → κ × m) :
    (twist bm N b Λ matter 1 ζ).val (𝐁 k) =
      (∏ v, (ζ v : ℂ) ^ N (k (.inr v)).2) • 𝐁 k := by
  classical
  refine (𝐁).repr.injective (Finsupp.ext fun k' ↦ ?_)
  rw [isSiteProduct_twist 1 ζ, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
    Fintype.prod_sum_type, Finsupp.single_apply]
  have h1 : ∀ e, (b.tensorProduct bm).repr (twistFactor (V := V) (E := E) (D := D) bm N 1 ζ (.inl e)
      (b.tensorProduct bm (k (.inl e)))) (k' (.inl e)) =
        if k (.inl e) = k' (.inl e) then 1 else 0 := fun e ↦ by
    have h2 : twistFactor (V := V) (E := E) (D := D) bm N 1 ζ (.inl e) = 1 := by
      change (leftHom D 1).rTensor Mm = 1
      rw [map_one]
      exact LinearMap.rTensor_id _ _
    rw [h2, one_apply_eq_self, Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr eq_comm rfl rfl
  have h3 : ∀ v, (b.tensorProduct bm).repr (twistFactor (V := V) (E := E) (D := D) bm N 1 ζ (.inr v)
      (b.tensorProduct bm (k (.inr v)))) (k' (.inr v)) =
        (ζ v : ℂ) ^ N (k (.inr v)).2 * if k (.inr v) = k' (.inr v) then 1 else 0 := fun v ↦ by
    change (b.tensorProduct bm).repr ((numberUnit bm N (ζ v)).val.lTensor (Space D) _) _ = _
    have h2 : (numberUnit bm N (ζ v)).val.lTensor (Space D) (b.tensorProduct bm (k (.inr v))) =
        (ζ v : ℂ) ^ N (k (.inr v)).2 • b.tensorProduct bm (k (.inr v)) := by
      rw [Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, numberUnit_basis,
        TensorProduct.tmul_smul]
    rw [h2, map_smul, _root_.smul_apply, Module.Basis.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    simp only [eq_comm]
  simp only [h1, h3, Finset.prod_mul_distrib, smul_eq_mul]
  rw [mul_left_comm, ← Fintype.prod_sum_type
    fun s ↦ if k s = k' s then (1 : ℂ) else 0]
  congr 1
  by_cases h : k = k'
  · simp [h]
  · obtain ⟨s, hs⟩ := Function.ne_iff.1 h
    rw [ite_eq_right (Ne.symm h)]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hs)

end Twist

/-! ### The twist on the square-summable functions -/

section Bounded

variable {X M : Type*} [AddCommGroup M] [Module ℂ M] {J : Module.Basis X ℂ M}

/-- An operator whose matrix elements connect only states with the same energy commutes with the
energy. -/
theorem preservesEnergy_extendL2 {A : Module.End ℂ M} {C : ℝ} (hA : IsL2Bounded J A C) {d : X → ℝ}
    (h : ∀ k k', J.repr (A (J k)) k' ≠ 0 → d k' = d k) : PreservesEnergy d (extendL2 J A) := by
  intro ψ φ hφ x
  have h1 : cut {k | d k = d x} φ = (d x : ℂ) • cut {k | d k = d x} ψ :=
    lp.ext (funext fun k ↦ by
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hk : k ∈ {k | d k = d x}
      · rw [cut_apply_of_mem hk, cut_apply_of_mem hk, hφ, show d k = d x from hk]
      · rw [cut_apply_of_notMem hk, cut_apply_of_notMem hk, mul_zero])
  have h2 (ψ : ℓ²(X, ℂ)) : extendL2 J A ψ x = extendL2 J A (cut {k | d k = d x} ψ) x := by
    rw [← cut_extendL2 hA (fun k k' h0 ↦ by
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h k k' h0]) ψ, cut_apply_of_mem rfl]
  rw [h2 φ, h1, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← h2]

end Bounded

section TwistL2

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]

/-- The number of the fermions in a configuration. -/
def totalNumber (N : m → ℕ) (k : E ⊕ V → κ × m) : ℕ := ∑ v, N (k (.inr v)).2

variable (κ V E) in
/-- **The states with `M` fermions.** -/
def numberSubspace (N : m → ℕ) (M : ℕ) : Submodule ℂ (ConfigL2 (E ⊕ V) (κ × m)) where
  carrier := {ψ | ∀ k, totalNumber N k ≠ M → ψ k = 0}
  zero_mem' _ _ := rfl
  add_mem' h h' k hk := by rw [lp.coeFn_add, Pi.add_apply, h k hk, h' k hk, add_zero]
  smul_mem' c ψ h k hk := by rw [lp.coeFn_smul, Pi.smul_apply, h k hk, smul_zero]

variable (bm : Module.Basis m ℂ Mm) (N : m → ℕ) (b : Module.Basis κ ℂ (Space D))
  (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm)) in
/-- **The twist** on the square-summable functions of the configurations. -/
def twistL2 (z : E → G) (ζ : V → ℂˣ) : ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (twist bm N b Λ matter z ζ).val

variable {bm : Module.Basis m ℂ Mm} {N : m → ℕ} {b : Module.Basis κ ℂ (Space D)}
  {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

local notation "𝐒" => siteSystem b bm Λ matter

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹)) {z : E → G} {ζ : V → ℂˣ}
  (hζ : ∀ v, ‖(ζ v : ℂ)‖ = 1)

include hl hζ

theorem isAdjoint_twist :
    IsAdjoint 𝐁 (twist bm N b Λ matter z ζ).val (twist bm N b Λ matter z⁻¹ ζ⁻¹).val :=
  (isSiteProduct_twist z ζ).isAdjoint (isSiteProduct_twist z⁻¹ ζ⁻¹) fun s ↦ by
    rcases s with e | v
    · exact (hl (z e)).rTensor bm
    · exact (isAdjoint_numberUnit (hζ v)).lTensor

theorem isL2Bounded_twist : IsL2Bounded 𝐁 (twist bm N b Λ matter z ζ).val 1 :=
  isL2Bounded_of_mem_isometrySubmonoid ((isAdjoint_twist hl hζ).mem_isometrySubmonoid (by
    rw [← Units.val_mul, ← twist_mul, inv_mul_cancel, inv_mul_cancel, twist_one, Units.val_one]))

theorem star_twistL2 :
    star (twistL2 bm N b Λ matter z ζ) = twistL2 bm N b Λ matter z⁻¹ ζ⁻¹ :=
  adjoint_extendL2 zero_le_one (isL2Bounded_twist hl hζ) (isAdjoint_twist hl hζ)

omit hζ in
theorem twistL2_mul {z' : E → G} {ζ' : V → ℂˣ} (hζ : ∀ v, ‖(ζ v : ℂ)‖ = 1)
    (hζ' : ∀ v, ‖(ζ' v : ℂ)‖ = 1) :
    twistL2 bm N b Λ matter (z * z') (ζ * ζ') =
      twistL2 bm N b Λ matter z ζ * twistL2 bm N b Λ matter z' ζ' := by
  rw [twistL2, twistL2, twistL2, twist_mul, Units.val_mul,
    extendL2_mul zero_le_one (isL2Bounded_twist hl hζ) (isL2Bounded_twist hl hζ')]

omit hl hζ in
theorem twistL2_one : twistL2 bm N b Λ matter 1 1 = 1 := by
  rw [twistL2, twist_one, Units.val_one]
  exact extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl

/-- **The twist is unitary.** -/
theorem twistL2_mem_unitary :
    twistL2 bm N b Λ matter z ζ ∈
      unitary (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m)) := by
  have hi : ∀ v, ‖((ζ⁻¹ v : ℂˣ) : ℂ)‖ = 1 := fun v ↦ by
    rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv, hζ, inv_one]
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩
  · rw [star_twistL2 hl hζ, ← twistL2_mul hl hi hζ, inv_mul_cancel, inv_mul_cancel, twistL2_one]
  · rw [star_twistL2 hl hζ, ← twistL2_mul hl hζ hi, mul_inv_cancel, mul_inv_cancel, twistL2_one]

/-- **The twist commutes with the energy.** -/
theorem preservesEnergy_twistL2 {ev : κ → ℝ} {a : E → ℝ} {M : V → m → ℝ}
    (hev : ∀ g k l, b.repr (leftHom D g (b l)) k ≠ 0 → ev k = ev l) :
    PreservesEnergy (MatterLattice.latticeEnergy ev a M) (twistL2 bm N b Λ matter z ζ) :=
  preservesEnergy_extendL2 (isL2Bounded_twist hl hζ) fun k k' h ↦ by
    obtain ⟨h1, -, h3⟩ := twist_ne_zero h
    rw [MatterLattice.latticeEnergy, MatterLattice.latticeEnergy]
    congr 1
    · exact Finset.sum_congr rfl fun e _ ↦ by rw [hev _ _ _ (h3 e)]
    · exact Finset.sum_congr rfl fun v _ ↦ by rw [h1]

/-- **The twist preserves the number of the fermions.** -/
theorem twistL2_mem_numberSubspace {M : ℕ} {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ numberSubspace κ V E N M) :
    twistL2 bm N b Λ matter z ζ ψ ∈ numberSubspace κ V E N M := by
  have h1 : cut {k | totalNumber N k = M} ψ = ψ := lp.ext (funext fun k ↦ by
    by_cases hk : k ∈ {k : E ⊕ V → κ × m | totalNumber N k = M}
    · rw [cut_apply_of_mem hk]
    · rw [cut_apply_of_notMem hk, hψ k hk])
  intro k hk
  rw [twistL2, ← h1, ← cut_extendL2 (isL2Bounded_twist hl hζ) (fun k k' h ↦ ?_) ψ]
  · exact cut_apply_of_notMem (B := {k | totalNumber N k = M}) hk _
  · have h2 : totalNumber N k' = totalNumber N k :=
      Finset.sum_congr rfl fun v _ ↦ by rw [(twist_ne_zero h).1]
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h2]

/-- **The twist preserves the physical states**, if the elements `z_e` are central. -/
theorem twistL2_mem_physicalSubspace (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
    (hM : ∀ v, IsUnitaryMatter bm (matter v)) (hN : IsNumberedMatter bm matter N)
    (hz : ∀ e, z e ∈ Subgroup.center G) {o : κ} {μ₀ : m} {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (hψ : ψ ∈ physicalSubspace b bm Λ matter o μ₀) :
    twistL2 bm N b Λ matter z ζ ψ ∈ physicalSubspace b bm Λ matter o μ₀ := by
  refine ⟨fun g ↦ ?_, fun k s hk ↦ ?_⟩
  · have h1 : Commute ((𝐒).gauge g).val (twist bm N b Λ matter z ζ).val :=
      (isSiteProduct_gauge g).commute (isSiteProduct_twist z ζ) fun s ↦ by
        rcases s with e | v
        · have h2 : Commute (leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e)))
              (leftHom D (z e)) :=
            Commute.mul_left
              (Commute.map (Subgroup.mem_center_iff.1 (hz e) (g (Λ.src e))) (leftHom D))
              (commute_leftHom_rightHom _ _).symm
          change (_ : Module.End ℂ _).rTensor Mm * (_ : Module.End ℂ _).rTensor Mm =
            (_ : Module.End ℂ _).rTensor Mm * (_ : Module.End ℂ _).rTensor Mm
          rw [← LinearMap.rTensor_mul, ← LinearMap.rTensor_mul, h2.eq]
        · change (_ : Module.End ℂ _).lTensor (Space D) * (_ : Module.End ℂ _).lTensor (Space D) =
            (_ : Module.End ℂ _).lTensor (Space D) * (_ : Module.End ℂ _).lTensor (Space D)
          rw [← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, (hN.commute_charge _ v _).eq]
    have h2 : gaugeL2 b bm Λ matter g * twistL2 bm N b Λ matter z ζ =
        twistL2 bm N b Λ matter z ζ * gaugeL2 b bm Λ matter g := by
      rw [gaugeL2, twistL2, ← extendL2_mul zero_le_one (isL2Bounded_gauge hl hr hM g)
        (isL2Bounded_twist hl hζ), h1.eq, extendL2_mul zero_le_one (isL2Bounded_twist hl hζ)
        (isL2Bounded_gauge hl hr hM g)]
    have h3 := DFunLike.congr_fun h2 ψ
    rw [mul_apply_eq_comp, mul_apply_eq_comp, hψ.1 g] at h3
    exact h3
  · have h1 : cut {k | idleValue o μ₀ s k = 1} ψ = ψ := lp.ext (funext fun k ↦ by
      by_cases hk : k ∈ {k : E ⊕ V → κ × m | idleValue o μ₀ s k = 1}
      · rw [cut_apply_of_mem hk]
      · rw [cut_apply_of_notMem hk, hψ.2 k s hk])
    rw [twistL2, ← h1, ← cut_extendL2 (isL2Bounded_twist hl hζ) (fun k k' h ↦ ?_) ψ]
    · exact cut_apply_of_notMem (B := {k | idleValue o μ₀ s k = 1}) hk _
    · obtain ⟨h3, h4, -⟩ := twist_ne_zero h
      have h2 : idleValue o μ₀ s k' = idleValue o μ₀ s k := by
        rcases s with e | v
        · exact congrArg (fun x ↦ @ite ℂ (x = μ₀) (Classical.propDecidable _) 1 (-1)) (h3 _)
        · exact congrArg (fun x ↦ @ite ℂ (x = o) (Classical.propDecidable _) 1 (-1)) (h4 _)
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, h2]

end TwistL2

/-! ### The terms -/

section Terms

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
  {V E P : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
  {plaq : P → Σ x : V, Λ.Path x x} {f : κ → ℕ} {β : P → ℂ} {t : E → ℂ} {N : m → ℕ}

local notation "𝐁" => configBasisL2 (E ⊕ V) (κ × m)

variable (Λ plaq) in
/-- **The phase of a term under the twist**: the holonomy of `χ` along a plaquette, and
`ζ_x ζ_y⁻¹ χ_e` for the hopping term of the link `e` from `x` to `y`. -/
def twistPhase (ζ : V → ℂˣ) (χ : E → ℂˣ) : P ⊕ E → ℂˣ :=
  Sum.elim (fun p ↦ (plaq p).2.holonomy χ) fun e ↦ ζ (Λ.src e) * (ζ (Λ.dst e))⁻¹ * χ e

variable (h : IsFermionMatter bm matter τ q) (hN : IsNumberedMatter bm matter N) (r : V ↪ ℕ)
  {z : E → G} {ζ : V → ℂˣ} {χ : E → ℂˣ}
  (hz : ∀ e, D (z e)⁻¹ = (χ e : ℂ) • (1 : Matrix n n ℂ))

include h hN hz

theorem IsFermionMatter.isPhased_twist (p : P ⊕ E) :
    IsPhased (twist bm N b Λ matter z ζ).val ((twistPhase Λ plaq ζ χ p : ℂˣ) : ℂ)
        (fermionTerm b bm Λ matter τ r plaq p) ∧
      IsPhased (twist bm N b Λ matter z ζ).val (((twistPhase Λ plaq ζ χ p)⁻¹ : ℂˣ) : ℂ)
        (fermionTermAdjoint b bm Λ matter τ r plaq p) := by
  let _ := rankOrder r
  have h1 : ∀ v, Commute (numberUnit bm N (ζ v)).val (τ v) := fun v ↦
    commute_numberUnit (h.string_apply v)
  rcases p with p | e
  · refine ⟨GaugeSystem.isPhased_matterRotation_mul_linkTranslation_wilsonLoop _ _ hz _, ?_⟩
    have h2 := GaugeSystem.isPhased_matterRotation_mul_linkTranslation_wilsonLoop
      (siteSystem b bm Λ matter) (fun v ↦ numberUnit bm N (ζ v)) hz (plaq p).2.reverse
    rw [Lattice.Path.holonomy_reverse] at h2
    exact h2
  · have h2 := fun {x y : V} (p : Λ.Path x y) ↦
      GaugeSystem.isPhased_matterRotation_mul_linkTranslation (siteSystem b bm Λ matter) h1
        (fun v a ↦ hN.isPhased_creation (ζ v) v a) (fun v a ↦ hN.isPhased_annihilation (ζ v) v a)
        hz p
    refine ⟨?_, ?_⟩
    · have h3 := h2 (.forward e (.nil _))
      simp only [Lattice.Path.holonomy, mul_one] at h3
      exact h3
    · have h3 := h2 (.backward e (.nil _))
      simp only [Lattice.Path.holonomy, mul_one] at h3
      have h4 : (twistPhase Λ plaq ζ χ (.inr e))⁻¹ =
          ζ (Λ.dst e) * (ζ (Λ.src e))⁻¹ * (χ e)⁻¹ := by
        change (ζ (Λ.src e) * (ζ (Λ.dst e))⁻¹ * χ e)⁻¹ = _
        rw [mul_inv, mul_inv, inv_inv, mul_comm (ζ (Λ.dst e))]
      rw [h4]
      exact h3

/-- **The twist and its inverse together**: `W* T W + W T W* = (ω + ω⁻¹) T` for a term `T` with the
phase `ω`. -/
theorem IsFermionMatter.conj_twistL2 (hU : IsUnitaryLink b f (linkU D) (linkUrev D))
    (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹)) (hζ : ∀ v, ‖(ζ v : ℂ)‖ = 1) (p : P ⊕ E) :
    star (twistL2 bm N b Λ matter z ζ) * fermionCoupling b bm Λ matter τ r plaq β t p *
          twistL2 bm N b Λ matter z ζ +
        twistL2 bm N b Λ matter z ζ * fermionCoupling b bm Λ matter τ r plaq β t p *
          star (twistL2 bm N b Λ matter z ζ) =
      (((twistPhase Λ plaq ζ χ p : ℂˣ) : ℂ) + (((twistPhase Λ plaq ζ χ p)⁻¹ : ℂˣ) : ℂ)) •
        fermionCoupling b bm Λ matter τ r plaq β t p := by
  obtain ⟨h1, h2, -⟩ := h.isL2Bounded_fermionTerm (Λ := Λ) (plaq := plaq) hU r p
  obtain ⟨h3, h4⟩ := h.isPhased_twist (b := b) (plaq := plaq) (ζ := ζ) hN r hz p
  obtain ⟨hW1, hW2⟩ := Unitary.mem_iff.1
    (twistL2_mem_unitary (bm := bm) (N := N) (Λ := Λ) (matter := matter) (z := z) hl hζ)
  have hW := isL2Bounded_twist (bm := bm) (N := N) (Λ := Λ) (matter := matter) (z := z) hl hζ
  set W := twistL2 bm N b Λ matter z ζ with hWdef
  have key : ∀ {ω : ℂˣ} {F : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)},
      IsL2Bounded 𝐁 F (Fintype.card n) → IsPhased (twist bm N b Λ matter z ζ).val (ω : ℂ) F →
        W * extendL2 𝐁 F * star W = (ω : ℂ) • extendL2 𝐁 F ∧
          star W * extendL2 𝐁 F * W = ((ω⁻¹ : ℂˣ) : ℂ) • extendL2 𝐁 F := fun {ω F} hF hp ↦ by
    have h5 : W * extendL2 𝐁 F = (ω : ℂ) • (extendL2 𝐁 F * W) := by
      rw [hWdef, twistL2, ← extendL2_mul zero_le_one hW hF, hp,
        extendL2_smul (hF.mul (Nat.cast_nonneg _) hW), extendL2_mul (Nat.cast_nonneg _) hF hW]
    refine ⟨by rw [h5, smul_mul_assoc, mul_assoc, hW2, mul_one], ?_⟩
    have h6 : extendL2 𝐁 F = (ω : ℂ) • (star W * extendL2 𝐁 F * W) := by
      rw [mul_assoc, ← mul_smul_comm, ← h5, ← mul_assoc, hW1, one_mul]
    conv_rhs => rw [h6, smul_smul, Units.inv_mul, one_smul]
  obtain ⟨h5, h6⟩ := key h1 h3
  obtain ⟨h7, h8⟩ := key h2 h4
  rw [inv_inv] at h8
  have h9 : fermionCoupling b bm Λ matter τ r plaq β t p =
      (Sum.elim β t p : ℂ) • extendL2 𝐁 (fermionTerm b bm Λ matter τ r plaq p) +
        star (Sum.elim β t p : ℂ) • extendL2 𝐁 (fermionTermAdjoint b bm Λ matter τ r plaq p) := by
    rw [fermionCoupling, hermitianTerm, extendL2_add (h1.smul _) (h2.smul _), extendL2_smul h1,
      extendL2_smul h2]
  rw [h9]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h5, h6, h7, h8]
  module

end Terms

end MatterSites

end YangMills

end LGT

end
