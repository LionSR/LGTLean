/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionGauss
import LGTLean.States.PEPS.Fermionic.OccupiedState

/-!
# The Hamiltonian with fermions on the Fock space of the modes

The gauge theory with fermions is defined with the ordered product of the states of the vertices and
with Jordan–Wigner strings (`LGT.GaugeSystem.fermionHopping`). Here it is written on one Fock
space with a mode for every vertex and colour. The states of a vertex are labelled by the occupied
modes `S`, which are particles at some vertices and holes at others
(`LGT.YangMills.MatterSites.IsModeSite`).

* `LGT.YangMills.MatterSites.modeMap`: the map `J` that sends a configuration to the same
  configuration of the gauge field, tensored with the state in which the modes are created in the
  order of the vertices.
* `LGT.YangMills.MatterSites.modeMap_link`: `J` carries an operator of the gauge field to itself.
* `LGT.YangMills.MatterSites.modeMap_injective`: `J` is injective.
* `LGT.YangMills.MatterSites.modeMap_jwAnnihilation`,
  `LGT.YangMills.MatterSites.modeMap_jwCreation`: **`J` carries the fermion operator `ψ_{v,a}` with
  its string to the annihilation operator of the mode `(v, a)`, or to the creation operator if the
  modes of `v` are holes, times a constant sign for each mode.**
* `LGT.YangMills.MatterSites.modeMap_fermionHopping`: so `J` carries the hopping term
  `ψ†_x W(p) ψ_y` to the same expression in the operators of the modes, without strings.
-/

open ManyBody LGT.FermionicPEPS
open scoped TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

/-- **A site with fermion modes.** The states are labelled by the sets `S` of occupied modes. If
`hole` is false, `ψ_a` annihilates and `ψ†_a` creates the mode `a`, up to the constant sign `η_a`;
if it is true, the modes are holes, and the two are exchanged. -/
structure IsModeSite {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    (bm : Module.Basis (Finset n) ℂ Mm) (matter : Matter D (Module.End ℂ Mm)) (hole : Bool)
    (η : n → ℂ) : Prop where
  /-- The operator that lowers the number of modes. -/
  lower_mem : ∀ {a S}, a ∈ S → (if hole then matter.ψdag a else matter.ψ a) (bm S) =
    (η a * paritySign (S.filter (· < a)).card) • bm (S.erase a)
  /-- It vanishes on an empty mode. -/
  lower_notMem : ∀ {a S}, a ∉ S → (if hole then matter.ψdag a else matter.ψ a) (bm S) = 0
  /-- The operator that raises the number of modes. -/
  raise_notMem : ∀ {a S}, a ∉ S → (if hole then matter.ψ a else matter.ψdag a) (bm S) =
    (η a * paritySign (S.filter (· < a)).card) • bm (insert a S)
  /-- It vanishes on an occupied mode. -/
  raise_mem : ∀ {a S}, a ∈ S → (if hole then matter.ψ a else matter.ψdag a) (bm S) = 0

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {κ : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [LinearOrder V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis (Finset n) ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {τ : V → Module.End ℂ Mm} {c : V → ℂ}
  {hole : V → Bool} {η : V → n → ℂ}

local notation "𝐒" => siteSystem b bm Λ matter

/-- The configuration with empty vertices. -/
def emptyVertices (k : E ⊕ V → κ × Finset n) : E ⊕ V → κ × Finset n :=
  Sum.elim (fun e ↦ k (.inl e)) fun v ↦ ((k (.inr v)).1, ∅)

/-- **The ordered product of the states of the vertices as a Fock space of modes.** -/
def modeMap (E' M : Type*) [LinearOrder E'] [LinearOrder M] :
    ((E ⊕ V → κ × Finset n) →₀ ℂ) →ₗ[ℂ] ((E ⊕ V → κ × Finset n) →₀ ℂ) ⊗[ℂ]
      FermionFock.Fock (Mode (fun _ : V ↦ n) (fun _ : E' ↦ M) fun _ : E' ↦ M) :=
  (configBasisL2 (E ⊕ V) (κ × Finset n)).constr ℂ fun k ↦
    configBasisL2 (E ⊕ V) (κ × Finset n) (emptyVertices k) ⊗ₜ
      occupiedState E' M fun v ↦ (k (.inr v)).2

section Map

variable {E' M : Type*} [LinearOrder E'] [LinearOrder M]

omit [Fintype E] [Fintype n] [DecidableEq E] in
theorem modeMap_basis (k : E ⊕ V → κ × Finset n) :
    modeMap E' M (configBasisL2 (E ⊕ V) (κ × Finset n) k) =
      configBasisL2 (E ⊕ V) (κ × Finset n) (emptyVertices k) ⊗ₜ
        occupiedState E' M fun v ↦ (k (.inr v)).2 :=
  Module.Basis.constr_basis _ _ _ _

omit [Fintype E] in
/-- **The operators of the gauge field are unchanged.** -/
theorem modeMap_link (e : E) (Y : Module.End ℂ (Space D)) (ψ : (E ⊕ V → κ × Finset n) →₀ ℂ) :
    modeMap E' M ((𝐒).linkEmb e Y ψ) =
      ((𝐒).linkEmb e Y).rTensor _ (modeMap E' M ψ) := by
  have h1 : modeMap E' M ∘ₗ (𝐒).linkEmb e Y =
      ((𝐒).linkEmb e Y).rTensor _ ∘ₗ modeMap E' M := by
    refine (configBasisL2 (E ⊕ V) (κ × Finset n)).ext fun k ↦ ?_
    have h2 : ∀ k, (𝐒).linkEmb e Y (configBasisL2 (E ⊕ V) (κ × Finset n) k) =
        placeSite (b.tensorProduct bm) (.inl e) k
          (Y.rTensor Mm (b.tensorProduct bm (k (.inl e)))) := fun k ↦ by
      have h : (𝐒).linkEmb e Y = siteAction (b.tensorProduct bm) (.inl e) (Y.rTensor Mm) := rfl
      rw [h, siteAction_basis]
    have h3 : ∀ w, modeMap E' M (placeSite (b.tensorProduct bm) (.inl e) k w) =
        placeSite (b.tensorProduct bm) (.inl e) (emptyVertices k) w ⊗ₜ
          occupiedState E' M fun v ↦ (k (.inr v)).2 := by
      have h4 : modeMap E' M ∘ₗ placeSite (b.tensorProduct bm) (.inl e) k =
          (TensorProduct.mk ℂ _ _).flip (occupiedState E' M fun v ↦ (k (.inr v)).2) ∘ₗ
            placeSite (b.tensorProduct bm) (.inl e) (emptyVertices k) := by
        refine (b.tensorProduct bm).ext fun x ↦ ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, placeSite_basis, placeSite_basis,
          modeMap_basis]
        have h5 : emptyVertices (Function.update k (.inl e) x) =
            Function.update (emptyVertices k) (.inl e) x := by
          funext y
          rcases y with e' | v
          · by_cases h : e' = e
            · subst h; simp [emptyVertices]
            · simp [emptyVertices, h]
          · simp [emptyVertices]
        rw [h5]
        simp
      exact fun w ↦ LinearMap.congr_fun h4 w
    rw [LinearMap.comp_apply, LinearMap.comp_apply, modeMap_basis, LinearMap.rTensor_tmul, h2, h2,
      h3]
    rfl
  exact LinearMap.congr_fun h1 ψ

omit [Fintype V] [Fintype E] in
/-- An operator of a vertex on a configuration whose vertex it carries to one state. -/
theorem matterEmb_basis_of_eq {v : V} {A : Module.End ℂ Mm}
    {k : E ⊕ V → κ × Finset n} {y : ℂ} {S : Finset n} (h : A (bm (k (.inr v)).2) = y • bm S) :
    (𝐒).matterEmb v A (configBasisL2 (E ⊕ V) (κ × Finset n) k) =
      y • configBasisL2 (E ⊕ V) (κ × Finset n)
        (Function.update k (.inr v) ((k (.inr v)).1, S)) := by
  have h1 : (𝐒).matterEmb v A (configBasisL2 (E ⊕ V) (κ × Finset n) k) =
      placeSite (b.tensorProduct bm) (.inr v) k
        (A.lTensor (Space D) (b.tensorProduct bm (k (.inr v)))) := by
    have h : (𝐒).matterEmb v A = siteAction (b.tensorProduct bm) (.inr v) (A.lTensor (Space D)) :=
      rfl
    rw [h, siteAction_basis]
  rw [h1, Module.Basis.tensorProduct_apply, LinearMap.lTensor_tmul, h, TensorProduct.tmul_smul,
    map_smul, ← Module.Basis.tensorProduct_apply, placeSite_basis]

omit [Fintype E] [Fintype n] in
theorem modeMap_update (k : E ⊕ V → κ × Finset n) (v : V) (S : Finset n) :
    modeMap E' M (configBasisL2 (E ⊕ V) (κ × Finset n)
      (Function.update k (.inr v) ((k (.inr v)).1, S))) =
        configBasisL2 (E ⊕ V) (κ × Finset n) (emptyVertices k) ⊗ₜ
          occupiedState E' M (Function.update (fun v ↦ (k (.inr v)).2) v S) := by
  rw [modeMap_basis]
  congr 2
  · funext y
    rcases y with e | w
    · simp [emptyVertices]
    · by_cases h : w = v
      · subst h; simp [emptyVertices]
      · simp [emptyVertices, h]
  · funext w
    by_cases h : w = v
    · subst h; simp
    · simp [h]

omit [Fintype E] in
/-- The string of a vertex on a configuration. -/
theorem jwString_basis (hq : ∀ v S, τ v (bm S) = (c v * paritySign S.card) • bm S) (v : V)
    (k : E ⊕ V → κ × Finset n) :
    (𝐒).jwString τ v (configBasisL2 (E ⊕ V) (κ × Finset n) k) =
      (∏ w with w < v, c w * paritySign (k (.inr w)).2.card) •
        configBasisL2 (E ⊕ V) (κ × Finset n) k := by
  rw [jwString]
  induction (Finset.univ.filter (· < v)) using Finset.induction_on with
  | empty => rw [jwStringOn_empty, Finset.prod_empty, one_smul]; rfl
  | insert w A hw ih =>
    rw [Finset.insert_eq, (𝐒).jwStringOn_union τ (Finset.disjoint_singleton_left.2 hw),
      jwStringOn_singleton, mul_apply_eq_comp, ih, map_smul, matterString_basis hq, smul_smul,
      ← Finset.insert_eq, Finset.prod_insert hw, mul_comm]

/-- **The constant sign of a mode**: the signs `c_w` of the vertices before `v`, and that of the
mode at the vertex. -/
def modeSign (c : V → ℂ) (η : V → n → ℂ) (v : V) (a : n) : ℂ :=
  (∏ w with w < v, c w) * η v a

variable (E' M) in
/-- **The operator `ψ_{v,a}` in the modes**: the annihilation operator of a particle or the creation
operator of a hole, with the constant sign of the mode. -/
def modeAnnihilation (c : V → ℂ) (hole : V → Bool) (η : V → n → ℂ) (v : V) (a : n) :
    Module.End ℂ (FermionFock.Fock (Mode (fun _ : V ↦ n) (fun _ : E' ↦ M) fun _ : E' ↦ M)) :=
  modeSign c η v a •
    if hole v then FermionFock.cdag (.inl ⟨v, a⟩) else FermionFock.c (.inl ⟨v, a⟩)

variable (E' M) in
/-- The operator `ψ†_{v,a}` in the modes. -/
def modeCreation (c : V → ℂ) (hole : V → Bool) (η : V → n → ℂ) (v : V) (a : n) :
    Module.End ℂ (FermionFock.Fock (Mode (fun _ : V ↦ n) (fun _ : E' ↦ M) fun _ : E' ↦ M)) :=
  modeSign c η v a •
    if hole v then FermionFock.c (.inl ⟨v, a⟩) else FermionFock.cdag (.inl ⟨v, a⟩)

section Site

variable (hq : ∀ v S, τ v (bm S) = (c v * paritySign S.card) • bm S)

include hq

omit [Fintype E] in
/-- The operator that lowers the number of modes, with its string. -/
theorem modeMap_lower {v : V} {a : n} {A : Module.End ℂ Mm}
    (h1 : ∀ {S}, a ∈ S → A (bm S) =
      (η v a * paritySign (S.filter (· < a)).card) • bm (S.erase a))
    (h2 : ∀ {S}, a ∉ S → A (bm S) = 0) (ψ : (E ⊕ V → κ × Finset n) →₀ ℂ) :
    modeMap E' M (((𝐒).jwString τ v * (𝐒).matterEmb v A) ψ) =
      (modeSign c η v a • FermionFock.c (.inl ⟨v, a⟩)).lTensor _ (modeMap E' M ψ) := by
  have h3 : modeMap E' M ∘ₗ ((𝐒).jwString τ v * (𝐒).matterEmb v A) =
      (modeSign c η v a • FermionFock.c (.inl ⟨v, a⟩)).lTensor _ ∘ₗ modeMap E' M := by
    refine (configBasisL2 (E ⊕ V) (κ × Finset n)).ext fun k ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, modeMap_basis, LinearMap.lTensor_tmul,
      LinearMap.smul_apply, mul_apply_eq_comp]
    by_cases h : a ∈ (k (.inr v)).2
    · rw [matterEmb_basis_of_eq (h1 h), map_smul, jwString_basis hq, map_smul, map_smul,
        modeMap_update, c_occupiedState (fun v ↦ (k (.inr v)).2) h, smul_smul, smul_smul,
        TensorProduct.tmul_smul]
      congr 1
      rw [Finset.prod_mul_distrib, modeSign]
      have h4 : ∏ w with w < v, paritySign
          (Function.update k (.inr v) ((k (.inr v)).1, (k (.inr v)).2.erase a) (.inr w)).2.card =
            ∏ w with w < v, paritySign (k (.inr w)).2.card :=
        Finset.prod_congr rfl fun w hw ↦ by
          rw [Function.update_of_ne fun h ↦
            (Finset.mem_filter.1 hw).2.ne (Sum.inr_injective h)]
      rw [h4]
      ring
    · have h5 : (0 : ℂ) • bm ∅ = 0 := zero_smul _ _
      rw [matterEmb_basis_of_eq ((h2 h).trans h5.symm), zero_smul, map_zero, map_zero,
        c_occupiedState_of_notMem (fun v ↦ (k (.inr v)).2) h, smul_zero, TensorProduct.tmul_zero]
  exact LinearMap.congr_fun h3 ψ

omit [Fintype E] in
/-- The operator that raises the number of modes, with its string. -/
theorem modeMap_raise {v : V} {a : n} {A : Module.End ℂ Mm}
    (h1 : ∀ {S}, a ∉ S → A (bm S) =
      (η v a * paritySign (S.filter (· < a)).card) • bm (insert a S))
    (h2 : ∀ {S}, a ∈ S → A (bm S) = 0) (ψ : (E ⊕ V → κ × Finset n) →₀ ℂ) :
    modeMap E' M (((𝐒).jwString τ v * (𝐒).matterEmb v A) ψ) =
      (modeSign c η v a • FermionFock.cdag (.inl ⟨v, a⟩)).lTensor _ (modeMap E' M ψ) := by
  have h3 : modeMap E' M ∘ₗ ((𝐒).jwString τ v * (𝐒).matterEmb v A) =
      (modeSign c η v a • FermionFock.cdag (.inl ⟨v, a⟩)).lTensor _ ∘ₗ modeMap E' M := by
    refine (configBasisL2 (E ⊕ V) (κ × Finset n)).ext fun k ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, modeMap_basis, LinearMap.lTensor_tmul,
      LinearMap.smul_apply, mul_apply_eq_comp]
    by_cases h : a ∈ (k (.inr v)).2
    · have h5 : (0 : ℂ) • bm ∅ = 0 := zero_smul _ _
      rw [matterEmb_basis_of_eq ((h2 h).trans h5.symm), zero_smul, map_zero, map_zero,
        cdag_occupiedState_of_mem (fun v ↦ (k (.inr v)).2) h, smul_zero, TensorProduct.tmul_zero]
    · rw [matterEmb_basis_of_eq (h1 h), map_smul, jwString_basis hq, map_smul, map_smul,
        modeMap_update, cdag_occupiedState (fun v ↦ (k (.inr v)).2) h, smul_smul, smul_smul,
        TensorProduct.tmul_smul]
      congr 1
      rw [Finset.prod_mul_distrib, modeSign]
      have h4 : ∏ w with w < v, paritySign
          (Function.update k (.inr v) ((k (.inr v)).1, insert a (k (.inr v)).2) (.inr w)).2.card =
            ∏ w with w < v, paritySign (k (.inr w)).2.card :=
        Finset.prod_congr rfl fun w hw ↦ by
          rw [Function.update_of_ne fun h ↦
            (Finset.mem_filter.1 hw).2.ne (Sum.inr_injective h)]
      rw [h4]
      ring
  exact LinearMap.congr_fun h3 ψ

variable (hm : ∀ v, IsModeSite bm (matter v) (hole v) (η v))

include hm

omit [Fintype E] in
/-- **The fermion operator `ψ_{v,a}` with its string is the operator of the mode.** -/
theorem modeMap_jwAnnihilation (v : V) (a : n) (ψ : (E ⊕ V → κ × Finset n) →₀ ℂ) :
    modeMap E' M ((𝐒).jwAnnihilation τ v a ψ) =
      (modeAnnihilation E' M c hole η v a).lTensor _ (modeMap E' M ψ) := by
  have h1 : (𝐒).jwAnnihilation τ v a = (𝐒).jwString τ v * (𝐒).matterEmb v ((matter v).ψ a) := rfl
  have h2 := hm v
  rw [h1, modeAnnihilation]
  cases h3 : hole v
  · rw [h3] at h2
    exact modeMap_lower hq h2.lower_mem h2.lower_notMem ψ
  · rw [h3] at h2
    exact modeMap_raise hq h2.raise_notMem h2.raise_mem ψ

omit [Fintype E] in
/-- **The fermion operator `ψ†_{v,a}` with its string is the operator of the mode.** -/
theorem modeMap_jwCreation (v : V) (a : n) (ψ : (E ⊕ V → κ × Finset n) →₀ ℂ) :
    modeMap E' M ((𝐒).jwCreation τ v a ψ) =
      (modeCreation E' M c hole η v a).lTensor _ (modeMap E' M ψ) := by
  have h1 : (𝐒).jwCreation τ v a = (𝐒).jwString τ v * (𝐒).matterEmb v ((matter v).ψdag a) := rfl
  have h2 := hm v
  rw [h1, modeCreation]
  cases h3 : hole v
  · rw [h3] at h2
    exact modeMap_raise hq h2.raise_notMem h2.raise_mem ψ
  · rw [h3] at h2
    exact modeMap_lower hq h2.lower_mem h2.lower_notMem ψ

omit hq hm in
theorem rTensor_sum {M₁ M₂ : Type*} [AddCommGroup M₁] [Module ℂ M₁] [AddCommGroup M₂] [Module ℂ M₂]
    {ι : Type*} (A : Finset ι) (f : ι → Module.End ℂ M₁) :
    (∑ k ∈ A, f k).rTensor M₂ = ∑ k ∈ A, (f k).rTensor M₂ :=
  map_sum (LinearMap.rTensorHom M₂) f A

omit hq hm in
omit [Fintype E] in
/-- The entries of a Wilson line are operators of the gauge field. -/
theorem modeMap_wilsonLine {x y : V} (p : Λ.Path x y) :
    ∀ (i j : n) (ψ : (E ⊕ V → κ × Finset n) →₀ ℂ),
      modeMap E' M ((𝐒).wilsonLine p i j ψ) =
        ((𝐒).wilsonLine p i j).rTensor _ (modeMap E' M ψ) := by
  induction p with
  | nil v =>
    intro i j ψ
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    · change _ = (LinearMap.id).rTensor _ _
      rw [LinearMap.rTensor_id]
      rfl
    · rw [LinearMap.rTensor_zero, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]
  | forward e p ih =>
    intro i j ψ
    rw [wilsonLine_forward, Matrix.mul_apply, LinearMap.sum_apply, map_sum, rTensor_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_apply_eq_comp, Module.End.mul_eq_comp, LinearMap.rTensor_comp, LinearMap.comp_apply,
      ← ih]
    exact modeMap_link (Λ := Λ) (matter := matter) e _ _
  | backward e p ih =>
    intro i j ψ
    rw [wilsonLine_backward, Matrix.mul_apply, LinearMap.sum_apply, map_sum, rTensor_sum,
      LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_apply_eq_comp, Module.End.mul_eq_comp, LinearMap.rTensor_comp, LinearMap.comp_apply,
      ← ih]
    exact modeMap_link (Λ := Λ) (matter := matter) e _ _

omit [Fintype E] in
/-- **The hopping term of the Hamiltonian in the modes**: `ψ†_x W(p) ψ_y` is
`Σ_{ij} W(p)_{ij} ⊗ Ψ†_{x,i} Ψ_{y,j}`, with the operators `Ψ` of the modes on the Fock space,
without strings. -/
theorem modeMap_fermionHopping {x y : V} (p : Λ.Path x y) (ψ : (E ⊕ V → κ × Finset n) →₀ ℂ) :
    modeMap E' M ((𝐒).fermionHopping τ p ψ) =
      ∑ i, ∑ j, TensorProduct.map ((𝐒).wilsonLine p i j)
        (modeCreation E' M c hole η x i * modeAnnihilation E' M c hole η y j)
          (modeMap E' M ψ) := by
  simp only [fermionHopping, dotProduct, Matrix.mulVec, Finset.mul_sum, LinearMap.sum_apply,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_apply_eq_comp, mul_apply_eq_comp, modeMap_jwCreation hq hm, modeMap_wilsonLine,
    modeMap_jwAnnihilation hq hm]
  generalize modeMap E' M ψ = φ
  have h : ((modeCreation E' M c hole η x i).lTensor ((E ⊕ V → κ × Finset n) →₀ ℂ) ∘ₗ
      ((𝐒).wilsonLine p i j).rTensor _) ∘ₗ (modeAnnihilation E' M c hole η y j).lTensor _ =
        TensorProduct.map ((𝐒).wilsonLine p i j)
          (modeCreation E' M c hole η x i * modeAnnihilation E' M c hole η y j) :=
    TensorProduct.ext' fun _ _ ↦ rfl
  exact LinearMap.congr_fun h φ

end Site

omit [Fintype E] [DecidableEq E] [Fintype n] in
/-- **The map is injective.** -/
theorem modeMap_injective [Finite n] [Finite E'] [Finite M] :
    Function.Injective (modeMap (n := n) (κ := κ) (V := V) (E := E) E' M) := by
  classical
  have _ := Fintype.ofFinite n
  have _ := Fintype.ofFinite E'
  have _ := Fintype.ofFinite M
  let F : (E ⊕ V → κ × Finset n) → ((E ⊕ V → κ × Finset n) →₀ ℂ) ⊗[ℂ]
      FermionFock.Fock (Mode (fun _ : V ↦ n) (fun _ : E' ↦ M) fun _ : E' ↦ M) →ₗ[ℂ] ℂ := fun k ↦
    LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (Finsupp.lapply (emptyVertices k))
      (FermionFock.fockInner _ (occupiedState E' M fun v ↦ (k (.inr v)).2))
  have h1 : ∀ k, F k ∘ₗ modeMap E' M = Finsupp.lapply k := fun k ↦ by
    refine (configBasisL2 (E ⊕ V) (κ × Finset n)).ext fun k' ↦ ?_
    rw [LinearMap.comp_apply, modeMap_basis]
    change (configBasisL2 (E ⊕ V) (κ × Finset n) (emptyVertices k')) (emptyVertices k) *
      FermionFock.fockInner _ (occupiedState E' M fun v ↦ (k (.inr v)).2)
        (occupiedState E' M fun v ↦ (k' (.inr v)).2) = configBasisL2 (E ⊕ V) (κ × Finset n) k' k
    rw [fockInner_occupiedState, configBasisL2_apply, configBasisL2_apply, Finsupp.single_apply,
      Finsupp.single_apply]
    by_cases h : k' = k
    · subst h; simp
    · rw [ite_eq_right (Ne.symm h)]
      by_cases h2 : emptyVertices k' = emptyVertices k
      · rw [ite_eq_right (c := (fun v ↦ (k (.inr v)).2) = _), mul_zero]
        intro h3
        refine h (funext fun x ↦ ?_)
        rcases x with e | v
        · exact congrFun h2 (.inl e)
        · have h4 : (emptyVertices k' (.inr v)).1 = (emptyVertices k (.inr v)).1 := by
            rw [h2]
          exact Prod.ext h4 (congrFun h3 v).symm
      · rw [ite_eq_right (Ne.symm h2), zero_mul]
  intro ψ ψ' h
  ext k
  have h2 := LinearMap.congr_fun (h1 k) ψ
  have h3 := LinearMap.congr_fun (h1 k) ψ'
  rw [LinearMap.comp_apply] at h2 h3
  exact h2.symm.trans ((congrArg (F k) h).trans h3)

end Map

end MatterSites
end YangMills
end LGT
end
