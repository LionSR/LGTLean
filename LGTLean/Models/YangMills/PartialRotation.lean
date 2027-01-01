/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.EvenFermionNet
import LGTLean.Models.YangMills.GaugeEnergies
import LGTLean.Models.YangMills.MatterSitesGauss

/-!
# The part of a gauge transformation on a set of sites

A gauge transformation is a product of unitary operators on the single links and vertices. The
product of the factors in a set `Y` of sites is `LGT.YangMills.MatterSites.partialL2`. It is an
operator on `Y`, and the transformation is the product of the parts on `Y` and on its complement
(`LGT.YangMills.MatterSites.partialL2_mul_compl`).

`LGT.YangMills.MatterSites.commute_partialL2`: **an even operator on `Y` that commutes with a gauge
transformation commutes with its part on `Y`.** So it is covariant with respect to the colours of
the links and of the matter in `Y`, whatever the state outside `Y` is.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

section Def

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] (b : Module.Basis κ ℂ (Space D))
  (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E) (matter : V → Matter D (Module.End ℂ Mm))

local notation "𝐒" => siteSystem b bm Λ matter

/-- A product of units of the links and of the vertices. -/
private def famEnd (a : E → (Module.End ℂ (Space D))ˣ) (c : V → (Module.End ℂ Mm)ˣ) :
    Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  MonoidHom.noncommPiCoprod (𝐒).linkUnitHom (𝐒).linkUnitHom_pairwise a *
    MonoidHom.noncommPiCoprod (𝐒).matterUnitHom (𝐒).matterUnitHom_pairwise c

private theorem famEnd_mul (a a' : E → (Module.End ℂ (Space D))ˣ)
    (c c' : V → (Module.End ℂ Mm)ˣ) :
    famEnd b bm Λ matter a c * famEnd b bm Λ matter a' c' =
      famEnd b bm Λ matter (a * a') (c * c') := by
  have h1 : Commute (MonoidHom.noncommPiCoprod (𝐒).linkUnitHom (𝐒).linkUnitHom_pairwise a')
      (MonoidHom.noncommPiCoprod (𝐒).matterUnitHom (𝐒).matterUnitHom_pairwise c) :=
    MonoidHom.commute_noncommPiCoprod_apply (𝐒).matterUnitHom
      (hcomm := (𝐒).matterUnitHom_pairwise) _ _ fun v ↦
        (MonoidHom.commute_noncommPiCoprod_apply (𝐒).linkUnitHom
          (hcomm := (𝐒).linkUnitHom_pairwise) _ _ fun e ↦
            ((𝐒).link_matter_commute e v _ _).symm).symm
  rw [famEnd, famEnd, famEnd, map_mul, map_mul, mul_assoc, ← mul_assoc _ _
    (MonoidHom.noncommPiCoprod (𝐒).matterUnitHom (𝐒).matterUnitHom_pairwise c'), ← h1.eq]
  simp only [mul_assoc]

/-- The part of the gauge transformation `g` on the sites of `Y`, on finitely supported
functions. -/
def partialEnd (Y : Finset (E ⊕ V)) (g : V → G) : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ) :=
  famEnd b bm Λ matter (fun e ↦ if .inl e ∈ Y then (𝐒).linkAct e g else 1)
    fun v ↦ if .inr v ∈ Y then (𝐒).matterAct v g else 1

/-- **The part of the gauge transformation `g` on the sites of `Y`.** -/
def partialL2 (Y : Finset (E ⊕ V)) (g : V → G) :
    ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m) :=
  extendL2 (configBasisL2 (E ⊕ V) (κ × m)) (partialEnd b bm Λ matter Y g)

variable {b bm Λ matter}

theorem partialEnd_univ (g : V → G) : partialEnd b bm Λ matter Finset.univ g =
    ((𝐒).gauge g).val := by
  simp only [partialEnd, Finset.mem_univ, ite_true]
  rfl

theorem partialEnd_empty (g : V → G) : partialEnd b bm Λ matter ∅ g = 1 := by
  simp only [partialEnd, Finset.notMem_empty, ite_false, famEnd]
  change MonoidHom.noncommPiCoprod (𝐒).linkUnitHom (𝐒).linkUnitHom_pairwise 1 *
    MonoidHom.noncommPiCoprod (𝐒).matterUnitHom (𝐒).matterUnitHom_pairwise 1 = 1
  rw [map_one, map_one, one_mul]

theorem partialEnd_mul (Y : Finset (E ⊕ V)) (g h : V → G) :
    partialEnd b bm Λ matter Y (g * h) =
      partialEnd b bm Λ matter Y g * partialEnd b bm Λ matter Y h := by
  rw [partialEnd, partialEnd, partialEnd, famEnd_mul]
  congr 1
  · funext e
    rw [Pi.mul_apply, map_mul]
    split_ifs <;> simp
  · funext v
    rw [Pi.mul_apply, map_mul]
    split_ifs <;> simp

theorem partialEnd_union {Y Y' : Finset (E ⊕ V)} (hY : Disjoint Y Y') (g : V → G) :
    partialEnd b bm Λ matter (Y ∪ Y') g =
      partialEnd b bm Λ matter Y g * partialEnd b bm Λ matter Y' g := by
  rw [partialEnd, partialEnd, partialEnd, famEnd_mul]
  congr 1
  · funext e
    rw [Pi.mul_apply]
    by_cases h : .inl e ∈ Y
    · simp [h, Finset.disjoint_left.1 hY h]
    · simp [h]
  · funext v
    rw [Pi.mul_apply]
    by_cases h : .inr v ∈ Y
    · simp [h, Finset.disjoint_left.1 hY h]
    · simp [h]

/-- The parts of a gauge transformation are in every submonoid that contains the factors of their
sites. -/
theorem partialEnd_mem (N : Submonoid (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)))
    {Y : Finset (E ⊕ V)} {g : V → G}
    (hl : ∀ e, .inl e ∈ Y →
      linkAlg V b bm e (leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) ∈ N)
    (hm : ∀ v, .inr v ∈ Y → matterAlg E b bm v ((matter v).charge (g v)).val ∈ N) :
    partialEnd b bm Λ matter Y g ∈ N := by
  refine mul_mem ?_ ?_
  · refine Submonoid.noncommProd_mem N Finset.univ
      (fun e ↦ (𝐒).linkUnitHom e (if .inl e ∈ Y then (𝐒).linkAct e g else 1))
      (fun _ _ _ _ h ↦ (𝐒).linkUnitHom_pairwise h _ _) fun e _ ↦ ?_
    split_ifs with h
    · exact hl e h
    · rw [map_one]; exact one_mem N
  · refine Submonoid.noncommProd_mem N Finset.univ
      (fun v ↦ (𝐒).matterUnitHom v (if .inr v ∈ Y then (𝐒).matterAct v g else 1))
      (fun _ _ _ _ h ↦ (𝐒).matterUnitHom_pairwise h _ _) fun v _ ↦ ?_
    split_ifs with h
    · exact hm v h
    · rw [map_one]; exact one_mem N

/-- The part on one link. -/
theorem partialEnd_inl (e : E) (g : V → G) : partialEnd b bm Λ matter {.inl e} g =
    linkAlg V b bm e (leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) := by
  have h1 : (fun e' ↦ if (.inl e' : E ⊕ V) ∈ ({.inl e} : Finset (E ⊕ V)) then (𝐒).linkAct e' g
      else 1) = Pi.mulSingle e ((𝐒).linkAct e g) := by
    funext e'
    by_cases h : e' = e
    · subst h; simp
    · simp [h]
  have h2 : (fun v ↦ if (.inr v : E ⊕ V) ∈ ({.inl e} : Finset (E ⊕ V)) then (𝐒).matterAct v g
      else 1) = 1 := by
    funext v
    simp
  rw [partialEnd, h1, h2, famEnd, map_one, mul_one, MonoidHom.noncommPiCoprod_mulSingle]
  rfl

/-- The part on one vertex. -/
theorem partialEnd_inr (v : V) (g : V → G) : partialEnd b bm Λ matter {.inr v} g =
    matterAlg E b bm v ((matter v).charge (g v)).val := by
  have h1 : (fun e ↦ if (.inl e : E ⊕ V) ∈ ({.inr v} : Finset (E ⊕ V)) then (𝐒).linkAct e g
      else 1) = 1 := by
    funext e
    simp
  have h2 : (fun w ↦ if (.inr w : E ⊕ V) ∈ ({.inr v} : Finset (E ⊕ V)) then (𝐒).matterAct w g
      else 1) = Pi.mulSingle v ((𝐒).matterAct v g) := by
    funext w
    by_cases h : w = v
    · subst h; simp
    · simp [h]
  rw [partialEnd, h1, h2, famEnd, map_one, one_mul, MonoidHom.noncommPiCoprod_mulSingle]
  rfl

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM

theorem partialEnd_mem_isometrySubmonoid (Y : Finset (E ⊕ V)) (g : V → G) :
    partialEnd b bm Λ matter Y g ∈ isometrySubmonoid (configBasisL2 (E ⊕ V) (κ × m)) := by
  refine partialEnd_mem _ (fun e _ ↦ ?_) fun v _ ↦ ?_
  · rw [map_mul]
    exact mul_mem ((isAdjoint_linkAlg e (hl _)).mem_isometrySubmonoid
        (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]))
      ((isAdjoint_linkAlg e (hr _)).mem_isometrySubmonoid
        (by rw [← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one]))
  · exact (isAdjoint_matterAlg v ((hM v).charge _)).mem_isometrySubmonoid
      (by rw [← map_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one,
        map_one])

theorem isL2Bounded_partialEnd (Y : Finset (E ⊕ V)) (g : V → G) :
    IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) (partialEnd b bm Λ matter Y g) 1 :=
  isL2Bounded_of_mem_isometrySubmonoid (partialEnd_mem_isometrySubmonoid hl hr hM Y g)

theorem partialL2_mul (Y : Finset (E ⊕ V)) (g h : V → G) :
    partialL2 b bm Λ matter Y (g * h) =
      partialL2 b bm Λ matter Y g * partialL2 b bm Λ matter Y h := by
  rw [partialL2, partialEnd_mul, extendL2_mul zero_le_one (isL2Bounded_partialEnd hl hr hM Y g)
    (isL2Bounded_partialEnd hl hr hM Y h)]
  rfl

theorem partialL2_union {Y Y' : Finset (E ⊕ V)} (hY : Disjoint Y Y') (g : V → G) :
    partialL2 b bm Λ matter (Y ∪ Y') g =
      partialL2 b bm Λ matter Y g * partialL2 b bm Λ matter Y' g := by
  rw [partialL2, partialEnd_union hY, extendL2_mul zero_le_one
    (isL2Bounded_partialEnd hl hr hM Y g) (isL2Bounded_partialEnd hl hr hM Y' g)]
  rfl

/-- **The transformation is the product of its parts on `Y` and on the complement.** -/
theorem partialL2_mul_compl (Y : Finset (E ⊕ V)) (g : V → G) :
    partialL2 b bm Λ matter Y g * partialL2 b bm Λ matter Yᶜ g = gaugeL2 b bm Λ matter g := by
  rw [← partialL2_union hl hr hM disjoint_compl_right, Finset.union_compl, partialL2,
    partialEnd_univ]
  rfl

omit hl hr hM in
theorem partialL2_one (Y : Finset (E ⊕ V)) : partialL2 b bm Λ matter Y 1 = 1 := by
  have h1 : partialEnd b bm Λ matter Y (1 : V → G) = 1 := by
    simp only [partialEnd, map_one, ite_self]
    change famEnd b bm Λ matter 1 1 = 1
    rw [famEnd, map_one, map_one, one_mul]
  rw [partialL2, h1]
  exact extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl

theorem partialL2_isometry (Y : Finset (E ⊕ V)) (g : V → G) (ψ φ : ConfigL2 (E ⊕ V) (κ × m)) :
    ⟪partialL2 b bm Λ matter Y g ψ, partialL2 b bm Λ matter Y g φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  have h1 := isL2Bounded_partialEnd (Λ := Λ) (matter := matter) hl hr hM Y g
  refine (denseRange_toL2 (configBasisL2 (E ⊕ V) (κ × m))).induction_on₂
    (p := fun ψ φ ↦ ⟪partialL2 b bm Λ matter Y g ψ, partialL2 b bm Λ matter Y g φ⟫_ℂ = ⟪ψ, φ⟫_ℂ)
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y ↦ ?_) ψ φ
  rw [partialL2, extendL2_toL2 h1, extendL2_toL2 h1, inner_toL2, inner_toL2]
  exact partialEnd_mem_isometrySubmonoid hl hr hM Y g x y

/-- **The adjoint of a part is the part of the inverse.** -/
theorem star_partialL2 (Y : Finset (E ⊕ V)) (g : V → G) :
    star (partialL2 b bm Λ matter Y g) = partialL2 b bm Λ matter Y g⁻¹ := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ χ ↦ ?_
  have h1 : partialL2 b bm Λ matter Y g (partialL2 b bm Λ matter Y g⁻¹ ψ) = ψ := by
    rw [← mul_apply_eq_comp, ← partialL2_mul hl hr hM, mul_inv_cancel, partialL2_one]
    rfl
  rw [← partialL2_isometry hl hr hM Y g, h1]

/-- The parts at different vertices commute. -/
theorem commute_partialL2_vertex (Y : Finset (E ⊕ V)) {v w : V} (hvw : v ≠ w) (g h : G) :
    Commute (partialL2 b bm Λ matter Y (Pi.mulSingle v g))
      (partialL2 b bm Λ matter Y (Pi.mulSingle w h)) := by
  change _ * _ = _ * _
  rw [← partialL2_mul hl hr hM, ← partialL2_mul hl hr hM]
  exact congrArg _ (Pi.mulSingle_commute (f := fun _ : V ↦ G) hvw g h).eq

/-- **The part on `Y` is an operator on `Y`.** -/
theorem partialL2_mem (Y : Finset (E ⊕ V)) (g : V → G) :
    partialL2 b bm Λ matter Y g ∈ (configNet (E ⊕ V) (κ × m)).region Y := by
  classical
  let I := isometrySubmonoid (configBasisL2 (E ⊕ V) (κ × m))
  have h1 {A : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} (hA : A ∈ I) :
      IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) A 1 := isL2Bounded_of_mem_isometrySubmonoid hA
  have hone : extendL2 (configBasisL2 (E ⊕ V) (κ × m)) 1 = 1 :=
    extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl
  let N : Submonoid (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) :=
    { carrier := {A | A ∈ I ∧ extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A ∈
        (configNet (E ⊕ V) (κ × m)).region Y}
      one_mem' := ⟨one_mem _, by rw [hone]; exact one_mem _⟩
      mul_mem' := fun {A B} hA hB ↦ ⟨mul_mem hA.1 hB.1, by
        rw [extendL2_mul zero_le_one (h1 hA.1) (h1 hB.1)]
        exact mul_mem hA.2 hB.2⟩ }
  refine (partialEnd_mem (b := b) (bm := bm) (Λ := Λ) (matter := matter) N
    (fun e he ↦ ?_) fun w hw ↦ ?_).2
  · have h2 : IsAdjoint b (leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e)))
        (rightHom D (g (Λ.dst e))⁻¹ * leftHom D (g (Λ.src e))⁻¹) := (hl _).mul (hr _)
    have h3 : rightHom D (g (Λ.dst e))⁻¹ * leftHom D (g (Λ.src e))⁻¹ *
        (leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) = 1 := by
      rw [mul_assoc, ← mul_assoc (leftHom D (g (Λ.src e))⁻¹), ← map_mul, inv_mul_cancel, map_one,
        one_mul, ← map_mul, inv_mul_cancel, map_one]
    refine ⟨(isAdjoint_linkAlg e h2).mem_isometrySubmonoid (by rw [← map_mul, h3, map_one]), ?_⟩
    exact (configNet (E ⊕ V) (κ × m)).mem_region_of_subset (Finset.singleton_subset_iff.2 he)
      (isProductSum_linkAlg (V := V) (bm := bm) e (hasDefect_of_mul_eq_one h2 h3)).2.mem_region
  · have h2 := (hM w).charge (g w)
    have h3 : ((matter w).charge (g w)⁻¹).val * ((matter w).charge (g w)).val = 1 := by
      rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
    refine ⟨(isAdjoint_matterAlg w h2).mem_isometrySubmonoid (by rw [← map_mul, h3, map_one]), ?_⟩
    exact (configNet (E ⊕ V) (κ × m)).mem_region_of_subset (Finset.singleton_subset_iff.2 hw)
      (isProductSum_matterAlg (E := E) (b := b) w (hasDefect_of_mul_eq_one h2 h3)).2.mem_region

/-- A configuration that is fixed by the factors of the sites of `Y` is fixed by the part. -/
theorem partialL2_ketL2_of_fixed {Y : Finset (E ⊕ V)} {g : V → G} {x : E ⊕ V → κ × m}
    (h1 : ∀ e, .inl e ∈ Y → linkAlg V b bm e (leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e)))
      (configBasisL2 _ _ x) = configBasisL2 _ _ x)
    (h2 : ∀ v, .inr v ∈ Y → matterAlg E b bm v ((matter v).charge (g v)).val
      (configBasisL2 _ _ x) = configBasisL2 _ _ x) :
    partialL2 b bm Λ matter Y g (ketL2 x) = ketL2 x := by
  let N : Submonoid (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) :=
    { carrier := {A | A (configBasisL2 _ _ x) = configBasisL2 _ _ x}
      one_mem' := rfl
      mul_mem' := fun {A B} hA hB ↦ by
        change A (B _) = _
        rw [show B _ = _ from hB, show A _ = _ from hA] }
  rw [← toL2_configBasisL2, partialL2, extendL2_toL2 (isL2Bounded_partialEnd hl hr hM Y g)]
  exact congrArg _ (partialEnd_mem (Λ := Λ) (matter := matter) N h1 h2)

end Def

/-! ### Even operators -/

/-- An operator on `S` that preserves the parities of the states of all sites is in the net of the
even operators. -/
theorem mem_fermionRegion_of_configNet {𝔼 κ : Type*} [Fintype 𝔼] [DecidableEq 𝔼]
    {p : 𝔼 → κ → ZMod 2} {r : 𝔼 → 𝔼 → Prop} [DecidableRel r] {S : Finset 𝔼}
    {O : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} (hO : O ∈ (configNet 𝔼 κ).region S)
    (h : ∀ x y, O (ketL2 y) x ≠ 0 → ∀ e, p e (x e) = p e (y e)) : O ∈ fermionRegion p r S := by
  have hcut : ∀ x y : 𝔼 → κ, (∀ e, p e (x e) = p e (y e)) →
      cutExponent p r S x = cutExponent p r S y := fun x y h ↦ by
    rw [cutExponent, pairExponent, pairExponent]
    simp only [h]
  have hs : ∀ x y : 𝔼 → κ,
      paritySign (cutExponent p r S x + cutExponent p r S y) * O (ketL2 y) x = O (ketL2 y) x := by
    intro x y
    by_cases h0 : O (ketL2 y) x = 0
    · rw [h0, mul_zero]
    · rw [hcut x y (h x y h0), CharTwo.add_self_eq_zero, paritySign_zero, one_mul]
  rw [mem_configNet_region_iff] at hO
  refine mem_fermionRegion_iff.2 ⟨⟨hO.1, fun x y x' y' h1 h2 h3 h4 ↦ ?_⟩, fun x y hxy ↦ ?_⟩
  · rw [hs, hs]
    exact hO.2 x y x' y' h1 h2 h3 h4
  · rw [parity, parity]
    exact Finset.sum_congr rfl fun e _ ↦ h x y hxy e

section Sector

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {δ : V → m → ℝ}
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM

/-- **The parts preserve the representations, the idle factors and `δ`.** -/
theorem sameSector_of_partialL2_ne_zero (hb : IsIrrepBasis R b)
    (hδ : ∀ v g ν ν', bm.repr (((matter v).charge g).val (bm ν)) ν' ≠ 0 → δ v ν' = δ v ν)
    {Y : Finset (E ⊕ V)} (g : V → G) {x y : E ⊕ V → (Σ J, d J × d J) × m}
    (hxy : partialL2 b bm Λ matter Y g (ketL2 y) x ≠ 0) : SameSector δ x y := by
  classical
  have hY := partialL2_mem (Λ := Λ) (matter := matter) hl hr hM Y g
  have hY' := partialL2_mem (Λ := Λ) (matter := matter) hl hr hM Yᶜ g
  have hout : ∀ s ∉ Y, x s = y s := fun s hs ↦ by_contra fun hne ↦
    hxy ((mem_configNet_region_iff.1 hY).1 x y ⟨s, hs, hne⟩)
  -- a configuration that the other part reaches
  obtain ⟨z, hz⟩ : ∃ z, partialL2 b bm Λ matter Yᶜ g (ketL2 y) z ≠ 0 := by
    by_contra! h0
    have h1 : partialL2 b bm Λ matter Yᶜ g (ketL2 y) = 0 := lp.ext (funext h0)
    have h2 := partialL2_isometry (Λ := Λ) (matter := matter) hl hr hM Yᶜ g (ketL2 y) (ketL2 y)
    rw [h1, inner_zero_left, inner_ketL2, ketL2_apply, ite_eq_left rfl] at h2
    exact zero_ne_one h2
  have hzY : ∀ s ∈ Y, z s = y s := fun s hs ↦ by_contra fun hne ↦
    hz ((mem_configNet_region_iff.1 hY').1 z y ⟨s, fun h ↦ Finset.mem_compl.1 h hs, hne⟩)
  set w := Y.piecewise x z with hw
  have h1 : Y.piecewise y w = z := by
    funext s
    by_cases hs : s ∈ Y
    · rw [Finset.piecewise_eq_of_mem _ _ _ hs, hzY s hs]
    · rw [Finset.piecewise_eq_of_notMem _ _ _ hs, hw, Finset.piecewise_eq_of_notMem _ _ _ hs]
  have h2 : partialL2 b bm Λ matter Y g (ketL2 z) w ≠ 0 := by
    rw [(mem_configNet_region_iff.1 hY).2 w z x y
      (fun s hs ↦ Finset.piecewise_eq_of_mem _ _ _ hs) hzY
      (fun s hs ↦ Finset.piecewise_eq_of_notMem _ _ _ hs) hout]
    exact hxy
  have h3 : gaugeL2 b bm Λ matter g (ketL2 y) w ≠ 0 := by
    rw [← partialL2_mul_compl hl hr hM Y g, configNet_mul_apply disjoint_compl_right hY hY', h1]
    exact mul_ne_zero h2 hz
  have h4 := sameSector_of_gaugeL2_ne_zero hl hr hM hb hδ g h3
  have h5 : ∀ s, x s = w s ∨ x s = y s := fun s ↦ by
    by_cases hs : s ∈ Y
    · exact .inl (Finset.piecewise_eq_of_mem _ _ _ hs).symm
    · exact .inr (hout s hs)
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · rcases h5 (.inl e) with h | h <;> rw [h]
    exact h4.link e
  · rcases h5 (.inl e) with h | h <;> rw [h]
    exact h4.idle e
  · rcases h5 (.inr v) with h | h <;> rw [h]
    exact h4.site v
  · rcases h5 (.inr v) with h | h <;> rw [h]
    exact h4.matter v

/-- **An even operator on `Y` that commutes with a gauge transformation commutes with its part on
`Y`**, if the parity of the matter is a function of `δ`. -/
theorem commute_partialL2 (hb : IsIrrepBasis R b)
    (hδ : ∀ v g ν ν', bm.repr (((matter v).charge g).val (bm ν)) ν' ≠ 0 → δ v ν' = δ v ν)
    {t : V → m → ℂ} {μ₀ : m} (ht : ∀ v ν ν', δ v ν = δ v ν' → t v ν = t v ν') {r : V ↪ ℕ}
    {Y : Finset (E ⊕ V)} (g : V → G)
    {T : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ] ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hT : T ∈ (evenNet (E := E) (Σ J, d J × d J) t μ₀ r).region Y)
    (hTg : Commute T (gaugeL2 b bm Λ matter g)) :
    Commute T (partialL2 b bm Λ matter Y g) := by
  let _ := rankOrder r
  have h1 : partialL2 b bm Λ matter Yᶜ g ∈
      (evenNet (E := E) (Σ J, d J × d J) t μ₀ r).region Yᶜ := by
    refine mem_fermionRegion_of_configNet (partialL2_mem hl hr hM Yᶜ g) fun x y hxy s ↦ ?_
    have h2 := sameSector_of_partialL2_ne_zero hl hr hM hb hδ g hxy
    rcases s with e | v
    · rfl
    · change (if _ then _ else _) = if _ then _ else _
      rw [ht v _ _ (h2.matter v)]
  have h2 : Commute T (partialL2 b bm Λ matter Yᶜ g) :=
    (evenNet (E := E) (Σ J, d J × d J) t μ₀ r).commute_of_disjoint disjoint_compl_right hT h1
  -- cancel the part outside
  have h3 : partialL2 b bm Λ matter Yᶜ g * partialL2 b bm Λ matter Yᶜ g⁻¹ = 1 := by
    rw [← partialL2_mul hl hr hM, mul_inv_cancel, partialL2_one]
  have h4 : partialL2 b bm Λ matter Y g =
      gaugeL2 b bm Λ matter g * partialL2 b bm Λ matter Yᶜ g⁻¹ := by
    rw [← partialL2_mul_compl hl hr hM Y g, mul_assoc, h3, mul_one]
  have h5 : Commute T (partialL2 b bm Λ matter Yᶜ g⁻¹) := by
    have h6 : partialL2 b bm Λ matter Yᶜ g⁻¹ * partialL2 b bm Λ matter Yᶜ g = 1 := by
      rw [← partialL2_mul hl hr hM, inv_mul_cancel, partialL2_one]
    change T * _ = _ * T
    calc _ = 1 * T * partialL2 b bm Λ matter Yᶜ g⁻¹ := by rw [one_mul]
      _ = partialL2 b bm Λ matter Yᶜ g⁻¹ * (partialL2 b bm Λ matter Yᶜ g * T) *
          partialL2 b bm Λ matter Yᶜ g⁻¹ := by rw [← h6]; simp only [mul_assoc]
      _ = partialL2 b bm Λ matter Yᶜ g⁻¹ * T *
          (partialL2 b bm Λ matter Yᶜ g * partialL2 b bm Λ matter Yᶜ g⁻¹) := by
        rw [← h2.eq]; simp only [mul_assoc]
      _ = _ := by rw [h3, mul_one]
  rw [h4]
  exact hTg.mul_right h5

end Sector

end MatterSites

end YangMills

end LGT

end
