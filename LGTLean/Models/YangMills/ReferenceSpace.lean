/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.ColourConfig
import LGTLean.Models.YangMills.PartialRotationSchur

/-!
# The space of a reference state in a region

A reference state of a gauge theory in a region `X`, such as a string of flux, is described by a
condition `P` on the labels of the links and vertices in `X`, and by the set `F` of the vertices at
which the colours in `X` are coupled to a singlet. `LGT.YangMills.MatterSites.refSpace` is the space
of the states whose configurations satisfy `P` and which the rotations restricted to `X` fix at the
vertices in `F`, and `LGT.YangMills.MatterSites.refProj` the projection on it. The states are
arbitrary outside `X`.

If `P` depends only on the sites in `X` and is a condition on the sectors, then the projection is a
gauge-invariant even operator on `X`. `LGT.YangMills.MatterSites.exists_of_one_sub_refProj`: a
gauge-invariant operator `T` on `X` takes the space to itself up to a change of the labels.
-/

open Matrix ManyBody Module LGT.CompactGroup LGT.ProductVacuum LGT.FluxTail
open scoped TensorProduct lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {μ₀ : m}
  {X : Finset (E ⊕ V)} {P : (E ⊕ V → (Σ J, d J × d J) × m) → Prop} {F : Set V}
  {x y : E ⊕ V → (Σ J, d J × d J) × m} {δ : V → m → ℝ} {t : V → m → ℂ} {rk : V ↪ ℕ}

/-! ### The space -/

variable (b bm Λ matter) in
/-- **The states with the labels `P` that the rotations restricted to `X` fix at the vertices in
`F`.** -/
def refSpace (P : (E ⊕ V → (Σ J, d J × d J) × m) → Prop) (F : Set V) (X : Finset (E ⊕ V)) :
    Submodule ℂ (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)) where
  carrier := {ψ | (∀ x, ψ x ≠ 0 → P x) ∧ ∀ v ∈ F, ∀ h,
    partialL2 b bm Λ matter X (Pi.mulSingle v h) ψ = ψ}
  zero_mem' := ⟨fun _ h ↦ (h rfl).elim, fun _ _ _ ↦ map_zero _⟩
  add_mem' := fun {ψ φ} hψ hφ ↦ ⟨fun x hx ↦ by
    by_cases h0 : ψ x = 0
    · refine hφ.1 x fun h1 ↦ hx ?_
      change ψ x + φ x = 0
      rw [h0, h1, add_zero]
    · exact hψ.1 x h0, fun v hv h ↦ by
      rw [map_add, hψ.2 v hv h, hφ.2 v hv h]⟩
  smul_mem' := fun c ψ hψ ↦ ⟨fun x hx ↦ hψ.1 x (right_ne_zero_of_mul hx),
    fun v hv h ↦ by rw [map_smul, hψ.2 v hv h]⟩

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem isClosed_refSpace : IsClosed (refSpace b bm Λ matter P F X :
    Set (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m))) := by
  have h1 : (refSpace b bm Λ matter P F X : Set (ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m))) =
      (⋂ x, ⋂ _ : ¬P x, {ψ | ψ x = 0}) ∩ ⋂ v ∈ F, ⋂ h,
        {ψ | partialL2 b bm Λ matter X (Pi.mulSingle v h) ψ = ψ} := by
    ext ψ
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    change (∀ x, ψ x ≠ 0 → P x) ∧ _ ↔ _
    exact and_congr (forall_congr' fun x ↦ not_imp_comm) Iff.rfl
  rw [h1]
  refine IsClosed.inter (isClosed_iInter fun x ↦ isClosed_iInter fun _ ↦ isClosed_eq
    (lp.evalCLM ℂ (fun _ ↦ ℂ) 2 x).continuous continuous_const) ?_
  exact isClosed_iInter fun v ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun h ↦
    isClosed_eq (ContinuousLinearMap.continuous _) continuous_id

instance : CompleteSpace (refSpace b bm Λ matter P F X) :=
  isClosed_refSpace.completeSpace_coe

variable (b bm Λ matter) in
/-- **The projection on the space of the reference.** -/
def refProj (P : (E ⊕ V → (Σ J, d J × d J) × m) → Prop) (F : Set V) (X : Finset (E ⊕ V)) :
    ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
    ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) :=
  (refSpace b bm Λ matter P F X).starProjection

local notation "𝐊" => refSpace b bm Λ matter P F X
local notation "𝐏" => refProj b bm Λ matter P F X
local notation "𝐑" => partialL2 b bm Λ matter X

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem star_refProj : star 𝐏 = 𝐏 := isSelfAdjoint_starProjection _

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem refProj_mem_space (ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)) : 𝐏 ψ ∈ 𝐊 :=
  Submodule.starProjection_apply_mem _ ψ

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem refProj_eq_self {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)} (h : ψ ∈ 𝐊) : 𝐏 ψ = ψ :=
  Submodule.starProjection_eq_self_iff.2 h

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem refProj_mul_self : 𝐏 * 𝐏 = 𝐏 :=
  ContinuousLinearMap.ext fun ψ ↦ refProj_eq_self (refProj_mem_space ψ)

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
/-- The matrix elements of `Π_X` connect configurations with the labels of the reference. -/
theorem of_refProj_ne_zero (h : 𝐏 (ketL2 y) x ≠ 0) : P x ∧ P y := by
  refine ⟨(refProj_mem_space _).1 x h, (refProj_mem_space (b := b) (bm := bm) (Λ := Λ)
    (matter := matter) (F := F) (X := X) (ketL2 x)).1 y fun h0 ↦ h ?_⟩
  rw [← star_refProj, star_ketL2_apply, h0, star_zero]

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-! ### The symmetries of the space -/

section Symmetry

include hl hr hM

omit hl hr hM [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- An operator that commutes with the restricted rotations and does not leave the labels of the
reference preserves the space. -/
theorem apply_mem_refSpace {U : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
      ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hU : ∀ x y, U (ketL2 y) x ≠ 0 → P y → P x)
    (hc : ∀ v h, Commute (𝐑 (Pi.mulSingle v h)) U)
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)} (hψ : ψ ∈ 𝐊) : U ψ ∈ 𝐊 := by
  refine ⟨fun x hx ↦ ?_, fun v hv h ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := exists_ne_zero_of_apply_ne_zero hx
    exact hU x y hxy (hψ.1 y hy)
  · have h4 := DFunLike.congr_fun (hc v h).eq ψ
    change 𝐑 _ (U ψ) = U (𝐑 _ ψ) at h4
    rw [h4, hψ.2 v hv h]

variable (hb : IsIrrepBasis R b)
  (hδ : ∀ v g ν ν', bm.repr (((matter v).charge g).val (bm ν)) ν' ≠ 0 → δ v ν' = δ v ν)
  (hP : ∀ x y, SameSector δ x y → P y → P x)

include hb hδ hP

/-- The parts of the gauge transformations on `X` preserve the space. -/
theorem partialL2_mem_refSpace (g : V → G) {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hψ : ψ ∈ 𝐊) : 𝐑 g ψ ∈ 𝐊 := by
  refine ⟨fun x hx ↦ ?_, fun v hv h ↦ ?_⟩
  · obtain ⟨y, hy, hxy⟩ := exists_ne_zero_of_apply_ne_zero hx
    exact hP x y (sameSector_of_partialL2_ne_zero hl hr hM hb hδ g hxy) (hψ.1 y hy)
  · have h4 : (Pi.mulSingle v h : V → G) * g = g * Pi.mulSingle v ((g v)⁻¹ * h * g v) := by
      funext w
      by_cases hw : w = v
      · subst hw
        simp only [Pi.mul_apply, Pi.mulSingle_eq_same]
        group
      · simp [Pi.mulSingle_eq_of_ne hw]
    rw [← mul_apply_eq_comp, ← partialL2_mul hl hr hM, h4, partialL2_mul hl hr hM,
      mul_apply_eq_comp, hψ.2 v hv]

/-- **`Π_X` commutes with the parts of the gauge transformations on `X`.** -/
theorem commute_refProj_partialL2 (g : V → G) : Commute 𝐏 (𝐑 g) := by
  refine commute_starProjection_of_mapsTo
    (fun ψ hψ ↦ partialL2_mem_refSpace hl hr hM hb hδ hP g hψ) fun ψ hψ ↦ ?_
  rw [star_partialL2 hl hr hM]
  exact partialL2_mem_refSpace hl hr hM hb hδ hP g⁻¹ hψ

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] hb hδ hP in
/-- **`Π_X` is an operator on `X`.** -/
theorem refProj_mem_configNet (hPX : ∀ x y, (∀ u ∈ X, x u = y u) → P y → P x) :
    𝐏 ∈ (configNet (E ⊕ V) ((Σ J, d J × d J) × m)).region X := by
  classical
  have hloc : ∀ v h, 𝐑 (Pi.mulSingle v h) ∈
      Subalgebra.centralizer ℂ (configOutsideOperators (E ⊕ V) ((Σ J, d J × d J) × m) X) :=
    fun v h ↦ partialL2_mem hl hr hM X _
  change _ ∈ Subalgebra.centralizer ℂ _
  rw [Subalgebra.mem_centralizer_iff]
  have hpres : ∀ U ∈ configOutsideOperators (E ⊕ V) ((Σ J, d J × d J) × m) X, ∀ ψ ∈ 𝐊,
      U ψ ∈ 𝐊 := fun U hU ψ hψ ↦ by
    refine apply_mem_refSpace (fun x y hxy hy ↦ ?_)
      (fun v h ↦ ((Subalgebra.mem_centralizer_iff ℂ).1 (hloc v h) U hU).symm) hψ
    rcases hU with ⟨π, hπ, rfl⟩ | ⟨e, he, a, rfl⟩
    · change embedL2 (configPerm π) (ketL2 y) x ≠ 0 at hxy
      rw [embedL2_ketL2, ketL2_apply] at hxy
      have h1 : x = configPerm π y := by_contra fun h ↦ hxy (ite_eq_right h)
      refine hPX x y (fun u hu ↦ ?_) hy
      rw [h1]
      change π u (y u) = y u
      rw [hπ u hu]
      rfl
    · rw [siteProjection_apply, ketL2_apply] at hxy
      have h1 : x = y := by_contra fun h ↦ hxy (by rw [ite_eq_right h, ite_self])
      rwa [h1]
  rintro U (⟨π, hπ, rfl⟩ | ⟨e, he, a, rfl⟩)
  · -- a permutation; its adjoint is the inverse permutation
    set U := (embedL2 (configPerm (E := E ⊕ V) (κ := (Σ J, d J × d J) × m) π)).toContinuousLinearMap
      with hU
    set U' := (embedL2 (configPerm (E := E ⊕ V) (κ := (Σ J, d J × d J) × m)
      fun e ↦ (π e).symm)).toContinuousLinearMap with hU'
    have h1 : ∀ ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m), U (U' ψ) = ψ := by
      have h2 : U * U' = 1 := ext_ketL2 fun y ↦ by
        change embedL2 (configPerm π) (embedL2 (configPerm fun e ↦ (π e).symm) (ketL2 y)) = _
        rw [embedL2_ketL2, embedL2_ketL2]
        change _ = ketL2 y
        congr 1
        funext e
        exact (π e).apply_symm_apply _
      exact DFunLike.congr_fun h2
    have h2 : star U = U' := by
      symm
      refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ χ ↦ ?_
      rw [← (embedL2 (configPerm π)).inner_map_map (U' ψ) χ]
      exact congrArg (fun φ ↦ ⟪φ, U χ⟫_ℂ) (h1 ψ)
    refine (commute_starProjection_of_mapsTo (fun ψ hψ ↦ hpres _ (.inl ⟨π, hπ, rfl⟩) ψ hψ)
      fun ψ hψ ↦ ?_).eq.symm
    rw [h2]
    exact hpres _ (.inl ⟨fun e ↦ (π e).symm, fun e he ↦ by
      change (π e).symm = 1
      rw [hπ e he]; rfl, rfl⟩) ψ hψ
  · have h2 : star (siteProjection e a : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ] _) =
        siteProjection e a := by
      refine ext_ketL2_apply fun x y ↦ ?_
      rw [star_ketL2_apply, siteProjection_apply, siteProjection_apply, ketL2_apply, ketL2_apply]
      by_cases h : x = y
      · subst h; split_ifs <;> simp
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]; simp
    refine (commute_starProjection_of_mapsTo (fun ψ hψ ↦ hpres _ (.inr ⟨e, he, a, rfl⟩) ψ hψ)
      fun ψ hψ ↦ ?_).eq.symm
    rw [h2]
    exact hpres _ (.inr ⟨e, he, a, rfl⟩) ψ hψ

omit [TopologicalSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] hb hδ hP in
/-- **`Π_X` is an even operator on `X`.** -/
theorem refProj_mem_evenNet (hPX : ∀ x y, (∀ u ∈ X, x u = y u) → P y → P x)
    (hPt : ∀ x y, P x → P y → ∀ v, .inr v ∈ X → t v (x (.inr v)).2 = t v (y (.inr v)).2) :
    𝐏 ∈ (evenNet (E := E) (Σ J, d J × d J) t μ₀ rk).region X := by
  let _ := rankOrder rk
  have h1 := refProj_mem_configNet (Λ := Λ) (P := P) (F := F) (X := X) hl hr hM hPX
  refine mem_fermionRegion_of_configNet h1 fun x y hxy u ↦ ?_
  by_cases hu : u ∈ X
  · obtain ⟨h2, h3⟩ := of_refProj_ne_zero hxy
    rcases u with e | v
    · rfl
    · change (if _ then _ else _) = if _ then _ else _
      rw [hPt x y h2 h3 v hu]
  · rw [by_contra fun hne ↦ hxy ((mem_configNet_region_iff.1 h1).1 x y ⟨u, hu, hne⟩)]

/-- **`Π_X` is gauge invariant.** -/
theorem commute_refProj_gaugeL2 (hPX : ∀ x y, (∀ u ∈ X, x u = y u) → P y → P x) (g : V → G) :
    Commute 𝐏 (gaugeL2 b bm Λ matter g) := by
  rw [← partialL2_mul_compl hl hr hM X g]
  refine (commute_refProj_partialL2 hl hr hM hb hδ hP g).mul_right ?_
  exact (configNet (E ⊕ V) ((Σ J, d J × d J) × m)).commute_of_disjoint disjoint_compl_right
    (refProj_mem_configNet hl hr hM hPX) (partialL2_mem hl hr hM Xᶜ g)

/-- **The projection of a state with singlets inside the string** is the restriction to the labels
of the reference. -/
theorem refProj_eq_cut {φ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hφ : ∀ v ∈ F, ∀ h, 𝐑 (Pi.mulSingle v h) φ = φ) : 𝐏 φ = cut {x | P x} φ := by
  set B := {x : E ⊕ V → (Σ J, d J × d J) × m | P x} with hB
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := 𝐊) ⟨fun x hx ↦ ?_,
    fun v hv h ↦ ?_⟩ fun χ hχ ↦ ?_)
  · by_contra h0
    exact hx (cut_apply_of_notMem (B := B) h0 φ)
  · have h4 : Commute (cut B) (𝐑 (Pi.mulSingle v h)) :=
      commute_cut_of_apply_ne_zero fun x y hxy ↦ by
        have h5 := sameSector_of_partialL2_ne_zero hl hr hM hb hδ _ hxy
        exact ⟨fun h6 ↦ hP y x ⟨fun e ↦ (h5.link e).symm, fun e ↦ (h5.idle e).symm,
          fun v ↦ (h5.site v).symm, fun v ↦ (h5.matter v).symm⟩ h6, fun h6 ↦ hP x y h5 h6⟩
    have h5 := DFunLike.congr_fun h4.eq φ
    change cut B (𝐑 _ φ) = 𝐑 _ (cut B φ) at h5
    rw [← h5, hφ v hv h]
  · rw [lp.inner_eq_tsum]
    refine (tsum_congr fun x ↦ ?_).trans tsum_zero
    by_cases hx : x ∈ B
    · have h1 : (φ - cut B φ) x = 0 := by
        rw [lp.coeFn_sub, Pi.sub_apply, cut_apply_of_mem hx, sub_self]
      rw [h1, inner_zero_left]
    · have h1 : χ x = 0 := by_contra fun h0 ↦ hx (hχ.1 x h0)
      rw [h1, inner_zero_right]

/-- **The change of the labels.** Let `T` commute with the restricted rotations, and let `x` be a
configuration in `(1 - 𝐏) T 𝐏 ψ`. Then `x` does not have the labels `P`, `T` reaches it from a
configuration that has them, and the rotations at `F` fix `T 𝐏 ψ`. -/
theorem exists_of_one_sub_refProj {T : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m) →L[ℂ]
      ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hT : ∀ v h, Commute T (𝐑 (Pi.mulSingle v h)))
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)} (h0 : ((1 - 𝐏) * T * 𝐏) ψ x ≠ 0) :
    ¬P x ∧ (∃ y, P y ∧ T (ketL2 y) x ≠ 0) ∧ T (𝐏 ψ) x ≠ 0 ∧
      ∀ v ∈ F, ∀ h, 𝐑 (Pi.mulSingle v h) (T (𝐏 ψ)) = T (𝐏 ψ) := by
  have hφ := refProj_mem_space (b := b) (bm := bm) (Λ := Λ) (matter := matter) (P := P) (F := F)
    (X := X) ψ
  have hfix : ∀ v ∈ F, ∀ h, 𝐑 (Pi.mulSingle v h) (T (𝐏 ψ)) = T (𝐏 ψ) := fun v hv h ↦ by
    rw [← mul_apply_eq_comp, ← (hT v h).eq, mul_apply_eq_comp, hφ.2 v hv h]
  have h1 : ((1 - 𝐏) * T * 𝐏) ψ x = T (𝐏 ψ) x - cut {x | P x} (T (𝐏 ψ)) x := by
    rw [← refProj_eq_cut hl hr hM hb hδ hP hfix]
    rfl
  rw [h1] at h0
  have hx : ¬P x := fun h ↦ h0 (by rw [cut_apply_of_mem h, sub_self])
  rw [cut_apply_of_notMem hx, sub_zero] at h0
  obtain ⟨y, hy, hxy⟩ := exists_ne_zero_of_apply_ne_zero h0
  exact ⟨hx, ⟨y, hφ.1 y hy, hxy⟩, h0, hfix⟩

end Symmetry

end MatterSites

end YangMills

end LGT

end
