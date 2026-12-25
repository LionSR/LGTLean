/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MatterSites

/-!
# Gauss' law with matter at a single vertex

The sites are the links and the vertices of a finite lattice, as in
`LGTLean/Models/YangMills/MatterSites.lean`. The gauge transformation by `g` at the vertex `v`,
`LGT.YangMills.MatterSites.gaugeL2` for the function that is `g` at `v` and `1` elsewhere, is an
operator on the matter at `v` and on the links at `v`
(`LGT.YangMills.MatterSites.vertexGaugeL2_mem`). Transformations at different vertices commute,
since the left and right translations of a link do, and the adjoint of a transformation is its
inverse. A gauge transformation preserves the electric energy of every link and the sets of idle
states: its matrix elements between configurations that differ in these vanish
(`LGT.YangMills.MatterSites.ev_eq_of_gaugeL2_ne_zero`,
`LGT.YangMills.MatterSites.idleValue_eq_of_gaugeL2_ne_zero`).
-/

open ManyBody MeasureTheory LGT.LocalCutoff LGT.FluxTail
open scoped Matrix TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {b : Module.Basis κ ℂ (Space D)}
  {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E} {matter : V → Matter D (Module.End ℂ Mm)}

local notation "𝐒" => siteSystem b bm Λ matter

/-- A unitary operator has the defect `0`. -/
theorem hasDefect_of_mul_eq_one {M X : Type*} [AddCommGroup M] [Module ℂ M]
    {c : Module.Basis X ℂ M} {A A' : Module.End ℂ M} (h : IsAdjoint c A A') (h1 : A' * A = 1) :
    HasDefect c A A' := ⟨h, 0, Fin.elim0, Fin.elim0, fun i ↦ i.elim0, by simpa using h1⟩

/-- The gauge transformation by `g` lies in every submonoid that contains its factors for the links
and for the vertices. -/
theorem gauge_mem_submonoid_of_factors (N : Submonoid (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)))
    (g : V → G)
    (hl : ∀ e, linkAlg V b bm e (leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e))) ∈ N)
    (hm : ∀ v, matterAlg E b bm v ((matter v).charge (g v)).val ∈ N) :
    ((𝐒).gauge g).val ∈ N := by
  rw [GaugeSystem.coe_gauge]
  refine mul_mem ?_ ?_
  · exact Submonoid.noncommProd_mem N Finset.univ
      (fun e ↦ (𝐒).linkUnitHom e ((𝐒).linkAct e g))
      (fun _ _ _ _ h ↦ (𝐒).linkUnitHom_pairwise h _ _) fun e _ ↦ hl e
  · exact Submonoid.noncommProd_mem N Finset.univ
      (fun v ↦ (𝐒).matterUnitHom v ((𝐒).matterAct v g))
      (fun _ _ _ _ h ↦ (𝐒).matterUnitHom_pairwise h _ _) fun v _ ↦ hm v

/-- The sites at the vertex `v`: its matter and its links. -/
def gaussSites (Λ : Lattice V E) (v : V) : Finset (E ⊕ V) :=
  insert (.inr v) ((Finset.univ.filter fun e ↦ Λ.src e = v ∨ Λ.dst e = v).map
    Function.Embedding.inl)

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM

theorem gaugeL2_mul (g h : V → G) :
    gaugeL2 b bm Λ matter (g * h) = gaugeL2 b bm Λ matter g * gaugeL2 b bm Λ matter h := by
  rw [gaugeL2, map_mul, Units.val_mul, extendL2_mul zero_le_one
    (isL2Bounded_gauge hl hr hM g) (isL2Bounded_gauge hl hr hM h)]
  rfl

/-- **The adjoint of a gauge transformation is its inverse.** -/
theorem adjoint_gaugeL2 (g : V → G) :
    ContinuousLinearMap.adjoint (gaugeL2 b bm Λ matter g) = gaugeL2 b bm Λ matter g⁻¹ := by
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun ψ χ ↦ ?_
  have h1 : gaugeL2 b bm Λ matter g (gaugeL2 b bm Λ matter g⁻¹ ψ) = ψ := by
    rw [← mul_apply_eq_comp, ← gaugeL2_mul hl hr hM, mul_inv_cancel, gaugeL2, map_one,
      Units.val_one, extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl]
    rfl
  rw [← gaugeL2_isometry hl hr hM g, h1]

/-- **Gauge transformations at different vertices commute.** -/
theorem commute_vertexGaugeL2 {v w : V} (hvw : v ≠ w) (g h : G) :
    Commute (gaugeL2 b bm Λ matter (Pi.mulSingle v g))
      (gaugeL2 b bm Λ matter (Pi.mulSingle w h)) := by
  change _ * _ = _ * _
  rw [← gaugeL2_mul hl hr hM, ← gaugeL2_mul hl hr hM]
  exact congrArg _ (Pi.mulSingle_commute (f := fun _ : V ↦ G) hvw g h).eq

/-- A vector that is fixed by the gauge transformations at the single vertices is fixed by all gauge
transformations. -/
theorem gaugeL2_eq_of_vertex {ψ : ConfigL2 (E ⊕ V) (κ × m)}
    (h : ∀ v g, gaugeL2 b bm Λ matter (Pi.mulSingle v g) ψ = ψ) (g : V → G) :
    gaugeL2 b bm Λ matter g ψ = ψ := by
  have h1 : gaugeL2 b bm Λ matter 1 ψ = ψ := by
    rw [gaugeL2, map_one, Units.val_one, extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl]
    rfl
  have h2 (g g' : V → G) (hg : gaugeL2 b bm Λ matter g ψ = ψ)
      (hg' : gaugeL2 b bm Λ matter g' ψ = ψ) : gaugeL2 b bm Λ matter (g * g') ψ = ψ := by
    rw [gaugeL2_mul hl hr hM, mul_apply_eq_comp, hg', hg]
  let N : Submonoid (V → G) :=
    { carrier := {g | gaugeL2 b bm Λ matter g ψ = ψ}
      one_mem' := h1
      mul_mem' := h2 _ _ }
  change g ∈ N
  exact Submonoid.pi_mem_of_mulSingle_mem g fun v ↦ h v (g v)

/-- **The gauge transformation at `v` acts on the matter and on the links at `v`.** -/
theorem vertexGaugeL2_mem (v : V) (g : G) :
    gaugeL2 b bm Λ matter (Pi.mulSingle v g) ∈
      (configNet (E ⊕ V) (κ × m)).region (gaussSites Λ v) := by
  classical
  let I := isometrySubmonoid (configBasisL2 (E ⊕ V) (κ × m))
  have h1 {A : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} (hA : A ∈ I) :
      IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) A 1 := isL2Bounded_of_mem_isometrySubmonoid hA
  have hone : extendL2 (configBasisL2 (E ⊕ V) (κ × m)) 1 = 1 :=
    extendL2_eq_of_toL2 (T := 1) .one fun _ ↦ rfl
  let N : Submonoid (Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)) :=
    { carrier := {A | A ∈ I ∧ extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A ∈
        (configNet (E ⊕ V) (κ × m)).region (gaussSites Λ v)}
      one_mem' := ⟨one_mem _, by rw [hone]; exact one_mem _⟩
      mul_mem' := fun {A B} hA hB ↦ ⟨mul_mem hA.1 hB.1, by
        rw [extendL2_mul zero_le_one (h1 hA.1) (h1 hB.1)]
        exact mul_mem hA.2 hB.2⟩ }
  refine (gauge_mem_submonoid_of_factors (b := b) (bm := bm) (Λ := Λ) (matter := matter) N _
    (fun e ↦ ?_) fun w ↦ ?_).2
  · by_cases he : Λ.src e = v ∨ Λ.dst e = v
    · set g₁ := (Pi.mulSingle v g : V → G) (Λ.src e)
      set g₂ := (Pi.mulSingle v g : V → G) (Λ.dst e)
      have h2 : IsAdjoint b (leftHom D g₁ * rightHom D g₂) (rightHom D g₂⁻¹ * leftHom D g₁⁻¹) :=
        (hl g₁).mul (hr g₂)
      have h3 : rightHom D g₂⁻¹ * leftHom D g₁⁻¹ * (leftHom D g₁ * rightHom D g₂) = 1 := by
        rw [mul_assoc, ← mul_assoc (leftHom D g₁⁻¹), ← map_mul, inv_mul_cancel, map_one, one_mul,
          ← map_mul, inv_mul_cancel, map_one]
      refine ⟨(isAdjoint_linkAlg e h2).mem_isometrySubmonoid (by
        rw [← map_mul, h3, map_one]), ?_⟩
      exact (configNet (E ⊕ V) (κ × m)).mem_region_of_subset (Finset.singleton_subset_iff.2
          (Finset.mem_insert_of_mem (Finset.mem_map_of_mem Function.Embedding.inl
            (Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩))))
        (isProductSum_linkAlg (V := V) (bm := bm) e (hasDefect_of_mul_eq_one h2 h3)).2.mem_region
    · push Not at he
      rw [Pi.mulSingle_eq_of_ne he.1, Pi.mulSingle_eq_of_ne he.2, map_one, map_one, one_mul,
        map_one]
      exact one_mem N
  · by_cases hw : w = v
    · subst hw
      rw [Pi.mulSingle_eq_same]
      have h2 := (hM w).charge g
      have h3 : ((matter w).charge g⁻¹).val * ((matter w).charge g).val = 1 := by
        rw [← Units.val_mul, ← map_mul, inv_mul_cancel, map_one, Units.val_one]
      refine ⟨(isAdjoint_matterAlg w h2).mem_isometrySubmonoid (by
        rw [← map_mul, h3, map_one]), ?_⟩
      exact (configNet (E ⊕ V) (κ × m)).mem_region_of_subset (Finset.singleton_subset_iff.2
          (Finset.mem_insert_self _ _))
        (isProductSum_matterAlg (E := E) (b := b) w (hasDefect_of_mul_eq_one h2 h3)).2.mem_region
    · rw [Pi.mulSingle_eq_of_ne hw, map_one, Units.val_one, map_one]
      exact one_mem N

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] hl hr hM in
theorem repr_eq_extendL2_ketL2 {A : Module.End ℂ ((E ⊕ V → κ × m) →₀ ℂ)} {C : ℝ}
    (hA : IsL2Bounded (configBasisL2 (E ⊕ V) (κ × m)) A C) (k k' : E ⊕ V → κ × m) :
    (configBasisL2 (E ⊕ V) (κ × m)).repr (A (configBasisL2 (E ⊕ V) (κ × m) k)) k' =
      extendL2 (configBasisL2 (E ⊕ V) (κ × m)) A (ketL2 k) k' := by
  rw [← toL2_configBasisL2, extendL2_toL2 hA, toL2_apply]

/-- **A gauge transformation preserves the electric energy of every site.** -/
theorem ev_eq_of_gaugeL2_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
    (hT : IsColourBasis T) {ev : κ → ℝ} (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (g : V → G) {k k' : E ⊕ V → κ × m} (h : gaugeL2 b bm Λ matter g (ketL2 k') k ≠ 0)
    (s : E ⊕ V) : ev (k s).1 = ev (k' s).1 := by
  classical
  have h0 : diagonalEnd bm (fun _ ↦ ((0 : ℝ) : ℂ)) = 0 := bm.ext fun μ ↦ by
    rw [diagonalEnd_basis, Complex.ofReal_zero, zero_smul, LinearMap.zero_apply]
  have h1 := cut_gaugeL2 (Λ := Λ) hl hr hM hT hev (Pi.single s 1) (fun _ _ ↦ 0)
    (fun v g ↦ by rw [h0]; exact Commute.zero_right _) g
    (ev (k' s).1) (ketL2 k')
  have hsum (k : E ⊕ V → κ × m) :
      ∑ s', ((Pi.single s 1 : E ⊕ V → ℝ) s' * ev (k s').1 + 0) = ev (k s).1 := by
    rw [Finset.sum_eq_single s (fun s' _ hs ↦ by simp [hs]) (by simp)]
    simp
  simp only [hsum] at h1
  have h2 : cut {k : E ⊕ V → κ × m | ev (k s).1 = ev (k' s).1} (ketL2 k') = ketL2 k' := by
    refine lp.ext (funext fun l ↦ ?_)
    by_cases hl' : l ∈ {k : E ⊕ V → κ × m | ev (k s).1 = ev (k' s).1}
    · rw [cut_apply_of_mem hl']
    · rw [cut_apply_of_notMem hl', ketL2_apply, ite_eq_right]
      rintro rfl
      exact hl' rfl
  rw [h2] at h1
  by_contra h3
  refine h ?_
  rw [← h1, cut_apply_of_notMem h3]

/-- **A gauge transformation does not act on the idle factors.** -/
theorem idleValue_eq_of_gaugeL2_ne_zero (o : κ) (μ₀ : m) (g : V → G) {k k' : E ⊕ V → κ × m}
    (h : gaugeL2 b bm Λ matter g (ketL2 k') k ≠ 0) (s : E ⊕ V) :
    idleValue o μ₀ s k = idleValue o μ₀ s k' := by
  classical
  set J := configBasisL2 (E ⊕ V) (κ × m) with hJ
  have hcomm : Commute (idleSign b bm o μ₀ s) ((𝐒).gauge g).val := by
    have h1 : ((𝐒).gauge g).val ∈ Submonoid.centralizer {idleSign b bm o μ₀ s} := by
      obtain ⟨h2, h3⟩ := commute_idleSign (b := b) (bm := bm) o μ₀ s
      refine gauge_mem_submonoid _ (fun e g h ↦ ?_) (fun v g ↦ ?_) g
      · exact Submonoid.mem_centralizer_iff.2 (by rintro _ rfl; exact (h2 e _).eq)
      · exact Submonoid.mem_centralizer_iff.2 (by rintro _ rfl; exact (h3 v _).eq)
    exact Submonoid.mem_centralizer_iff.1 h1 _ rfl
  have hrepr (y : (E ⊕ V → κ × m) →₀ ℂ) :
      J.repr (idleSign b bm o μ₀ s y) k = idleValue o μ₀ s k * J.repr y k := by
    have h1 : Finsupp.lapply k ∘ₗ J.repr.toLinearMap ∘ₗ idleSign b bm o μ₀ s =
        idleValue o μ₀ s k • (Finsupp.lapply k ∘ₗ J.repr.toLinearMap) := by
      refine J.ext fun l ↦ ?_
      change J.repr (idleSign b bm o μ₀ s (J l)) k = idleValue o μ₀ s k * J.repr (J l) k
      rw [hJ, idleSign_basis, map_smul, Finsupp.smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul]
      split_ifs with hl'
      · rw [hl']
      · rw [mul_zero, mul_zero]
    exact LinearMap.congr_fun h1 y
  have h1 := hrepr (((𝐒).gauge g).val (J k'))
  rw [← mul_apply_eq_comp, hcomm.eq, mul_apply_eq_comp, hJ, idleSign_basis, map_smul, map_smul,
    Finsupp.smul_apply, smul_eq_mul] at h1
  refine (mul_right_cancel₀ ?_ h1).symm
  rw [repr_eq_extendL2_ketL2 (isL2Bounded_gauge hl hr hM g)]
  exact h

/-- **A gauge transformation commutes with a cutoff of the electric energies of the sites.** -/
theorem cut_box_gaugeL2 {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}
    (hT : IsColourBasis T) {ev : κ → ℝ} (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k)
    (g : V → G) {B : Set (E ⊕ V → κ × m)}
    (hB : ∀ k k' : E ⊕ V → κ × m, (∀ s, ev (k s).1 = ev (k' s).1) → (k ∈ B ↔ k' ∈ B))
    (ψ : ConfigL2 (E ⊕ V) (κ × m)) :
    cut B (gaugeL2 b bm Λ matter g ψ) = gaugeL2 b bm Λ matter g (cut B ψ) := by
  refine cut_extendL2 (isL2Bounded_gauge hl hr hM g) (fun k k' h ↦ (hB k' k ?_).symm) ψ
  rw [repr_eq_extendL2_ketL2 (isL2Bounded_gauge hl hr hM g)] at h
  exact ev_eq_of_gaugeL2_ne_zero hl hr hM hT hev g h

end MatterSites

end YangMills

end LGT

end
