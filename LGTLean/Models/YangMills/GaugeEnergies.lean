/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.VertexRotation

/-!
# The gauge transformations preserve the representations on the links

In the representation basis a gauge transformation has nonzero matrix elements only between
configurations with the same irreducible representations on all links, the same states of the idle
factors, and the same value of any function of the matter at a vertex that the gauge group
preserves, such as the number of the fermions
(`LGT.YangMills.MatterSites.sameSector_of_gaugeL2_ne_zero`).
-/

open Matrix ManyBody Module LGT.CompactGroup
open scoped TensorProduct lp

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {δ : V → m → ℝ}

/-- Two configurations with the same representations on the links, the same idle factors, and the
same value of `δ_v` at every vertex. -/
structure SameSector (δ : V → m → ℝ) (x y : E ⊕ V → (Σ J, d J × d J) × m) : Prop where
  link : ∀ e, (x (.inl e)).1.1 = (y (.inl e)).1.1
  idle : ∀ e, (x (.inl e)).2 = (y (.inl e)).2
  site : ∀ v, (x (.inr v)).1 = (y (.inr v)).1
  matter : ∀ v, δ v (x (.inr v)).2 = δ v (y (.inr v)).2

namespace SameSector

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [DecidableEq V] [DecidableEq E] [Fintype V]
  [Fintype E]

theorem refl (x : E ⊕ V → (Σ J, d J × d J) × m) : SameSector δ x x :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem trans {x y z : E ⊕ V → (Σ J, d J × d J) × m} (h : SameSector δ x y)
    (h' : SameSector δ y z) : SameSector δ x z :=
  ⟨fun e ↦ (h.link e).trans (h'.link e), fun e ↦ (h.idle e).trans (h'.idle e),
    fun v ↦ (h.site v).trans (h'.site v), fun v ↦ (h.matter v).trans (h'.matter v)⟩

end SameSector

section Monoid

variable {X : Type*} {r : X → X → Prop}

/-- A sum of basis vectors related to `y` has nonzero values only at configurations related to
`y`. -/
private theorem rel_of_sum_ne_zero {K : Type*} {s : Finset K} {c : K → ℂ} {w : K → X} {x y : X}
    (hw : ∀ k ∈ s, r (w k) y) (h : (∑ k ∈ s, c k • Finsupp.single (w k) (1 : ℂ)) x ≠ 0) :
    r x y := by
  classical
  rw [Finsupp.finsetSum_apply] at h
  obtain ⟨k, hks, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : x = w k := by
    by_contra hne
    refine hk ?_
    rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne hne, smul_zero]
  rw [h1]
  exact hw k hks

/-- The operators with nonzero matrix elements only between related configurations. -/
private def relMonoid (hr : ∀ x, r x x) (ht : ∀ x y z, r x y → r y z → r x z) :
    Submonoid (Module.End ℂ (X →₀ ℂ)) where
  carrier := {T | ∀ y x, T (Finsupp.single y 1) x ≠ 0 → r x y}
  one_mem' := fun y x h ↦ by
    classical
    have h1 : x = y := by
      by_contra hne
      exact h (Finsupp.single_eq_of_ne hne)
    rw [h1]
    exact hr y
  mul_mem' := fun {T S} hT hS y x h ↦ by
    have h1 : (T * S) (Finsupp.single y 1) x = ∑ z ∈ (S (Finsupp.single y 1)).support,
        S (Finsupp.single y 1) z * T (Finsupp.single z 1) x := by
      change T (S _) x = _
      generalize S (Finsupp.single y 1) = f
      conv_lhs => rw [← Finsupp.sum_single f, Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have h2 : (Finsupp.single z (f z) : X →₀ ℂ) = f z • Finsupp.single z 1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h2, map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [h1] at h
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ht _ _ _ (hT z x (right_ne_zero_of_mul hz)) (hS y z (left_ne_zero_of_mul hz))

end Monoid

/-- The operators that preserve the sectors. -/
private def sectorMonoid (δ : V → m → ℝ) :
    Submonoid (Module.End ℂ ((E ⊕ V → (Σ J, d J × d J) × m) →₀ ℂ)) :=
  relMonoid (r := SameSector δ) .refl fun _ _ _ ↦ .trans

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype V] [Fintype E] in
private theorem sameSector_update (y : E ⊕ V → (Σ J, d J × d J) × m) (e : E)
    {k : (Σ J, d J × d J)} {μ : m} (hk : k.1 = (y (.inl e)).1.1) (hμ : μ = (y (.inl e)).2) :
    SameSector δ (Function.update y (.inl e) (k, μ)) y := by
  refine ⟨fun e' ↦ ?_, fun e' ↦ ?_, fun v ↦ ?_, fun v ↦ ?_⟩
  · by_cases h : e' = e
    · rw [h, Function.update_self]; exact hk
    · rw [Function.update_of_ne fun h' ↦ h (Sum.inl_injective h')]
  · by_cases h : e' = e
    · rw [h, Function.update_self]; exact hμ
    · rw [Function.update_of_ne fun h' ↦ h (Sum.inl_injective h')]
  · rw [Function.update_of_ne Sum.inr_ne_inl]
  · rw [Function.update_of_ne Sum.inr_ne_inl]

omit [Fintype V] [Fintype E] in
private theorem left_mem_sectorMonoid (hb : IsIrrepBasis R b) (e : E) (g : G) :
    linkAlg V b bm e (leftHom D g) ∈ sectorMonoid (V := V) (E := E) (d := d) δ := fun y x hx ↦ by
  obtain ⟨⟨⟨K, a, q⟩, ν⟩, hK⟩ : ∃ k, k = y (.inl e) := ⟨_, rfl⟩
  rw [← configBasisL2_apply, linkAlg_leftHom_basis hb g hK.symm] at hx
  simp only [configBasisL2_apply] at hx
  exact rel_of_sum_ne_zero (r := SameSector δ)
    (fun a' _ ↦ sameSector_update y e (by rw [← hK]) (by rw [← hK])) hx

omit [Fintype V] [Fintype E] in
private theorem right_mem_sectorMonoid (hb : IsIrrepBasis R b) (e : E) (g : G) :
    linkAlg V b bm e (rightHom D g) ∈ sectorMonoid (V := V) (E := E) (d := d) δ := fun y x hx ↦ by
  obtain ⟨⟨⟨K, a, q⟩, ν⟩, hK⟩ : ∃ k, k = y (.inl e) := ⟨_, rfl⟩
  rw [← configBasisL2_apply, linkAlg_rightHom_basis hb g hK.symm] at hx
  simp only [configBasisL2_apply] at hx
  exact rel_of_sum_ne_zero (r := SameSector δ)
    (fun a' _ ↦ sameSector_update y e (by rw [← hK]) (by rw [← hK])) hx

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype V] [Fintype E] in
private theorem matter_mem_sectorMonoid (v : V) {T : Module.End ℂ Mm}
    (hT : ∀ ν ν', bm.repr (T (bm ν)) ν' ≠ 0 → δ v ν' = δ v ν) :
    matterAlg E b bm v T ∈ sectorMonoid (V := V) (E := E) (d := d) δ := fun y x hx ↦ by
  obtain ⟨⟨k, ν⟩, hk⟩ : ∃ k, k = y (.inr v) := ⟨_, rfl⟩
  have h1 : matterAlg E b bm v T (configBasisL2 _ _ y) =
      ∑ ν' ∈ (bm.repr (T (bm ν))).support, bm.repr (T (bm ν)) ν' •
        configBasisL2 _ _ (Function.update y (.inr v) (k, ν')) := by
    rw [matterAlg, AlgHom.comp_apply, siteAction_basis, ← hk, Module.Basis.tensorProduct_apply]
    change placeSite _ _ _ (b k ⊗ₜ[ℂ] T (bm ν)) = _
    conv_lhs => rw [← bm.linearCombination_repr (T (bm ν)), Finsupp.linearCombination_apply,
      Finsupp.sum, TensorProduct.tmul_sum, map_sum]
    refine Finset.sum_congr rfl fun ν' _ ↦ ?_
    rw [TensorProduct.tmul_smul, map_smul, ← Module.Basis.tensorProduct_apply, placeSite_basis]
  rw [← configBasisL2_apply, h1] at hx
  simp only [configBasisL2_apply] at hx
  refine rel_of_sum_ne_zero (r := SameSector δ) (fun ν' hν' ↦ ?_) hx
  have h3 := hT ν ν' (Finsupp.mem_support_iff.1 hν')
  refine ⟨fun e ↦ ?_, fun e ↦ ?_, fun w ↦ ?_, fun w ↦ ?_⟩
  · rw [Function.update_of_ne Sum.inl_ne_inr]
  · rw [Function.update_of_ne Sum.inl_ne_inr]
  · by_cases h : w = v
    · rw [h, Function.update_self, ← hk]
    · rw [Function.update_of_ne fun h' ↦ h (Sum.inr_injective h')]
  · by_cases h : w = v
    · rw [h, Function.update_self, ← hk]; exact h3
    · rw [Function.update_of_ne fun h' ↦ h (Sum.inr_injective h')]

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

include hl hr hM in
/-- **The gauge transformations preserve the representations, the idle factors and `δ`.** -/
theorem sameSector_of_gaugeL2_ne_zero (hb : IsIrrepBasis R b)
    (hδ : ∀ v g ν ν', bm.repr (((matter v).charge g).val (bm ν)) ν' ≠ 0 → δ v ν' = δ v ν)
    (g : V → G) {x y : E ⊕ V → (Σ J, d J × d J) × m}
    (hxy : gaugeL2 b bm Λ matter g (ketL2 y) x ≠ 0) : SameSector δ x y := by
  have hN : ((siteSystem b bm Λ matter).gauge g).val ∈
      sectorMonoid (V := V) (E := E) (d := d) δ := by
    refine gauge_mem_submonoid _ (fun e g h ↦ ?_)
      (fun v g ↦ matter_mem_sectorMonoid v (hδ v g)) g
    rw [map_mul]
    exact mul_mem (left_mem_sectorMonoid hb e g) (right_mem_sectorMonoid hb e h)
  refine hN y x ?_
  rw [← toL2_configBasisL2, gaugeL2, extendL2_toL2 (isL2Bounded_gauge hl hr hM _),
    toL2_apply] at hxy
  rw [← configBasisL2_apply]
  exact hxy

end MatterSites

end YangMills

end LGT

end
