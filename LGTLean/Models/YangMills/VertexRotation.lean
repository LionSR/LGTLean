/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.MatterSites
import LGTLean.Realization.IrrepBasis

/-!
# Gauge rotations at a vertex with two links, and the representations on the two links

Let `v` be a vertex of a lattice that is the target of exactly one link `e` and the source of
exactly one link `f`, as inside a chain. In the representation basis of the links
(`LGT.RepFunctions.IsIrrepBasis`) a gauge transformation `h` at `v` rotates the second colour index
of `e` and the first colour index of `f`, and the matter at `v`
(`LGT.YangMills.MatterSites.gauge_mulSingle_basis`).

Let `ψ` be fixed by these transformations, and let the matter at `v` be in an invariant state in the
configuration `x`. Then the values of `ψ` for the colour indices at `v` form a matrix that
intertwines the representations on the two links
(`LGT.YangMills.MatterSites.vertexMatrix_mul_rep`). By Schur's lemma the two representations are
the same if `ψ(x) ≠ 0` (`LGT.YangMills.MatterSites.fst_eq_fst_of_apply_ne_zero`): **the flux does
not change at a vertex without charge.**
-/

open Matrix ManyBody Module LGT.CompactGroup
open scoped TensorProduct InnerProductSpace lp

noncomputable section

namespace LGT

/-- **A vertex inside a chain**: `v` is the target of the link `e` only and the source of the link
`f` only, and `e ≠ f`. -/
structure IsInnerVertex (Λ : Lattice V E) (v : V) (e f : E) : Prop where
  dst_iff : ∀ e', Λ.dst e' = v ↔ e' = e
  src_iff : ∀ e', Λ.src e' = v ↔ e' = f
  ne : e ≠ f

namespace GaugeSystem

variable {𝕜 G V E n : Type*} [Field 𝕜] [Group G] [Fintype n] [DecidableEq n] [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] {Λ : Lattice V E} {D : G →* Matrix n n 𝕜}
  {AL : E → Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] {AM : V → Type*} [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] {𝒜 : Type*} [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)
  {v : V} {e f : E}

omit [Fintype E] in
/-- The part of a gauge transformation at one vertex that acts on the matter. -/
theorem gaugeMatter_mulSingle (v : V) (h : G) :
    S.gaugeMatter (Pi.mulSingle v h) = S.matterEmb v ((S.matter v).charge h) := by
  have h2 : (fun w ↦ S.matterAct w (Pi.mulSingle v h)) =
      Pi.mulSingle v ((S.matter v).charge h) := by
    funext w
    rw [matterAct_apply]
    by_cases hw : w = v
    · subst hw; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hw, Pi.mulSingle_eq_of_ne hw, map_one]
  change MonoidHom.noncommPiCoprod S.matterUnitHom S.matterUnitHom_pairwise
    (fun w ↦ S.matterAct w (Pi.mulSingle v h)) = _
  rw [h2, MonoidHom.noncommPiCoprod_mulSingle]
  rfl

/-- **The gauge transformation at an inner vertex of a chain** acts on two links and the matter. -/
theorem gauge_mulSingle (hv : IsInnerVertex Λ v e f) (h : G) :
    (S.gauge (Pi.mulSingle v h) : 𝒜) = S.linkEmb e ((S.link e).leftRight (1, h)) *
      S.linkEmb f ((S.link f).leftRight (h, 1)) * S.matterEmb v ((S.matter v).charge h) := by
  have h1 : (fun e' ↦ S.linkAct e' (Pi.mulSingle v h)) =
      Pi.mulSingle e ((S.link e).leftRight (1, h)) *
        Pi.mulSingle f ((S.link f).leftRight (h, 1)) := by
    funext e'
    rw [linkAct_apply, Pi.mul_apply]
    by_cases h1 : e' = e
    · subst h1
      rw [(hv.dst_iff e').2 rfl, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same,
        Pi.mulSingle_eq_of_ne fun h2 ↦ hv.ne ((hv.src_iff e').1 h2),
        Pi.mulSingle_eq_of_ne hv.ne, mul_one]
    · rw [Pi.mulSingle_eq_of_ne fun h2 ↦ h1 ((hv.dst_iff e').1 h2), Pi.mulSingle_eq_of_ne h1,
        one_mul]
      by_cases h3 : e' = f
      · subst h3
        rw [(hv.src_iff e').2 rfl, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · rw [Pi.mulSingle_eq_of_ne fun h2 ↦ h3 ((hv.src_iff e').1 h2), Pi.mulSingle_eq_of_ne h3]
        exact map_one _
  have h3 : S.gaugeLinks (Pi.mulSingle v h) = MonoidHom.noncommPiCoprod S.linkUnitHom
      (hcomm := S.linkUnitHom_pairwise) (fun e' ↦ S.linkAct e' (Pi.mulSingle v h)) := rfl
  rw [coe_gauge, S.gaugeMatter_mulSingle, h3, h1, map_mul, MonoidHom.noncommPiCoprod_mulSingle,
    MonoidHom.noncommPiCoprod_mulSingle]
  rfl

/-- The gauge transformation at a vertex that is only the source of the link `f`. -/
theorem gauge_mulSingle_src (hd : ∀ e', Λ.dst e' ≠ v) (hs : ∀ e', Λ.src e' = v ↔ e' = f) (h : G) :
    (S.gauge (Pi.mulSingle v h) : 𝒜) =
      S.linkEmb f ((S.link f).leftRight (h, 1)) * S.matterEmb v ((S.matter v).charge h) := by
  have h1 : (fun e' ↦ S.linkAct e' (Pi.mulSingle v h)) =
      Pi.mulSingle f ((S.link f).leftRight (h, 1)) := by
    funext e'
    rw [linkAct_apply, Pi.mulSingle_eq_of_ne (hd e')]
    by_cases h3 : e' = f
    · subst h3
      rw [(hs e').2 rfl, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne fun h2 ↦ h3 ((hs e').1 h2), Pi.mulSingle_eq_of_ne h3]
      exact map_one _
  rw [coe_gauge, S.gaugeMatter_mulSingle, gaugeLinks, MonoidHom.comp_apply]
  change MonoidHom.noncommPiCoprod S.linkUnitHom S.linkUnitHom_pairwise
    (fun e' ↦ S.linkAct e' (Pi.mulSingle v h)) * _ = _
  rw [h1, MonoidHom.noncommPiCoprod_mulSingle]
  rfl

/-- The gauge transformation at a vertex that is only the target of the link `e`. -/
theorem gauge_mulSingle_dst (hd : ∀ e', Λ.dst e' = v ↔ e' = e) (hs : ∀ e', Λ.src e' ≠ v) (h : G) :
    (S.gauge (Pi.mulSingle v h) : 𝒜) =
      S.linkEmb e ((S.link e).leftRight (1, h)) * S.matterEmb v ((S.matter v).charge h) := by
  have h1 : (fun e' ↦ S.linkAct e' (Pi.mulSingle v h)) =
      Pi.mulSingle e ((S.link e).leftRight (1, h)) := by
    funext e'
    rw [linkAct_apply, Pi.mulSingle_eq_of_ne (hs e')]
    by_cases h3 : e' = e
    · subst h3
      rw [(hd e').2 rfl, Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne fun h2 ↦ h3 ((hd e').1 h2), Pi.mulSingle_eq_of_ne h3]
      exact map_one _
  rw [coe_gauge, S.gaugeMatter_mulSingle, gaugeLinks, MonoidHom.comp_apply]
  change MonoidHom.noncommPiCoprod S.linkUnitHom S.linkUnitHom_pairwise
    (fun e' ↦ S.linkAct e' (Pi.mulSingle v h)) * _ = _
  rw [h1, MonoidHom.noncommPiCoprod_mulSingle]
  rfl

end GaugeSystem

namespace YangMills

namespace MatterSites

open RepFunctions GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E]
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {bm : Module.Basis m ℂ Mm} {Λ : Lattice V E}
  {matter : V → Matter D (Module.End ℂ Mm)} {v : V} {e f : E}

variable {x : E ⊕ V → (Σ J, d J × d J) × m} {J K : ι} {p c : d J} {a q : d K} {μ ν : m}

omit [Fintype V] [Fintype E] in
theorem linkAlg_rightHom_basis (hb : IsIrrepBasis R b) (h : G)
    (hx : x (.inl e) = (⟨J, p, c⟩, μ)) :
    linkAlg V b bm e (rightHom D h) (configBasisL2 _ _ x) = ∑ c', star (R.rep J h c' c) •
      configBasisL2 _ _ (Function.update x (.inl e) (⟨J, p, c'⟩, μ)) := by
  rw [linkAlg, AlgHom.comp_apply, siteAction_basis, hx, Module.Basis.tensorProduct_apply]
  change placeSite _ _ _ (rightHom D h (b ⟨J, p, c⟩) ⊗ₜ[ℂ] bm μ) = _
  rw [hb.rightHom_apply h J p c, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [← TensorProduct.smul_tmul', map_smul, ← Module.Basis.tensorProduct_apply, placeSite_basis]

omit [Fintype V] [Fintype E] in
theorem linkAlg_leftHom_basis (hb : IsIrrepBasis R b) (h : G)
    (hx : x (.inl f) = (⟨K, a, q⟩, ν)) :
    linkAlg V b bm f (leftHom D h) (configBasisL2 _ _ x) = ∑ a', R.rep K h a' a •
      configBasisL2 _ _ (Function.update x (.inl f) (⟨K, a', q⟩, ν)) := by
  rw [linkAlg, AlgHom.comp_apply, siteAction_basis, hx, Module.Basis.tensorProduct_apply]
  change placeSite _ _ _ (leftHom D h (b ⟨K, a, q⟩) ⊗ₜ[ℂ] bm ν) = _
  rw [hb.leftHom_apply h K a q, TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [← TensorProduct.smul_tmul', map_smul, ← Module.Basis.tensorProduct_apply, placeSite_basis]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [Fintype V] [Fintype E] [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] in
theorem matterAlg_basis_of_fixed {A : Module.End ℂ Mm}
    (hA : A (bm (x (.inr v)).2) = bm (x (.inr v)).2) :
    matterAlg E b bm v A (configBasisL2 _ _ x) = configBasisL2 _ _ x := by
  have h1 : (Module.End.lTensorAlgHom ℂ Mm (Space D) A) (b.tensorProduct bm (x (.inr v))) =
      b.tensorProduct bm (x (.inr v)) := by
    rw [show x (.inr v) = ((x (.inr v)).1, (x (.inr v)).2) from rfl,
      Module.Basis.tensorProduct_apply]
    change _ ⊗ₜ[ℂ] A _ = _
    rw [hA]
    rfl
  rw [matterAlg, AlgHom.comp_apply, siteAction_basis, h1, placeSite_basis, Function.update_eq_self]

/-- **A gauge rotation at an inner vertex** of a configuration with invariant matter there. -/
theorem gauge_mulSingle_basis (hb : IsIrrepBasis R b) (hv : IsInnerVertex Λ v e f) (h : G)
    (he : x (.inl e) = (⟨J, p, c⟩, μ)) (hf : x (.inl f) = (⟨K, a, q⟩, ν))
    (hx : ((matter v).charge h).val (bm (x (.inr v)).2) = bm (x (.inr v)).2) :
    ((siteSystem b bm Λ matter).gauge (Pi.mulSingle v h)).val (configBasisL2 _ _ x) =
      ∑ a', ∑ c', (R.rep K h a' a * star (R.rep J h c' c)) • configBasisL2 _ _
        (Function.update (Function.update x (.inl f) (⟨K, a', q⟩, ν)) (.inl e)
          (⟨J, p, c'⟩, μ)) := by
  have h1 := (siteSystem b bm Λ matter).gauge_mulSingle hv h
  have h2 : ((siteSystem b bm Λ matter).gauge (Pi.mulSingle v h)).val =
      linkAlg V b bm e (rightHom D h) * linkAlg V b bm f (leftHom D h) *
        matterAlg E b bm v ((matter v).charge h).val := by
    refine h1.trans ?_
    have h3 : (((gaugeLink D).leftRight (1, h)) : Module.End ℂ (Space D)) = rightHom D h := by
      change leftHom D 1 * rightHom D h = _
      rw [map_one, one_mul]
    have h4 : (((gaugeLink D).leftRight (h, 1)) : Module.End ℂ (Space D)) = leftHom D h := by
      change leftHom D h * rightHom D 1 = _
      rw [map_one, mul_one]
    rw [← h3, ← h4]
    rfl
  rw [h2, mul_apply_eq_comp, mul_apply_eq_comp, matterAlg_basis_of_fixed hx,
    linkAlg_leftHom_basis hb h hf, map_sum]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  have h5 : (.inl e : E ⊕ V) ≠ .inl f := fun h ↦ hv.ne (Sum.inl_injective h)
  rw [map_smul, linkAlg_rightHom_basis hb h
    ((Function.update_of_ne h5 _ _).trans he), Finset.smul_sum]
  exact Finset.sum_congr rfl fun c' _ ↦ smul_smul _ _ _

variable (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v))

/-- The values of `ψ` for the colour indices of the links `e` and `f` at their common vertex. -/
def vertexMatrix (ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m))
    (x : E ⊕ V → (Σ J, d J × d J) × m) (e f : E) {J K : ι} (p : d J) (q : d K) (μ ν : m) :
    Matrix (d K) (d J) ℂ :=
  Matrix.of fun a c ↦ ψ (Function.update (Function.update x (.inl f) (⟨K, a, q⟩, ν)) (.inl e)
    (⟨J, p, c⟩, μ))

include hl hr hM in
/-- **Schur's relation at a vertex without charge**: the matrix of the values of a gauge-invariant
state intertwines the representations on the two links. -/
theorem vertexMatrix_mul_rep (hb : IsIrrepBasis R b) (hv : IsInnerVertex Λ v e f)
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hψ : ∀ h, gaugeL2 b bm Λ matter (Pi.mulSingle v h) ψ = ψ)
    (hx : ∀ h, ((matter v).charge h).val (bm (x (.inr v)).2) = bm (x (.inr v)).2) (h : G) :
    vertexMatrix ψ x e f p q μ ν * R.rep J h = R.rep K h * vertexMatrix ψ x e f p q μ ν := by
  classical
  have hef : (.inl e : E ⊕ V) ≠ .inl f := fun h ↦ hv.ne (Sum.inl_injective h)
  have h1 : vertexMatrix ψ x e f p q μ ν =
      (R.rep K h)ᴴ * vertexMatrix ψ x e f p q μ ν * R.rep J h := by
    ext a c
    set y := Function.update (Function.update x (.inl f) (⟨K, a, q⟩, ν)) (.inl e)
      ((⟨J, p, c⟩, μ) : (Σ J, d J × d J) × m) with hy
    have he : y (.inl e) = (⟨J, p, c⟩, μ) := Function.update_self _ _ _
    have hf : y (.inl f) = (⟨K, a, q⟩, ν) := by
      rw [hy, Function.update_of_ne hef.symm, Function.update_self]
    have hyv : y (.inr v) = x (.inr v) := by
      rw [hy, Function.update_of_ne Sum.inr_ne_inl, Function.update_of_ne Sum.inr_ne_inl]
    have h2 : gaugeL2 b bm Λ matter (Pi.mulSingle v h) (ketL2 y) =
        ∑ a', ∑ c', (R.rep K h a' a * star (R.rep J h c' c)) •
          ketL2 (Function.update (Function.update x (.inl f) (⟨K, a', q⟩, ν)) (.inl e)
            (⟨J, p, c'⟩, μ)) := by
      rw [← toL2_configBasisL2, gaugeL2, extendL2_toL2 (isL2Bounded_gauge hl hr hM _),
        gauge_mulSingle_basis hb hv h he hf (by rw [hyv]; exact hx h)]
      simp only [map_sum, map_smul, toL2_configBasisL2]
      refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
      congr 2
      rw [hy, Function.update_comm hef, Function.update_idem, Function.update_idem]
    have h3 : ψ y = ⟪gaugeL2 b bm Λ matter (Pi.mulSingle v h) (ketL2 y), ψ⟫_ℂ := by
      conv_rhs => rw [← hψ h]
      rw [gaugeL2_isometry hl hr hM, inner_ketL2]
    change ψ y = _
    rw [h3, h2, sum_inner, Matrix.mul_apply]
    simp only [sum_inner, inner_smul_left, inner_ketL2, Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c' _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
    rw [conjTranspose_apply, map_mul, Complex.star_def, Complex.conj_conj]
    change _ * _ * _ = _ * ψ _ * _
    ring
  have h4 : R.rep K h * (R.rep K h)ᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 (R.unitary K h)
  conv_rhs => rw [h1]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h4, Matrix.one_mul]

include hl hr hM in
/-- **The flux does not change at a vertex without charge**: if a gauge-invariant state is not zero
at a configuration with invariant matter at `v`, then the links `e` and `f` carry the same
irreducible representation. -/
theorem fst_eq_fst_of_apply_ne_zero (hb : IsIrrepBasis R b) (hv : IsInnerVertex Λ v e f)
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hψ : ∀ h, gaugeL2 b bm Λ matter (Pi.mulSingle v h) ψ = ψ)
    (hx : ∀ h, ((matter v).charge h).val (bm (x (.inr v)).2) = bm (x (.inr v)).2)
    (h0 : ψ x ≠ 0) : (x (.inl e)).1.1 = (x (.inl f)).1.1 := by
  obtain ⟨⟨⟨J, p, c⟩, μ⟩, he⟩ : ∃ k, k = x (.inl e) := ⟨_, rfl⟩
  obtain ⟨⟨⟨K, a, q⟩, ν⟩, hf⟩ : ∃ k, k = x (.inl f) := ⟨_, rfl⟩
  rw [← he, ← hf]
  by_contra hne
  have := R.irreducible J
  have := R.irreducible K
  have := R.inequivalent (Ne.symm (hne : J ≠ K) |>.symm)
  have h1 := FiniteFourier.eq_zero_of_isEmpty_equiv (R.rep J) (R.rep K)
    fun h ↦ (vertexMatrix_mul_rep (p := p) (q := q) (μ := μ) (ν := ν) hl hr hM hb hv hψ hx h).symm
  refine h0 ?_
  have h2 := congrFun (congrFun h1 a) c
  rwa [vertexMatrix, Matrix.of_apply, hf, he, Function.update_eq_self,
    Function.update_eq_self] at h2

include hl hr hM in
/-- **The singlet at a vertex without charge**: for equal representations on the two links the
values of a gauge-invariant state are `z` for equal colour indices at `v` and zero for different
ones. -/
theorem exists_vertexMatrix_eq (hb : IsIrrepBasis R b) (hv : IsInnerVertex Λ v e f)
    {ψ : ConfigL2 (E ⊕ V) ((Σ J, d J × d J) × m)}
    (hψ : ∀ h, gaugeL2 b bm Λ matter (Pi.mulSingle v h) ψ = ψ)
    (hx : ∀ h, ((matter v).charge h).val (bm (x (.inr v)).2) = bm (x (.inr v)).2)
    (p q : d J) (μ ν : m) :
    ∃ z : ℂ, vertexMatrix ψ x e f p q μ ν = Matrix.scalar (d J) z := by
  have := R.irreducible J
  obtain ⟨z, hz⟩ := FiniteFourier.mem_range_scalar_of_isIrreducible (R.rep J)
    fun h ↦ (vertexMatrix_mul_rep (p := p) (q := q) (μ := μ) (ν := ν) hl hr hM hb hv hψ hx h).symm
  exact ⟨z, hz.symm⟩

end MatterSites

end YangMills

end LGT

end
