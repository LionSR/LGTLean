/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TensorSystem

/-!
# Gauge systems whose matter space is not a tensor product over the vertices

The matter of a lattice theory with fermions lives on one Fock space `M` for the whole lattice,
which is not a tensor product of spaces of the vertices: the fermions of different vertices
anticommute. The even operators of different vertices still commute, so the data of a gauge system
are commuting algebras `AM v` of operators on `M`, one for every vertex, together with a link
space for every link. The observables are the operators on `M ⊗ (⨂ e, ML e)`.

`LGT.GaugeSystem.tensor` is the case `M = ⨂ v, MM v`.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, lines 55–60 (the Hilbert space: the Fock
space of the matter fermions tensored with a space for every link) and `gaugetrans`,
lines 87–94.

## Main definitions

* `LGT.GaugeSystem.withMatter` — the gauge system on `M ⊗ (⨂ e, ML e)`.
* `LGT.GaugeSystem.matterPart` — the matter part of a gauge transformation, on `M`.

## Main results

* `LGT.GaugeSystem.withMatter_gauge_tmul_tprod` — a gauge transformation acts on
  `φ ⊗ (product of link states)` by its matter part and by the translations of every link.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq E] {D : G →* Matrix n n 𝕜}
  {ML : E → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module 𝕜 (ML e)]
  {M : Type*} [AddCommGroup M] [Module 𝕜 M]
  {AM : V → Type*} [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)]

/-- **The gauge system with matter space `M`**: the operators of the vertex `v` are the image of
`AM v` in the operators on `M`, images of different vertices commuting, and the operators of a
link act on its tensor factor. Source: arXiv:1710.11013, lines 55–60. -/
def withMatter (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End 𝕜 (ML e)))
    (emb : ∀ v, AM v →ₐ[𝕜] Module.End 𝕜 M)
    (hemb : ∀ ⦃v v' : V⦄, v ≠ v' → ∀ a b, Commute (emb v a) (emb v' b))
    (matter : ∀ v, Matter D (AM v)) :
    GaugeSystem Λ D (fun e ↦ Module.End 𝕜 (ML e)) AM (Module.End 𝕜 (M ⊗[𝕜] (⨂[𝕜] e, ML e))) where
  linkEmb e := (Module.End.lTensorAlgHom 𝕜 (⨂[𝕜] e, ML e) M).comp (siteEnd e)
  matterEmb v := (Module.End.rTensorAlgHom 𝕜 M (⨂[𝕜] e, ML e)).comp (emb v)
  link := link
  matter := matter
  link_commute _ _ h a b :=
    (commute_siteEnd h a b).map (Module.End.lTensorAlgHom 𝕜 (⨂[𝕜] e, ML e) M)
  matter_commute _ _ h a b := (hemb h a b).map (Module.End.rTensorAlgHom 𝕜 M (⨂[𝕜] e, ML e))
  link_matter_commute e v a b := by
    change LinearMap.lTensor _ (siteEnd e a) ∘ₗ LinearMap.rTensor _ (emb v b) =
      LinearMap.rTensor _ (emb v b) ∘ₗ LinearMap.lTensor _ (siteEnd e a)
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

/-- **The matter part of a gauge transformation**, on the matter space: the product over the
vertices of the charges. -/
def matterPart [Fintype V] (emb : ∀ v, AM v →ₐ[𝕜] Module.End 𝕜 M)
    (hemb : ∀ ⦃v v' : V⦄, v ≠ v' → ∀ a b, Commute (emb v a) (emb v' b))
    (matter : ∀ v, Matter D (AM v)) : (V → G) →* Module.End 𝕜 M :=
  MonoidHom.noncommPiCoprod
    (fun v ↦ ((emb v : AM v →* Module.End 𝕜 M).comp (Units.coeHom (AM v))).comp (matter v).charge)
    fun _ _ h _ _ ↦ hemb h _ _

/-- The matter part of a gauge transformation at the single vertex `v`. -/
theorem matterPart_mulSingle [Fintype V] [DecidableEq V] (emb : ∀ v, AM v →ₐ[𝕜] Module.End 𝕜 M)
    (hemb : ∀ ⦃v v' : V⦄, v ≠ v' → ∀ a b, Commute (emb v a) (emb v' b))
    (matter : ∀ v, Matter D (AM v)) (v : V) (g : G) :
    matterPart emb hemb matter (Pi.mulSingle v g) = emb v ((matter v).charge g) :=
  MonoidHom.noncommPiCoprod_mulSingle _ _ _

variable (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End 𝕜 (ML e)))
  (emb : ∀ v, AM v →ₐ[𝕜] Module.End 𝕜 M)
  (hemb : ∀ ⦃v v' : V⦄, v ≠ v' → ∀ a b, Commute (emb v a) (emb v' b))
  (matter : ∀ v, Matter D (AM v))

/-- A matter operator acts on the matter factor. -/
theorem withMatter_matterEmb_tmul (v : V) (a : AM v) (φ : M) (χ : ⨂[𝕜] e, ML e) :
    (withMatter Λ link emb hemb matter).matterEmb v a (φ ⊗ₜ χ) = emb v a φ ⊗ₜ χ :=
  LinearMap.rTensor_tmul _ _ _ _

/-- A link operator acts on the link factor. -/
theorem withMatter_linkEmb_tmul (e : E) (K : Module.End 𝕜 (ML e)) (φ : M) (χ : ⨂[𝕜] e, ML e) :
    (withMatter Λ link emb hemb matter).linkEmb e K (φ ⊗ₜ χ) = φ ⊗ₜ siteEnd e K χ :=
  LinearMap.lTensor_tmul _ _ _ _

/-- The part of a gauge transformation acting on the matter, as an operator on the matter
space. -/
theorem withMatter_gaugeMatter [Fintype V] (k : V → G) :
    (withMatter Λ link emb hemb matter).gaugeMatter k =
      Module.End.rTensorAlgHom 𝕜 M (⨂[𝕜] e, ML e) (matterPart emb hemb matter k) := by
  classical
  have h : (withMatter Λ link emb hemb matter).gaugeMatter =
      ((Module.End.rTensorAlgHom 𝕜 M (⨂[𝕜] e, ML e) :
        Module.End 𝕜 M →* Module.End 𝕜 (M ⊗[𝕜] (⨂[𝕜] e, ML e)))).comp
          (matterPart emb hemb matter) := by
    refine MonoidHom.pi_ext fun v g ↦ ?_
    have h1 : MonoidHom.pi (withMatter Λ link emb hemb matter).matterAct (Pi.mulSingle v g) =
        Pi.mulSingle v ((matter v).charge g) := by
      funext v'
      by_cases hv : v' = v
      · subst hv
        simp [withMatter]
      · simp [withMatter, hv]
    rw [gaugeMatter, MonoidHom.comp_apply, h1, MonoidHom.noncommPiCoprod_mulSingle,
      MonoidHom.comp_apply, matterPart_mulSingle]
    rfl
  exact DFunLike.congr_fun h k

/-- A product of operators on distinct links acts on a product of link states factor by
factor. -/
theorem noncommProd_siteEnd_tprod (K : ∀ e, Module.End 𝕜 (ML e)) (s : Finset E)
    (comm : (s : Set E).Pairwise fun e e' ↦ Commute
      ((withMatter Λ link emb hemb matter).linkEmb e (K e))
      ((withMatter Λ link emb hemb matter).linkEmb e' (K e'))) (φ : M) (l : ∀ e, ML e) :
    s.noncommProd (fun e ↦ (withMatter Λ link emb hemb matter).linkEmb e (K e)) comm
        (φ ⊗ₜ PiTensorProduct.tprod 𝕜 l) =
      φ ⊗ₜ PiTensorProduct.tprod 𝕜 (fun e ↦ if e ∈ s then K e (l e) else l e) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Module.End.mul_apply, ih,
      withMatter_linkEmb_tmul, siteEnd_tprod]
    congr 2
    funext e
    by_cases he : e = a
    · subst he
      simp [ha]
    · simp [he]

/-- **A gauge transformation acts on `φ ⊗ (product of link states)`** by its matter part on `φ`
and by the translations of every link. Source: arXiv:1710.11013, `gaugetrans`, lines 87–94. -/
theorem withMatter_gauge_tmul_tprod [Fintype V] [Fintype E] (k : V → G) (φ : M)
    (l : ∀ e, ML e) :
    ((withMatter Λ link emb hemb matter).gauge k).val (φ ⊗ₜ PiTensorProduct.tprod 𝕜 l) =
      matterPart emb hemb matter k φ ⊗ₜ PiTensorProduct.tprod 𝕜 fun e ↦
        ((link e).leftRight (k (Λ.src e), k (Λ.dst e)) : Module.End 𝕜 (ML e)) (l e) := by
  have hL : (withMatter Λ link emb hemb matter).gaugeLinks k = Finset.univ.noncommProd
      (fun e ↦ (withMatter Λ link emb hemb matter).linkEmb e
        ((link e).leftRight (k (Λ.src e), k (Λ.dst e))))
      (fun _ _ _ _ h ↦ (withMatter Λ link emb hemb matter).link_commute h _ _) :=
    MonoidHom.noncommPiCoprod_apply
      (hcomm := (withMatter Λ link emb hemb matter).linkUnitHom_pairwise) _ _
  rw [coe_gauge, Module.End.mul_apply, withMatter_gaugeMatter, hL]
  refine (noncommProd_siteEnd_tprod Λ link emb hemb matter
    (fun e ↦ ((link e).leftRight (k (Λ.src e), k (Λ.dst e)) : Module.End 𝕜 (ML e))) _ _ _ _).trans
      ?_
  simp only [Finset.mem_univ, ite_true]

end GaugeSystem

end LGT

end
