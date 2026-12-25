/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.System
import LGTLean.Net.TensorSites
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The gauge system on a tensor product of matter and link spaces

Given a space of matter states for every vertex and a space of link states for every link, the
state space of the lattice is the tensor product of all the matter spaces with all the link
spaces. Operators of one vertex or of one link act on their factor. If the algebras of
operators of the link spaces carry gauge-link structures and those of the matter spaces carry
matter structures, the operators on the state space form a gauge system.

This is how a gauge system is realized on wave functions: every choice of link and matter
realizations gives one, with no condition on dimensions. With link spaces of finitely supported
functions of an integer flux it is the Hilbert-space-free form of a `U(1)` lattice gauge theory;
with link spaces of functions on a finite group it is the finite-dimensional theory.

## Main definitions

* `LGT.GaugeSystem.tensor` — the gauge system of operators on the tensor product of the matter
  and link spaces.
* `LGT.tensorBasis` — product basis states, for matter and link spaces with bases.
* `LGT.tensorRelabel` — the relabelling of identical vertices and links, by conjugation with
  the reindexing of the tensor factors.

## Main results

* `LGT.GaugeSystem.tensor_linkEmb_tensorBasis`, `LGT.GaugeSystem.tensor_matterEmb_tensorBasis` —
  the action of link and matter operators on product basis states.
* `LGT.GaugeSystem.tensorRelabel_matterEmb`, `LGT.GaugeSystem.tensorRelabel_linkEmb` — the
  relabelling moves the operators of a vertex or of a link to the relabelled vertex or link.
-/

open scoped TensorProduct
open ManyBody

namespace LGT

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq V] [DecidableEq E] {D : G →* Matrix n n 𝕜}
  {ML : E → Type*} {MM : V → Type*} [∀ e, AddCommGroup (ML e)] [∀ e, Module 𝕜 (ML e)]
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]

/-- **The gauge system on a tensor product of matter and link spaces.** The observables are the
operators on `(⨂ v, MM v) ⊗ (⨂ e, ML e)`; the operators of a vertex or of a link act on their
factor. -/
def GaugeSystem.tensor (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End 𝕜 (ML e)))
    (matter : ∀ v, Matter D (Module.End 𝕜 (MM v))) :
    GaugeSystem Λ D (fun e ↦ Module.End 𝕜 (ML e)) (fun v ↦ Module.End 𝕜 (MM v))
      (Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] e, ML e))) where
  linkEmb e := (Module.End.lTensorAlgHom 𝕜 (⨂[𝕜] e, ML e) (⨂[𝕜] v, MM v)).comp (siteEnd e)
  matterEmb v := (Module.End.rTensorAlgHom 𝕜 (⨂[𝕜] v, MM v) (⨂[𝕜] e, ML e)).comp (siteEnd v)
  link := link
  matter := matter
  link_commute _ _ h a b :=
    (commute_siteEnd h a b).map (Module.End.lTensorAlgHom 𝕜 (⨂[𝕜] e, ML e) (⨂[𝕜] v, MM v))
  matter_commute _ _ h a b :=
    (commute_siteEnd h a b).map (Module.End.rTensorAlgHom 𝕜 (⨂[𝕜] v, MM v) (⨂[𝕜] e, ML e))
  link_matter_commute e v a b := by
    change LinearMap.lTensor _ (siteEnd e a) ∘ₗ LinearMap.rTensor _ (siteEnd v b) =
      LinearMap.rTensor _ (siteEnd v b) ∘ₗ LinearMap.lTensor _ (siteEnd e a)
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]

section Basis

variable {XL : E → Type*} {XM : V → Type*}

variable (𝕜) in
/-- The product basis state of a matter configuration `m` and a link configuration `l`. -/
noncomputable def tensorBasis (m : ∀ v, XM v) (l : ∀ e, XL e) :
    (⨂[𝕜] v, (XM v →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] e, (XL e →₀ 𝕜)) :=
  basisVec 𝕜 m ⊗ₜ[𝕜] basisVec 𝕜 l

variable (𝕜) in
/-- The product basis states form a basis of the tensor product of the matter and link spaces,
for finitely many vertices and links. -/
noncomputable def tensorBasisBasis (XM : V → Type*) (XL : E → Type*) [Finite V] [Finite E] :
    Module.Basis ((∀ v, XM v) × (∀ e, XL e)) 𝕜
      ((⨂[𝕜] v, (XM v →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] e, (XL e →₀ 𝕜))) :=
  (basisVecBasis 𝕜 XM).tensorProduct (basisVecBasis 𝕜 XL)

omit [DecidableEq V] [DecidableEq E] in
@[simp]
theorem tensorBasisBasis_apply [Finite V] [Finite E] (p : (∀ v, XM v) × (∀ e, XL e)) :
    tensorBasisBasis 𝕜 XM XL p = tensorBasis 𝕜 p.1 p.2 := by
  rw [tensorBasisBasis, Module.Basis.tensorProduct_apply', basisVecBasis_apply,
    basisVecBasis_apply]
  rfl

omit [DecidableEq V] [DecidableEq E] in
/-- Product basis states of distinct configurations are linearly independent. -/
theorem linearIndependent_tensorBasis [Finite V] [Finite E] :
    LinearIndependent 𝕜 (fun p : (∀ v, XM v) × (∀ e, XL e) ↦ tensorBasis 𝕜 p.1 p.2) := by
  have h : (fun p : (∀ v, XM v) × (∀ e, XL e) ↦ tensorBasis 𝕜 p.1 p.2) =
      tensorBasisBasis 𝕜 XM XL :=
    funext fun p ↦ (tensorBasisBasis_apply p).symm
  rw [h]
  exact Module.Basis.linearIndependent _

variable (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End 𝕜 (XL e →₀ 𝕜)))
  (matter : ∀ v, Matter D (Module.End 𝕜 (XM v →₀ 𝕜)))

/-- A link operator sending `|l e⟩` to `c |x⟩` acts on a product basis state by changing the
state of the link `e` to `x` and multiplying by `c`. -/
theorem GaugeSystem.tensor_linkEmb_tensorBasis (e : E) (K : Module.End 𝕜 (XL e →₀ 𝕜))
    (m : ∀ v, XM v) (l : ∀ e, XL e) (x : XL e) (c : 𝕜)
    (hK : K (Finsupp.single (l e) 1) = Finsupp.single x c) :
    (GaugeSystem.tensor Λ link matter).linkEmb e K (tensorBasis 𝕜 m l) =
      c • tensorBasis 𝕜 m (Function.update l e x) := by
  change LinearMap.lTensor _ (siteEnd e K) (basisVec 𝕜 m ⊗ₜ[𝕜] basisVec 𝕜 l) = _
  rw [LinearMap.lTensor_tmul, siteEnd_basisVec e K l x c hK, TensorProduct.tmul_smul]
  rfl

/-- A matter operator sending `|m v⟩` to `c |x⟩` acts on a product basis state by changing the
state of the vertex `v` to `x` and multiplying by `c`. -/
theorem GaugeSystem.tensor_matterEmb_tensorBasis (v : V) (K : Module.End 𝕜 (XM v →₀ 𝕜))
    (m : ∀ v, XM v) (l : ∀ e, XL e) (x : XM v) (c : 𝕜)
    (hK : K (Finsupp.single (m v) 1) = Finsupp.single x c) :
    (GaugeSystem.tensor Λ link matter).matterEmb v K (tensorBasis 𝕜 m l) =
      c • tensorBasis 𝕜 (Function.update m v x) l := by
  change LinearMap.rTensor _ (siteEnd v K) (basisVec 𝕜 m ⊗ₜ[𝕜] basisVec 𝕜 l) = _
  rw [LinearMap.rTensor_tmul, siteEnd_basisVec v K m x c hK, ← TensorProduct.smul_tmul']
  rfl

/-- A product of operators on distinct links, each moving the basis states of its link along a
map, moves a product basis state along these maps on the links of the product. -/
theorem GaugeSystem.tensor_noncommProd_linkEmb_tensorBasis (K : ∀ e, Module.End 𝕜 (XL e →₀ 𝕜))
    (T : ∀ e, XL e → XL e)
    (hK : ∀ e x, K e (Finsupp.single x 1) = Finsupp.single (T e x) 1) (s : Finset E)
    (comm : (s : Set E).Pairwise fun e e' ↦ Commute
      ((GaugeSystem.tensor Λ link matter).linkEmb e (K e))
      ((GaugeSystem.tensor Λ link matter).linkEmb e' (K e')))
    (m : ∀ v, XM v) (l : ∀ e, XL e) :
    s.noncommProd (fun e ↦ (GaugeSystem.tensor Λ link matter).linkEmb e (K e)) comm
        (tensorBasis 𝕜 m l) =
      tensorBasis 𝕜 m (fun e ↦ if e ∈ s then T e (l e) else l e) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_apply_eq_comp, ih,
      GaugeSystem.tensor_linkEmb_tensorBasis Λ link matter a (K a) m _ (T a (l a)) 1
        (by simp only [ha, ↓reduceIte]; exact hK a (l a)), one_smul]
    congr 1
    funext e
    by_cases he : e = a
    · subst he
      simp
    · simp [he]

end Basis

section ProductStates

variable (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End 𝕜 (ML e)))
  (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))

/-- A link operator acts on a product state through the factor of its link. -/
theorem GaugeSystem.tensor_linkEmb_tprod (e : E) (K : Module.End 𝕜 (ML e)) (m : ∀ v, MM v)
    (l : ∀ e, ML e) :
    (GaugeSystem.tensor Λ link matter).linkEmb e K
        (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) =
      PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 (Function.update l e (K (l e))) := by
  change LinearMap.lTensor _ (siteEnd e K) _ = _
  rw [LinearMap.lTensor_tmul, siteEnd_tprod]

/-- A matter operator acts on a product state through the factor of its vertex. -/
theorem GaugeSystem.tensor_matterEmb_tprod (v : V) (K : Module.End 𝕜 (MM v)) (m : ∀ v, MM v)
    (l : ∀ e, ML e) :
    (GaugeSystem.tensor Λ link matter).matterEmb v K
        (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) =
      PiTensorProduct.tprod 𝕜 (Function.update m v (K (m v))) ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l := by
  change LinearMap.rTensor _ (siteEnd v K) _ = _
  rw [LinearMap.rTensor_tmul, siteEnd_tprod]

theorem GaugeSystem.tensor_noncommProd_linkEmb_tprod (K : ∀ e, Module.End 𝕜 (ML e))
    (s : Finset E)
    (comm : (s : Set E).Pairwise fun e e' ↦ Commute
      ((GaugeSystem.tensor Λ link matter).linkEmb e (K e))
      ((GaugeSystem.tensor Λ link matter).linkEmb e' (K e')))
    (m : ∀ v, MM v) (l : ∀ e, ML e) :
    s.noncommProd (fun e ↦ (GaugeSystem.tensor Λ link matter).linkEmb e (K e)) comm
        (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) =
      PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜]
        PiTensorProduct.tprod 𝕜 (fun e ↦ if e ∈ s then K e (l e) else l e) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_apply_eq_comp, ih,
      GaugeSystem.tensor_linkEmb_tprod]
    congr 2
    funext e
    by_cases he : e = a
    · subst he
      simp [ha]
    · simp [he]

theorem GaugeSystem.tensor_noncommProd_matterEmb_tprod (K : ∀ v, Module.End 𝕜 (MM v))
    (s : Finset V)
    (comm : (s : Set V).Pairwise fun v v' ↦ Commute
      ((GaugeSystem.tensor Λ link matter).matterEmb v (K v))
      ((GaugeSystem.tensor Λ link matter).matterEmb v' (K v')))
    (m : ∀ v, MM v) (l : ∀ e, ML e) :
    s.noncommProd (fun v ↦ (GaugeSystem.tensor Λ link matter).matterEmb v (K v)) comm
        (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) =
      PiTensorProduct.tprod 𝕜 (fun v ↦ if v ∈ s then K v (m v) else m v) ⊗ₜ[𝕜]
        PiTensorProduct.tprod 𝕜 l := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, mul_apply_eq_comp, ih,
      GaugeSystem.tensor_matterEmb_tprod]
    congr 2
    funext v
    by_cases hv : v = a
    · subst hv
      simp [ha]
    · simp [hv]

/-- **A gauge transformation acts on a product state factor by factor**: by the left and right
translations on every link and by the charge on every vertex. -/
theorem GaugeSystem.tensor_gauge_tprod [Fintype V] [Fintype E] (g : V → G) (m : ∀ v, MM v)
    (l : ∀ e, ML e) :
    ((GaugeSystem.tensor Λ link matter).gauge g : Module.End 𝕜 _)
        (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) =
      PiTensorProduct.tprod 𝕜 (fun v ↦ ((matter v).charge (g v) : Module.End 𝕜 (MM v)) (m v))
        ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜
          (fun e ↦
            ((link e).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End 𝕜 (ML e)) (l e)) := by
  have hM : (GaugeSystem.tensor Λ link matter).gaugeMatter g = Finset.univ.noncommProd
      (fun v ↦ (GaugeSystem.tensor Λ link matter).matterEmb v ((matter v).charge (g v)))
      (fun _ _ _ _ h ↦ (GaugeSystem.tensor Λ link matter).matter_commute h _ _) :=
    MonoidHom.noncommPiCoprod_apply
      (hcomm := (GaugeSystem.tensor Λ link matter).matterUnitHom_pairwise) _ _
  have hL : (GaugeSystem.tensor Λ link matter).gaugeLinks g = Finset.univ.noncommProd
      (fun e ↦ (GaugeSystem.tensor Λ link matter).linkEmb e
        ((link e).leftRight (g (Λ.src e), g (Λ.dst e))))
      (fun _ _ _ _ h ↦ (GaugeSystem.tensor Λ link matter).link_commute h _ _) :=
    MonoidHom.noncommPiCoprod_apply
      (hcomm := (GaugeSystem.tensor Λ link matter).linkUnitHom_pairwise) _ _
  rw [GaugeSystem.coe_gauge, mul_apply_eq_comp, hM, hL]
  erw [GaugeSystem.tensor_noncommProd_matterEmb_tprod Λ link matter
      (fun v ↦ ((matter v).charge (g v) : Module.End 𝕜 (MM v))),
    GaugeSystem.tensor_noncommProd_linkEmb_tprod Λ link matter
      (fun e ↦ ((link e).leftRight (g (Λ.src e), g (Λ.dst e)) : Module.End 𝕜 (ML e)))]
  simp

/-- A link operator with the factor of its link as eigenvector multiplies the product state by
the eigenvalue. -/
theorem GaugeSystem.tensor_linkEmb_tprod_of_eq_smul (e : E) (K : Module.End 𝕜 (ML e))
    (m : ∀ v, MM v) (l : ∀ e, ML e) {c : 𝕜} (hK : K (l e) = c • l e) :
    (GaugeSystem.tensor Λ link matter).linkEmb e K
        (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) =
      c • (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) := by
  rw [GaugeSystem.tensor_linkEmb_tprod, hK, MultilinearMap.map_update_smul,
    Function.update_eq_self, RingHom.id_apply, TensorProduct.tmul_smul]

/-- A matter operator with the factor of its vertex as eigenvector multiplies the product state
by the eigenvalue. -/
theorem GaugeSystem.tensor_matterEmb_tprod_of_eq_smul (v : V) (K : Module.End 𝕜 (MM v))
    (m : ∀ v, MM v) (l : ∀ e, ML e) {c : 𝕜} (hK : K (m v) = c • m v) :
    (GaugeSystem.tensor Λ link matter).matterEmb v K
        (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) =
      c • (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l) := by
  rw [GaugeSystem.tensor_matterEmb_tprod, hK, MultilinearMap.map_update_smul,
    Function.update_eq_self, RingHom.id_apply, TensorProduct.smul_tmul']

end ProductStates

section Relabel

/-! ### Relabelling identical vertices and links -/

/-- Conjugation by a tensor product of linear equivalences acts on an operator of the left
factor through the conjugation by the first one. -/
theorem _root_.TensorProduct.conjAlgEquiv_congr_rTensor {M N M' N' : Type*} [AddCommGroup M]
    [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N] [AddCommGroup M'] [Module 𝕜 M'] [AddCommGroup N']
    [Module 𝕜 N'] (e : M ≃ₗ[𝕜] M') (e' : N ≃ₗ[𝕜] N') (f : Module.End 𝕜 M) :
    (TensorProduct.congr e e').conjAlgEquiv 𝕜 (f.rTensor N) =
      (e.conjAlgEquiv 𝕜 f).rTensor N' :=
  TensorProduct.ext' fun x y ↦ by simp [LinearEquiv.conjAlgEquiv_apply]

/-- Conjugation by a tensor product of linear equivalences acts on an operator of the right
factor through the conjugation by the second one. -/
theorem _root_.TensorProduct.conjAlgEquiv_congr_lTensor {M N M' N' : Type*} [AddCommGroup M]
    [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N] [AddCommGroup M'] [Module 𝕜 M'] [AddCommGroup N']
    [Module 𝕜 N'] (e : M ≃ₗ[𝕜] M') (e' : N ≃ₗ[𝕜] N') (f : Module.End 𝕜 N) :
    (TensorProduct.congr e e').conjAlgEquiv 𝕜 (f.lTensor M) =
      (e'.conjAlgEquiv 𝕜 f).lTensor M' :=
  TensorProduct.ext' fun x y ↦ by simp [LinearEquiv.conjAlgEquiv_apply]

variable {M L : Type*} [AddCommGroup M] [Module 𝕜 M] [AddCommGroup L] [Module 𝕜 L]

variable (𝕜 M L) in
/-- **The relabelling of identical vertices and links**: with the same matter space `M` at
every vertex and the same link space `L` on every link, the conjugation by the linear
equivalence of the state space that moves the tensor factor of the vertex `v` to `σV v` and that
of the link `e` to `σE e`. -/
def tensorRelabel (σV : V ≃ V) (σE : E ≃ E) :
    Module.End 𝕜 ((⨂[𝕜] _ : V, M) ⊗[𝕜] (⨂[𝕜] _ : E, L)) ≃ₐ[𝕜]
      Module.End 𝕜 ((⨂[𝕜] _ : V, M) ⊗[𝕜] (⨂[𝕜] _ : E, L)) :=
  (TensorProduct.congr (PiTensorProduct.reindex 𝕜 (fun _ ↦ M) σV)
    (PiTensorProduct.reindex 𝕜 (fun _ ↦ L) σE)).conjAlgEquiv 𝕜

variable (Λ : Lattice V E) (link : E → GaugeLink D (Module.End 𝕜 L))
  (matter : V → Matter D (Module.End 𝕜 M)) (σV : V ≃ V) (σE : E ≃ E)

/-- The relabelling moves the operators of the vertex `v` to the vertex `σV v`. -/
theorem GaugeSystem.tensorRelabel_matterEmb (v : V) (K : Module.End 𝕜 M) :
    tensorRelabel 𝕜 M L σV σE
        ((GaugeSystem.tensor (ML := fun _ ↦ L) (MM := fun _ ↦ M) Λ link matter).matterEmb v K) =
      (GaugeSystem.tensor (ML := fun _ ↦ L) (MM := fun _ ↦ M) Λ link matter).matterEmb (σV v) K :=
  (TensorProduct.conjAlgEquiv_congr_rTensor _ _ _).trans
    (congrArg (LinearMap.rTensor _) (conjAlgEquiv_reindex_siteEnd σV v K))

/-- The relabelling moves the operators of the link `e` to the link `σE e`. -/
theorem GaugeSystem.tensorRelabel_linkEmb (e : E) (K : Module.End 𝕜 L) :
    tensorRelabel 𝕜 M L σV σE
        ((GaugeSystem.tensor (ML := fun _ ↦ L) (MM := fun _ ↦ M) Λ link matter).linkEmb e K) =
      (GaugeSystem.tensor (ML := fun _ ↦ L) (MM := fun _ ↦ M) Λ link matter).linkEmb (σE e) K :=
  (TensorProduct.conjAlgEquiv_congr_lTensor _ _ _).trans
    (congrArg (LinearMap.lTensor _) (conjAlgEquiv_reindex_siteEnd σE e K))

end Relabel

end LGT
