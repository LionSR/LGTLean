/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.SystemMap
import LGTLean.Gauge.TensorSystem
import LGTLean.Realization.FinsuppOperator
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Gauge systems on the matrices of the configurations

For links and matter with finite-dimensional state spaces, with bases indexed by `XL e` and
`XM v`, the state space `(⨂ v, 𝕜^{XM v}) ⊗ (⨂ e, 𝕜^{XL e})` of `LGT.GaugeSystem.tensor` has the
product basis of the configurations `(l, m)`: a basis state `l e` of every link and a basis state
`m v` of every vertex. Its operators are the matrices indexed by these configurations, and the
gauge system transported along `LinearMap.toMatrixAlgEquiv` is a gauge system of matrices, in
which the adjoint, the exponential and the operator norm are available. The entry of an operator
of one link or vertex between two configurations is its entry between the two states of that link
or vertex if the configurations agree elsewhere, and zero otherwise.

Links in the group-element basis of a finite group (`LGT.GroupElement.matrixSystem`) and links of
an abelian group with finitely many fluxes are instances.

## Main definitions

* `LGT.configurationBasis` — the product basis, indexed by the configurations.
* `LGT.configurationSystem` — the gauge system on the matrices of the configurations.

## Main results

* `LGT.configurationSystem_linkEmb_apply`, `LGT.configurationSystem_matterEmb_apply` — the entries
  of the operators of a link and of a vertex.
* `LGT.configurationSystem_linkEmb_diagEnd`, `LGT.configurationSystem_matterEmb_diagEnd` — a
  diagonal operator of a link or of a vertex is a diagonal matrix.
* `LGT.conjTranspose_configurationSystem_linkEmb`,
  `LGT.conjTranspose_configurationSystem_matterEmb` — the adjoint is taken on the link or the
  vertex.
-/

open scoped TensorProduct
open ManyBody Matrix

noncomputable section

namespace ManyBody

variable {𝕜 S : Type*} [CommSemiring 𝕜] [DecidableEq S] {X : S → Type*}

/-- **An operator of one site on a product basis state**: `K` at the site `s` sends the product
basis state of `σ` to `Σ_x ⟨x|K|σ s⟩` times the product basis state of `σ` with `x` at `s`. -/
theorem siteEnd_basisVec_eq_sum (s : S) [Fintype (X s)] (K : Module.End 𝕜 (X s →₀ 𝕜))
    (σ : ∀ s, X s) :
    siteEnd s K (basisVec 𝕜 σ) =
      ∑ x, K (Finsupp.single (σ s) 1) x • basisVec 𝕜 (Function.update σ s x) := by
  have hK : K (Finsupp.single (σ s) 1) =
      ∑ x, K (Finsupp.single (σ s) 1) x • (Finsupp.single x 1 : X s →₀ 𝕜) := by
    conv_lhs => rw [← Finsupp.univ_sum_single (K (Finsupp.single (σ s) 1))]
    simp only [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [basisVec, siteEnd_tprod, hK, MultilinearMap.map_update_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [MultilinearMap.map_update_smul, RingHom.id_apply, basisVec]
  congr 2
  funext i
  by_cases h : i = s
  · subst h
    simp
  · simp [h]

end ManyBody

namespace LGT

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {XL : E → Type*} [∀ e, Fintype (XL e)] [∀ e, DecidableEq (XL e)] {XM : V → Type*}
  [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)]

variable (𝕜 XL XM) in
/-- **The product basis of the configurations**: the product basis state of the configuration
`(l, m)`, with the state `l e` on the link `e` and the state `m v` at the vertex `v`. -/
def configurationBasis :
    Module.Basis ((∀ e, XL e) × (∀ v, XM v)) 𝕜
      ((⨂[𝕜] v, (XM v →₀ 𝕜)) ⊗[𝕜] (⨂[𝕜] e, (XL e →₀ 𝕜))) :=
  (tensorBasisBasis 𝕜 XM XL).reindex (Equiv.prodComm _ _)

omit [DecidableEq V] [DecidableEq E] [∀ e, Fintype (XL e)] [∀ e, DecidableEq (XL e)]
  [∀ v, Fintype (XM v)] [∀ v, DecidableEq (XM v)] in
theorem configurationBasis_apply (q : (∀ e, XL e) × (∀ v, XM v)) :
    configurationBasis 𝕜 XL XM q = tensorBasis 𝕜 q.2 q.1 := by
  simp [configurationBasis, Module.Basis.reindex_apply]

omit [DecidableEq V] [DecidableEq E] [∀ e, Fintype (XL e)] [∀ v, Fintype (XM v)] in
private theorem configurationBasis_repr_apply_eq (q q' : (∀ e, XL e) × (∀ v, XM v)) :
    (configurationBasis 𝕜 XL XM).repr (configurationBasis 𝕜 XL XM q') q =
      if q' = q then 1 else 0 := by
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  simp only [eq_comm]

variable (Λ : Lattice V E) (link : ∀ e, GaugeLink D (Module.End 𝕜 (XL e →₀ 𝕜)))
  (matter : ∀ v, Matter D (Module.End 𝕜 (XM v →₀ 𝕜)))

/-- **The gauge system on the matrices of the configurations**: the gauge system
`LGT.GaugeSystem.tensor` with the given links and matter, written as matrices in the product basis
of the configurations. -/
def configurationSystem :
    GaugeSystem Λ D (fun e ↦ Module.End 𝕜 (XL e →₀ 𝕜)) (fun v ↦ Module.End 𝕜 (XM v →₀ 𝕜))
      (Matrix ((∀ e, XL e) × (∀ v, XM v)) ((∀ e, XL e) × (∀ v, XM v)) 𝕜) :=
  (GaugeSystem.tensor Λ link matter).map
    (LinearMap.toMatrixAlgEquiv (configurationBasis 𝕜 XL XM)).toAlgHom

/-- **The entries of an operator of a vertex**: the entry of `K` at the vertex `v` between the
configurations `q` and `q'` is `⟨q_v|K|q'_v⟩` when `q` and `q'` agree on the links and on every
other vertex, and `0` otherwise. -/
theorem configurationSystem_matterEmb_apply (v : V) (K : Module.End 𝕜 (XM v →₀ 𝕜))
    (q q' : (∀ e, XL e) × (∀ v, XM v)) :
    (configurationSystem Λ link matter).matterEmb v K q q' =
      if q.1 = q'.1 ∧ ∀ w, w ≠ v → q.2 w = q'.2 w then
        K (Finsupp.single (q'.2 v) 1) (q.2 v) else 0 := by
  have h : (GaugeSystem.tensor Λ link matter).matterEmb v K (configurationBasis 𝕜 XL XM q') =
      ∑ x, K (Finsupp.single (q'.2 v) 1) x •
        configurationBasis 𝕜 XL XM (q'.1, Function.update q'.2 v x) := by
    rw [configurationBasis_apply]
    change LinearMap.rTensor _ (siteEnd v K) (basisVec 𝕜 q'.2 ⊗ₜ[𝕜] basisVec 𝕜 q'.1) = _
    rw [LinearMap.rTensor_tmul, siteEnd_basisVec_eq_sum, TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← TensorProduct.smul_tmul', configurationBasis_apply]
    rfl
  change LinearMap.toMatrixAlgEquiv (configurationBasis 𝕜 XL XM)
    ((GaugeSystem.tensor Λ link matter).matterEmb v K) q q' = _
  rw [LinearMap.toMatrixAlgEquiv_apply, h, map_sum, Finset.sum_apply']
  simp only [map_smul, Finsupp.smul_apply, configurationBasis_repr_apply_eq, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single (q.2 v)]
  · refine if_congr ?_ rfl rfl
    constructor
    · intro hq
      rw [← hq]
      exact ⟨rfl, fun w hw ↦ by simp [hw]⟩
    · rintro ⟨h1, h2⟩
      refine Prod.ext h1.symm (funext fun w ↦ ?_)
      by_cases hw : w = v
      · subst hw
        simp
      · simp [hw, h2 w hw]
  · intro x _ hx
    rw [ite_eq_right]
    rintro hq
    rw [← hq] at hx
    simp at hx
  · simp

/-- **The entries of an operator of a link**: the entry of `K` at the link `e` between the
configurations `q` and `q'` is `⟨q_e|K|q'_e⟩` when `q` and `q'` agree on the matter and on every
other link, and `0` otherwise. -/
theorem configurationSystem_linkEmb_apply (e : E) (K : Module.End 𝕜 (XL e →₀ 𝕜))
    (q q' : (∀ e, XL e) × (∀ v, XM v)) :
    (configurationSystem Λ link matter).linkEmb e K q q' =
      if q.2 = q'.2 ∧ ∀ f, f ≠ e → q.1 f = q'.1 f then
        K (Finsupp.single (q'.1 e) 1) (q.1 e) else 0 := by
  have h : (GaugeSystem.tensor Λ link matter).linkEmb e K (configurationBasis 𝕜 XL XM q') =
      ∑ g, K (Finsupp.single (q'.1 e) 1) g •
        configurationBasis 𝕜 XL XM (Function.update q'.1 e g, q'.2) := by
    rw [configurationBasis_apply]
    change LinearMap.lTensor _ (siteEnd e K)
      (basisVec 𝕜 q'.2 ⊗ₜ[𝕜] basisVec 𝕜 q'.1) = _
    rw [LinearMap.lTensor_tmul, siteEnd_basisVec_eq_sum,
      TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [TensorProduct.tmul_smul, configurationBasis_apply]
    rfl
  change LinearMap.toMatrixAlgEquiv (configurationBasis 𝕜 XL XM)
    ((GaugeSystem.tensor Λ link matter).linkEmb e K) q q' = _
  rw [LinearMap.toMatrixAlgEquiv_apply, h, map_sum, Finset.sum_apply']
  simp only [map_smul, Finsupp.smul_apply, configurationBasis_repr_apply_eq, smul_eq_mul, mul_ite,
    mul_one, mul_zero]
  rw [Finset.sum_eq_single (q.1 e)]
  · refine if_congr ?_ rfl rfl
    constructor
    · intro hq
      rw [← hq]
      exact ⟨rfl, fun f hf ↦ by simp [hf]⟩
    · rintro ⟨h1, h2⟩
      refine Prod.ext (funext fun f ↦ ?_) h1.symm
      by_cases hf : f = e
      · subst hf
        simp
      · simp [hf, h2 f hf]
  · intro g _ hg
    rw [ite_eq_right]
    rintro hq
    rw [← hq] at hg
    simp at hg
  · simp

/-- **An operator of a vertex diagonal in its basis is a diagonal matrix**: `diagEnd f` at the
vertex `v` is the diagonal matrix of `(l, m) ↦ f (m v)`. -/
theorem configurationSystem_matterEmb_diagEnd (v : V) (f : XM v → 𝕜) :
    (configurationSystem Λ link matter).matterEmb v (diagEnd f) =
      Matrix.diagonal fun q ↦ f (q.2 v) := by
  ext q q'
  rw [configurationSystem_matterEmb_apply, diagEnd_single, mul_one, Finsupp.single_apply]
  by_cases hq : q = q'
  · subst hq
    simp
  · rw [Matrix.diagonal_apply_ne _ hq]
    split_ifs with h1 h2
    · refine absurd (Prod.ext h1.1 (funext fun w ↦ ?_)) hq
      by_cases hw : w = v
      · subst hw
        exact h2
      · exact h1.2 w hw
    · rfl
    · rfl

/-- **An operator of a link diagonal in its basis is a diagonal matrix**: `diagEnd f` on the link
`e` is the diagonal matrix of `(l, m) ↦ f (l e)`. -/
theorem configurationSystem_linkEmb_diagEnd (e : E) (f : XL e → 𝕜) :
    (configurationSystem Λ link matter).linkEmb e (diagEnd f) =
      Matrix.diagonal fun q ↦ f (q.1 e) := by
  ext q q'
  rw [configurationSystem_linkEmb_apply, diagEnd_single, mul_one, Finsupp.single_apply]
  by_cases hq : q = q'
  · subst hq
    simp
  · rw [Matrix.diagonal_apply_ne _ hq]
    split_ifs with h1 h2
    · refine absurd (Prod.ext (funext fun w ↦ ?_) h1.1) hq
      by_cases hw : w = e
      · subst hw
        exact h2
      · exact h1.2 w hw
    · rfl
    · rfl

variable [StarRing 𝕜]

/-- **The operators of a vertex commute with the adjoint**: if the matrix of `K'` in the basis of
the vertex is the conjugate transpose of that of `K`, `⟨o|K'|o'⟩ = ⟨o'|K|o⟩*`, then on the
configuration matrices the operator `K'` at `v` is the conjugate transpose of `K` at `v`. -/
theorem conjTranspose_configurationSystem_matterEmb (v : V) {K K' : Module.End 𝕜 (XM v →₀ 𝕜)}
    (h : ∀ o o', K' (Finsupp.single o' 1) o = star (K (Finsupp.single o 1) o')) :
    ((configurationSystem Λ link matter).matterEmb v K)ᴴ =
      (configurationSystem Λ link matter).matterEmb v K' := by
  ext q q'
  rw [Matrix.conjTranspose_apply, configurationSystem_matterEmb_apply,
    configurationSystem_matterEmb_apply]
  by_cases hq : q.1 = q'.1 ∧ ∀ w, w ≠ v → q.2 w = q'.2 w
  · rw [ite_eq_left ⟨hq.1.symm, fun w hw ↦ (hq.2 w hw).symm⟩, ite_eq_left hq, h]
  · rw [ite_eq_right fun h' ↦ hq ⟨h'.1.symm, fun w hw ↦ (h'.2 w hw).symm⟩, ite_eq_right hq,
      star_zero]

/-- **The operators of a link commute with the adjoint**: if `⟨x|K'|y⟩ = ⟨y|K|x⟩*`, then on
the configuration matrices the operator `K'` at `e` is the conjugate transpose of `K` at `e`. -/
theorem conjTranspose_configurationSystem_linkEmb (e : E) {K K' : Module.End 𝕜 (XL e →₀ 𝕜)}
    (h : ∀ x y : XL e, K' (Finsupp.single y 1) x = star (K (Finsupp.single x 1) y)) :
    ((configurationSystem Λ link matter).linkEmb e K)ᴴ =
      (configurationSystem Λ link matter).linkEmb e K' := by
  ext q q'
  rw [Matrix.conjTranspose_apply, configurationSystem_linkEmb_apply,
    configurationSystem_linkEmb_apply]
  by_cases hq : q.2 = q'.2 ∧ ∀ f, f ≠ e → q.1 f = q'.1 f
  · rw [ite_eq_left ⟨hq.1.symm, fun f hf ↦ (hq.2 f hf).symm⟩, ite_eq_left hq, h]
  · rw [ite_eq_right fun h' ↦ hq ⟨h'.1.symm, fun f hf ↦ (h'.2 f hf).symm⟩, ite_eq_right hq,
      star_zero]

end LGT
