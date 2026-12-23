/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BasisInner
import LGTLean.Realization.GroupElementGauge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.DirectSum.Finsupp

/-!
# States of matter and gauge field over configurations of group elements

A state of a gauge theory with matter is `Ψ = Σ_G |G⟩ ⊗ ψ(G)`: to every configuration `G` of group
elements on the links belongs a state `ψ(G)` of the matter. This file states when `Ψ` is gauge
invariant and how expectation values are averages over the configurations.

**Gauge invariance.** `Ψ` is invariant under a gauge transformation `k` exactly when
`ψ(k · G) = θ_k ψ(G)` for every `G`, where `θ_k` is the action of `k` on the matter. The source
proves that the condition suffices; it is also necessary, for each `k` separately and for every
group.

**Expectation values.** For an operator `T` on the matter, `⟨Ψ, (1 ⊗ T) Ψ⟩ = Σ_G ⟨ψ(G), T ψ(G)⟩`, so
`⟨T⟩_Ψ = Σ_G p(G) ⟨T⟩_{ψ(G)}` with the weight `p(G) = ‖ψ(G)‖² / Σ_{G'} ‖ψ(G')‖²`, the same weight as
for the functions of the gauge field. The operator `T` does not involve the gauge field, but `ψ(G)`
does.

Source: Zohar and Cirac, arXiv:1710.11013 (`MC.tex`), the state `psibig` (lines 65–69), the weight
`p(G)` (lines 194–205), and the gauge invariance in Appendix C (lines 387–418). The gauge
transformation of the source by `h` is the one here by `h⁻¹`.

## Main definitions

* `LGT.Configuration.gauge` — the transformation `|x⟩ ⊗ m ↦ |σ x⟩ ⊗ θ m` of a state over
  configurations.
* `LGT.Configuration.onMatter` — the operator `1 ⊗ T`.
* `LGT.GroupElement.matterComponent` — the matter state `ψ(G)` of a state of the gauge system.

## Main results

* `LGT.Configuration.gauge_eq_self_iff` — `Ψ` is invariant exactly when `ψ(σ x) = θ ψ(x)`.
* `LGT.GroupElement.gauge_eq_self_iff_matterComponent` — **the criterion for the gauge system with
  any matter**, for every group and every lattice.
* `LGT.Configuration.inner_onMatter`, `LGT.Configuration.expectation_onMatter` — expectation values
  of matter operators as averages with the weight `p(G)`.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace Configuration

section Gauge

variable {𝕜 X M : Type*} [CommRing 𝕜] [AddCommGroup M] [Module 𝕜 M]

/-- The transformation `|x⟩ ⊗ m ↦ |σ x⟩ ⊗ θ m` of the states `Ψ = Σ_x |x⟩ ⊗ ψ(x)`, written as
finitely supported functions `x ↦ ψ(x)`. -/
def gauge (σ : Equiv.Perm X) (θ : Module.End 𝕜 M) : Module.End 𝕜 (X →₀ M) :=
  Finsupp.lmapDomain M 𝕜 σ ∘ₗ Finsupp.mapRange.linearMap θ

@[simp]
theorem gauge_single (σ : Equiv.Perm X) (θ : Module.End 𝕜 M) (x : X) (m : M) :
    gauge σ θ (Finsupp.single x m) = Finsupp.single (σ x) (θ m) := by
  simp [gauge]

theorem gauge_apply (σ : Equiv.Perm X) (θ : Module.End 𝕜 M) (Ψ : X →₀ M) (x : X) :
    gauge σ θ Ψ (σ x) = θ (Ψ x) := by
  change Finsupp.mapDomain σ _ (σ x) = _
  rw [Finsupp.mapDomain_apply_of_injective σ.injective,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]

/-- **`Σ_x |x⟩ ⊗ ψ(x)` is invariant exactly when `ψ(σ x) = θ ψ(x)` for every `x`.** Source:
arXiv:1710.11013, lines 390–418, where the condition is shown to suffice. -/
theorem gauge_eq_self_iff (σ : Equiv.Perm X) (θ : Module.End 𝕜 M) (Ψ : X →₀ M) :
    gauge σ θ Ψ = Ψ ↔ ∀ x, Ψ (σ x) = θ (Ψ x) := by
  constructor
  · intro h x
    rw [← gauge_apply σ θ Ψ x, h]
  · intro h
    ext y
    obtain ⟨x, rfl⟩ := σ.surjective y
    rw [gauge_apply, h]

/-- The operator `1 ⊗ T` of an operator `T` on the matter. -/
def onMatter (X : Type*) (T : Module.End 𝕜 M) : Module.End 𝕜 (X →₀ M) :=
  Finsupp.mapRange.linearMap T

@[simp]
theorem onMatter_apply (T : Module.End 𝕜 M) (Ψ : X →₀ M) (x : X) :
    onMatter X T Ψ x = T (Ψ x) :=
  rfl

end Gauge

section Expectation

variable {X κ M : Type*} [Fintype X] [AddCommGroup M] [Module ℂ M]

/-- **The inner product of `Σ_x |x⟩ ⊗ ψ(x)` and `Σ_x |x⟩ ⊗ φ(x)` is `Σ_x ⟨ψ(x), φ(x)⟩`**: the states
`|x⟩` are orthonormal. Source: arXiv:1710.11013, lines 194–203. -/
theorem inner_eq_sum (b : Module.Basis κ ℂ M) (Ψ Φ : X →₀ M) :
    basisInner (Finsupp.basis fun _ : X ↦ b) Ψ Φ = ∑ x, basisInner b (Ψ x) (Φ x) := by
  classical
  rw [basisInner_eq_sum _ (s := Finset.univ.sigma fun x ↦ (b.repr (Ψ x)).support),
    Finset.sum_sigma]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [basisInner_eq_sum _ subset_rfl]
    simp only [Finsupp.basis_repr]
  · intro k hk
    rw [Finsupp.mem_support_iff, Finsupp.basis_repr] at hk
    simpa using hk

/-- `⟨Ψ, (1 ⊗ T) Ψ⟩ = Σ_x ⟨ψ(x), T ψ(x)⟩`. -/
theorem inner_onMatter (b : Module.Basis κ ℂ M) (T : Module.End ℂ M) (Ψ : X →₀ M) :
    basisInner (Finsupp.basis fun _ : X ↦ b) Ψ (onMatter X T Ψ) =
      ∑ x, basisInner b (Ψ x) (T (Ψ x)) :=
  inner_eq_sum b Ψ _

/-- The expectation value `⟨m, T m⟩ / ⟨m, m⟩` of an operator in a state that need not be
normalized. It is `0` for `m = 0`. -/
def expectation (b : Module.Basis κ ℂ M) (T : Module.End ℂ M) (m : M) : ℂ :=
  basisInner b m (T m) / basisInner b m m

/-- **The expectation value of a matter operator is the average over the configurations** of its
expectation value in `ψ(x)`, with the weight `p(x) = ‖ψ(x)‖² / Σ_y ‖ψ(y)‖²`. Source: the weight of
arXiv:1710.11013, lines 194–205; the source states the average for functions of the gauge field and
for mesons. -/
theorem expectation_onMatter (b : Module.Basis κ ℂ M) (T : Module.End ℂ M) (Ψ : X →₀ M) :
    expectation (Finsupp.basis fun _ : X ↦ b) (onMatter X T) Ψ =
      ∑ x, basisInner b (Ψ x) (Ψ x) / (∑ y, basisInner b (Ψ y) (Ψ y)) *
        expectation b T (Ψ x) := by
  rw [expectation, inner_onMatter, inner_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : Ψ x = 0
  · simp [hx]
  · have h : basisInner b (Ψ x) (Ψ x) ≠ 0 := fun h ↦ hx ((basisInner_self_eq_zero_iff b).mp h)
    rw [expectation]
    field_simp

end Expectation

end Configuration

namespace GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} [DecidableEq V] [DecidableEq E] {D : G →* Matrix n n 𝕜} {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)] [Fintype E]

open scoped Classical in
variable (𝕜 G E MM) in
/-- The state space of matter and links in the group-element basis as the space of functions
`G ↦ ψ(G)` from configurations of group elements to states of the matter. -/
def configurationEquiv :
    (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜)) ≃ₗ[𝕜] ((E → G) →₀ ⨂[𝕜] v, MM v) :=
  (TensorProduct.congr (LinearEquiv.refl 𝕜 _) (basisVecBasis 𝕜 fun _ : E ↦ G).repr).trans
    (TensorProduct.finsuppScalarRight 𝕜 𝕜 _ _)

/-- **The matter state `ψ(G)`** in `Ψ = Σ_G ψ(G) ⊗ |G⟩`. Source: arXiv:1710.11013, `psibig`. -/
def matterComponent (Ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜))) (g : E → G) :
    ⨂[𝕜] v, MM v :=
  configurationEquiv 𝕜 G E MM Ψ g

omit [DecidableEq V] [DecidableEq E] [Group G] in
theorem configurationEquiv_tmul (m : ⨂[𝕜] v, MM v) (g : E → G) :
    configurationEquiv 𝕜 G E MM (m ⊗ₜ[𝕜] basisVec 𝕜 g) = Finsupp.single g m := by
  classical
  have h : (basisVecBasis 𝕜 fun _ : E ↦ G).repr (basisVec 𝕜 g) = Finsupp.single g 1 := by
    rw [← basisVecBasis_apply, Module.Basis.repr_self]
  rw [configurationEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul, h,
    TensorProduct.finsuppScalarRight_apply_tmul]
  simp

variable (Λ : Lattice V E)

/-- The action of a gauge transformation on the configurations, as a permutation. -/
def configurationPerm (k : V → G) : Equiv.Perm (E → G) where
  toFun := gaugeAct (Λ := Λ) k
  invFun := gaugeAct (Λ := Λ) k⁻¹
  left_inv g := by simp [gaugeAct_gaugeAct, gaugeAct_one]
  right_inv g := by simp [gaugeAct_gaugeAct, gaugeAct_one]

variable (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))

/-- The action `θ_k = ⊗_v θ_{k(v)}` of a gauge transformation on the matter. -/
def matterGauge (k : V → G) : Module.End 𝕜 (⨂[𝕜] v, MM v) :=
  PiTensorProduct.map fun v ↦ ((matter v).charge (k v) : Module.End 𝕜 (MM v))

omit [Group G] [DecidableEq V] [DecidableEq E] in
/-- An operator that acts on product states by a permutation of the configurations and an operator
of the matter acts so on every state. -/
theorem configurationEquiv_apply_of_tprod (σ : Equiv.Perm (E → G))
    (θ : Module.End 𝕜 (⨂[𝕜] v, MM v))
    (U : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜))))
    (hU : ∀ (m : ∀ v, MM v) (g : E → G), U (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] basisVec 𝕜 g) =
      θ (PiTensorProduct.tprod 𝕜 m) ⊗ₜ[𝕜] basisVec 𝕜 (σ g))
    (Ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜))) :
    configurationEquiv 𝕜 G E MM (U Ψ) =
      Configuration.gauge σ θ (configurationEquiv 𝕜 G E MM Ψ) := by
  have h : (configurationEquiv 𝕜 G E MM).toLinearMap ∘ₗ U =
      Configuration.gauge σ θ ∘ₗ (configurationEquiv 𝕜 G E MM).toLinearMap := by
    refine TensorProduct.ext ?_
    refine PiTensorProduct.ext (MultilinearMap.ext fun m ↦ ?_)
    refine (basisVecBasis 𝕜 fun _ : E ↦ G).ext fun g ↦ ?_
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.compr₂ₛₗ_apply, TensorProduct.mk_apply,
      LinearMap.comp_apply, LinearEquiv.coe_coe, basisVecBasis_apply, hU, configurationEquiv_tmul,
      Configuration.gauge_single]
  exact LinearMap.congr_fun h Ψ

variable [Fintype V]

/-- A gauge transformation sends `ψ ⊗ |G⟩` to `θ_k ψ ⊗ |k · G⟩`, for a product state `ψ`. -/
theorem gauge_tprod_basisVec (k : V → G) (m : ∀ v, MM v) (g : E → G) :
    ((GaugeSystem.tensor (ML := fun _ ↦ G →₀ 𝕜) Λ (fun _ ↦ gaugeLink D) matter).gauge k :
        Module.End 𝕜 _) (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] basisVec 𝕜 g) =
      matterGauge matter k (PiTensorProduct.tprod 𝕜 m) ⊗ₜ[𝕜]
        basisVec 𝕜 (configurationPerm Λ k g) := by
  rw [basisVec, basisVec, GaugeSystem.tensor_gauge_tprod, matterGauge, PiTensorProduct.map_tprod]
  congr 2
  funext e
  rw [GaugeLink.leftRight_apply, Units.val_mul, Module.End.mul_apply]
  change leftHom 𝕜 G _ (rightHom 𝕜 G _ _) = _
  simp [configurationPerm, gaugeAct, mul_assoc]

/-- **A state `Σ_G ψ(G) ⊗ |G⟩` of gauge field and matter is gauge invariant exactly when
`ψ(k · G) = θ_k ψ(G)`**, for one gauge transformation `k`, every group, every lattice and every
matter. Source: arXiv:1710.11013, lines 387–418, where the condition is shown to suffice; without
matter this is `LGT.GroupElement.gauge_invariant_iff`. -/
theorem gauge_eq_self_iff_matterComponent (k : V → G)
    (Ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜))) :
    ((GaugeSystem.tensor (ML := fun _ ↦ G →₀ 𝕜) Λ (fun _ ↦ gaugeLink D) matter).gauge k :
        Module.End 𝕜 _) Ψ = Ψ ↔
      ∀ g : E → G, matterComponent Ψ (gaugeAct (Λ := Λ) k g) =
        matterGauge matter k (matterComponent Ψ g) := by
  rw [← (configurationEquiv 𝕜 G E MM).injective.eq_iff,
    configurationEquiv_apply_of_tprod (configurationPerm Λ k) (matterGauge matter k) _
      (gauge_tprod_basisVec Λ matter k)]
  exact Configuration.gauge_eq_self_iff _ _ _

end GroupElement

end LGT

end
