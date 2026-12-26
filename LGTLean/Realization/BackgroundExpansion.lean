/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.MatterFactor
import LGTLean.Net.BasisInner
import LGTLean.Realization.GroupElementGauge
import LGTLean.Rep.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# States expanded in background gauge-field configurations

For a finite gauge group with links in the group-element basis, every state of the matter space
`M` and the links is `|Ψ⟩ = Σ_𝒢 |ψ(𝒢)⟩ ⊗ |𝒢⟩`, a sum over the configurations `𝒢 : E → G` of
group elements on the links, with matter states `|ψ(𝒢)⟩` in the background field `𝒢`. This file
proves, for an arbitrary family `ψ(𝒢)` and an arbitrary matter space (in the source the Fock space
of the fermions):

* `|Ψ⟩` is gauge invariant exactly when the matter part of every gauge transformation `k` maps
  `|ψ(𝒢)⟩` to `|ψ(k·𝒢)⟩`, with `(k·𝒢)(e) = k(src e) 𝒢(e) k(dst e)⁻¹`;
* the expectation value of a Wilson loop, and of every observable diagonal in the group-element
  basis, is its average over the probability distribution
  `p(𝒢) = ⟨ψ(𝒢)|ψ(𝒢)⟩ / Σ_𝒢' ⟨ψ(𝒢')|ψ(𝒢')⟩`;
* the same holds for a meson operator `Σ_{ab} K_{ab} W_{ab}(p)` (matter operators `K_{ab}`
  contracted with a Wilson line), averaging
  `Σ_{ab} D_{ab}(hol_p 𝒢) ⟨ψ(𝒢)|K_{ab}|ψ(𝒢)⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩`;
* and for an operator `O` of the gauge field alone, averaging
  `F_O(𝒢) = Σ_𝒢' ⟨𝒢'|O|𝒢⟩ ⟨ψ(𝒢')|ψ(𝒢)⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩`, which for an operator of one link is a
  sum over one group element.

The inner product of `M` is the one in which a given basis `b` is orthonormal
(`ManyBody.basisInner`), and `b` is arbitrary. The expectation values are quotients
`⟨Ψ|X|Ψ⟩ / ⟨Ψ|Ψ⟩`; they hold for every family `ψ`, and `p` is a probability distribution when
`|Ψ⟩ ≠ 0`. A configuration with `|ψ(𝒢)⟩ = 0` has probability zero, so the division by
`⟨ψ(𝒢)|ψ(𝒢)⟩` is harmless.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`: `psibig` (lines 63–70), `eigst` and the
Wilson loops (lines 184–205), appendix `appc` (lines 407–416, the invariance of `|Ψ⟩` from the
covariance of `|ψ(𝒢)⟩`), appendix `appe` (lines 525–587, mesons and electric observables).

**Compact groups.** The group is finite here, and the integral over the group is the sum over its
elements (the source's own reading, footnote of line 68). For a compact group with its Haar measure
the state is the function `𝒢 ↦ ψ(𝒢)` in `L²(G^E; M)` and the averages are integrals:
`LGTLean/Realization/CompactBackground.lean`, where
`LGT.CompactGroup.densityMeasure_real_singleton_eq_configProb` identifies the two distributions for
a finite group. The lattice is an arbitrary finite one.

## Main definitions

* `LGT.GroupElement.configState` — `|Ψ⟩ = Σ_𝒢 |ψ(𝒢)⟩ ⊗ |𝒢⟩`.
* `LGT.GroupElement.configProb` — the distribution `p(𝒢)`.
* `LGT.GroupElement.stateExpect` — the expectation value `⟨Ψ|X|Ψ⟩ / ⟨Ψ|Ψ⟩`.

## Main results

* `LGT.GroupElement.existsUnique_configState` — every state has a unique expansion.
* `LGT.GroupElement.configState_mem_physical_iff` — gauge invariance of `|Ψ⟩`.
* `LGT.GroupElement.configProb_nonneg`, `LGT.GroupElement.sum_configProb`,
  `LGT.GroupElement.configProb_gaugeAct`.
* `LGT.GroupElement.stateExpect_of_diagonal`, `LGT.GroupElement.stateExpect_wilsonLoop`,
  `LGT.GroupElement.stateExpect_meson`, `LGT.GroupElement.stateExpect_lTensor`,
  `LGT.GroupElement.stateExpect_linkEmb`, `LGT.GroupElement.stateExpect_electric`.
-/

open scoped TensorProduct
open ManyBody

noncomputable section

namespace LGT

namespace GroupElement

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {M : Type*} [AddCommGroup M] [Module 𝕜 M]

/-! ### The expansion in configurations -/

section ConfigState

variable [Fintype G] [Fintype E] [DecidableEq E]

variable (𝕜) in
/-- **The state of a family of matter states in background fields**,
`|Ψ⟩ = Σ_𝒢 |ψ(𝒢)⟩ ⊗ |𝒢⟩`. Source: arXiv:1710.11013, `psibig`, lines 63–68. -/
def configState (ψ : (E → G) → M) : M ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜)) :=
  ∑ g, ψ g ⊗ₜ basisVec 𝕜 g

theorem configState_def (ψ : (E → G) → M) :
    configState 𝕜 ψ = ∑ g, ψ g ⊗ₜ basisVec 𝕜 g :=
  rfl

/-- **Every state of the matter and the links is `Σ_𝒢 |ψ(𝒢)⟩ ⊗ |𝒢⟩` for a unique family
`ψ`.** Source: arXiv:1710.11013, lines 63–68. -/
theorem existsUnique_configState (Ψ : M ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜))) :
    ∃! ψ : (E → G) → M, configState 𝕜 ψ = Ψ := by
  classical
  have key : ∀ ψ : (E → G) → M, configState 𝕜 ψ =
      (TensorProduct.equivFinsuppOfBasisRight (M := M) (basisVecBasis 𝕜 fun _ : E ↦ G)).symm
        (Finsupp.equivFunOnFinite.symm ψ) := fun ψ ↦ by
    rw [TensorProduct.equivFinsuppOfBasisRight_symm_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp only [basisVecBasis_apply]
    rfl
  refine ⟨Finsupp.equivFunOnFinite
    (TensorProduct.equivFinsuppOfBasisRight (M := M) (basisVecBasis 𝕜 fun _ : E ↦ G) Ψ), ?_, ?_⟩
  · simp only [key, Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  · rintro ψ rfl
    rw [key, LinearEquiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The family of a state is determined by the state. -/
theorem configState_injective :
    Function.Injective (configState 𝕜 : ((E → G) → M) → M ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜))) :=
  fun ψ _ h ↦ (existsUnique_configState (configState 𝕜 ψ)).unique rfl h.symm

/-- An operator with `X (φ ⊗ |𝒢⟩) = (K(𝒢) φ) ⊗ |𝒢⟩` acts on the family. -/
theorem apply_configState_of_block {X : Module.End 𝕜 (M ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜)))}
    {K : (E → G) → Module.End 𝕜 M}
    (hX : ∀ φ g, X (φ ⊗ₜ basisVec 𝕜 g) = K g φ ⊗ₜ basisVec 𝕜 g) (ψ : (E → G) → M) :
    X (configState 𝕜 ψ) = configState 𝕜 fun g ↦ K g (ψ g) := by
  simp only [configState_def, map_sum, hX]

end ConfigState

/-! ### Gauge invariance -/

section Gauge

variable [Group G] [DecidableEq E] {D : G →* Matrix n n 𝕜} {AM : V → Type*}
  [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)]
  (Λ : Lattice V E) (emb : ∀ v, AM v →ₐ[𝕜] Module.End 𝕜 M)
  (hemb : ∀ ⦃v v' : V⦄, v ≠ v' → ∀ a b, Commute (emb v a) (emb v' b))
  (matter : ∀ v, Matter D (AM v))

/-- The gauge system with matter space `M` and links in the group-element basis. -/
abbrev backgroundSystem :
    GaugeSystem Λ D (fun _ : E ↦ Module.End 𝕜 (G →₀ 𝕜)) AM
      (Module.End 𝕜 (M ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜)))) :=
  GaugeSystem.withMatter (ML := fun _ : E ↦ G →₀ 𝕜) Λ (fun _ ↦ gaugeLink D) emb hemb matter

/-- **A gauge transformation `k` maps `φ ⊗ |𝒢⟩` to `(k φ) ⊗ |k·𝒢⟩`.** Source: arXiv:1710.11013,
`gaugetrans`, lines 75–94. -/
theorem backgroundSystem_gauge_tmul_basisVec [Fintype V] [Fintype E] (k : V → G) (φ : M)
    (g : E → G) :
    ((backgroundSystem Λ emb hemb matter).gauge k).val (φ ⊗ₜ basisVec 𝕜 g) =
      GaugeSystem.matterPart emb hemb matter k φ ⊗ₜ basisVec 𝕜 (gaugeAct (Λ := Λ) k g) := by
  rw [basisVec, GaugeSystem.withMatter_gauge_tmul_tprod, basisVec]
  congr 2
  funext e
  have hl : ((gaugeLink D).left (k (Λ.src e)) : Module.End 𝕜 (G →₀ 𝕜)) =
    leftHom 𝕜 G (k (Λ.src e)) := rfl
  have hr : ((gaugeLink D).right (k (Λ.dst e)) : Module.End 𝕜 (G →₀ 𝕜)) =
    rightHom 𝕜 G (k (Λ.dst e)) := rfl
  rw [GaugeLink.leftRight_apply, Units.val_mul, mul_apply_eq_comp, hl, hr, rightHom_single,
    leftHom_single, ← mul_assoc]
  rfl

omit [DecidableEq E] in
/-- A gauge transformation permutes the configurations. -/
theorem gaugeAct_bijective (k : V → G) :
    Function.Bijective (gaugeAct (Λ := Λ) k : (E → G) → E → G) :=
  Function.bijective_iff_has_inverse.mpr ⟨gaugeAct (Λ := Λ) k⁻¹,
    fun g ↦ by rw [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one],
    fun g ↦ by rw [gaugeAct_gaugeAct, mul_inv_cancel, gaugeAct_one]⟩

variable [Fintype V] [Fintype E] [Fintype G]

/-- A gauge transformation acts on the family by `ψ(𝒢) ↦ k ψ(k⁻¹·𝒢)`; read at the configuration
`k·𝒢`. -/
theorem gauge_configState (k : V → G) (ψ : (E → G) → M) :
    ((backgroundSystem Λ emb hemb matter).gauge k).val (configState 𝕜 ψ) =
      ∑ g, GaugeSystem.matterPart emb hemb matter k (ψ g) ⊗ₜ
        basisVec 𝕜 (gaugeAct (Λ := Λ) k g) := by
  simp only [configState_def, map_sum, backgroundSystem_gauge_tmul_basisVec]

/-- **Gauge invariance of `Σ_𝒢 |ψ(𝒢)⟩ ⊗ |𝒢⟩`**: the state is in the gauge-invariant subspace
exactly when every gauge transformation maps `|ψ(𝒢)⟩` to `|ψ(k·𝒢)⟩`. The source proves the
sufficiency. Source: arXiv:1710.11013, line 70 (the condition is to be imposed on `ψ(𝒢)`) and
appendix `appc`, lines 407–416. -/
theorem configState_mem_physical_iff (ψ : (E → G) → M) :
    configState 𝕜 ψ ∈ (backgroundSystem Λ emb hemb matter).physical ↔
      ∀ k g, GaugeSystem.matterPart emb hemb matter k (ψ g) = ψ (gaugeAct (Λ := Λ) k g) := by
  rw [GaugeSystem.mem_physical_iff]
  refine forall_congr' fun k ↦ ?_
  have hs : ∀ φ : (E → G) → M, ∑ g, φ g ⊗ₜ[𝕜] basisVec 𝕜 (gaugeAct (Λ := Λ) k g) =
      configState 𝕜 fun g ↦ φ (gaugeAct (Λ := Λ) k⁻¹ g) := fun φ ↦ by
    rw [configState_def, ← (gaugeAct_bijective Λ k).sum_comp
      fun g ↦ φ (gaugeAct (Λ := Λ) k⁻¹ g) ⊗ₜ[𝕜] basisVec 𝕜 g]
    simp only [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]
  rw [gauge_configState, hs, configState_injective.eq_iff, funext_iff,
    (gaugeAct_bijective Λ k).surjective.forall]
  simp only [gaugeAct_gaugeAct, inv_mul_cancel, gaugeAct_one]

end Gauge

/-! ### Wilson lines -/

section Wilson

variable [Group G] [DecidableEq E] {D : G →* Matrix n n 𝕜} {AM : V → Type*}
  [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)]
  (Λ : Lattice V E) (emb : ∀ v, AM v →ₐ[𝕜] Module.End 𝕜 M)
  (hemb : ∀ ⦃v v' : V⦄, v ≠ v' → ∀ a b, Commute (emb v a) (emb v' b))
  (matter : ∀ v, Matter D (AM v))

/-- A diagonal link operator multiplies `φ ⊗ |𝒢⟩` by its value at `𝒢(e)`. -/
theorem linkEmb_diagEnd_tmul_basisVec (e : E) (f : G → 𝕜) (φ : M) (g : E → G) :
    (backgroundSystem Λ emb hemb matter).linkEmb e (diagEnd f) (φ ⊗ₜ basisVec 𝕜 g) =
      f (g e) • (φ ⊗ₜ basisVec 𝕜 g) := by
  rw [GaugeSystem.withMatter_linkEmb_tmul, siteEnd_basisVec e (diagEnd f) g (g e) (f (g e))
    (by rw [diagEnd_single, mul_one]), Function.update_eq_self, TensorProduct.tmul_smul]

/-- **`|𝒢⟩` is an eigenvector of every Wilson line**: the matrix of the Wilson line of `p` acts on
`φ ⊗ |𝒢⟩` as `D` of the holonomy of `p`. Source: arXiv:1710.11013, `eigst`, lines 184–189. -/
theorem wilsonLine_tmul_basisVec (φ : M) (g : E → G) : ∀ {x y : V} (p : Λ.Path x y) (a b : n),
    (backgroundSystem Λ emb hemb matter).wilsonLine p a b (φ ⊗ₜ basisVec 𝕜 g) =
      D (p.holonomy g) a b • (φ ⊗ₜ basisVec 𝕜 g)
  | _, _, .nil _, a, b => by
    by_cases h : a = b
    · subst h
      simp [Lattice.Path.holonomy]
    · simp [Lattice.Path.holonomy, Matrix.one_apply_ne h]
  | _, _, .forward e p, a, b => by
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply, LinearMap.sum_apply,
      Lattice.Path.holonomy, map_mul, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_apply_eq_comp, wilsonLine_tmul_basisVec φ g p, map_smul]
    change D (p.holonomy g) c b • (backgroundSystem Λ emb hemb matter).linkEmb e
      (diagEnd fun h ↦ D h a c) (φ ⊗ₜ basisVec 𝕜 g) = _
    rw [linkEmb_diagEnd_tmul_basisVec, smul_smul, mul_comm]
  | _, _, .backward e p, a, b => by
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply, LinearMap.sum_apply,
      Lattice.Path.holonomy, map_mul, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [mul_apply_eq_comp, wilsonLine_tmul_basisVec φ g p, map_smul]
    change D (p.holonomy g) c b • (backgroundSystem Λ emb hemb matter).linkEmb e
      (diagEnd fun h ↦ D h⁻¹ a c) (φ ⊗ₜ basisVec 𝕜 g) = _
    rw [linkEmb_diagEnd_tmul_basisVec, smul_smul, mul_comm]

/-- **A Wilson loop multiplies `φ ⊗ |𝒢⟩` by the character of the holonomy.** Source:
arXiv:1710.11013, lines 191–200. -/
theorem wilsonLoop_tmul_basisVec {x : V} (p : Λ.Path x x) (φ : M) (g : E → G) :
    (backgroundSystem Λ emb hemb matter).wilsonLoop p (φ ⊗ₜ basisVec 𝕜 g) =
      (D (p.holonomy g)).trace • (φ ⊗ₜ basisVec 𝕜 g) := by
  rw [GaugeSystem.wilsonLoop, Matrix.trace, LinearMap.sum_apply, Matrix.trace, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a _ ↦ wilsonLine_tmul_basisVec Λ emb hemb matter φ g p a a

/-- **The meson operator** `Σ_{ab} K_{ab} W_{ab}(p)` of matter operators `K_{ab}` contracted with
the Wilson line of a path. With `K_{ab} = ψ†_a(x) ψ_b(y)` this is
`ψ†_a(x) (∏_{p} U)_{ab} ψ_b(y)`. Source: arXiv:1710.11013, appendix `appe`, lines 531–536. -/
def mesonOp {x y : V} (p : Λ.Path x y) (K : n → n → Module.End 𝕜 M) :
    Module.End 𝕜 (M ⊗[𝕜] (⨂[𝕜] _ : E, (G →₀ 𝕜))) :=
  ∑ a, ∑ b, (K a b).rTensor _ * (backgroundSystem Λ emb hemb matter).wilsonLine p a b

theorem mesonOp_tmul_basisVec {x y : V} (p : Λ.Path x y) (K : n → n → Module.End 𝕜 M) (φ : M)
    (g : E → G) :
    mesonOp Λ emb hemb matter p K (φ ⊗ₜ basisVec 𝕜 g) =
      (∑ a, ∑ b, D (p.holonomy g) a b • K a b) φ ⊗ₜ basisVec 𝕜 g := by
  simp only [mesonOp, LinearMap.sum_apply, mul_apply_eq_comp, wilsonLine_tmul_basisVec,
    map_smul, LinearMap.rTensor_tmul, LinearMap.smul_apply, TensorProduct.sum_tmul,
    TensorProduct.smul_tmul']

end Wilson

end GroupElement

/-! ### The inner product of a tensor product -/

/-- The inner product of the tensor product of two bases is the product of the inner products. -/
theorem _root_.ManyBody.basisInner_tensorProduct_tmul {κ κ' N N' : Type*} [AddCommGroup N]
    [Module ℂ N] [AddCommGroup N'] [Module ℂ N'] (b : Module.Basis κ ℂ N)
    (b' : Module.Basis κ' ℂ N') (u v : N) (u' v' : N') :
    basisInner (b.tensorProduct b') (u ⊗ₜ u') (v ⊗ₜ v') =
      basisInner b u v * basisInner b' u' v' := by
  classical
  rw [basisInner_eq_sum _ (s := (b.repr u).support ×ˢ (b'.repr u').support),
    basisInner_eq_sum b subset_rfl, basisInner_eq_sum b' subset_rfl, Finset.sum_mul_sum,
    Finset.sum_product]
  · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, star_mul']
    ring
  · rintro ⟨i, j⟩ h
    rw [Finsupp.mem_support_iff, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul] at h
    rw [Finset.mem_product, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
    exact ⟨right_ne_zero_of_mul h, left_ne_zero_of_mul h⟩

namespace GroupElement

/-! ### Expectation values -/

section Expectation

open scoped ComplexOrder

variable {G : Type*} {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {M : Type*} [AddCommGroup M] [Module ℂ M]
  [Fintype E] [DecidableEq E] {κ : Type*} (b : Module.Basis κ ℂ M)

variable (G E) in
/-- The basis `b_i ⊗ |𝒢⟩` of the matter and the links, orthonormal for the inner product of the
states. -/
def stateBasis : Module.Basis (κ × (E → G)) ℂ (M ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) :=
  b.tensorProduct (basisVecBasis ℂ fun _ : E ↦ G)

/-- **The expectation value** `⟨Ψ|X|Ψ⟩ / ⟨Ψ|Ψ⟩` of an observable. -/
def stateExpect (X : Module.End ℂ (M ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))))
    (Ψ : M ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ))) : ℂ :=
  basisInner (stateBasis G E b) Ψ (X Ψ) / basisInner (stateBasis G E b) Ψ Ψ

variable [Fintype G]

/-- **The inner product of two states is the sum over the configurations of the inner products of
the matter states.** Source: arXiv:1710.11013, lines 197–204. -/
theorem basisInner_configState (ψ ψ' : (E → G) → M) :
    basisInner (stateBasis G E b) (configState ℂ ψ) (configState ℂ ψ') =
      ∑ g, basisInner b (ψ g) (ψ' g) := by
  classical
  simp only [configState_def, map_sum, LinearMap.sum_apply, stateBasis,
    basisInner_tensorProduct_tmul, ← basisVecBasis_apply, basisInner_basis, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The probability of the configuration `𝒢`**,
`p(𝒢) = ⟨ψ(𝒢)|ψ(𝒢)⟩ / Σ_𝒢' ⟨ψ(𝒢')|ψ(𝒢')⟩`. Source: arXiv:1710.11013, lines 201–204. -/
def configProb (ψ : (E → G) → M) (g : E → G) : ℝ :=
  (basisInner b (ψ g) (ψ g)).re / ∑ g', (basisInner b (ψ g') (ψ g')).re

omit [Fintype E] [DecidableEq E] in
private theorem coe_re_basisInner_self (u : M) :
    ((basisInner b u u).re : ℂ) = basisInner b u u :=
  (Complex.eq_re_of_ofReal_le (r := 0) (by simpa using basisInner_self_nonneg b u)).symm

theorem coe_configProb (ψ : (E → G) → M) (g : E → G) :
    (configProb b ψ g : ℂ) =
      basisInner b (ψ g) (ψ g) / ∑ g', basisInner b (ψ g') (ψ g') := by
  simp only [configProb, Complex.ofReal_div, Complex.ofReal_sum, coe_re_basisInner_self]

/-- **The probabilities are nonnegative.** Source: arXiv:1710.11013, lines 205–206. -/
theorem configProb_nonneg (ψ : (E → G) → M) (g : E → G) : 0 ≤ configProb b ψ g :=
  div_nonneg (Complex.nonneg_iff.mp (basisInner_self_nonneg b _)).1
    (Finset.sum_nonneg fun _ _ ↦ (Complex.nonneg_iff.mp (basisInner_self_nonneg b _)).1)

/-- **The probabilities sum to one** for a nonzero state. Source: arXiv:1710.11013,
lines 205–206. -/
theorem sum_configProb {ψ : (E → G) → M} (hψ : configState ℂ ψ ≠ 0) :
    ∑ g, configProb b ψ g = 1 := by
  have h : (∑ g, basisInner b (ψ g) (ψ g)) ≠ 0 := by
    rw [← basisInner_configState, Ne, basisInner_self_eq_zero_iff]
    exact hψ
  have h' : ((∑ g, configProb b ψ g : ℝ) : ℂ) = 1 := by
    simp only [Complex.ofReal_sum, coe_configProb, ← Finset.sum_div]
    exact div_self h
  exact_mod_cast h'

/-- The unnormalized form of an average over `p`. -/
theorem sum_configProb_mul (ψ : (E → G) → M) (F : (E → G) → ℂ) :
    ∑ g, F g * (configProb b ψ g : ℂ) =
      (∑ g, F g * basisInner b (ψ g) (ψ g)) / ∑ g, basisInner b (ψ g) (ψ g) := by
  simp only [coe_configProb, Finset.sum_div, mul_div_assoc]

/-- An average over `p` of a quotient by `⟨ψ(𝒢)|ψ(𝒢)⟩`, when the numerator vanishes together with
`ψ(𝒢)`. -/
theorem sum_div_mul_configProb (ψ : (E → G) → M) (A : (E → G) → ℂ)
    (hA : ∀ g, ψ g = 0 → A g = 0) :
    ∑ g, A g / basisInner b (ψ g) (ψ g) * (configProb b ψ g : ℂ) =
      (∑ g, A g) / ∑ g, basisInner b (ψ g) (ψ g) := by
  rw [sum_configProb_mul]
  congr 1
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  by_cases h : ψ g = 0
  · rw [hA g h, zero_div, zero_mul]
  · exact div_mul_cancel₀ _ (mt (basisInner_self_eq_zero_iff b).mp h)

/-- **The expectation value of an operator acting on the matter in every background**: if
`X (φ ⊗ |𝒢⟩) = (K(𝒢) φ) ⊗ |𝒢⟩`, then
`⟨X⟩ = Σ_𝒢 ⟨ψ(𝒢)|K(𝒢)|ψ(𝒢)⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩ p(𝒢)`. -/
theorem stateExpect_of_block {X : Module.End ℂ (M ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ)))}
    {K : (E → G) → Module.End ℂ M}
    (hX : ∀ φ g, X (φ ⊗ₜ basisVec ℂ g) = K g φ ⊗ₜ basisVec ℂ g) (ψ : (E → G) → M) :
    stateExpect b X (configState ℂ ψ) =
      ∑ g, basisInner b (ψ g) (K g (ψ g)) / basisInner b (ψ g) (ψ g) *
        (configProb b ψ g : ℂ) := by
  rw [sum_div_mul_configProb _ _ _ fun g h ↦ by simp [h], stateExpect,
    apply_configState_of_block hX, basisInner_configState, basisInner_configState]

/-- **Observables diagonal in the group-element basis are averages over `p`**: if
`X (φ ⊗ |𝒢⟩) = F(𝒢) φ ⊗ |𝒢⟩`, then `⟨X⟩ = Σ_𝒢 F(𝒢) p(𝒢)`. Source: arXiv:1710.11013,
lines 184–205. -/
theorem stateExpect_of_diagonal {X : Module.End ℂ (M ⊗[ℂ] (⨂[ℂ] _ : E, (G →₀ ℂ)))}
    {F : (E → G) → ℂ}
    (hX : ∀ φ g, X (φ ⊗ₜ basisVec ℂ g) = F g • (φ ⊗ₜ basisVec ℂ g)) (ψ : (E → G) → M) :
    stateExpect b X (configState ℂ ψ) = ∑ g, F g * (configProb b ψ g : ℂ) := by
  rw [sum_configProb_mul, stateExpect,
    apply_configState_of_block (K := fun g ↦ F g • 1) fun φ g ↦ by
      rw [hX, LinearMap.smul_apply, one_apply_eq_self, TensorProduct.smul_tmul'],
    basisInner_configState, basisInner_configState]
  simp only [LinearMap.smul_apply, one_apply_eq_self, map_smul, smul_eq_mul]

/-! ### Operators of the gauge field -/

/-- The matrix element `⟨𝒢'|O|𝒢⟩` of an operator of the gauge field. -/
def linkMatrixElement (O : Module.End ℂ (⨂[ℂ] _ : E, (G →₀ ℂ))) (g' g : E → G) : ℂ :=
  (basisVecBasis ℂ fun _ : E ↦ G).repr (O (basisVec ℂ g)) g'

/-- The action of an operator of the gauge field on a configuration. -/
theorem apply_basisVec_eq_sum (O : Module.End ℂ (⨂[ℂ] _ : E, (G →₀ ℂ))) (g : E → G) :
    O (basisVec ℂ g) = ∑ g', linkMatrixElement O g' g • basisVec ℂ g' := by
  conv_lhs => rw [← (basisVecBasis ℂ fun _ : E ↦ G).sum_repr (O (basisVec ℂ g))]
  simp only [basisVecBasis_apply]
  rfl

/-- **An operator `O` of the gauge field is an average over `p`** of
`F_O(𝒢) = Σ_𝒢' ⟨𝒢'|O|𝒢⟩ ⟨ψ(𝒢')|ψ(𝒢)⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩`. Source: arXiv:1710.11013, appendix
`appe`, lines 565–587. -/
theorem stateExpect_lTensor (O : Module.End ℂ (⨂[ℂ] _ : E, (G →₀ ℂ))) (ψ : (E → G) → M) :
    stateExpect b (O.lTensor M) (configState ℂ ψ) =
      ∑ g, (∑ g', linkMatrixElement O g' g * basisInner b (ψ g') (ψ g)) /
        basisInner b (ψ g) (ψ g) * (configProb b ψ g : ℂ) := by
  have hO : O.lTensor M (configState ℂ ψ) =
      configState ℂ fun g' ↦ ∑ g, linkMatrixElement O g' g • ψ g := by
    simp only [configState_def, map_sum, LinearMap.lTensor_tmul, apply_basisVec_eq_sum O,
      TensorProduct.tmul_sum, TensorProduct.sum_tmul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul']
    exact Finset.sum_comm
  rw [sum_div_mul_configProb _ _ _ fun g h ↦ by simp [h], stateExpect, hO,
    basisInner_configState, basisInner_configState]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]

variable [Group G] {D : G →* Matrix n n ℂ} {AM : V → Type*}
  [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  (Λ : Lattice V E) (emb : ∀ v, AM v →ₐ[ℂ] Module.End ℂ M)
  (hemb : ∀ ⦃v v' : V⦄, v ≠ v' → ∀ a b, Commute (emb v a) (emb v' b))
  (matter : ∀ v, Matter D (AM v))

/-- **The expectation value of a Wilson loop** is the average over `p` of the character of its
holonomy, `⟨W(C)⟩ = Σ_𝒢 tr D(hol_C 𝒢) p(𝒢)`. Source: arXiv:1710.11013, lines 191–205. -/
theorem stateExpect_wilsonLoop {x : V} (p : Λ.Path x x) (ψ : (E → G) → M) :
    stateExpect b ((backgroundSystem Λ emb hemb matter).wilsonLoop p) (configState ℂ ψ) =
      ∑ g, (D (p.holonomy g)).trace * (configProb b ψ g : ℂ) :=
  stateExpect_of_diagonal b (wilsonLoop_tmul_basisVec Λ emb hemb matter p) ψ

/-- **The expectation value of a meson operator** `Σ_{ab} K_{ab} W_{ab}(p)` is the average over
`p` of `Σ_{ab} D_{ab}(hol_p 𝒢) ⟨ψ(𝒢)|K_{ab}|ψ(𝒢)⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩`. Source: arXiv:1710.11013,
appendix `appe`, lines 531–550; the source writes `⟨ψ(𝒢)|ψ†_m(x) ψ_n(y)|ψ(𝒢)⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩`
through the covariance matrix of `ψ(𝒢)`, which is not used here. -/
theorem stateExpect_meson {x y : V} (p : Λ.Path x y) (K : n → n → Module.End ℂ M)
    (ψ : (E → G) → M) :
    stateExpect b (mesonOp Λ emb hemb matter p K) (configState ℂ ψ) =
      ∑ g, (∑ a, ∑ c, D (p.holonomy g) a c *
        (basisInner b (ψ g) (K a c (ψ g)) / basisInner b (ψ g) (ψ g))) *
          (configProb b ψ g : ℂ) := by
  rw [stateExpect_of_block b (mesonOp_tmul_basisVec Λ emb hemb matter p K)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul,
    Finset.sum_div, mul_div_assoc]

/-- **The expectation value of an operator `K` of the link `e`** is the average over `p` of a sum
over one group element, `Σ_h ⟨h|K|𝒢(e)⟩ ⟨ψ(𝒢[e ↦ h])|ψ(𝒢)⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩`. Source:
arXiv:1710.11013, appendix `appe`, lines 565–587, for a set of links with one element. -/
theorem stateExpect_linkEmb (e : E) (K : Module.End ℂ (G →₀ ℂ)) (ψ : (E → G) → M) :
    stateExpect b ((backgroundSystem Λ emb hemb matter).linkEmb e K) (configState ℂ ψ) =
      ∑ g, (∑ h, K (Finsupp.single (g e) 1) h *
        basisInner b (ψ (Function.update g e h)) (ψ g)) / basisInner b (ψ g) (ψ g) *
          (configProb b ψ g : ℂ) := by
  classical
  have hK : ∀ (φ : M) (g : E → G),
      (backgroundSystem Λ emb hemb matter).linkEmb e K (φ ⊗ₜ basisVec ℂ g) =
        ∑ h, K (Finsupp.single (g e) 1) h • (φ ⊗ₜ basisVec ℂ (Function.update g e h)) :=
      fun φ g ↦ by
    have h1 : K (Finsupp.single (g e) 1) =
        ∑ h, K (Finsupp.single (g e) 1) h • Finsupp.single h (1 : ℂ) := by
      ext h
      simp
    rw [GaugeSystem.withMatter_linkEmb_tmul, basisVec, siteEnd_tprod, h1,
      MultilinearMap.map_update_sum, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [MultilinearMap.map_update_smul, RingHom.id_apply, TensorProduct.tmul_smul, basisVec, ← h1]
    congr 3
    funext e'
    by_cases he : e' = e
    · subst he
      simp
    · simp [he]
  have h2 : basisInner (stateBasis G E b) (configState ℂ ψ)
      ((backgroundSystem Λ emb hemb matter).linkEmb e K (configState ℂ ψ)) =
        ∑ g, ∑ h, K (Finsupp.single (g e) 1) h *
          basisInner b (ψ (Function.update g e h)) (ψ g) := by
    conv_lhs => arg 2; rw [configState_def]
    simp only [map_sum, hK, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
    congr 1
    simp only [configState_def, map_sum, LinearMap.sum_apply, stateBasis,
      basisInner_tensorProduct_tmul, ← basisVecBasis_apply, basisInner_basis, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [sum_div_mul_configProb _ _ _ fun g h ↦ by simp [h], stateExpect, h2, basisInner_configState]

/-- **The expectation value of the electric operator** `Σ_h c(h) Θᴸ_h` of the link `e`, in
particular of `Σ_j f_j Π_j` with `f_j` functions of the irreducible representations: the average
over `p` of `Σ_h c(h) ⟨ψ(𝒢[e ↦ h 𝒢(e)])|ψ(𝒢)⟩ / ⟨ψ(𝒢)|ψ(𝒢)⟩`. Source: arXiv:1710.11013, appendix
`appe`, lines 552–587. -/
theorem stateExpect_electric (e : E) (c : G → ℂ) (ψ : (E → G) → M) :
    stateExpect b ((backgroundSystem Λ emb hemb matter).linkEmb e (electric ℂ c))
        (configState ℂ ψ) =
      ∑ g, (∑ h, c h * basisInner b (ψ (Function.update g e (h * g e))) (ψ g)) /
        basisInner b (ψ g) (ψ g) * (configProb b ψ g : ℂ) := by
  classical
  rw [stateExpect_linkEmb]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  congr 2
  rw [← Equiv.sum_comp (Equiv.mulRight (g e))]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  congr 1
  simp [electric, LinearMap.sum_apply, leftHom_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply]

/-- **The distribution `p` is gauge invariant** when the family is covariant and the matter part
of the gauge transformations preserves the inner product. -/
theorem configProb_gaugeAct [Fintype V] {ψ : (E → G) → M} (k : V → G)
    (hψ : ∀ g, GaugeSystem.matterPart emb hemb matter k (ψ g) = ψ (gaugeAct (Λ := Λ) k g))
    (hu : ∀ u v, basisInner b (GaugeSystem.matterPart emb hemb matter k u)
      (GaugeSystem.matterPart emb hemb matter k v) = basisInner b u v) (g : E → G) :
    configProb b ψ (gaugeAct (Λ := Λ) k g) = configProb b ψ g := by
  rw [configProb, ← hψ, hu, configProb]

end Expectation

end GroupElement

end LGT

end
