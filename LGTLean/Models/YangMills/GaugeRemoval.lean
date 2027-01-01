/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.MatterSystem
import LGTLean.Models.YangMills.Defs
import LGTLean.Realization.HolonomyDerivative
import LGTLean.Rep.Basic

/-!
# Removal of a nonabelian gauge field along a spanning tree

Let `G` be any group with a matrix representation `D` over a field, with the representative
functions of `D` on the links of a connected finite lattice with a spanning tree `T`, and any
matter at the vertices whose representations `ρ_v` have representative functions as orbit maps
(`LGT.RepFunctions.IsRegularRep`); the matter spaces may have infinite dimension. The operator `Θ`
(`LGT.YangMills.removal`) rotates the matter at every vertex `v` by the parallel transport `g_v`
from the root to `v`: at the configuration `u` of group elements on the links

`(Θ ψ)(u) = (⨂_v ρ_v(g_v(u))) ψ(u)`.

On an open chain with the root at the first site, `g_n = u_0 u_1 ⋯ u_{n-1}` is the product of the
link variables to the left of the site `n`. `Θ` is invertible, and it moves the link variables of a
hopping term to the closed path through the root, `Θ (ψ†_x W(p) ψ_y) Θ⁻¹ = ψ†_x W(t_x p t_y⁻¹) ψ_y`
with `t_v` the path of the tree to `v` (`LGT.YangMills.conj_removal_contract`); on a tree it removes
them (`LGT.YangMills.conj_removal_fermionHopping`). The invariant states and the operators on them
are described in `LGTLean.Models.YangMills.GaugeReduction`.

The link functions are the representative functions, without completion; this is where the
untruncated theory of this library lives.

Source: arXiv:1805.05190, section "Decoupling the gauge field", for the open chain: the
transformation `thetamod` (lines 224–228), and appendix `app:Elim`, `Cond` (lines 619–622) and
`tranf` (lines 625–628). The source writes the transformed generator as `Θ† G_n Θ` where the
transformed states satisfy the conditions for `Θ G_n Θ†`; here all operators are conjugated as `Θ A
Θ⁻¹`.

## Main definitions

* `LGT.YangMills.contract` — a contraction `Σ_{ab} c_a W(p)_{ab} d_b` along a path.
* `LGT.YangMills.removal` — the transformation `Θ`.
-/

open Matrix ManyBody
open scoped TensorProduct

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

/-- The representation of the gauge group on a matter site. -/
def Matter.representation {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] {D : G →* Matrix n n 𝕜} {A : Type*} [Ring A] [Algebra 𝕜 A] (m : Matter D A) :
    G →* A :=
  (Units.coeHom A).comp m.charge

namespace YangMills

open RepFunctions

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜}

section Values

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)] {Λ : Lattice V E}
  (matter : ∀ v, Matter D (Module.End 𝕜 (MM v)))

/-- An operator on a link multiplying the value at `u e` by the number `c` multiplies the value at
the configuration `u` by `c`. -/
theorem value_linkEmb (u : E → G) (e : E) {K : Module.End 𝕜 (Space D)} {c : 𝕜}
    (hK : ∀ f : Space D, (K f).val (u e) = c * f.val (u e))
    (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value u ((system Λ matter).linkEmb e K ψ) = c • value u ψ := by
  change (value u ∘ₗ LinearMap.lTensor _ (siteEnd e K)) ψ = (c • value u) ψ
  congr 1
  refine TensorProduct.ext' fun m l ↦ ?_
  have h : linkEval u ∘ₗ siteEnd e K = c • linkEval u := by
    refine PiTensorProduct.ext (MultilinearMap.ext fun f ↦ ?_)
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, siteEnd_tprod,
      linkEval_tprod, LinearMap.smul_apply, smul_eq_mul]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e),
      ← Finset.mul_prod_erase Finset.univ (fun e ↦ (f e).val (u e)) (Finset.mem_univ e),
      Function.update_self, hK, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun e' he' ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  have h' := LinearMap.congr_fun h l
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at h'
  simp [h', mul_smul]

/-- An operator of the matter acts on the values. -/
theorem value_matterEmb (u : E → G) (v : V) (K : Module.End 𝕜 (MM v))
    (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value u ((system Λ matter).matterEmb v K ψ) = siteEnd v K (value u ψ) :=
  value_rTensor u (siteEnd v K) ψ

/-- **The Wilson line multiplies by the parallel transport.** -/
theorem value_wilsonLine (u : E → G) : ∀ {x y : V} (p : Λ.Path x y) (i j : n)
    (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)),
    value u ((system Λ matter).wilsonLine p i j ψ) = D (p.holonomy u) i j • value u ψ
  | _, _, .nil _, i, j, ψ => by
    rw [GaugeSystem.wilsonLine_nil, Lattice.Path.holonomy, map_one]
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  | _, _, .forward e p, i, j, ψ => by
    rw [GaugeSystem.wilsonLine_forward, Matrix.mul_apply, LinearMap.sum_apply, map_sum,
      Lattice.Path.holonomy, map_mul, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_apply_eq_comp, mul_smul, ← value_wilsonLine u p k j ψ]
    exact value_linkEmb (Λ := Λ) matter u e (fun f ↦ by
      change (linkU D i k f).val (u e) = _
      rw [linkU_apply, RepFunctions.mul_apply, coeff_apply]) _
  | _, _, .backward e p, i, j, ψ => by
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply, LinearMap.sum_apply, map_sum,
      Lattice.Path.holonomy, map_mul, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_apply_eq_comp, mul_smul, ← value_wilsonLine u p k j ψ]
    exact value_linkEmb (Λ := Λ) matter u e (fun f ↦ by
      change (linkUrev D i k f).val (u e) = _
      rw [linkUrev_apply, RepFunctions.mul_apply, coeffInv_apply]) _

/-- The Wilson loop multiplies by the character of the holonomy. -/
theorem value_wilsonLoop (u : E → G) {x : V} (p : Λ.Path x x)
    (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value u ((system Λ matter).wilsonLoop p ψ) = (D (p.holonomy u)).trace • value u ψ := by
  simp only [GaugeSystem.wilsonLoop, Matrix.trace, Matrix.diag, LinearMap.sum_apply, map_sum,
    value_wilsonLine, Finset.sum_smul]

/-- **The contraction** `Σ_{ab} c_a W(p)_{ab} d_b` of two multiplets of operators of the matter
along a path. The hopping terms are of this form. -/
def contract (Λ : Lattice V E) (c d : n → Module.End 𝕜 (⨂[𝕜] v, MM v)) {x y : V}
    (p : Λ.Path x y) : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :=
  (fun a ↦ (c a).rTensor (⨂[𝕜] _ : E, Space D)) ⬝ᵥ ((system Λ matter).wilsonLine p *ᵥ
    fun b ↦ (d b).rTensor (⨂[𝕜] _ : E, Space D))

/-- A contraction at a configuration. -/
theorem value_contract (c d : n → Module.End 𝕜 (⨂[𝕜] v, MM v)) (u : E → G) {x y : V}
    (p : Λ.Path x y) (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value u (contract matter Λ c d p ψ) =
      (c ⬝ᵥ (liftMatrix _ (D (p.holonomy u)) *ᵥ d)) (value u ψ) := by
  simp only [contract, dotProduct, mulVec, LinearMap.sum_apply, mul_apply_eq_comp, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  refine (value_rTensor (D := D) u (c a) _).trans (congrArg (c a) ?_)
  refine (value_wilsonLine matter u p a b _).trans ?_
  rw [liftMatrix_apply, Module.algebraMap_end_apply]
  exact congrArg (D (p.holonomy u) a b • ·) (value_rTensor (D := D) u (d b) ψ)

omit [DecidableEq E] [Fintype E] in
/-- A gauge transformation of a contraction of multiplets with a matrix of numbers. -/
theorem conj_gauge_dotProduct [Fintype V] {c d : n → Module.End 𝕜 (⨂[𝕜] v, MM v)} {x y : V}
    (hc : ∀ g : V → G, conjAlgEquiv 𝕜 ((matterSystem matter).gauge g) ∘ c =
      c ᵥ* liftMatrix _ (D (g x)))
    (hd : ∀ g : V → G, conjAlgEquiv 𝕜 ((matterSystem matter).gauge g) ∘ d =
      liftMatrix _ (D (g y)⁻¹) *ᵥ d) (g : V → G) (k : G) :
    conjAlgEquiv 𝕜 ((matterSystem matter).gauge g) (c ⬝ᵥ (liftMatrix _ (D k) *ᵥ d)) =
      c ⬝ᵥ (liftMatrix _ (D (g x * k * (g y)⁻¹)) *ᵥ d) := by
  have h1 : ∀ (φ : Module.End 𝕜 (⨂[𝕜] v, MM v) ≃ₐ[𝕜] Module.End 𝕜 (⨂[𝕜] v, MM v))
      (M : Matrix n n 𝕜), φ (c ⬝ᵥ (liftMatrix _ M *ᵥ d)) =
        (φ ∘ c) ⬝ᵥ (liftMatrix _ M *ᵥ (φ ∘ d)) := fun φ M ↦ by
    simp [dotProduct, mulVec, liftMatrix_apply]
  rw [h1, hc, hd, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul,
    ← map_mul, ← map_mul, mul_assoc]

variable [Fintype V]

/-- **A gauge transformation at a configuration**:
`(Θ_h ψ)(u) = (⨂_v ρ_v(h_v)) ψ(h_{src e}⁻¹ u_e h_{dst e})`. -/
theorem value_gauge (h : V → G) (u : E → G)
    (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value u (((system Λ matter).gauge h : Module.End 𝕜 _) ψ) =
      ((matterSystem matter).gauge h : Module.End 𝕜 _)
        (value (fun e ↦ (h (Λ.src e))⁻¹ * u e * h (Λ.dst e)) ψ) := by
  change (value u ∘ₗ ((system Λ matter).gauge h : Module.End 𝕜 _)) ψ =
    (((matterSystem matter).gauge h : Module.End 𝕜 _) ∘ₗ value _) ψ
  congr 1
  refine TensorProduct.ext (PiTensorProduct.ext (MultilinearMap.ext fun m ↦
    PiTensorProduct.ext (MultilinearMap.ext fun l ↦ ?_)))
  change value u (((system Λ matter).gauge h : Module.End 𝕜 _)
    (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l)) =
      ((matterSystem matter).gauge h : Module.End 𝕜 _)
        (value _ (PiTensorProduct.tprod 𝕜 m ⊗ₜ[𝕜] PiTensorProduct.tprod 𝕜 l))
  rw [system, GaugeSystem.tensor_gauge_tprod, value_tmul_tprod, value_tmul_tprod, map_smul,
    coe_gauge_matterSystem, PiTensorProduct.map_tprod]
  rfl

end Values

/-! ### The transformation -/

section Removal

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]
  {Λ : Lattice V E} (T : Λ.SpanningTree) {matter : ∀ v, Matter D (Module.End 𝕜 (MM v))}
  (hρ : ∀ v, IsRegularRep D (matter v).representation)

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
include hρ in
theorem isRegular_charge_transport (v : V) (m : MM v) :
    IsRegular D fun u : E → G ↦
      ((matter v).charge (T.transport u v) : Module.End 𝕜 (MM v)) m := by
  classical
  obtain ⟨x, hx⟩ := hρ v m
  exact HasLinkDeriv.isRegular fun e ↦
    (hasLinkDeriv_siteValue_transport (T := T) e 0 v x).congr (fun u ↦ hx _) fun u ↦ rfl

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
include hρ in
theorem isRegular_charge_transport_inv (v : V) (m : MM v) :
    IsRegular D fun u : E → G ↦
      ((matter v).charge ((T.transport u)⁻¹ v) : Module.End 𝕜 (MM v)) m := by
  obtain ⟨x, hx⟩ := hρ v m
  obtain ⟨y, hy⟩ := isRegular_siteValue_transport_inv (T := T) v x
  exact ⟨y, fun u ↦ (hy u).trans (hx _)⟩

omit [DecidableEq E] in
include hρ in
/-- The matter rotated by the parallel transports depends on the links by representative
functions. -/
theorem isRegular_gauge_transport {F : (E → G) → ⨂[𝕜] v, MM v} (hF : IsRegular D F) :
    IsRegular D fun u ↦
      ((matterSystem matter).gauge (T.transport u) : Module.End 𝕜 _) (F u) := by
  simp only [coe_gauge_matterSystem]
  exact IsRegular.piTensorMap (isRegular_charge_transport T hρ) hF

omit [DecidableEq E] in
include hρ in
theorem isRegular_gauge_transport_inv {F : (E → G) → ⨂[𝕜] v, MM v} (hF : IsRegular D F) :
    IsRegular D fun u ↦
      ((matterSystem matter).gauge (T.transport u)⁻¹ : Module.End 𝕜 _) (F u) := by
  simp only [coe_gauge_matterSystem]
  exact IsRegular.piTensorMap (isRegular_charge_transport_inv T hρ) hF

/-- The operator that acts at the configuration `u` as the operator `B u` of the matter. -/
def pointwiseOp (B : (E → G) → Module.End 𝕜 (⨂[𝕜] v, MM v))
    (hB : ∀ F : (E → G) → ⨂[𝕜] v, MM v, IsRegular D F → IsRegular D fun u ↦ B u (F u)) :
    Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :=
  ofFunctions (LinearMap.pi fun u ↦ B u ∘ₗ value u) fun x ↦ hB _ (.of_value x)

omit [DecidableEq V] [Fintype V] [DecidableEq E] in
theorem value_pointwiseOp (B : (E → G) → Module.End 𝕜 (⨂[𝕜] v, MM v))
    (hB : ∀ F : (E → G) → ⨂[𝕜] v, MM v, IsRegular D F → IsRegular D fun u ↦ B u (F u))
    (u : E → G) (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value u (pointwiseOp B hB ψ) = B u (value u ψ) :=
  value_ofFunctions _ _ _ _

/-- **The transformation `Θ` that removes the gauge field along the tree**: the matter at every
vertex is rotated by the parallel transport from the root to the vertex. The inverse rotates by the
inverse transport. Source: arXiv:1805.05190, `thetamod`, lines 224–228, on an open chain. -/
def removal : ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) ≃ₗ[𝕜]
    ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :=
  LinearEquiv.ofLinearMap
    (pointwiseOp (fun u ↦ ((matterSystem matter).gauge (T.transport u) : Module.End 𝕜 _))
      fun _ ↦ isRegular_gauge_transport T hρ)
    (pointwiseOp (fun u ↦ ((matterSystem matter).gauge (T.transport u)⁻¹ : Module.End 𝕜 _))
      fun _ ↦ isRegular_gauge_transport_inv T hρ)
    (LinearMap.ext fun ψ ↦ value_ext fun u ↦ by
      rw [LinearMap.comp_apply, value_pointwiseOp, value_pointwiseOp,
        ← mul_apply_eq_comp, map_inv, Units.mul_inv]
      rfl)
    (LinearMap.ext fun ψ ↦ value_ext fun u ↦ by
      rw [LinearMap.comp_apply, value_pointwiseOp, value_pointwiseOp,
        ← mul_apply_eq_comp, map_inv, Units.inv_mul]
      rfl)

omit [DecidableEq E] in
/-- **The transformation `Θ` at a configuration.** -/
theorem value_removal (u : E → G) (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value u (removal T hρ ψ) =
      ((matterSystem matter).gauge (T.transport u) : Module.End 𝕜 _) (value u ψ) :=
  value_ofFunctions _ _ _ _

omit [DecidableEq E] in
theorem value_removal_symm (u : E → G) (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value u ((removal T hρ).symm ψ) =
      ((matterSystem matter).gauge (T.transport u)⁻¹ : Module.End 𝕜 _) (value u ψ) :=
  value_ofFunctions _ _ _ _

omit [DecidableEq E] in
/-- An operator with the value `B(u)` at every configuration becomes the operator with the value
`B(u)` rotated by the parallel transports. -/
theorem conj_removal_eq {A A' : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D))}
    {B : (E → G) → Module.End 𝕜 (⨂[𝕜] v, MM v)} (hA : ∀ u ψ, value u (A ψ) = B u (value u ψ))
    (hB : ∀ u ψ, value u (A' ψ) =
      conjAlgEquiv 𝕜 ((matterSystem matter).gauge (T.transport u)) (B u) (value u ψ)) :
    (removal T hρ).conjAlgEquiv 𝕜 A = A' := by
  refine LinearMap.ext fun ψ ↦ value_ext fun u ↦ ?_
  rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, value_removal, hA, LinearEquiv.coe_toLinearMap, value_removal_symm,
    hB, conjAlgEquiv_apply, map_inv]
  rfl

/-- **Invariant operators of the matter are unchanged**, in particular the mass terms. -/
theorem conj_removal_matterEmb {v : V} {K : Module.End 𝕜 (MM v)}
    (hK : K ∈ (matter v).invariants) :
    (removal T hρ).conjAlgEquiv 𝕜 ((system Λ matter).matterEmb v K) =
      (system Λ matter).matterEmb v K :=
  conj_removal_eq T hρ (B := fun _ ↦ siteEnd v K) (fun u ψ ↦ value_rTensor u (siteEnd v K) ψ)
    fun u ψ ↦ (value_rTensor u (siteEnd v K) ψ).trans (LinearMap.congr_fun
      ((matterSystem matter).conj_gauge_matterEmb_of_mem_invariants _ v hK).symm _)

/-- **The Wilson loops are unchanged.** -/
theorem conj_removal_wilsonLoop {x : V} (p : Λ.Path x x) :
    (removal T hρ).conjAlgEquiv 𝕜 ((system Λ matter).wilsonLoop p) =
      (system Λ matter).wilsonLoop p :=
  conj_removal_eq T hρ (B := fun u ↦ (D (p.holonomy u)).trace • 1)
    (fun u ψ ↦ value_wilsonLoop matter u p ψ) fun u ψ ↦ by
      rw [map_smul, map_one]
      exact value_wilsonLoop matter u p ψ

/-- **The link variables of a contraction move to the path through the root**:
`Θ (c W(p) d) Θ⁻¹ = c W(t_x p t_y⁻¹) d`, with `t_v` the path of the tree to the vertex `v`. -/
theorem conj_removal_contract {x y : V} (p : Λ.Path x y) {c d : n → Module.End 𝕜 (⨂[𝕜] v, MM v)}
    (hc : ∀ g : V → G, conjAlgEquiv 𝕜 ((matterSystem matter).gauge g) ∘ c =
      c ᵥ* liftMatrix _ (D (g x)))
    (hd : ∀ g : V → G, conjAlgEquiv 𝕜 ((matterSystem matter).gauge g) ∘ d =
      liftMatrix _ (D (g y)⁻¹) *ᵥ d) :
    (removal T hρ).conjAlgEquiv 𝕜 (contract matter Λ c d p) =
      contract matter Λ c d ((T.path x).append (p.append (T.path y).reverse)) :=
  conj_removal_eq T hρ (fun u ψ ↦ value_contract matter c d u p ψ) fun u ψ ↦ by
    rw [value_contract, conj_gauge_dotProduct matter hc hd, Lattice.Path.holonomy_append,
      Lattice.Path.holonomy_append, Lattice.Path.holonomy_reverse, ← mul_assoc]
    rfl

/-- **On a tree the link variables are removed**: `Θ (Σ_{ab} c_a W(p)_{ab} d_b) Θ⁻¹ = Σ_a c_a d_a`,
for every path `p`. -/
theorem conj_removal_contract_of_tree (hT : ∀ e, e ∈ T.links) {x y : V} (p : Λ.Path x y)
    {c d : n → Module.End 𝕜 (⨂[𝕜] v, MM v)}
    (hc : ∀ g : V → G, conjAlgEquiv 𝕜 ((matterSystem matter).gauge g) ∘ c =
      c ᵥ* liftMatrix _ (D (g x)))
    (hd : ∀ g : V → G, conjAlgEquiv 𝕜 ((matterSystem matter).gauge g) ∘ d =
      liftMatrix _ (D (g y)⁻¹) *ᵥ d) :
    (removal T hρ).conjAlgEquiv 𝕜 (contract matter Λ c d p) = (c ⬝ᵥ d).rTensor _ :=
  conj_removal_eq T hρ (fun u ψ ↦ value_contract matter c d u p ψ) fun u ψ ↦ by
    have h1 := T.loopHolonomy_of_path hT u p
    rw [conj_gauge_dotProduct matter hc hd, h1, map_one, map_one, one_mulVec]
    exact value_rTensor u (c ⬝ᵥ d) ψ

omit [Fintype V] [Fintype E] in
/-- **The hopping terms**, for matter without statistics. -/
theorem hopping_eq_contract {x y : V} (p : Λ.Path x y) :
    (system Λ matter).hopping p =
      contract matter Λ ((matterSystem matter).creation x) ((matterSystem matter).annihilation y)
        p :=
  rfl

/-- **On a tree the hopping terms lose their link variables**, for matter without statistics:
`Θ (ψ†_x W(p) ψ_y) Θ⁻¹ = ψ†_x ψ_y`. -/
theorem conj_removal_hopping (hT : ∀ e, e ∈ T.links) {x y : V} (p : Λ.Path x y) :
    (removal T hρ).conjAlgEquiv 𝕜 ((system Λ matter).hopping p) =
      ((matterSystem matter).creation x ⬝ᵥ (matterSystem matter).annihilation y).rTensor _ :=
  conj_removal_contract_of_tree T hρ hT p (fun g ↦ (matterSystem matter).conj_gauge_creation g x)
    fun g ↦ (matterSystem matter).conj_gauge_annihilation g y

end Removal

section Fermions

variable {V E : Type*} [LinearOrder V] [Fintype V] [DecidableEq E] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)]
  {Λ : Lattice V E} (T : Λ.SpanningTree) {matter : ∀ v, Matter D (Module.End 𝕜 (MM v))}
  (hρ : ∀ v, IsRegularRep D (matter v).representation) (τ : ∀ v, Module.End 𝕜 (MM v))

omit [Fintype E] in
/-- The fermionic hopping term is a contraction of the fermionic multiplets of the matter. -/
theorem fermionHopping_eq_contract {x y : V} (p : Λ.Path x y) :
    (system Λ matter).fermionHopping τ p =
      contract matter Λ ((matterSystem matter).jwCreation τ x)
        ((matterSystem matter).jwAnnihilation τ y) p := by
  have h1 : (system Λ matter).jwCreation τ x =
      fun a ↦ ((matterSystem matter).jwCreation τ x a).rTensor (⨂[𝕜] _ : E, Space D) :=
    funext fun a ↦ GaugeSystem.tensor_jwCreation (ML := fun _ : E ↦ Space D) matter Λ _ τ x a
  have h2 : (system Λ matter).jwAnnihilation τ y =
      fun a ↦ ((matterSystem matter).jwAnnihilation τ y a).rTensor (⨂[𝕜] _ : E, Space D) :=
    funext fun a ↦ GaugeSystem.tensor_jwAnnihilation (ML := fun _ : E ↦ Space D) matter Λ _ τ y a
  rw [GaugeSystem.fermionHopping, h1, h2]
  rfl

/-- **On a tree the fermionic hopping terms lose their link variables**:
`Θ (ψ†_x W(p) ψ_y) Θ⁻¹ = ψ†_x ψ_y` for every path `p` from `x` to `y`, in particular
`ψ†_n U_n ψ_{n+1} ↦ ψ†_n ψ_{n+1}` on an open chain. Source: arXiv:1805.05190, `H`, lines 231–237. -/
theorem conj_removal_fermionHopping (hT : ∀ e, e ∈ T.links)
    (hτ : ∀ v, τ v ∈ (matter v).invariants) {x y : V} (p : Λ.Path x y) :
    (removal T hρ).conjAlgEquiv 𝕜 ((system Λ matter).fermionHopping τ p) =
      ((matterSystem matter).jwCreation τ x ⬝ᵥ (matterSystem matter).jwAnnihilation τ y).rTensor
        _ := by
  rw [fermionHopping_eq_contract]
  exact conj_removal_contract_of_tree T hρ hT p
    (fun g ↦ (matterSystem matter).conj_gauge_jwCreation hτ g x)
    fun g ↦ (matterSystem matter).conj_gauge_jwAnnihilation hτ g y

end Fermions

end YangMills

end LGT

end
