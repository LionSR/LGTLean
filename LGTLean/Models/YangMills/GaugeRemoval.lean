/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.MatterSystem
import LGTLean.Gauge.SpanningTree
import LGTLean.Models.YangMills.Defs
import LGTLean.Realization.HolonomyDerivative
import LGTLean.Rep.Basic

/-!
# Removal of a nonabelian gauge field on a tree

Let `G` be any group with a matrix representation `D`, with the representative functions of `D` on
the links of a finite tree `T` with a root, and any matter of finite dimension at the vertices
whose representations have matrix elements among the representative functions
(`LGT.RepFunctions.IsRegularRep`). The operator `Θ` (`LGT.YangMills.removal`) rotates the matter at
every vertex `v` by the parallel transport `g_v` from the root to `v`: at the configuration `u` of
group elements on the links

`(Θ ψ)(u) = (⨂_v ρ_v(g_v(u))) ψ(u)`.

On an open chain with the root at the first site, `g_n = u_0 u_1 ⋯ u_{n-1}` is the product of the
link variables to the left of the site `n`.

* `Θ` is invertible, and it removes the link variables from the hopping terms:
  `Θ (ψ†_x W(p) ψ_y) Θ⁻¹ = ψ†_x ψ_y` for every path `p` from `x` to `y`
  (`LGT.YangMills.conj_removal_fermionHopping`).
* The states invariant under the gauge transformations that are trivial at the root go onto the
  states `χ ⊗ 1`, with `χ` an arbitrary state of the matter and `1` the constant function of the
  links (`LGT.YangMills.forall_gauge_eq_iff`). This is the theory with a free boundary field at the
  root, where no Gauss law is imposed there.
* The gauge-invariant states go onto the states `χ ⊗ 1` with `χ` invariant under the global
  transformations `⨂_v ρ_v(g)`, `g ∈ G` (`LGT.YangMills.mem_physical_iff_removal`,
  `LGT.YangMills.physicalEquiv`). A transformation that is `g` at the root acts on `χ ⊗ 1` by the
  global transformation `g`. So with both ends of a chain free and no boundary field, the only
  constraint that remains is that the total charge vanishes. A boundary field `R_0` with values in
  a representation is a static charge at the root in this library, and it enters the total charge.
* Every operator `H` that commutes with the gauge transformations acts on these states as an
  operator of the matter alone, `LGT.YangMills.reduced H`
  (`LGT.YangMills.apply_removal_symm_constant`), and the reduced operators commute with the global
  transformations.

**Scope restriction (algebraic link space):** the link functions are the representative functions,
without completion; this is where the untruncated theory of this library lives.

Source: arXiv:1805.05190, section "Decoupling the gauge degrees of freedom": the transformation
`thetamod` (line 227), and appendix `app:Elim`, `Cond` (line 621) and `tranf` (line 627). The
source writes the transformed generator as `Θ† G_n Θ` where the transformed states satisfy the
conditions for `Θ G_n Θ†`; here all operators are conjugated as `Θ A Θ⁻¹`.

## Main definitions

* `LGT.YangMills.removal` — the transformation `Θ`.
* `LGT.YangMills.globalInvariants` — the states of the matter without total charge.
* `LGT.YangMills.reduced` — the operator of the matter alone.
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
    (hK : ∀ f : Space D, (K f).1 (u e) = c * f.1 (u e))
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
      ← Finset.mul_prod_erase Finset.univ (fun e ↦ (f e).1 (u e)) (Finset.mem_univ e),
      Function.update_self, hK, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun e' he' ↦ by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase he')]
  have h' := LinearMap.congr_fun h l
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul] at h'
  simp [h', mul_smul]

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
    rw [Module.End.mul_apply, mul_smul, ← value_wilsonLine u p k j ψ]
    exact value_linkEmb (Λ := Λ) matter u e (fun f ↦ by
      change (linkU D i k f).1 (u e) = _
      rw [linkU_apply, RepFunctions.mul_apply, coeff_apply]) _
  | _, _, .backward e p, i, j, ψ => by
    rw [GaugeSystem.wilsonLine_backward, Matrix.mul_apply, LinearMap.sum_apply, map_sum,
      Lattice.Path.holonomy, map_mul, Matrix.mul_apply, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Module.End.mul_apply, mul_smul, ← value_wilsonLine u p k j ψ]
    exact value_linkEmb (Λ := Λ) matter u e (fun f ↦ by
      change (linkUrev D i k f).1 (u e) = _
      rw [linkUrev_apply, RepFunctions.mul_apply, coeffInv_apply]) _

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

/-- **The states of the matter without total charge**: those invariant under the global
transformations `⨂_v ρ_v(g)`. -/
def globalInvariants : Submodule 𝕜 (⨂[𝕜] v, MM v) :=
  sector ((matterSystem matter).gauge.comp (Pi.constMonoidHom V G)) 1

variable {matter} in
theorem mem_globalInvariants_iff (χ : ⨂[𝕜] v, MM v) :
    χ ∈ globalInvariants matter ↔
      ∀ g : G, ((matterSystem matter).gauge fun _ ↦ g : Module.End 𝕜 _) χ = χ :=
  mem_sector_one_iff _ χ

end Values

/-! ### The transformation -/

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)] [∀ v, Module.Finite 𝕜 (MM v)]
  {Λ : Lattice V E} (T : Λ.SpanningTree) (hT : ∀ e, e ∈ T.links)
  {matter : ∀ v, Matter D (Module.End 𝕜 (MM v))}
  (hρ : ∀ v, IsRegularRep D (matter v).representation)

include hT hρ

theorem exists_value_gauge_transport :
    ∃ F : Module.End 𝕜 (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D), ∀ u,
      value u F = ((matterSystem matter).gauge (T.transport u) : Module.End 𝕜 _) := by
  obtain ⟨F, hF⟩ := HasLinkDeriv.exists_value fun e : E ↦ HasLinkDeriv.piTensorMap
    (J := fun _ _ ↦ 0) fun v ↦ ((hρ v).hasLinkDeriv_zero hT e v).congr (fun _ ↦ rfl) (by simp)
  exact ⟨F, fun u ↦ (hF u).trans (coe_gauge_matterSystem matter _).symm⟩

theorem exists_value_gauge_transport_inv :
    ∃ F : Module.End 𝕜 (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D), ∀ u,
      value u F = ((matterSystem matter).gauge (T.transport u)⁻¹ : Module.End 𝕜 _) := by
  obtain ⟨F, hF⟩ := HasLinkDeriv.exists_value fun e : E ↦ HasLinkDeriv.piTensorMap
    (J := fun _ _ ↦ 0) fun v ↦ ((hρ v).hasLinkDeriv_inv_zero hT e v).congr (fun _ ↦ rfl) (by simp)
  exact ⟨F, fun u ↦ (hF u).trans (coe_gauge_matterSystem matter _).symm⟩

/-- **The transformation `Θ` that removes the gauge field**: the matter at every vertex is rotated
by the parallel transport from the root to the vertex. The inverse rotates by the inverse
transport. Source: arXiv:1805.05190, `thetamod`, line 227, on an open chain. -/
def removal : ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) ≃ₗ[𝕜]
    ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :=
  LinearEquiv.ofLinearMap (mulOp (exists_value_gauge_transport T hT hρ).choose)
    (mulOp (exists_value_gauge_transport_inv T hT hρ).choose)
    (LinearMap.ext fun ψ ↦ value_ext fun u ↦ by
      rw [LinearMap.comp_apply, value_mulOp, value_mulOp,
        (exists_value_gauge_transport T hT hρ).choose_spec,
        (exists_value_gauge_transport_inv T hT hρ).choose_spec, ← Module.End.mul_apply, map_inv,
        Units.mul_inv]
      rfl)
    (LinearMap.ext fun ψ ↦ value_ext fun u ↦ by
      rw [LinearMap.comp_apply, value_mulOp, value_mulOp,
        (exists_value_gauge_transport T hT hρ).choose_spec,
        (exists_value_gauge_transport_inv T hT hρ).choose_spec, ← Module.End.mul_apply, map_inv,
        Units.inv_mul]
      rfl)

/-- **The transformation `Θ` at a configuration.** -/
theorem value_removal (u : E → G) (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value u (removal T hT hρ ψ) =
      ((matterSystem matter).gauge (T.transport u) : Module.End 𝕜 _) (value u ψ) := by
  rw [← (exists_value_gauge_transport T hT hρ).choose_spec, ← value_mulOp]
  rfl

theorem value_removal_symm (u : E → G) (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    value u ((removal T hT hρ).symm ψ) =
      ((matterSystem matter).gauge (T.transport u)⁻¹ : Module.End 𝕜 _) (value u ψ) := by
  rw [← (exists_value_gauge_transport_inv T hT hρ).choose_spec, ← value_mulOp]
  rfl

/-- An operator with the value `B(u)` at every configuration becomes the operator `K` of the
matter alone when `B(u)` is `K` rotated by the parallel transports. -/
theorem conj_removal_eq_rTensor {A : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D))}
    {B : (E → G) → Module.End 𝕜 (⨂[𝕜] v, MM v)} {K : Module.End 𝕜 (⨂[𝕜] v, MM v)}
    (hA : ∀ u ψ, value u (A ψ) = B u (value u ψ))
    (hB : ∀ u, conjAlgEquiv 𝕜 ((matterSystem matter).gauge (T.transport u)) (B u) = K) :
    (removal T hT hρ).conjAlgEquiv 𝕜 A = K.rTensor _ := by
  refine LinearMap.ext fun ψ ↦ value_ext fun u ↦ ?_
  rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, value_removal, hA, LinearEquiv.coe_coe, value_removal_symm,
    value_rTensor, ← hB u, conjAlgEquiv_apply, map_inv]
  rfl

/-- **Invariant operators of the matter are unchanged**, in particular the mass terms. -/
theorem conj_removal_matterEmb {v : V} {K : Module.End 𝕜 (MM v)}
    (hK : K ∈ (matter v).invariants) :
    (removal T hT hρ).conjAlgEquiv 𝕜 ((system Λ matter).matterEmb v K) =
      (siteEnd v K).rTensor _ :=
  conj_removal_eq_rTensor T hT hρ (B := fun _ ↦ siteEnd v K)
    (fun u ψ ↦ value_rTensor u (siteEnd v K) ψ) fun _ ↦
      (matterSystem matter).conj_gauge_matterEmb_of_mem_invariants _ v hK

/-- **The link variables are removed from a contraction** `Σ_{ab} c_a W(p)_{ab} d_b` of multiplets
of the matter along a path. -/
theorem conj_removal_contract {x y : V} (p : Λ.Path x y) (c d : n → Module.End 𝕜 (⨂[𝕜] v, MM v))
    (hc : ∀ g : V → G, conjAlgEquiv 𝕜 ((matterSystem matter).gauge g) ∘ c =
      c ᵥ* liftMatrix _ (D (g x)))
    (hd : ∀ g : V → G, conjAlgEquiv 𝕜 ((matterSystem matter).gauge g) ∘ d =
      liftMatrix _ (D (g y)⁻¹) *ᵥ d) :
    (removal T hT hρ).conjAlgEquiv 𝕜
        ((fun a ↦ (c a).rTensor (⨂[𝕜] _ : E, Space D)) ⬝ᵥ ((system Λ matter).wilsonLine p *ᵥ
          fun b ↦ (d b).rTensor (⨂[𝕜] _ : E, Space D))) =
      (c ⬝ᵥ d).rTensor _ := by
  refine conj_removal_eq_rTensor T hT hρ
    (B := fun u ↦ c ⬝ᵥ (liftMatrix _ (D (p.holonomy u)) *ᵥ d)) (fun u ψ ↦ ?_) fun u ↦ ?_
  · simp only [dotProduct, mulVec, LinearMap.sum_apply, Module.End.mul_apply, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine (value_rTensor (D := D) u (c a) _).trans (congrArg (c a) ?_)
    refine (value_wilsonLine matter u p a b _).trans ?_
    rw [liftMatrix_apply, Module.algebraMap_end_apply]
    exact congrArg (D (p.holonomy u) a b • ·) (value_rTensor (D := D) u (d b) ψ)
  · have h1 : ∀ (φ : Module.End 𝕜 (⨂[𝕜] v, MM v) ≃ₐ[𝕜] Module.End 𝕜 (⨂[𝕜] v, MM v))
        (M : Matrix n n 𝕜), φ (c ⬝ᵥ (liftMatrix _ M *ᵥ d)) =
          (φ ∘ c) ⬝ᵥ (liftMatrix _ M *ᵥ (φ ∘ d)) := fun φ M ↦ by
      simp [dotProduct, mulVec, liftMatrix_apply]
    rw [h1, hc, hd, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, ← map_mul, ← map_mul,
      ← map_mul, ← map_mul, T.holonomy_eq hT u p]
    simp

/-- **The hopping terms lose their link variables**, for matter without statistics:
`Θ (ψ†_x W(p) ψ_y) Θ⁻¹ = ψ†_x ψ_y`. -/
theorem conj_removal_hopping {x y : V} (p : Λ.Path x y) :
    (removal T hT hρ).conjAlgEquiv 𝕜 ((system Λ matter).hopping p) =
      ((matterSystem matter).creation x ⬝ᵥ (matterSystem matter).annihilation y).rTensor _ :=
  conj_removal_contract T hT hρ p _ _ (fun g ↦ (matterSystem matter).conj_gauge_creation g x)
    fun g ↦ (matterSystem matter).conj_gauge_annihilation g y

/-- **A Wilson loop is a number** on a tree, the dimension of the representation. -/
theorem conj_removal_wilsonLoop {x : V} (p : Λ.Path x x) :
    (removal T hT hρ).conjAlgEquiv 𝕜 ((system Λ matter).wilsonLoop p) =
      ((Fintype.card n : 𝕜) • (1 : Module.End 𝕜 (⨂[𝕜] v, MM v))).rTensor _ := by
  refine conj_removal_eq_rTensor T hT hρ (B := fun _ ↦ (Fintype.card n : 𝕜) • 1) (fun u ψ ↦ ?_)
    fun u ↦ by rw [map_smul, map_one]
  have h : p.holonomy u = 1 := by rw [T.holonomy_eq hT, inv_mul_cancel]
  simp only [GaugeSystem.wilsonLoop, Matrix.trace, Matrix.diag, LinearMap.sum_apply, map_sum,
    value_wilsonLine, h, map_one, Matrix.one_apply_eq, one_smul, Finset.sum_const,
    Finset.card_univ, Nat.cast_smul_eq_nsmul]
  rfl

/-! ### Gauge-invariant states -/

omit [∀ v, Module.Finite 𝕜 (MM v)] [DecidableEq E] [Fintype E] hT hρ [Fintype V] [DecidableEq V] in
/-- The transports of a gauge-transformed configuration: `g_v ↦ h_r⁻¹ g_v h_v`, with `r` the
root. -/
theorem transport_gauge (h : V → G) (u : E → G) (v : V) :
    T.transport (fun e ↦ (h (Λ.src e))⁻¹ * u e * h (Λ.dst e)) v =
      (h T.root)⁻¹ * T.transport u v * h v := by
  have := (T.path v).holonomy_conj (fun w ↦ (h w)⁻¹) u
  simp only [inv_inv] at this
  exact this

/-- **A gauge transformation acts on the states `Θ⁻¹(χ ⊗ 1)` by its value at the root**, through
the global transformation of the matter. -/
theorem gauge_removal_symm_constant (h : V → G) (χ : ⨂[𝕜] v, MM v) :
    ((system Λ matter).gauge h : Module.End 𝕜 _) ((removal T hT hρ).symm (constant χ)) =
      (removal T hT hρ).symm (constant
        (((matterSystem matter).gauge fun _ ↦ h T.root : Module.End 𝕜 _) χ)) := by
  refine value_ext fun u ↦ ?_
  rw [value_gauge, value_removal_symm, value_removal_symm, value_constant, value_constant,
    ← Module.End.mul_apply, ← Module.End.mul_apply, ← Units.val_mul, ← Units.val_mul, ← map_mul,
    ← map_mul]
  congr 3
  funext v
  simp only [Pi.mul_apply, Pi.inv_apply, transport_gauge T]
  group

/-- The value of an invariant state at every configuration is determined by the value at the
configuration `1`. -/
theorem removal_eq_constant {ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)}
    (hψ : ∀ h : V → G, h T.root = 1 → ((system Λ matter).gauge h : Module.End 𝕜 _) ψ = ψ) :
    removal T hT hρ ψ = constant (value 1 ψ) := by
  refine value_ext fun u ↦ ?_
  have h1 := congrArg (value u) (hψ (T.transport u)⁻¹
    (by rw [Pi.inv_apply, T.transport_root hT, inv_one]))
  rw [value_gauge] at h1
  rw [value_removal, value_constant, ← h1, ← Module.End.mul_apply, ← Units.val_mul, ← map_mul,
    mul_inv_cancel, map_one, Units.val_one, Module.End.one_apply]
  congr 2
  funext e
  rw [Pi.inv_apply, Pi.inv_apply, inv_inv, T.transport_dst u (hT e)]
  simp

/-- **The states of the theory without a Gauss law at the root**: a state is invariant under the
gauge transformations that are trivial at the root exactly when `Θ` sends it to `χ ⊗ 1`, with a
state `χ` of the matter and the constant function of the links. No condition on `χ` remains.
Source: arXiv:1805.05190, lines 227–236, the chain with a boundary field. -/
theorem forall_gauge_eq_iff (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    (∀ h : V → G, h T.root = 1 → ((system Λ matter).gauge h : Module.End 𝕜 _) ψ = ψ) ↔
      ∃ χ, removal T hT hρ ψ = constant χ := by
  refine ⟨fun h ↦ ⟨_, removal_eq_constant T hT hρ h⟩, fun ⟨χ, hχ⟩ h hh ↦ ?_⟩
  rw [← (removal T hT hρ).symm_apply_eq.2 hχ.symm, gauge_removal_symm_constant, hh,
    show (fun _ : V ↦ (1 : G)) = 1 from rfl, map_one, Units.val_one, Module.End.one_apply]

/-- **The gauge-invariant states**: `Θ` sends them onto the states `χ ⊗ 1` with `χ` a state of the
matter without total charge.
Source: arXiv:1805.05190, lines 227–241, with the boundary field `R_0 = 0`. -/
theorem mem_physical_iff_removal (ψ : (⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) :
    ψ ∈ (system Λ matter).physical ↔
      ∃ χ ∈ globalInvariants matter, removal T hT hρ ψ = constant χ := by
  rw [GaugeSystem.mem_physical_iff]
  constructor
  · intro h
    have h1 := removal_eq_constant T hT hρ fun g _ ↦ h g
    refine ⟨_, (mem_globalInvariants_iff _).2 fun g ↦ ?_, h1⟩
    have h2 := h fun _ ↦ g
    rw [← (removal T hT hρ).symm_apply_eq.2 h1.symm, gauge_removal_symm_constant] at h2
    have h3 := congrArg (value 1) ((removal T hT hρ).symm.injective h2)
    rwa [value_constant, value_constant] at h3
  · rintro ⟨χ, hχ, h1⟩ h
    rw [← (removal T hT hρ).symm_apply_eq.2 h1.symm, gauge_removal_symm_constant,
      (mem_globalInvariants_iff χ).1 hχ]

/-- **The physical space is the space of the states of the matter without total charge**: the
state `χ` corresponds to `Θ⁻¹(χ ⊗ 1)`, and a gauge-invariant state to its value at the
configuration `1`. -/
def physicalEquiv : (system Λ matter).physical ≃ₗ[𝕜] globalInvariants matter where
  toFun ψ := ⟨value 1 ψ.1, by
    obtain ⟨χ, hχ, h⟩ := (mem_physical_iff_removal T hT hρ ψ.1).1 ψ.2
    have h1 := removal_eq_constant T hT hρ fun g _ ↦ (GaugeSystem.mem_physical_iff _ _).1 ψ.2 g
    have h2 := congrArg (value 1) (h1.symm.trans h)
    rw [value_constant, value_constant] at h2
    rwa [h2]⟩
  map_add' ψ φ := Subtype.ext (map_add _ _ _)
  map_smul' c ψ := Subtype.ext (map_smul _ _ _)
  invFun χ := ⟨(removal T hT hρ).symm (constant χ.1), (mem_physical_iff_removal T hT hρ _).2
    ⟨χ.1, χ.2, LinearEquiv.apply_symm_apply _ _⟩⟩
  left_inv ψ := Subtype.ext ((removal T hT hρ).symm_apply_eq.2 (removal_eq_constant T hT hρ
    fun g _ ↦ (GaugeSystem.mem_physical_iff _ _).1 ψ.2 g).symm)
  right_inv χ := Subtype.ext (by
    change value 1 ((removal T hT hρ).symm (constant χ.1)) = χ.1
    have h : (T.transport (1 : E → G))⁻¹ = 1 := funext fun v ↦ by
      refine inv_eq_one.2 ?_
      exact (T.path v).holonomy_map (1 : G →* G) (1 : E → G)
    rw [value_removal_symm, h, map_one, value_constant]
    rfl)

@[simp]
theorem removal_physicalEquiv_symm (χ : globalInvariants matter) :
    removal T hT hρ ((physicalEquiv T hT hρ).symm χ).1 = constant χ.1 :=
  LinearEquiv.apply_symm_apply _ _

/-! ### The operator of the matter alone -/

/-- **The operator of the matter alone** that an operator `H` of the gauge theory becomes: the
operator `Θ H Θ⁻¹` on the states `χ ⊗ 1`, evaluated at the configuration `1`. -/
def reduced : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D)) →ₗ[𝕜]
    Module.End 𝕜 (⨂[𝕜] v, MM v) where
  toFun H := value 1 ∘ₗ (removal T hT hρ).conjAlgEquiv 𝕜 H ∘ₗ constant
  map_add' H H' := by
    rw [map_add, LinearMap.add_comp, LinearMap.comp_add]
  map_smul' c H := by
    rw [map_smul, LinearMap.smul_comp, LinearMap.comp_smul, RingHom.id_apply]

/-- An operator that acts on the states `χ ⊗ 1` as the operator `K` of the matter has `K` as
reduced operator. -/
theorem reduced_eq_of {H : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D))}
    {K : Module.End 𝕜 (⨂[𝕜] v, MM v)}
    (h : ∀ χ, (removal T hT hρ).conjAlgEquiv 𝕜 H (constant χ) = constant (K χ)) :
    reduced T hT hρ H = K :=
  LinearMap.ext fun χ ↦ (congrArg (value 1) (h χ)).trans (value_constant _ _)

theorem reduced_eq_of_rTensor {H : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D))}
    {K : Module.End 𝕜 (⨂[𝕜] v, MM v)}
    (h : (removal T hT hρ).conjAlgEquiv 𝕜 H = K.rTensor _) : reduced T hT hρ H = K :=
  reduced_eq_of T hT hρ fun χ ↦ by rw [h, constant_apply, LinearMap.rTensor_tmul]; rfl

/-- **A gauge-invariant Hamiltonian acts on the matter alone**: an operator `H` that commutes with
the gauge transformations trivial at the root satisfies `H Θ⁻¹(χ ⊗ 1) = Θ⁻¹(H_red χ ⊗ 1)` for
every state `χ` of the matter. Source: arXiv:1805.05190, `H` and `He`, lines 236–241. -/
theorem apply_removal_symm_constant
    {H : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D))}
    (hH : ∀ h : V → G, h T.root = 1 → Commute ((system Λ matter).gauge h : Module.End 𝕜 _) H)
    (χ : ⨂[𝕜] v, MM v) :
    H ((removal T hT hρ).symm (constant χ)) =
      (removal T hT hρ).symm (constant (reduced T hT hρ H χ)) := by
  obtain ⟨χ', hχ'⟩ := (forall_gauge_eq_iff T hT hρ (H ((removal T hT hρ).symm (constant χ)))).1
    fun h hh ↦ by
      rw [← Module.End.mul_apply, (hH h hh).eq, Module.End.mul_apply,
        (forall_gauge_eq_iff T hT hρ _).2 ⟨χ, LinearEquiv.apply_symm_apply _ _⟩ h hh]
  have h1 : reduced T hT hρ H χ = χ' :=
    (congrArg (value 1) hχ').trans (value_constant _ _)
  rw [h1, ← hχ', LinearEquiv.symm_apply_apply]

/-- The operator of the matter alone commutes with the global transformations. -/
theorem commute_gauge_reduced {H : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D))}
    (hH : ∀ h : V → G, Commute ((system Λ matter).gauge h : Module.End 𝕜 _) H) (g : G) :
    Commute ((matterSystem matter).gauge fun _ ↦ g : Module.End 𝕜 _) (reduced T hT hρ H) := by
  refine LinearMap.ext fun χ ↦ ?_
  have h1 := LinearMap.congr_fun (hH fun _ ↦ g).eq ((removal T hT hρ).symm (constant χ))
  rw [Module.End.mul_apply, Module.End.mul_apply, gauge_removal_symm_constant,
    apply_removal_symm_constant T hT hρ fun h _ ↦ hH h,
    apply_removal_symm_constant T hT hρ fun h _ ↦ hH h, gauge_removal_symm_constant] at h1
  have h2 := congrArg (value 1) ((removal T hT hρ).symm.injective h1)
  rwa [value_constant, value_constant] at h2

/-- On the physical space, seen as the space of the states of the matter without total charge, a
gauge-invariant Hamiltonian is its reduced operator. -/
theorem apply_physicalEquiv_symm
    {H : Module.End 𝕜 ((⨂[𝕜] v, MM v) ⊗[𝕜] (⨂[𝕜] _ : E, Space D))}
    (hH : ∀ h : V → G, Commute ((system Λ matter).gauge h : Module.End 𝕜 _) H)
    (χ : globalInvariants matter) :
    H ((physicalEquiv T hT hρ).symm χ).1 =
      (removal T hT hρ).symm (constant (reduced T hT hρ H χ.1)) :=
  apply_removal_symm_constant T hT hρ (fun h _ ↦ hH h) χ.1

omit hT hρ

section Fermions

variable {V : Type*} [LinearOrder V] [Fintype V] {MM : V → Type*}
  [∀ v, AddCommGroup (MM v)] [∀ v, Module 𝕜 (MM v)] [∀ v, Module.Finite 𝕜 (MM v)]
  {Λ : Lattice V E} (T : Λ.SpanningTree) (hT : ∀ e, e ∈ T.links)
  {matter : ∀ v, Matter D (Module.End 𝕜 (MM v))}
  (hρ : ∀ v, IsRegularRep D (matter v).representation) (τ : ∀ v, Module.End 𝕜 (MM v))

/-- **The fermionic hopping terms lose their link variables**: `Θ (ψ†_x W(p) ψ_y) Θ⁻¹ = ψ†_x ψ_y`
for every path `p` from `x` to `y`, in particular `ψ†_n U_n ψ_{n+1} ↦ ψ†_n ψ_{n+1}` on an open
chain. Source: arXiv:1805.05190, `H`, line 236. -/
theorem conj_removal_fermionHopping (hτ : ∀ v, τ v ∈ (matter v).invariants) {x y : V}
    (p : Λ.Path x y) :
    (removal T hT hρ).conjAlgEquiv 𝕜 ((system Λ matter).fermionHopping τ p) =
      ((matterSystem matter).jwCreation τ x ⬝ᵥ (matterSystem matter).jwAnnihilation τ y).rTensor
        _ := by
  have h1 : (system Λ matter).jwCreation τ x =
      fun a ↦ ((matterSystem matter).jwCreation τ x a).rTensor (⨂[𝕜] _ : E, Space D) :=
    funext fun a ↦ GaugeSystem.tensor_jwCreation (ML := fun _ : E ↦ Space D) matter Λ _ τ x a
  have h2 : (system Λ matter).jwAnnihilation τ y =
      fun a ↦ ((matterSystem matter).jwAnnihilation τ y a).rTensor (⨂[𝕜] _ : E, Space D) :=
    funext fun a ↦ GaugeSystem.tensor_jwAnnihilation (ML := fun _ : E ↦ Space D) matter Λ _ τ y a
  rw [GaugeSystem.fermionHopping, h1, h2]
  exact conj_removal_contract T hT hρ p _ _
    (fun g ↦ (matterSystem matter).conj_gauge_jwCreation hτ g x)
    fun g ↦ (matterSystem matter).conj_gauge_jwAnnihilation hτ g y

end Fermions

end YangMills

end LGT

end
