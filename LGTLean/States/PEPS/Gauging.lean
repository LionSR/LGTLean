/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.GroupElementGauging
import LGTLean.States.PEPS.CopyTensor
import QICLean.Representation.Permutation.PermutationRepresentation

/-!
# Gauging a projected entangled pair state

Let `ψ(A)` be the projected entangled pair state of vertex tensors `A_v` with virtual alphabets
`D_e` and identity bonds, and let the matter at `v` transform by matrices `Q_v(g)` of a finite
group `G`. Haegeman, Van Acoleyen, Schuch, Cirac and Verstraete write the gauged state `G ψ(A)` as
a projected entangled pair state `Ψ(B)` with virtual alphabets `D_e × G`, vertex tensors

`B_v = |G|⁻¹ Σ_g Q_v(g) A_v ⊗ (|g⟩ on every virtual leg at v)`

and link tensors `B_e(τ) = 1_{D_e} ⊗ Σ_{x,y} [τ = y x⁻¹] |x)(y|`, the label `y` at the source of
the link and `x` at its target. This file proves:

* `Ψ(B) = G ψ(A)`, first on coefficients (`LGT.PEPS.gpeps_gaugedVertex`) and then as an equation
  of vectors with the gauging map `LGT.GroupElement.gaugingMap` of the matter spaces `ℂ[P_v]`
  (`LGT.PEPS.gaugingMap_peps`); this needs no symmetry of `A`;
* if `A` satisfies the intertwining condition `Q_v(g) A_v = (V(g) on the virtual legs) A_v`
  (`eq:intertwiner`), then `B_v` and `B_e` are invariant under `V(g) ⊗ R'(g)` on the virtual
  legs, with `R'` the right regular representation (`LGT.PEPS.gaugedVertex_invariant`,
  `LGT.PEPS.gaugedLink_invariant`).

The contraction of the vertex tensors, a copy of one group element to all virtual legs at a vertex
tensored with a tensor on the alphabets `D_e`, is `LGT.PEPS.network_copyProd`, the product form of
`LGT.PEPS.network_copy`.

## Conventions

The library transforms a link by the left translation at its source and the right translation at
its target, and the gauged state has link configuration `k(src e) k(dst e)⁻¹`
(`LGT.GroupElement.gaugingMap_eq_sum`); the source's `|g_{v_{e-}} g_{v_{e+}}^{-1}⟩` is its form
with every link reversed. Correspondingly the link tensor here is `Σ [τ = y x⁻¹] |x)(y|` with `y`
at the source, the source's `Σ |g_- g_+⁻¹⟩ ⊗ |g_-)(g_+|` with the link reversed. The intertwining
condition `eq:intertwiner` is written as in `LGT.PEPS.gaugeOp_gpeps` and
`LGT.PEPS.network_one_global_invariant`: `Q_v(g)` on the matter equals `gaugeAction Wh Wt g` on the
virtual legs, `Wh_e(g)` acting (by its transpose) on the legs at the targets of the links and
`Wt_e(g)` on those at their sources; the source's single `V_e(g)` on both ends of a bond is the
case `Wh_e(g) Wt_e(g) = 1`, which is what the invariance of `B_e` uses. As in the source, the right
regular representation acts by `R'(g)` on the legs where the links arrive and by `R'(g⁻¹)` on those
where they leave.

**Scope restriction (finite gauge group):** the source allows a compact group, for which the
virtual spaces `ℂ[G]` are infinite dimensional; only finite groups are treated. Recorded in
`docs/paper-gaps/hvscv15_gauging_normalization.tex`. The normalization `|G|⁻¹` of `B_v` is the
normalized counting measure, and with it `Ψ(B) = G ψ(A)` holds with no further factor.

Source: arXiv:1407.1025v2, lines 145–188: the PEPS (`eq:tensor`, lines 146–150), the intertwining
condition (`eq:intertwiner`, lines 152–154), the gauged tensors `B_v`, `B_e` and `Ψ(B) = G ψ(A)`
(lines 173–181), and their virtual invariance (lines 182–188).

## Main definitions

* `LGT.PEPS.copyProdTensor` — a copy of one label to all virtual legs, tensored with a tensor on
  the remaining alphabets.
* `LGT.PEPS.rightRegular` — the right regular representation `R'(g)|h⟩ = |h g⁻¹⟩`.
* `LGT.PEPS.leftRegular` — the left regular representation `L(g)|h⟩ = |g h⟩`.
* `LGT.PEPS.linkCopy`, `LGT.PEPS.gaugedLink` — the link tensor `B_e`.
* `LGT.PEPS.gaugedVertex` — the vertex tensor `B_v`.

## Main results

* `LGT.PEPS.network_copyProd` — the contraction of copy-product tensors.
* `LGT.PEPS.gpeps_gaugedVertex` — the coefficients of `Ψ(B)`.
* `LGT.PEPS.gaugingMap_peps` — `Ψ(B) = G ψ(A)`.
* `LGT.PEPS.gaugedVertex_invariant`, `LGT.PEPS.gaugedLink_invariant` — the virtual invariance of
  `B_v` and `B_e` under `V ⊗ R'`.
-/

open TNLean.Network.DependentBondNetwork
open scoped Kronecker TensorProduct
open ManyBody

namespace LGT

namespace PEPS

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E) (D : E → Type*) [∀ e, Fintype (D e)] {P : V → Type*}

/-! ### Copy-product tensors -/

section CopyProd

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The copy-product tensor: `B_v(η, s) = Σ_x [every leg of η carries x] a_v(x, η_D, s)`, with
virtual alphabets `D_e × X` and `η_D` the `D`-labels of `η`. -/
noncomputable def copyProdTensor
    (a : (v : V) → X → LocalConfig Λ.src Λ.dst D v → P v → ℂ) (v : V)
    (η : LocalConfig Λ.src Λ.dst (fun e ↦ D e × X) v) (s : P v) : ℂ :=
  ∑ x, if ∀ p, (η p).2 = x then a v x (fun p ↦ (η p).1) s else 0

/-- Endpoint labels in a product alphabet, as a pair of endpoint labels. -/
def endpointProdEquiv :
    EndpointConfig (fun e ↦ D e × X) ≃ EndpointConfig D × EndpointConfig (fun _ : E ↦ X) where
  toFun β := (fun p ↦ (β p).1, fun p ↦ (β p).2)
  invFun q p := (q.1 p, q.2 p)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The contraction of copy-product tensors** is a sum over labellings `r` of the vertices of
the contractions with the tensors `a_v(r v)`, weighted by the link matrices `C_e`. -/
theorem network_copyProd (a : (v : V) → X → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (M : (e : E) → Matrix (D e) (D e) ℂ) (C : E → Matrix X X ℂ) (σ : (v : V) → P v) :
    network Λ.src Λ.dst (fun e ↦ D e × X) (copyProdTensor Λ D a) (fun e ↦ M e ⊗ₖ C e) σ =
      ∑ r : V → X, (∏ e, C e (r (Λ.dst e)) (r (Λ.src e))) *
        network Λ.src Λ.dst D (fun v ↦ a v (r v)) M σ := by
  unfold network copyProdTensor
  simp_rw [Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [Finset.prod_ite_zero, Finset.mem_univ, true_implies, mul_ite, mul_zero]
  rw [← (endpointProdEquiv D).symm.sum_comp, Fintype.sum_prod_type]
  have key : ∀ (β : EndpointConfig D) (ζ : EndpointConfig (fun _ : E ↦ X)),
      (∀ v, ∀ p : IncidentEndpoint Λ.src Λ.dst v,
        (endpointSiteEquiv Λ.src Λ.dst (fun e ↦ D e × X) ((endpointProdEquiv D).symm (β, ζ))
          v p).2 = r v) ↔ ζ = fun p ↦ r (endpointVertex Λ.src Λ.dst p) := by
    intro β ζ
    constructor
    · intro h
      funext p
      exact h _ ⟨p, rfl⟩
    · rintro rfl v p
      change r (endpointVertex Λ.src Λ.dst p.val) = r v
      rw [p.property]
  simp_rw [key, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp only [bondWeight, Matrix.kroneckerMap_apply, Finset.prod_mul_distrib]
  exact (mul_right_comm _ _ _).trans (mul_comm _ _)

end CopyProd

/-! ### The gauged tensors -/

variable [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)] {G : Type*} [Group G] [Fintype G]
  [DecidableEq G]

variable (G) in
/-- The right regular representation `R'(g)|h⟩ = |h g⁻¹⟩` of `G` on `ℂ[G]`, as permutation
matrices. Source: arXiv:1407.1025v2, line 186 (`R'_e(g)`, the right group action on `𝕍'_e`). -/
abbrev rightRegular : G →* Matrix G G ℂ :=
  PermutationRepresentation.permOp
    ((MulAction.toPermHom Gᵐᵒᵖ G).comp (MulEquiv.inv' G).toMonoidHom)

theorem rightRegular_apply (g x y : G) : rightRegular G g x y = if x = y * g⁻¹ then 1 else 0 := by
  rw [PermutationRepresentation.permOp_apply_apply]
  simp [MulEquiv.inv', eq_comm]

theorem rightRegular_apply' (g x y : G) : rightRegular G g x y = if y = x * g then 1 else 0 := by
  rw [rightRegular_apply]
  exact if_congr (eq_mul_inv_iff_mul_eq.trans eq_comm) rfl rfl

variable (G) in
/-- The left regular representation `L(g)|h⟩ = |g h⟩` of `G` on `ℂ[G]`, as permutation matrices.
Source: arXiv:2410.18947, line 516 (`L_g`). -/
abbrev leftRegular : G →* Matrix G G ℂ :=
  PermutationRepresentation.permOp (MulAction.toPermHom G G)

theorem leftRegular_apply (g x y : G) : leftRegular G g x y = if x = g * y then 1 else 0 := by
  rw [PermutationRepresentation.permOp_apply_apply]
  simp [eq_comm]

omit [Fintype G] in
/-- The link part `C(τ) = Σ_{x,y} [τ = y x⁻¹] |x)(y|` of the gauged link tensor: the row `x` is
the label at the target of the link, the column `y` that at its source. -/
def linkCopy (τ : G) : Matrix G G ℂ :=
  Matrix.of fun x y ↦ if τ = y * x⁻¹ then 1 else 0

variable [∀ e, DecidableEq (D e)]

variable (G) in
/-- **The gauged link tensor** `B_e(τ) = 1_{D_e} ⊗ C(τ)`, on the virtual alphabet `D_e × G`.
Source: arXiv:1407.1025v2, lines 177–179, with the link reversed (module docstring). -/
noncomputable def gaugedLink (e : E) (τ : G) : Matrix (D e × G) (D e × G) ℂ :=
  (1 : Matrix (D e) (D e) ℂ) ⊗ₖ linkCopy τ

/-- **The gauged vertex tensor** `B_v = |G|⁻¹ Σ_g Q_v(g) A_v ⊗ (|g⟩ on every virtual leg)`, on the
virtual alphabets `D_e × G`. Source: arXiv:1407.1025v2, lines 173–176. -/
noncomputable def gaugedVertex (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (Q : (v : V) → G →* Matrix (P v) (P v) ℂ) :
    (v : V) → LocalConfig Λ.src Λ.dst (fun e ↦ D e × G) v → P v → ℂ :=
  copyProdTensor Λ D fun v g η s ↦ (Fintype.card G : ℂ)⁻¹ * ∑ s', Q v g s s' * A v η s'

/-- **The coefficients of the gauged state**:
`⟨σ, τ | Ψ(B)⟩ = |G|^{-|V|} Σ_k [τ_e = k(src e) k(dst e)⁻¹ ∀ e] ⟨σ | ⊗_v Q_v(k_v) | ψ(A)⟩`, the
coefficients of `G ψ(A)` (`LGT.GroupElement.gaugingMap_eq_sum`). Source: arXiv:1407.1025v2,
lines 173–181. -/
theorem gpeps_gaugedVertex (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (Q : (v : V) → G →* Matrix (P v) (P v) ℂ) (σ : (v : V) → P v) (τ : E → G) :
    gpeps Λ (fun e ↦ D e × G) (gaugedVertex Λ D A Q) (gaugedLink D G) σ τ =
      (Fintype.card G : ℂ)⁻¹ ^ Fintype.card V * ∑ k : V → G,
        if ∀ e, τ e = k (Λ.src e) * (k (Λ.dst e))⁻¹ then
          ∑ σ', (∏ v, Q v (k v) (σ v) (σ' v)) * network Λ.src Λ.dst D A (fun _ ↦ 1) σ'
        else 0 := by
  rw [gpeps_eq_network]
  unfold gaugedVertex gaugedLink
  rw [network_copyProd, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [linkCopy, Matrix.of_apply]
  rw [Finset.prod_boole]
  simp only [Finset.mem_univ, true_implies]
  split_ifs with h
  · rw [one_mul]
    have := network_physicalMap Λ D A (fun _ ↦ 1)
      (fun v ↦ (Fintype.card G : ℂ)⁻¹ • Q v (k v)) σ
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' _ ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc]
  · rw [zero_mul, mul_zero]

/-! ### `Ψ(B) = G ψ(A)` -/

section Gauging

variable {n : Type*} [Fintype n] [DecidableEq n] {ρ : G →* Matrix n n ℂ}
  (matter : ∀ v, Matter ρ (Module.End ℂ (P v →₀ ℂ)))

omit [Fintype G] [DecidableEq G] in
/-- The matter part of a gauge transformation on a basis state, when the charge at every vertex
acts by the matrices `Q_v`. -/
theorem matterGauge_basisVec (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (hQ : ∀ v g s', ((matter v).charge g : Module.End ℂ (P v →₀ ℂ)) (Finsupp.single s' 1) =
      ∑ s, Q v g s s' • Finsupp.single s 1) (k : V → G) (σ' : (v : V) → P v) :
    GroupElement.matterGauge matter k (basisVec ℂ σ') =
      ∑ σ, (∏ v, Q v (k v) (σ v) (σ' v)) • basisVec ℂ σ := by
  rw [basisVec, GroupElement.matterGauge_tprod]
  simp only [hQ, MultilinearMap.map_sum, MultilinearMap.map_smul_univ]
  rfl

/-- **The gauged projected entangled pair state is the gauged state**, `Ψ(B) = G ψ(A)`: with
matter spaces `ℂ[P_v]` whose charges act by the matrices `Q_v`, the gauging map sends the
matter state `ψ(A) = Σ_σ ⟨σ|ψ(A)⟩ |σ⟩` to the state with coefficients `⟨σ, τ | Ψ(B)⟩`. No symmetry
of `A` is needed. Source: arXiv:1407.1025v2, lines 173–181. -/
theorem gaugingMap_peps [Invertible (Fintype.card G : ℂ)]
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (hQ : ∀ v g s', ((matter v).charge g : Module.End ℂ (P v →₀ ℂ)) (Finsupp.single s' 1) =
      ∑ s, Q v g s s' • Finsupp.single s 1) :
    GroupElement.gaugingMap matter Λ
        (∑ σ, network Λ.src Λ.dst D A (fun _ ↦ 1) σ • basisVec ℂ σ) =
      ∑ σ, ∑ τ : E → G, gpeps Λ (fun e ↦ D e × G) (gaugedVertex Λ D A Q) (gaugedLink D G) σ τ •
        (basisVec ℂ σ ⊗ₜ[ℂ] basisVec ℂ τ) := by
  simp only [map_sum, map_smul, GroupElement.gaugingMap_eq_sum,
    matterGauge_basisVec matter Q hQ, gpeps_gaugedVertex, invOf_eq_inv]
  simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul', Finset.smul_sum, smul_smul,
    Finset.mul_sum, mul_ite, mul_zero, ite_smul, zero_smul, Finset.sum_smul]
  have hτ : ∀ (k : V → G) (τ : E → G), (∀ e, τ e = k (Λ.src e) * (k (Λ.dst e))⁻¹) ↔
      τ = GroupElement.gaugeAct (Λ := Λ) k 1 := fun k τ ↦ by
    rw [funext_iff]
    simp [GroupElement.gaugeAct]
  simp only [hτ]
  conv_rhs =>
    enter [2, σ]
    rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, k]
    rw [Finset.sum_comm]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun σ' _ ↦ ?_
  congr 2
  ring

end Gauging

/-! ### Virtual invariance -/

omit [Fintype V] [DecidableEq E] [∀ e, Fintype (D e)] [Group G] [Fintype G] [DecidableEq G]
  [∀ e, DecidableEq (D e)] in
/-- The action on product virtual legs is the product of the actions on the two factors. -/
theorem gaugeAction_kronecker {X : Type*}
    (Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ) (Rh Rt : G → Matrix X X ℂ) (g : G) (v : V)
    (η η' : LocalConfig Λ.src Λ.dst (fun e ↦ D e × X) v) :
    gaugeAction Λ (fun e ↦ D e × X) (fun e g ↦ Wh e g ⊗ₖ Rh g) (fun e g ↦ Wt e g ⊗ₖ Rt g) g v
        η η' =
      gaugeAction Λ D Wh Wt g v (fun p ↦ (η p).1) (fun p ↦ (η' p).1) *
        gaugeAction Λ (fun _ : E ↦ X) (fun _ ↦ Rh) (fun _ ↦ Rt) g v (fun p ↦ (η p).2)
          (fun p ↦ (η' p).2) := by
  unfold gaugeAction endpointAction
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  split_ifs <;> simp

omit [DecidableEq E] [Fintype V] in
/-- The right regular representation on the virtual legs at a vertex, `R'(g)` on the legs at
the targets of the links and `R'(g⁻¹)` on those at their sources, moves every label `x` to
`x g⁻¹`. -/
theorem gaugeAction_rightRegular (g : G) (v : V)
    (ζ ζ' : LocalConfig Λ.src Λ.dst (fun _ : E ↦ G) v) :
    gaugeAction Λ (fun _ : E ↦ G) (fun _ ↦ rightRegular G) (fun _ g ↦ rightRegular G g⁻¹) g v
        ζ ζ' =
      if ∀ p, ζ' p = ζ p * g⁻¹ then 1 else 0 := by
  have h : (if ∀ p, ζ' p = ζ p * g⁻¹ then (1 : ℂ) else 0) =
      ∏ p, if ζ' p = ζ p * g⁻¹ then 1 else 0 := by
    rw [Finset.prod_boole]
    simp
  rw [h]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  by_cases hp : p.val.2 = true
  · simp only [hp, ite_true, rightRegular_apply]
  · simp only [hp, Bool.false_eq_true, ite_false, rightRegular_apply, inv_inv]
    congr 1
    exact propext ⟨fun h ↦ by rw [h, mul_inv_cancel_right],
      fun h ↦ by rw [h, inv_mul_cancel_right]⟩

omit [Fintype V] [∀ e, DecidableEq (D e)] in
/-- **Virtual invariance of the gauged vertex tensor**: if `A` satisfies the intertwining
condition `Q_v(g) A_v = gaugeAction Wh Wt g A_v` (`eq:intertwiner`), then `B_v` is invariant under
`V(g) ⊗ R'(g)` on its virtual legs: `Wh(g) ⊗ R'(g)` on the legs at the targets of the links and
`Wt(g) ⊗ R'(g⁻¹)` on those at their sources. Source: arXiv:1407.1025v2, lines 182–184. -/
theorem gaugedVertex_invariant (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (Q : (v : V) → G →* Matrix (P v) (P v) ℂ) {Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ}
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s)
    (g : G) (v : V) (η : LocalConfig Λ.src Λ.dst (fun e ↦ D e × G) v) (s : P v) :
    ∑ η', gaugeAction Λ (fun e ↦ D e × G) (fun e g ↦ Wh e g ⊗ₖ rightRegular G g)
        (fun e g ↦ Wt e g ⊗ₖ rightRegular G g⁻¹) g v η η' * gaugedVertex Λ D A Q v η' s =
      gaugedVertex Λ D A Q v η s := by
  let e : LocalConfig Λ.src Λ.dst (fun e ↦ D e × G) v ≃
      LocalConfig Λ.src Λ.dst D v × LocalConfig Λ.src Λ.dst (fun _ : E ↦ G) v :=
    { toFun η := (fun p ↦ (η p).1, fun p ↦ (η p).2)
      invFun q p := (q.1 p, q.2 p)
      left_inv _ := rfl
      right_inv _ := rfl }
  set ηD : LocalConfig Λ.src Λ.dst D v := fun p ↦ (η p).1
  set ζ₀ : LocalConfig Λ.src Λ.dst (fun _ : E ↦ G) v := fun p ↦ (η p).2 * g⁻¹
  set F : G → LocalConfig Λ.src Λ.dst D v → ℂ :=
    fun x ξ ↦ (Fintype.card G : ℂ)⁻¹ * ∑ s', Q v x s s' * A v ξ s'
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp only [gaugeAction_kronecker, gaugeAction_rightRegular]
  change ∑ ξ : LocalConfig Λ.src Λ.dst D v, ∑ ζ : LocalConfig Λ.src Λ.dst (fun _ : E ↦ G) v,
      gaugeAction Λ D Wh Wt g v ηD ξ * (if ∀ p, ζ p = (η p).2 * g⁻¹ then 1 else 0) *
        gaugedVertex Λ D A Q v (e.symm (ξ, ζ)) s = _
  -- The `G`-labels are summed out: they are `(η p).2 g⁻¹`.
  have hζ : ∀ ζ : LocalConfig Λ.src Λ.dst (fun _ : E ↦ G) v,
      (∀ p, ζ p = (η p).2 * g⁻¹) ↔ ζ = ζ₀ := fun ζ ↦ funext_iff.symm
  simp only [hζ, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hV : ∀ ξ, gaugedVertex Λ D A Q v (e.symm (ξ, ζ₀)) s =
      ∑ x, if ∀ p, (η p).2 = x * g then F x ξ else 0 := by
    intro ξ
    refine Finset.sum_congr rfl fun x _ ↦ if_congr (forall_congr' fun p ↦ ?_) rfl rfl
    exact mul_inv_eq_iff_eq_mul
  -- The intertwining condition moves the virtual action into `Q_v(g)`.
  have hint : ∀ x : G, ∑ ξ, gaugeAction Λ D Wh Wt g v ηD ξ * F x ξ = F (x * g) ηD := by
    intro x
    calc ∑ ξ, gaugeAction Λ D Wh Wt g v ηD ξ * F x ξ
        = (Fintype.card G : ℂ)⁻¹ * ∑ s', Q v x s s' *
            ∑ ξ, gaugeAction Λ D Wh Wt g v ηD ξ * A v ξ s' := by
          simp only [F, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          ring
      _ = (Fintype.card G : ℂ)⁻¹ * ∑ s', Q v x s s' * ∑ s'', Q v g s' s'' * A v ηD s'' := by
          simp only [hA]
      _ = F (x * g) ηD := by
          simp only [F, map_mul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
          ring
  simp only [hV, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [gaugedVertex, copyProdTensor]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun x ↦ ?_
  simp only [Equiv.coe_mulRight]
  by_cases h : ∀ p, (η p).2 = x * g
  · simp only [h, implies_true, ite_true]
    exact hint x
  · simp only [h, ite_false, mul_zero, Finset.sum_const_zero]

omit [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [∀ e, Fintype (D e)] in
/-- **Virtual invariance of the gauged link tensor**: if the matrices of the two ends of a bond
are inverse, `Wh_e(g) Wt_e(g) = 1`, then `(Wh_e(g) ⊗ R'(g)) B_e(τ) (Wt_e(g) ⊗ R'(g⁻¹)) = B_e(τ)`.
Source: arXiv:1407.1025v2, lines 185–186. -/
theorem gaugedLink_invariant [∀ e, Fintype (D e)] {Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ}
    (hW : ∀ e g, Wh e g * Wt e g = 1) (e : E) (g τ : G) :
    (Wh e g ⊗ₖ rightRegular G g) * gaugedLink D G e τ * (Wt e g ⊗ₖ rightRegular G g⁻¹) =
      gaugedLink D G e τ := by
  rw [gaugedLink, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, hW]
  congr 1
  ext x y
  have h1 : ∀ z, (rightRegular G g * linkCopy τ) x z = linkCopy τ (x * g) z := fun z ↦ by
    simp only [Matrix.mul_apply, rightRegular_apply', ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Matrix.mul_apply]
  simp only [h1]
  simp only [rightRegular_apply, inv_inv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, linkCopy, Matrix.of_apply]
  simp [mul_assoc]

end PEPS

end LGT
