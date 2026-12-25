/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.TensorSystem
import LGTLean.Rep.Basic
import LGTLean.States.PEPS.GaugeInvariance

/-!
# Gauge-invariant projected entangled pair states with untruncated physical spaces

The gauge-invariant projected entangled pair states of Zohar and Burrello (arXiv:1511.08426)
contract finitely many virtual states, those of the maximally entangled bond states
`D^{-1/2} Σ |j m⟩|j m⟩` (lines 270–290), while the matter and the gauge field of a compact group
live in infinite-dimensional spaces. This file states the construction and its gauge invariance for
such spaces: the matter space `MM v` of every vertex and the link space `ML e` are arbitrary
modules, a vertex tensor is a family of vectors of `MM v` labelled by the virtual legs at `v`, a
link tensor a family of vectors of `ML e` labelled by its two virtual legs, and the state is the
vector

`Σ_β (⨂_v A_v(β|_v)) ⊗ (⨂_e B_e(β(e, head), β(e, tail)))`  (`LGT.PEPS.tensorState`)

of `(⨂ v, MM v) ⊗ (⨂ e, ML e)`, the space of `LGT.GaugeSystem.tensor`. If the tensors satisfy the
source's local conditions `eqsym1` and `eqsym2`, the state is fixed by every gauge transformation of
that gauge system (`LGT.PEPS.tensorState_mem_physical`). No truncation of the link space enters,
and nothing is assumed about the group.

The proof reduces to the statement for coefficients, `LGT.PEPS.applyProduct_gpeps`: the state is the
image of the universal state whose physical legs are copies of the virtual ones
(`LGT.PEPS.tensorState_eq_sum`), and the local conditions say that operators on the physical spaces
act on the image as matrices on those copies.

Source: Zohar and Burrello, arXiv:1511.08426, `eqsym1` (lines 306–311), `eqsym2` (lines 403–411) and
lines 341–432.

## Main definitions

* `LGT.PEPS.tensorState` — the state as a vector of the tensor product.

## Main results

* `LGT.PEPS.map_tensorState` — invariance under products of operators on the sites and links.
* `LGT.PEPS.gauge_tensorState`, `LGT.PEPS.tensorState_mem_physical` — **gauge invariance**.
-/

open TNLean.Network.DependentBondNetwork
open scoped Matrix TensorProduct

namespace LGT

namespace PEPS

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E) (D : E → Type*) [∀ e, Fintype (D e)]
  {MM : V → Type*} {ML : E → Type*} [∀ v, AddCommGroup (MM v)] [∀ v, Module ℂ (MM v)]
  [∀ e, AddCommGroup (ML e)] [∀ e, Module ℂ (ML e)]

/-- **The projected entangled pair state as a vector** of the tensor product of the matter and link
spaces: `Σ_β (⨂_v A_v(β|_v)) ⊗ (⨂_e B_e(β(e, head), β(e, tail)))`, the sum over the virtual
configurations. Source: arXiv:1511.08426, lines 382–390. -/
noncomputable def tensorState (A : (v : V) → LocalConfig Λ.src Λ.dst D v → MM v)
    (B : (e : E) → D e → D e → ML e) : (⨂[ℂ] v, MM v) ⊗[ℂ] (⨂[ℂ] e, ML e) :=
  ∑ β : EndpointConfig D,
    PiTensorProduct.tprod ℂ (fun v ↦ A v (endpointSiteEquiv Λ.src Λ.dst D β v)) ⊗ₜ[ℂ]
      PiTensorProduct.tprod ℂ (fun e ↦ B e (β (e, true)) (β (e, false)))

variable [∀ e, DecidableEq (D e)]

/-- The coefficients of the universal state: the physical leg of a vertex is a copy of its virtual
legs, and that of a link a copy of its two virtual legs. -/
noncomputable def universalCoeff (σ : (v : V) → LocalConfig Λ.src Λ.dst D v)
    (τ : (e : E) → D e × D e) : ℂ :=
  gpeps Λ D (fun _ η s ↦ if η = s then 1 else 0) (fun _ t ↦ Matrix.single t.1 t.2 1) σ τ

/-- The state is the image of the universal state under the vertex and link tensors. -/
theorem tensorState_eq_sum (A : (v : V) → LocalConfig Λ.src Λ.dst D v → MM v)
    (B : (e : E) → D e → D e → ML e) :
    tensorState Λ D A B = ∑ σ, ∑ τ, universalCoeff Λ D σ τ •
      (PiTensorProduct.tprod ℂ (fun v ↦ A v (σ v)) ⊗ₜ[ℂ]
        PiTensorProduct.tprod ℂ (fun e ↦ B e (τ e).1 (τ e).2)) := by
  have hσ : ∀ (β : EndpointConfig D) (σ : (v : V) → LocalConfig Λ.src Λ.dst D v),
      (∏ v, if endpointSiteEquiv Λ.src Λ.dst D β v = σ v then (1 : ℂ) else 0) =
        if endpointSiteEquiv Λ.src Λ.dst D β = σ then 1 else 0 := fun β σ ↦ by
    simp only [Finset.prod_ite_zero, Finset.mem_univ, true_implies, Finset.prod_const_one,
      funext_iff]
  have hτ : ∀ (β : EndpointConfig D) (τ : (e : E) → D e × D e),
      bondWeight D (fun e ↦ Matrix.single (τ e).1 (τ e).2 (1 : ℂ)) β =
        if endpointPairEquiv D β = τ then 1 else 0 := fun β τ ↦ by
    simp only [bondWeight, Matrix.single_apply, Finset.prod_ite_zero, Finset.mem_univ,
      true_implies, Finset.prod_const_one, funext_iff, endpointPairEquiv_apply, Prod.ext_iff,
      eq_comm]
  simp only [universalCoeff, gpeps, contraction_eq_network, network, hσ, hτ, Finset.sum_smul]
  rw [Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_eq_single (endpointSiteEquiv Λ.src Λ.dst D β),
    Finset.sum_eq_single (endpointPairEquiv D β)]
  · simp
  · intro τ _ h; simp [Ne.symm h]
  · simp
  · intro σ _ h; simp [Ne.symm h]
  · simp

/-- On the universal state, matrices on the copies of the virtual legs cancel: the matrix that
transforms the legs at the vertices is inverse to the one on the links. -/
theorem applyProduct_universalCoeff {Xh Yh Xt Yt : (e : E) → Matrix (D e) (D e) ℂ}
    (hh : ∀ e, Yh e * Xh e = 1) (ht : ∀ e, Xt e * Yt e = 1) :
    applyProduct (fun v ↦ (endpointAction Λ D Yh Yt v)ᵀ)
      (fun e ↦ Matrix.of fun p q : D e × D e ↦ Xh e q.1 p.1 * Xt e p.2 q.2)
      (universalCoeff Λ D) = universalCoeff Λ D := by
  refine applyProduct_gpeps (P := fun v ↦ LocalConfig Λ.src Λ.dst D v) (K := fun e ↦ D e × D e)
    Λ D (fun _ η s ↦ if η = s then 1 else 0) (fun _ t ↦ Matrix.single t.1 t.2 1)
    (fun v ↦ (endpointAction Λ D Yh Yt v)ᵀ)
    (fun e ↦ Matrix.of fun p q : D e × D e ↦ Xh e q.1 p.1 * Xt e p.2 q.2)
    (Xh := Xh) (Yh := Yh) (Xt := Xt) (Yt := Yt) hh ht (fun e τ ↦ ?_) fun v η s ↦ ?_
  · ext a b
    rw [Matrix.sum_apply, Fintype.sum_eq_single (a, b)]
    · simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]
    · rintro ⟨a', b'⟩ hne
      have : ¬ (a' = a ∧ b' = b) := fun h ↦ hne (Prod.ext h.1 h.2)
      simp [this]
  · simp

/-- **Invariance under products of operators** on the untruncated physical spaces: if
`W_e B_e(h, t) = Σ Xh(h, h') Xt(t', t) B_e(h', t')` on every link and `U_v A_v` is
`endpointAction Yh Yt` acting on the virtual legs, with `Yh Xh = 1` and `Xt Yt = 1`, then
`(⨂ U) ⊗ (⨂ W)` fixes the state. Source: arXiv:1511.08426, lines 414–432. -/
theorem map_tensorState (A : (v : V) → LocalConfig Λ.src Λ.dst D v → MM v)
    (B : (e : E) → D e → D e → ML e) (U : (v : V) → Module.End ℂ (MM v))
    (W : (e : E) → Module.End ℂ (ML e)) {Xh Yh Xt Yt : (e : E) → Matrix (D e) (D e) ℂ}
    (hh : ∀ e, Yh e * Xh e = 1) (ht : ∀ e, Xt e * Yt e = 1)
    (hB : ∀ e h t, W e (B e h t) = ∑ h', ∑ t', (Xh e h h' * Xt e t' t) • B e h' t')
    (hA : ∀ v η, U v (A v η) = ∑ η', endpointAction Λ D Yh Yt v η η' • A v η') :
    TensorProduct.map (PiTensorProduct.map U) (PiTensorProduct.map W) (tensorState Λ D A B) =
      tensorState Λ D A B := by
  let U' : (v : V) → Matrix (LocalConfig Λ.src Λ.dst D v) (LocalConfig Λ.src Λ.dst D v) ℂ :=
    fun v ↦ (endpointAction Λ D Yh Yt v)ᵀ
  let W' : (e : E) → Matrix (D e × D e) (D e × D e) ℂ :=
    fun e ↦ Matrix.of fun p q ↦ Xh e q.1 p.1 * Xt e p.2 q.2
  have huniv : applyProduct U' W' (universalCoeff Λ D) = universalCoeff Λ D :=
    applyProduct_universalCoeff Λ D hh ht
  have hU : ∀ σ : (v : V) → LocalConfig Λ.src Λ.dst D v,
      PiTensorProduct.tprod ℂ (fun v ↦ U v (A v (σ v))) =
        ∑ σ' : (v : V) → LocalConfig Λ.src Λ.dst D v, (∏ v, U' v (σ' v) (σ v)) •
          PiTensorProduct.tprod ℂ (fun v ↦ A v (σ' v)) := fun σ ↦ by
    simp only [hA, U', Matrix.transpose_apply]
    rw [MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun σ' _ ↦ MultilinearMap.map_smul_univ _ _ _
  have hW : ∀ τ : (e : E) → D e × D e,
      PiTensorProduct.tprod ℂ (fun e ↦ W e (B e (τ e).1 (τ e).2)) =
        ∑ τ' : (e : E) → D e × D e, (∏ e, W' e (τ' e) (τ e)) •
          PiTensorProduct.tprod ℂ (fun e ↦ B e (τ' e).1 (τ' e).2) := fun τ ↦ by
    have : ∀ e, W e (B e (τ e).1 (τ e).2) = ∑ p : D e × D e, W' e p (τ e) • B e p.1 p.2 :=
      fun e ↦ by rw [hB, Fintype.sum_prod_type]; rfl
    simp only [this]
    rw [MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun τ' _ ↦ MultilinearMap.map_smul_univ _ _ _
  let T := fun (σ : (v : V) → LocalConfig Λ.src Λ.dst D v) (τ : (e : E) → D e × D e) ↦
    PiTensorProduct.tprod ℂ (fun v ↦ A v (σ v)) ⊗ₜ[ℂ]
      PiTensorProduct.tprod ℂ (fun e ↦ B e (τ e).1 (τ e).2)
  have hT : ∀ σ τ, TensorProduct.map (PiTensorProduct.map U) (PiTensorProduct.map W) (T σ τ) =
      ∑ σ', ∑ τ', ((∏ v, U' v (σ' v) (σ v)) * ∏ e, W' e (τ' e) (τ e)) • T σ' τ' := fun σ τ ↦ by
    simp only [T, TensorProduct.map_tmul, PiTensorProduct.map_tprod, hU, hW,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul]
    exact Finset.sum_comm
  rw [tensorState_eq_sum]
  calc TensorProduct.map (PiTensorProduct.map U) (PiTensorProduct.map W)
        (∑ σ, ∑ τ, universalCoeff Λ D σ τ • T σ τ)
      = ∑ x : ((v : V) → LocalConfig Λ.src Λ.dst D v) × ((e : E) → D e × D e),
          ∑ y : ((v : V) → LocalConfig Λ.src Λ.dst D v) × ((e : E) → D e × D e),
            (((∏ v, U' v (y.1 v) (x.1 v)) * ∏ e, W' e (y.2 e) (x.2 e)) *
              universalCoeff Λ D x.1 x.2) • T y.1 y.2 := by
        simp only [map_sum, map_smul, hT, Finset.smul_sum, smul_smul, Fintype.sum_prod_type,
          mul_comm (universalCoeff Λ D _ _)]
    _ = ∑ σ, ∑ τ, applyProduct U' W' (universalCoeff Λ D) σ τ • T σ τ := by
        rw [Finset.sum_comm]
        simp only [applyProduct_apply, Finset.sum_smul, Fintype.sum_prod_type]
    _ = _ := by rw [huniv]

/-! ### Gauge transformations -/

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {R : G →* Matrix n n ℂ}

/-- **Gauge invariance of the state on untruncated physical spaces**: if the link tensors satisfy
`Θᴸ_g B = B Vt(g)` and `Θᴿ_g B = Vh(g) B` (`eqsym2`) and the vertex tensors satisfy
`Θ_g A = gaugeAction Wh Wt g A` (`eqsym1`), with `Wh(g) Vh(g) = 1` and `Vt(g) Wt(g) = 1`, then every
gauge transformation of the gauge system on `(⨂ v, MM v) ⊗ (⨂ e, ML e)` fixes the state. The link
spaces are not truncated and the group is arbitrary.
Source: arXiv:1511.08426, `Lsym` (lines 341–345) and lines 403–432. -/
theorem gauge_tensorState (link : ∀ e, GaugeLink R (Module.End ℂ (ML e)))
    (matter : ∀ v, Matter R (Module.End ℂ (MM v)))
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → MM v) (B : (e : E) → D e → D e → ML e)
    {Vt Wt Vh Wh : (e : E) → G → Matrix (D e) (D e) ℂ}
    (hVt : ∀ e g, Vt e g * Wt e g = 1) (hVh : ∀ e g, Wh e g * Vh e g = 1)
    (hL : ∀ e g h t, ((link e).left g : Module.End ℂ (ML e)) (B e h t) =
      ∑ t', Vt e g t' t • B e h t')
    (hR : ∀ e g h t, ((link e).right g : Module.End ℂ (ML e)) (B e h t) =
      ∑ h', Vh e g h h' • B e h' t)
    (hA : ∀ v g η, ((matter v).charge g : Module.End ℂ (MM v)) (A v η) =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' • A v η') (k : V → G) :
    ((GaugeSystem.tensor Λ link matter).gauge k : Module.End ℂ _) (tensorState Λ D A B) =
      tensorState Λ D A B := by
  refine Eq.trans ?_ (map_tensorState Λ D A B
    (fun v ↦ ((matter v).charge (k v) : Module.End ℂ (MM v)))
    (fun e ↦ ((link e).leftRight (k (Λ.src e), k (Λ.dst e)) : Module.End ℂ (ML e)))
    (Xh := fun e ↦ Vh e (k (Λ.dst e))) (Yh := fun e ↦ Wh e (k (Λ.dst e)))
    (Xt := fun e ↦ Vt e (k (Λ.src e))) (Yt := fun e ↦ Wt e (k (Λ.src e)))
    (fun e ↦ hVh _ _) (fun e ↦ hVt _ _) (fun e h t ↦ ?_) fun v η ↦ ?_)
  · simp only [tensorState, map_sum, GaugeSystem.tensor_gauge_tprod, TensorProduct.map_tmul,
      PiTensorProduct.map_tprod]
  · change ((link e).left _ : Module.End ℂ (ML e))
      (((link e).right _ : Module.End ℂ (ML e)) (B e h t)) = _
    simp only [hR, map_sum, map_smul, hL, Finset.smul_sum, smul_smul]
  · rw [hA, endpointAction_gauge]

/-- **The state lies in the gauge-invariant subspace** of the untruncated gauge theory.
Source: arXiv:1511.08426, `Lsym`, lines 341–345. -/
theorem tensorState_mem_physical (link : ∀ e, GaugeLink R (Module.End ℂ (ML e)))
    (matter : ∀ v, Matter R (Module.End ℂ (MM v)))
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → MM v) (B : (e : E) → D e → D e → ML e)
    {Vt Wt Vh Wh : (e : E) → G → Matrix (D e) (D e) ℂ}
    (hVt : ∀ e g, Vt e g * Wt e g = 1) (hVh : ∀ e g, Wh e g * Vh e g = 1)
    (hL : ∀ e g h t, ((link e).left g : Module.End ℂ (ML e)) (B e h t) =
      ∑ t', Vt e g t' t • B e h t')
    (hR : ∀ e g h t, ((link e).right g : Module.End ℂ (ML e)) (B e h t) =
      ∑ h', Vh e g h h' • B e h' t)
    (hA : ∀ v g η, ((matter v).charge g : Module.End ℂ (MM v)) (A v η) =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' • A v η') :
    tensorState Λ D A B ∈ (GaugeSystem.tensor Λ link matter).physical :=
  (GaugeSystem.mem_physical_iff _ _).2 fun k ↦
    gauge_tensorState Λ D link matter A B hVt hVh hL hR hA k

end PEPS

end LGT
