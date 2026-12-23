/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattice
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Matrix.Basic
import TNLean.Network.DependentBond.DependentBondNetwork

/-!
# Gauge-invariant projected entangled pair states

A gauge-invariant projected entangled pair state on a lattice has a tensor `A_v` at every vertex,
with a physical leg for the matter and one virtual leg for every link end at the vertex, and a
tensor `B_e` on every link, with a physical leg for the gauge field and two virtual legs. Its
coefficient on a matter configuration `σ` and a link configuration `τ` is the contraction of the
vertex tensors at `σ` with the matrices `B_e(τ_e)` on the links:
`⟨σ, τ | Ψ⟩ = Σ_β Π_e B_e(τ_e)_{β(e,head), β(e,tail)} Π_v A_v(β|_v, σ_v)`.
The contraction is that of TNLean (`TNLean.Network.DependentBondNetwork.network`), on the
directed multigraph of the lattice, with self-links and parallel links allowed.

The state is invariant under every gauge transformation as soon as the tensors satisfy the
local conditions of Zohar and Burrello:

* on a link, a transformation by `g` at the source end of the link (`Θᴸ_g`) moves into a matrix
  on the virtual leg at the source end, and one at the target end (`Θᴿ_g`) into a matrix on the
  virtual leg at the target end;
* at a vertex, the transformation of the matter by `g` moves into the inverse matrices on all
  the virtual legs at the vertex.

The proof is pure bookkeeping: the matrices that the links put on their virtual legs are
cancelled by those that the vertices put on the same legs. It needs no group structure on the
virtual matrices, no unitarity and no injectivity: only that the matrices on the two sides of
each virtual leg are inverse to each other. The core statement `LGT.PEPS.applyProduct_gpeps` is
stated for arbitrary operators on the sites and links, and the gauge statement is its special
case.

Sources: Zohar and Burrello, arXiv:1511.08426, `eqsym1` (lines 306–311), `eqsym2` (lines
403–411) and the verification at lines 414–432, on the square lattice; Blanik, Garre-Rubio,
Molnár, Pérez-García, Zohar and Cirac, arXiv:2410.18947, `eqB` (lines 447–455) and `eq:13`
(lines 482–483), with the remark at lines 484–486 that these are the conditions of Zohar and
Burrello. On an arbitrary lattice the sufficiency is the same computation; the sources state it
for the square lattice.

**Scope restriction (finite virtual and physical alphabets):** the contraction is a finite
sum, so the virtual, matter and link alphabets are finite. For compact groups this is the
truncated setting of arXiv:1511.08426 (lines 334, 439), in which the relations stay exact. See
`docs/paper-gaps/zb15_finite_alphabets.tex`.

## Main definitions

* `LGT.PEPS.gpeps` — the coefficients of the state.
* `LGT.PEPS.applyProduct` — a product of operators on the sites and links, on coefficients.
* `LGT.PEPS.endpointAction` — matrices on the virtual legs at a vertex.
* `LGT.PEPS.gaugeOp` — a gauge transformation.

## Main results

* `LGT.PEPS.network_physicalMap`, `LGT.PEPS.gpeps_edgeMap`, `LGT.PEPS.network_endpointAction`
  — operators on the physical legs move into the tensors, and matrices on the virtual legs at the
  vertices move onto the links.
* `LGT.PEPS.applyProduct_gpeps_eq` — operators on the sites and links move into the tensors.
* `LGT.PEPS.applyProduct_gpeps` — sufficiency of the local conditions, for arbitrary operators.
* `LGT.PEPS.gaugeOp_gpeps` — **gauge invariance** of the state under every gauge transformation.
-/

open TNLean.Network.DependentBondNetwork

namespace LGT

namespace PEPS

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E) (D : E → Type*) [∀ e, Fintype (D e)]
  {P : V → Type*} {K : E → Type*} [∀ v, Fintype (P v)] [∀ e, Fintype (K e)]

/-- The coefficients `⟨σ, τ | Ψ(A, B)⟩` of a gauge-invariant projected entangled pair state: the
contraction of the vertex tensors at the matter configuration `σ` with the link matrices at the
link configuration `τ`. The rows of `B e (τ e)` are labelled by the virtual leg at the target
of `e`. Source: arXiv:2410.18947, `eq:27` (lines 755–805); arXiv:1511.08426, lines 382–390. -/
noncomputable def gpeps (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (σ : (v : V) → P v) (τ : (e : E) → K e) : ℂ :=
  network Λ.src Λ.dst D A (fun e ↦ B e (τ e)) σ

/-- The product `(⊗_v U_v) ⊗ (⊗_e W_e)` of operators on the sites and the links, acting on the
coefficients of a state. -/
def applyProduct (U : (v : V) → Matrix (P v) (P v) ℂ) (W : (e : E) → Matrix (K e) (K e) ℂ)
    (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ) : ((v : V) → P v) → ((e : E) → K e) → ℂ :=
  fun σ τ ↦ ∑ σ', ∑ τ', (∏ v, U v (σ v) (σ' v)) * (∏ e, W e (τ e) (τ' e)) * Ψ σ' τ'

/-- Matrices on the virtual legs at a vertex: `Yh e` on every leg at the target of a link `e`,
acting by its transpose, and `Yt e` on every leg at the source of `e`. -/
def endpointAction (Yh Yt : (e : E) → Matrix (D e) (D e) ℂ) (v : V) :
    Matrix (LocalConfig Λ.src Λ.dst D v) (LocalConfig Λ.src Λ.dst D v) ℂ :=
  fun η η' ↦ ∏ p : IncidentEndpoint Λ.src Λ.dst v,
    if p.val.2 then Yh p.val.1 (η' p) (η p) else Yt p.val.1 (η p) (η' p)

omit [Fintype V] in
/-- Matrices on the virtual legs compose leg by leg; on the legs at the targets of the links the
order is reversed, since they act by their transposes. -/
theorem endpointAction_mul (Yh Yt Yh' Yt' : (e : E) → Matrix (D e) (D e) ℂ) (v : V) :
    endpointAction Λ D Yh Yt v * endpointAction Λ D Yh' Yt' v =
      endpointAction Λ D (fun e ↦ Yh' e * Yh e) (fun e ↦ Yt e * Yt' e) v := by
  ext η η''
  let F : (p : IncidentEndpoint Λ.src Λ.dst v) → D p.val.1 → ℂ := fun p x ↦
    (if p.val.2 then Yh p.val.1 x (η p) else Yt p.val.1 (η p) x) *
      if p.val.2 then Yh' p.val.1 (η'' p) x else Yt' p.val.1 x (η'' p)
  calc (endpointAction Λ D Yh Yt v * endpointAction Λ D Yh' Yt' v) η η''
      = ∑ j : LocalConfig Λ.src Λ.dst D v, ∏ p, F p (j p) := by
        simp only [Matrix.mul_apply, endpointAction, F, ← Finset.prod_mul_distrib]
    _ = ∏ p, ∑ x, F p x := (Fintype.prod_sum F).symm
    _ = _ := by
        unfold endpointAction
        refine Finset.prod_congr rfl fun p _ ↦ ?_
        simp only [F]
        split_ifs
        · simp only [Matrix.mul_apply, mul_comm]
        · simp only [Matrix.mul_apply]

/-- **Operators on the matter move into the vertex tensors.** -/
theorem network_physicalMap (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → Matrix (D e) (D e) ℂ) (U : (v : V) → Matrix (P v) (P v) ℂ)
    (σ : (v : V) → P v) :
    ∑ σ', (∏ v, U v (σ v) (σ' v)) * network Λ.src Λ.dst D A B σ' =
      network Λ.src Λ.dst D (fun v η s ↦ ∑ s', U v s s' * A v η s') B σ := by
  unfold network
  simp_rw [Finset.mul_sum, Fintype.prod_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
  rw [Finset.prod_mul_distrib]
  ring

omit [DecidableEq V] [∀ v, Fintype (P v)] in
/-- **Operators on the gauge field move into the link matrices.** -/
theorem gpeps_edgeMap (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (W : (e : E) → Matrix (K e) (K e) ℂ)
    (σ : (v : V) → P v) (τ : (e : E) → K e) :
    ∑ τ', (∏ e, W e (τ e) (τ' e)) * gpeps Λ D A B σ τ' =
      network Λ.src Λ.dst D A (fun e ↦ ∑ t, W e (τ e) t • B e t) σ := by
  unfold gpeps network bondWeight
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  simp_rw [← mul_assoc, ← Finset.prod_mul_distrib, ← Finset.sum_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Fintype.prod_sum]

omit [∀ v, Fintype (P v)] in
/-- **Matrices on the virtual legs at the vertices move onto the links.** If every vertex tensor
is transformed by `endpointAction Yh Yt`, the state is that of the original vertex tensors with
the link matrices `Yh e * B e * Yt e`. -/
theorem network_endpointAction (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → Matrix (D e) (D e) ℂ) (Yh Yt : (e : E) → Matrix (D e) (D e) ℂ)
    (σ : (v : V) → P v) :
    network Λ.src Λ.dst D (fun v η s ↦ ∑ η', endpointAction Λ D Yh Yt v η η' * A v η' s) B σ =
      network Λ.src Λ.dst D A (fun e ↦ Yh e * B e * Yt e) σ := by
  unfold network
  simp_rw [Fintype.prod_sum]
  simp_rw [← (endpointSiteEquiv Λ.src Λ.dst D).sum_comp, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β' _ ↦ ?_
  simp_rw [Finset.prod_mul_distrib, ← mul_assoc, ← Finset.sum_mul]
  congr 1
  have hprod : ∀ β : EndpointConfig D,
      ∏ v, endpointAction Λ D Yh Yt v (endpointSiteEquiv Λ.src Λ.dst D β v)
        (endpointSiteEquiv Λ.src Λ.dst D β' v) =
      ∏ e, Yt e (β (e, false)) (β' (e, false)) * Yh e (β' (e, true)) (β (e, true)) := by
    intro β
    unfold endpointAction
    simp only [endpointSiteEquiv_apply]
    rw [prod_incident_eq_prod_edge Λ.src Λ.dst
      (fun p ↦ if p.2 then Yh p.1 (β' p) (β p) else Yt p.1 (β p) (β' p))]
    simp
  simp_rw [hprod, bondWeight, ← Finset.prod_mul_distrib]
  rw [sum_endpoint_prod_eq_prod_sum D (fun e h t ↦
    B e h t * (Yt e t (β' (e, false)) * Yh e (β' (e, true)) h))]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
  ring

/-- **Operators on the sites and links move into the tensors**: `(⊗ U) ⊗ (⊗ W)` applied to the
state is the state of the tensors `U A` and `W B`, with the same virtual alphabets. In particular
local filtering does not increase the bond dimension. -/
theorem applyProduct_gpeps_eq (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (U : (v : V) → Matrix (P v) (P v) ℂ)
    (W : (e : E) → Matrix (K e) (K e) ℂ) :
    applyProduct U W (gpeps Λ D A B) =
      gpeps Λ D (fun v η s ↦ ∑ s', U v s s' * A v η s') (fun e t ↦ ∑ t', W e t t' • B e t') := by
  funext σ τ
  unfold applyProduct
  simp_rw [mul_assoc, ← Finset.mul_sum, gpeps_edgeMap, network_physicalMap]
  rfl

/-- **Sufficiency of the local conditions.** Let operators `U v` on the sites and `W e` on the
links be given. If on every link `Σ_τ' W_{ττ'} B(τ') = Xh B(τ) Xt`, and at every vertex `U`
acting on the matter is the same as `endpointAction Yh Yt` acting on the virtual legs, where
`Yh * Xh = 1` and `Xt * Yt = 1`, then the state is invariant under `(⊗ U) ⊗ (⊗ W)`.
Source: arXiv:1511.08426, lines 414–432, on the square lattice. -/
theorem applyProduct_gpeps [∀ e, DecidableEq (D e)]
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (U : (v : V) → Matrix (P v) (P v) ℂ)
    (W : (e : E) → Matrix (K e) (K e) ℂ) {Xh Yh Xt Yt : (e : E) → Matrix (D e) (D e) ℂ}
    (hh : ∀ e, Yh e * Xh e = 1) (ht : ∀ e, Xt e * Yt e = 1)
    (hB : ∀ e τ, ∑ τ', W e τ τ' • B e τ' = Xh e * B e τ * Xt e)
    (hA : ∀ v η s, ∑ s', U v s s' * A v η s' =
      ∑ η', endpointAction Λ D Yh Yt v η η' * A v η' s) :
    applyProduct U W (gpeps Λ D A B) = gpeps Λ D A B := by
  rw [applyProduct_gpeps_eq]
  funext σ τ
  unfold gpeps
  simp_rw [hB, hA, network_endpointAction]
  congr 1
  funext e
  rw [show Yh e * (Xh e * B e (τ e) * Xt e) * Yt e =
      (Yh e * Xh e) * B e (τ e) * (Xt e * Yt e) by simp only [Matrix.mul_assoc],
    hh, ht, Matrix.one_mul, Matrix.mul_one]

/-! ### Gauge transformations -/

variable [∀ e, DecidableEq (D e)] [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)]
  {G : Type*} [Group G]

/-- The action on the virtual legs at a vertex of matrices `Wh e g` at the targets and `Wt e g`
at the sources of the links, all at the same group element. -/
def gaugeAction (Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ) (g : G) (v : V) :
    Matrix (LocalConfig Λ.src Λ.dst D v) (LocalConfig Λ.src Λ.dst D v) ℂ :=
  endpointAction Λ D (fun e ↦ Wh e g) (fun e ↦ Wt e g) v

/-- The gauge transformation by `k : V → G` on the coefficients of a state: `Q v (k v)` on the
matter at `v`, and on a link `e` the left transformation by `k (src e)` and the right
transformation by `k (dst e)`. Source: arXiv:1511.08426, `GaussOp`, lines 393–400. -/
def gaugeOp (Q : (v : V) → G →* Matrix (P v) (P v) ℂ) (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ)
    (k : V → G) (Ψ : ((v : V) → P v) → ((e : E) → K e) → ℂ) :
    ((v : V) → P v) → ((e : E) → K e) → ℂ :=
  applyProduct (fun v ↦ Q v (k v)) (fun e ↦ Lk e (k (Λ.src e)) * Rk e (k (Λ.dst e))) Ψ

omit [Fintype V] [DecidableEq E] [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)] [Group G] in
/-- A gauge transformation acts at each vertex through the action at its own group element. -/
theorem endpointAction_gauge (Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ) (k : V → G) (v : V) :
    endpointAction Λ D (fun e ↦ Wh e (k (Λ.dst e))) (fun e ↦ Wt e (k (Λ.src e))) v =
      gaugeAction Λ D Wh Wt (k v) v := by
  funext η η'
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hp := p.property
  unfold endpointVertex at hp
  split_ifs at hp ⊢ <;> simp only [hp]

/-- **Gauge invariance of the state.** If the link matrices satisfy
`Θᴸ_g B = B Vt(g)` and `Θᴿ_g B = Vh(g) B` (`eqsym2`, `eqB`), and the vertex tensors satisfy
`Q_g A = gaugeAction Wh Wt g A` (`eqsym1`, `eq:13`) with `Wh(g) Vh(g) = 1` and
`Vt(g) Wt(g) = 1`, then the state is invariant under every gauge transformation.
Sources: arXiv:1511.08426, lines 403–432; arXiv:2410.18947, `eqB` and `eq:13`, lines 447–486. -/
theorem gaugeOp_gpeps (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {Vt Wt Vh Wh : (e : E) → G → Matrix (D e) (D e) ℂ}
    (hVt : ∀ e g, Vt e g * Wt e g = 1) (hVh : ∀ e g, Wh e g * Vh e g = 1)
    (hL : ∀ e g τ, ∑ τ', Lk e g τ τ' • B e τ' = B e τ * Vt e g)
    (hR : ∀ e g τ, ∑ τ', Rk e g τ τ' • B e τ' = Vh e g * B e τ)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s)
    (k : V → G) : gaugeOp Λ Q Lk Rk k (gpeps Λ D A B) = gpeps Λ D A B := by
  refine applyProduct_gpeps Λ D A B _ _ (Xh := fun e ↦ Vh e (k (Λ.dst e)))
    (Yh := fun e ↦ Wh e (k (Λ.dst e))) (Xt := fun e ↦ Vt e (k (Λ.src e)))
    (Yt := fun e ↦ Wt e (k (Λ.src e))) (fun e ↦ hVh _ _) (fun e ↦ hVt _ _) (fun e τ ↦ ?_)
    (fun v η s ↦ ?_)
  · calc ∑ τ', (Lk e (k (Λ.src e)) * Rk e (k (Λ.dst e))) τ τ' • B e τ'
        = ∑ τ'', Lk e (k (Λ.src e)) τ τ'' • ∑ τ', Rk e (k (Λ.dst e)) τ'' τ' • B e τ' := by
          simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
          exact Finset.sum_comm
      _ = Vh e (k (Λ.dst e)) * B e τ * Vt e (k (Λ.src e)) := by
          simp_rw [hR, ← Matrix.mul_smul, ← Matrix.mul_sum, hL, Matrix.mul_assoc]
  · rw [hA, endpointAction_gauge]

/-- **Invariance under the transformation at one vertex**: the local symmetry
`Û_v |Ψ⟩ = |Ψ⟩`. Source: arXiv:2410.18947, `eq:local-sym`, lines 337–347; arXiv:1511.08426,
`Lsym`, lines 341–345. -/
theorem gaugeOp_single_gpeps (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {Vt Wt Vh Wh : (e : E) → G → Matrix (D e) (D e) ℂ}
    (hVt : ∀ e g, Vt e g * Wt e g = 1) (hVh : ∀ e g, Wh e g * Vh e g = 1)
    (hL : ∀ e g τ, ∑ τ', Lk e g τ τ' • B e τ' = B e τ * Vt e g)
    (hR : ∀ e g τ, ∑ τ', Rk e g τ τ' • B e τ' = Vh e g * B e τ)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s) (v : V) (g : G) :
    gaugeOp Λ Q Lk Rk (Pi.mulSingle v g) (gpeps Λ D A B) = gpeps Λ D A B :=
  gaugeOp_gpeps Λ D A B Q Lk Rk hVt hVh hL hR hA _

end PEPS

end LGT
