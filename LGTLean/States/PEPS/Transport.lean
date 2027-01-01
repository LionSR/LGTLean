/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LatticeIso
import LGTLean.States.PEPS.RegionUnion

/-!
# Transport of gauge-invariant projected entangled pair states along lattice isomorphisms

The orientation of a link is a convention: the link `e` from `x` to `y` and the link from `y` to
`x` describe the same lattice. A gauge-invariant projected entangled pair state on a lattice `Λ'`
pulls back along an isomorphism `Φ : Λ ≅ Λ'` (`LGT.Lattice.Iso`) that may reverse some links:

* the vertex tensor at `v` is that of `Λ'` at `Φ v`, read through the map of the link ends;
* the link matrix of a reversed link is the transpose of that of its image, since its rows are
  labelled by the end at the target (arXiv:2410.18947, `eq:27`, lines 795–805), and the target
  becomes the source;
* on a reversed link, the transformations at the source and at the target (`R_e` and `L_e` of
  arXiv:2410.18947, lines 812–828) are exchanged;
* matrices acting on the virtual legs at the vertices, as in `eq:13` (lines 447–486), are
  exchanged between the two ends of a reversed link and transposed, and representations on them
  are replaced by their contragredients.

The state, its gauge invariance, the injectivity of regions (`lem:blocking`, lines 701–728) and
the left and right injectivity of links (`def:lri`, lines 201–229) transport. The conclusion of
`thm:1` (lines 853–870) at the target of a link `e` becomes its conclusion at the source of the
reversed link, and conversely; the vertex relation `eq:13` transports with contragredient
representations on the reversed links. So the two halves of `thm:1`, and the vertex relation at
a vertex whose links enter it and at one whose links leave it, are images of each other under the
reversal of the links (`LGT.Lattice.Iso.toReverse`).

The transport is pure bookkeeping, a change of the summation variables; it makes no use of the
group structure of the gauge group beyond the exchange of the transformations of a reversed link,
which needs the transformations at its two ends to commute.

## Main definitions

* `LGT.Lattice.Iso.endpoint` — the map of the link ends along an isomorphism.
* `LGT.Lattice.Iso.pullVertexTensor`, `LGT.Lattice.Iso.pullLinkTensor` — the tensors pulled back.
* `LGT.Lattice.Iso.pullSrcRep`, `LGT.Lattice.Iso.pullDstRep` — the transformations of the links.
* `LGT.Lattice.Iso.pullRegion` — a region pulled back.
* `LGT.PEPS.contragredient` — the contragredient `g ↦ ρ(g⁻¹)ᵀ` of a matrix representation.

## Main results

* `LGT.Lattice.Iso.gpeps_pull`, `LGT.Lattice.Iso.gpeps_pull_ne_zero_iff` — the state pulls back.
* `LGT.Lattice.Iso.gaugeOp_pull` — gauge invariance pulls back.
* `LGT.Lattice.Iso.blocked_pull`, `LGT.Lattice.Iso.isInjectiveRegion_pull` — blocked tensors and
  injective regions pull back.
* `LGT.Lattice.Iso.isLeftInjective_pullLinkTensor` — left and right injective links pull back.
* `LGT.Lattice.Iso.exists_linkTensor_mul_pull_iff`, `LGT.Lattice.Iso.exists_mul_linkTensor_pull_iff`
  — the conclusion of `thm:1` at one end of a reversed link is that at the other end of its image.
* `LGT.Lattice.Iso.exists_gaugeAction_pull_iff` — the vertex relation `eq:13` transports.
-/

open TNLean.Network.DependentBondNetwork Matrix

namespace LGT

namespace PEPS

/-- The contragredient `g ↦ ρ(g⁻¹)ᵀ` of a matrix representation `ρ`: the representation on the
dual space in the dual basis. It is the representation on a virtual leg read from the other end
of a reversed link (arXiv:2410.18947, `eq:13`, lines 447–486, with `B_e ∈ V_{e^t} ⊗ H_e ⊗
V_{e^o}^*`, `eq:27`, lines 795–805). -/
def contragredient {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n ℂ) : G →* Matrix n n ℂ where
  toFun g := (ρ g⁻¹)ᵀ
  map_one' := by simp
  map_mul' g h := by rw [mul_inv_rev, map_mul, transpose_mul]

/-- The contragredient at `g` is the transpose of `ρ(g⁻¹)` (arXiv:2410.18947, `eq:13`, lines
447–486). -/
@[simp]
theorem contragredient_apply {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    (ρ : G →* Matrix n n ℂ) (g : G) : contragredient ρ g = (ρ g⁻¹)ᵀ :=
  rfl

/-- The transposed link tensor is left injective exactly when the link tensor is right injective
(arXiv:2410.18947, `def:lri`, lines 201–229). -/
theorem isLeftInjective_transpose_iff {κ n : Type*} [Fintype n] {M : κ → Matrix n n ℂ} :
    IsLeftInjective (fun t ↦ (M t)ᵀ) ↔ IsRightInjective M := by
  simp only [IsLeftInjective, IsRightInjective, mulVec_transpose]

/-- The transposed link tensor is right injective exactly when the link tensor is left injective
(arXiv:2410.18947, `def:lri`, lines 201–229). -/
theorem isRightInjective_transpose_iff {κ n : Type*} [Fintype n] {M : κ → Matrix n n ℂ} :
    IsRightInjective (fun t ↦ (M t)ᵀ) ↔ IsLeftInjective M := by
  simp only [IsLeftInjective, IsRightInjective, vecMul_transpose]

/-- A function of the link ends takes the same value at two descriptions of one end, the ends
`e^t` and `e^o` of arXiv:2410.18947 (Definition (gPEPS), lines 755–776, and `eq:7`, lines
1164–1168). -/
theorem apply_end_congr {α : Type*} {T : α → Sort*} (f : (p : α × Bool) → T p.1) (a : α)
    {b b' : Bool} (h : b = b') : f (a, b) = f (a, b') := by
  subst h
  rfl

end PEPS

namespace Lattice

namespace Iso

open PEPS

universe u

variable {V E V' E' : Type*} {Λ : Lattice V E} {Λ' : Lattice V' E'} (Φ : Λ.Iso Λ')

/-! ### Link ends and labels -/

/-- The map of the link ends (the half edges `e^t`, `e^o` of arXiv:2410.18947, `eq:7`, lines
1164–1168) along an isomorphism: the end `(e, b)` goes to the end of `Φ.link e` at the image
of its vertex, the same end of a link that is not reversed and the other end of one that is. -/
def endpoint : Endpoint E ≃ Endpoint E' where
  toFun p := (Φ.link p.1, xor (Φ.rev p.1) p.2)
  invFun q := (Φ.link.symm q.1, xor (Φ.rev (Φ.link.symm q.1)) q.2)
  left_inv p := by simp
  right_inv q := by simp

/-- The image of a link end (arXiv:2410.18947, `eq:7`, lines 1164–1168). -/
@[simp]
theorem endpoint_apply (p : Endpoint E) :
    Φ.endpoint p = (Φ.link p.1, xor (Φ.rev p.1) p.2) :=
  rfl

/-- The vertex of the image of a link end is the image of its vertex (arXiv:2410.18947, `eq:7`,
lines 1164–1168). -/
theorem endpointVertex_endpoint (p : Endpoint E) :
    endpointVertex Λ'.src Λ'.dst (Φ.endpoint p) = Φ.vertex (endpointVertex Λ.src Λ.dst p) := by
  obtain ⟨e, b⟩ := p
  cases b <;> cases h : Φ.rev e <;> simp [endpointVertex, Φ.src_link, Φ.dst_link, h]

/-- Labels of the ends where `S` holds, pulled back from the labels of the ends where `S'` holds,
for `S` the preimage of `S'`: the virtual labels of arXiv:2410.18947, `eq:27` (lines 795–805). -/
def labelsEquiv (D' : E' → Type*) {S : Endpoint E → Prop} {S' : Endpoint E' → Prop}
    (h : ∀ p, S p ↔ S' (Φ.endpoint p)) :
    ((p : {p // S p}) → D' (Φ.link p.val.1)) ≃ ((q : {q // S' q}) → D' q.val.1) :=
  Equiv.piCongrLeft (fun q : {q // S' q} ↦ D' q.val.1) (Φ.endpoint.subtypeEquiv h)

/-- The pulled-back labels at the image of an end are the labels at the end (arXiv:2410.18947,
`eq:27`, lines 795–805). -/
theorem labelsEquiv_apply (D' : E' → Type*) {S : Endpoint E → Prop} {S' : Endpoint E' → Prop}
    (h : ∀ p, S p ↔ S' (Φ.endpoint p)) (c : (p : {p // S p}) → D' (Φ.link p.val.1))
    (p : Endpoint E) (hp : S' (Φ.endpoint p)) :
    Φ.labelsEquiv D' h c ⟨Φ.endpoint p, hp⟩ = c (⟨p, (h p).2 hp⟩ : {p // S p}) :=
  Equiv.piCongrLeft_apply_apply (fun q : {q // S' q} ↦ D' q.val.1) (Φ.endpoint.subtypeEquiv h) c
    ⟨p, (h p).2 hp⟩

/-- The pulled-back labels at the image of an end are the labels at the end (arXiv:2410.18947,
`eq:27`, lines 795–805). -/
theorem labelsEquiv_apply_subtypeEquiv (D' : E' → Type*) {S : Endpoint E → Prop}
    {S' : Endpoint E' → Prop} (h : ∀ p, S p ↔ S' (Φ.endpoint p))
    (c : (p : {p // S p}) → D' (Φ.link p.val.1)) (p : {p // S p}) :
    Φ.labelsEquiv D' h c (Φ.endpoint.subtypeEquiv h p) = c p :=
  Equiv.piCongrLeft_apply_apply (fun q : {q // S' q} ↦ D' q.val.1) (Φ.endpoint.subtypeEquiv h) c p

/-- The end `p` lies at the vertex `v` exactly when its image lies at the image of `v`
(arXiv:2410.18947, `eq:7`, lines 1164–1168). -/
theorem incident_iff (v : V) (p : Endpoint E) :
    endpointVertex Λ.src Λ.dst p = v ↔
      endpointVertex Λ'.src Λ'.dst (Φ.endpoint p) = Φ.vertex v := by
  rw [Φ.endpointVertex_endpoint, Φ.vertex.apply_eq_iff_eq]

/-- The labels at a vertex, pulled back from those at its image: the virtual legs of the vertex
tensor `A_v` of arXiv:2410.18947, `eq:27` (lines 795–805). -/
def localEquiv (D' : E' → Type*) (v : V) :
    LocalConfig Λ.src Λ.dst (fun e ↦ D' (Φ.link e)) v ≃
      LocalConfig Λ'.src Λ'.dst D' (Φ.vertex v) :=
  Φ.labelsEquiv D' (Φ.incident_iff v)

/-- The labels of all the link ends, pulled back (arXiv:2410.18947, `eq:27`, lines 795–805). -/
def endpointConfigEquiv (D' : E' → Type*) :
    EndpointConfig (fun e ↦ D' (Φ.link e)) ≃ EndpointConfig D' :=
  Equiv.piCongrLeft (fun q : Endpoint E' ↦ D' q.1) Φ.endpoint

/-- The pulled-back labels at an end of the image of a link (arXiv:2410.18947, `eq:27`, lines
795–805). -/
theorem endpointConfigEquiv_apply (D' : E' → Type*) (β : EndpointConfig (fun e ↦ D' (Φ.link e)))
    (e : E) (b : Bool) : Φ.endpointConfigEquiv D' β (Φ.link e, b) = β (e, xor (Φ.rev e) b) := by
  refine (apply_end_congr (Φ.endpointConfigEquiv D' β) (Φ.link e)
    (show b = xor (Φ.rev e) (xor (Φ.rev e) b) by simp)).trans ?_
  exact Equiv.piCongrLeft_apply_apply (fun q : Endpoint E' ↦ D' q.1) Φ.endpoint β
    (e, xor (Φ.rev e) b)

/-- The physical configurations of the vertices, pulled back (the spaces `H_v` of
arXiv:2410.18947, lines 778–785). -/
def vertexConfigEquiv (P' : V' → Type*) : ((v : V) → P' (Φ.vertex v)) ≃ ((v' : V') → P' v') :=
  Equiv.piCongrLeft P' Φ.vertex

/-- The physical configurations of the links, pulled back (the spaces `H_e` of
arXiv:2410.18947, lines 778–785). -/
def linkConfigEquiv (K' : E' → Type*) : ((e : E) → K' (Φ.link e)) ≃ ((e' : E') → K' e') :=
  Equiv.piCongrLeft K' Φ.link

/-! ### The tensors pulled back -/

variable {D' : E' → Type*} {P' : V' → Type u} {K' : E' → Type u}

/-- The vertex tensors pulled back along an isomorphism: the tensor at `v` is that at `Φ v`, read
on the labels at the ends of the image links (arXiv:2410.18947, `eq:27`, lines 795–805). -/
def pullVertexTensor (A' : (v' : V') → LocalConfig Λ'.src Λ'.dst D' v' → P' v' → ℂ) :
    (v : V) → LocalConfig Λ.src Λ.dst (fun e ↦ D' (Φ.link e)) v → P' (Φ.vertex v) → ℂ :=
  fun v η s ↦ A' (Φ.vertex v) (Φ.localEquiv D' v η) s

/-- The link tensors pulled back along an isomorphism: that of the image link, transposed where
the link is reversed, since the rows of a link matrix are labelled by the end at the target
(arXiv:2410.18947, `eq:27`, lines 795–805). -/
def pullLinkTensor (B' : (e' : E') → K' e' → Matrix (D' e') (D' e') ℂ) :
    (e : E) → K' (Φ.link e) → Matrix (D' (Φ.link e)) (D' (Φ.link e)) ℂ :=
  fun e t ↦ if Φ.rev e then (B' (Φ.link e) t)ᵀ else B' (Φ.link e) t

/-- The transformation of a link at its source, pulled back: that of the image link at its source,
or at its target where the link is reversed (`R_e` and `L_e` of arXiv:2410.18947, lines
812–828). -/
def pullSrcRep {G : Type*} [Group G] [∀ e', Fintype (K' e')] [∀ e', DecidableEq (K' e')]
    (Lk' Rk' : (e' : E') → G →* Matrix (K' e') (K' e') ℂ)
    (e : E) : G →* Matrix (K' (Φ.link e)) (K' (Φ.link e)) ℂ :=
  if Φ.rev e then Rk' (Φ.link e) else Lk' (Φ.link e)

/-- The transformation of a link at its target, pulled back: that of the image link at its
target, or at its source where the link is reversed (`L_e` and `R_e` of arXiv:2410.18947, lines
812–828). -/
def pullDstRep {G : Type*} [Group G] [∀ e', Fintype (K' e')] [∀ e', DecidableEq (K' e')]
    (Lk' Rk' : (e' : E') → G →* Matrix (K' e') (K' e') ℂ)
    (e : E) : G →* Matrix (K' (Φ.link e)) (K' (Φ.link e)) ℂ :=
  if Φ.rev e then Lk' (Φ.link e) else Rk' (Φ.link e)

/-- Matrices on the virtual legs at the targets of the links, pulled back: those at the targets
of the image links, or the transposes of those at their sources where the link is reversed (the
matrices of `eq:13`, arXiv:2410.18947, lines 447–486). -/
def pullDstMatrix (Yh' Yt' : (e' : E') → Matrix (D' e') (D' e') ℂ) (e : E) :
    Matrix (D' (Φ.link e)) (D' (Φ.link e)) ℂ :=
  if Φ.rev e then (Yt' (Φ.link e))ᵀ else Yh' (Φ.link e)

/-- Matrices on the virtual legs at the sources of the links, pulled back: those at the sources
of the image links, or the transposes of those at their targets where the link is reversed (the
matrices of `eq:13`, arXiv:2410.18947, lines 447–486). -/
def pullSrcMatrix (Yh' Yt' : (e' : E') → Matrix (D' e') (D' e') ℂ) (e : E) :
    Matrix (D' (Φ.link e)) (D' (Φ.link e)) ℂ :=
  if Φ.rev e then (Yh' (Φ.link e))ᵀ else Yt' (Φ.link e)

/-! ### Links -/

section Links

variable [∀ e', Fintype (D' e')]

/-- **Left and right injective links pull back** (arXiv:2410.18947, `def:lri`, lines
201–229). -/
theorem isLeftInjective_pullLinkTensor {B' : (e' : E') → K' e' → Matrix (D' e') (D' e') ℂ}
    {e : E} (h : IsLeftInjective (B' (Φ.link e)) ∧ IsRightInjective (B' (Φ.link e))) :
    IsLeftInjective (Φ.pullLinkTensor B' e) ∧ IsRightInjective (Φ.pullLinkTensor B' e) := by
  unfold pullLinkTensor
  cases Φ.rev e
  · simpa using h
  · simp only [↓reduceIte]
    exact ⟨isLeftInjective_transpose_iff.2 h.2, isRightInjective_transpose_iff.2 h.1⟩

variable [∀ e', Fintype (K' e')] [∀ e', DecidableEq (K' e')]

/-- **The conclusion of `thm:1` at the source of a reversed link is that at the target of its
image** (arXiv:2410.18947, `thm:1`, lines 853–870): the transformation at the source moves to the
virtual leg at the source, `L_e(g) B = B W`, exactly when the transformation of the image link
at its target moves to its virtual leg at the target, `R_e(g) B' = W' B'`. -/
theorem exists_linkTensor_mul_pull_iff {G : Type*} [Group G]
    (Lk' Rk' : (e' : E') → G →* Matrix (K' e') (K' e') ℂ)
    (B' : (e' : E') → K' e' → Matrix (D' e') (D' e') ℂ) {e : E} (hr : Φ.rev e = true) (g : G) :
    (∃ W : Matrix (D' (Φ.link e)) (D' (Φ.link e)) ℂ, ∀ t,
        ∑ t', Φ.pullSrcRep Lk' Rk' e g t t' • Φ.pullLinkTensor B' e t' =
          Φ.pullLinkTensor B' e t * W) ↔
      ∃ W : Matrix (D' (Φ.link e)) (D' (Φ.link e)) ℂ, ∀ t,
        ∑ t', Rk' (Φ.link e) g t t' • B' (Φ.link e) t' = W * B' (Φ.link e) t := by
  simp only [pullSrcRep, pullLinkTensor, hr, ↓reduceIte]
  refine ⟨fun ⟨W, hW⟩ ↦ ⟨Wᵀ, fun t ↦ ?_⟩, fun ⟨W, hW⟩ ↦ ⟨Wᵀ, fun t ↦ ?_⟩⟩
  · simpa [transpose_sum, transpose_smul, transpose_mul] using congrArg transpose (hW t)
  · simpa [transpose_sum, transpose_smul, transpose_mul] using congrArg transpose (hW t)

/-- **The conclusion of `thm:1` at the target of a reversed link is that at the source of its
image** (arXiv:2410.18947, `thm:1`, lines 853–870). -/
theorem exists_mul_linkTensor_pull_iff {G : Type*} [Group G]
    (Lk' Rk' : (e' : E') → G →* Matrix (K' e') (K' e') ℂ)
    (B' : (e' : E') → K' e' → Matrix (D' e') (D' e') ℂ) {e : E} (hr : Φ.rev e = true) (g : G) :
    (∃ W : Matrix (D' (Φ.link e)) (D' (Φ.link e)) ℂ, ∀ t,
        ∑ t', Φ.pullDstRep Lk' Rk' e g t t' • Φ.pullLinkTensor B' e t' =
          W * Φ.pullLinkTensor B' e t) ↔
      ∃ W : Matrix (D' (Φ.link e)) (D' (Φ.link e)) ℂ, ∀ t,
        ∑ t', Lk' (Φ.link e) g t t' • B' (Φ.link e) t' = B' (Φ.link e) t * W := by
  simp only [pullDstRep, pullLinkTensor, hr, ↓reduceIte]
  refine ⟨fun ⟨W, hW⟩ ↦ ⟨Wᵀ, fun t ↦ ?_⟩, fun ⟨W, hW⟩ ↦ ⟨Wᵀ, fun t ↦ ?_⟩⟩
  · simpa [transpose_sum, transpose_smul, transpose_mul] using congrArg transpose (hW t)
  · simpa [transpose_sum, transpose_smul, transpose_mul] using congrArg transpose (hW t)

end Links

/-! ### The state -/

section State

variable [Fintype V] [Fintype E] [Fintype V'] [Fintype E']

/-- **The state pulls back**: the coefficients of the pulled-back state are those of the state on
`Λ'` at the transported configurations, for physical and virtual index sets of any size
(arXiv:2410.18947, `eq:27`, lines 755–805). -/
theorem gpeps_pull (A' : (v' : V') → LocalConfig Λ'.src Λ'.dst D' v' → P' v' → ℂ)
    (B' : (e' : E') → K' e' → Matrix (D' e') (D' e') ℂ) (σ : (v : V) → P' (Φ.vertex v))
    (τ : (e : E) → K' (Φ.link e)) :
    gpeps Λ (fun e ↦ D' (Φ.link e)) (Φ.pullVertexTensor A') (Φ.pullLinkTensor B') σ τ =
      gpeps Λ' D' A' B' (Φ.vertexConfigEquiv P' σ) (Φ.linkConfigEquiv K' τ) := by
  classical
  unfold gpeps contraction
  rw [← finsum_comp_equiv (Φ.endpointConfigEquiv D')]
  refine finsum_congr fun β ↦ ?_
  congr 1
  · unfold bondProd
    refine Fintype.prod_equiv Φ.link _ _ fun e ↦ ?_
    dsimp only
    rw [linkConfigEquiv, Equiv.piCongrLeft_apply_apply, endpointConfigEquiv_apply,
      endpointConfigEquiv_apply]
    unfold pullLinkTensor
    generalize Φ.rev e = r
    cases r <;> rfl
  · refine Fintype.prod_equiv Φ.vertex _ _ fun v ↦ ?_
    rw [vertexConfigEquiv, Equiv.piCongrLeft_apply_apply]
    unfold pullVertexTensor
    congr 1
    funext q
    obtain ⟨p, rfl⟩ := (Φ.endpoint.subtypeEquiv (Φ.incident_iff v)).surjective q
    exact (Equiv.piCongrLeft_apply_apply _ _ _ p).trans
      (Equiv.piCongrLeft_apply_apply (fun q : Endpoint E' ↦ D' q.1) Φ.endpoint β p.val).symm

/-- The pulled-back state vanishes exactly when the state vanishes (the nonzero state of
arXiv:2410.18947, `thm:1`, lines 853–870). -/
theorem gpeps_pull_ne_zero_iff (A' : (v' : V') → LocalConfig Λ'.src Λ'.dst D' v' → P' v' → ℂ)
    (B' : (e' : E') → K' e' → Matrix (D' e') (D' e') ℂ) :
    gpeps Λ (fun e ↦ D' (Φ.link e)) (Φ.pullVertexTensor A') (Φ.pullLinkTensor B') ≠ 0 ↔
      gpeps Λ' D' A' B' ≠ 0 := by
  refine not_congr ⟨fun h ↦ funext fun σ ↦ funext fun τ ↦ ?_, fun h ↦ ?_⟩
  · have := congrFun (congrFun h ((Φ.vertexConfigEquiv P').symm σ))
      ((Φ.linkConfigEquiv K').symm τ)
    rwa [gpeps_pull, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this
  · funext σ τ
    rw [gpeps_pull, h]
    rfl

/-- Operators on the sites and links pulled back act on the pulled-back coefficients as the
operators act on the coefficients (arXiv:2410.18947, the operators `Û_v` of lines 812–828). -/
theorem applyProduct_pull (U' : (v' : V') → Matrix (P' v') (P' v') ℂ)
    (W' : (e' : E') → Matrix (K' e') (K' e') ℂ) (Ψ' : ((v' : V') → P' v') → ((e' : E') → K' e') → ℂ)
    (σ : (v : V) → P' (Φ.vertex v)) (τ : (e : E) → K' (Φ.link e)) :
    applyProduct (fun v ↦ U' (Φ.vertex v)) (fun e ↦ W' (Φ.link e))
        (fun σ τ ↦ Ψ' (Φ.vertexConfigEquiv P' σ) (Φ.linkConfigEquiv K' τ)) σ τ =
      applyProduct U' W' Ψ' (Φ.vertexConfigEquiv P' σ) (Φ.linkConfigEquiv K' τ) := by
  unfold applyProduct
  rw [← finsum_comp_equiv (Φ.vertexConfigEquiv P')]
  refine finsum_congr fun σ₁ ↦ ?_
  rw [← finsum_comp_equiv (Φ.linkConfigEquiv K')]
  refine finsum_congr fun τ₁ ↦ ?_
  congr 2
  · exact Fintype.prod_equiv Φ.vertex _ _ fun v ↦ by
      simp only [vertexConfigEquiv, Equiv.piCongrLeft_apply_apply]
  · exact Fintype.prod_equiv Φ.link _ _ fun e ↦ by
      simp only [linkConfigEquiv, Equiv.piCongrLeft_apply_apply]

variable [∀ v', Fintype (P' v')] [∀ e', Fintype (K' e')] [∀ v', DecidableEq (P' v')]
  [∀ e', DecidableEq (K' e')]

/-- **Gauge invariance pulls back.** If the state on `Λ'` is invariant under the gauge
transformation by `k'`, the pulled-back state is invariant under the pulled-back transformation by
`k' ∘ Φ`, provided the transformations at the two ends of every reversed link commute, as the
left and right translations do (arXiv:2410.18947, gauge invariance, lines 812–828). -/
theorem gaugeOp_pull {G : Type*} [Group G]
    (A' : (v' : V') → LocalConfig Λ'.src Λ'.dst D' v' → P' v' → ℂ)
    (B' : (e' : E') → K' e' → Matrix (D' e') (D' e') ℂ)
    (Q' : (v' : V') → G →* Matrix (P' v') (P' v') ℂ)
    (Lk' Rk' : (e' : E') → G →* Matrix (K' e') (K' e') ℂ)
    (hcomm : ∀ e, Φ.rev e = true → ∀ g h : G, Commute (Lk' (Φ.link e) g) (Rk' (Φ.link e) h))
    (k' : V' → G) (hinv : gaugeOp Λ' Q' Lk' Rk' k' (gpeps Λ' D' A' B') = gpeps Λ' D' A' B') :
    gaugeOp Λ (fun v ↦ Q' (Φ.vertex v)) (Φ.pullSrcRep Lk' Rk') (Φ.pullDstRep Lk' Rk')
        (fun v ↦ k' (Φ.vertex v))
        (gpeps Λ (fun e ↦ D' (Φ.link e)) (Φ.pullVertexTensor A') (Φ.pullLinkTensor B')) =
      gpeps Λ (fun e ↦ D' (Φ.link e)) (Φ.pullVertexTensor A') (Φ.pullLinkTensor B') := by
  have hΨ : gpeps Λ (fun e ↦ D' (Φ.link e)) (Φ.pullVertexTensor A') (Φ.pullLinkTensor B') =
      fun σ τ ↦ gpeps Λ' D' A' B' (Φ.vertexConfigEquiv P' σ) (Φ.linkConfigEquiv K' τ) :=
    funext fun σ ↦ funext fun τ ↦ Φ.gpeps_pull A' B' σ τ
  have hW : ∀ e, Φ.pullSrcRep Lk' Rk' e (k' (Φ.vertex (Λ.src e))) *
      Φ.pullDstRep Lk' Rk' e (k' (Φ.vertex (Λ.dst e))) =
        Lk' (Φ.link e) (k' (Λ'.src (Φ.link e))) * Rk' (Φ.link e) (k' (Λ'.dst (Φ.link e))) := by
    intro e
    cases hr : Φ.rev e
    · simp [pullSrcRep, pullDstRep, hr, Φ.src_link, Φ.dst_link]
    · simp only [pullSrcRep, pullDstRep, hr, Φ.src_link, Φ.dst_link, ↓reduceIte]
      exact (hcomm e hr _ _).eq.symm
  rw [gaugeOp_eq_applyProduct] at hinv ⊢
  funext σ τ
  simp only [hW]
  rw [hΨ]
  refine (Φ.applyProduct_pull (fun v' ↦ Q' v' (k' v'))
    (fun e' ↦ Lk' e' (k' (Λ'.src e')) * Rk' e' (k' (Λ'.dst e'))) _ σ τ).trans ?_
  exact congrFun (congrFun hinv _) _

/-- **Gauge invariance pulls back**, under all gauge transformations at once
(arXiv:2410.18947, gauge invariance, lines 812–828). -/
theorem gaugeOp_pull_of_forall {G : Type*} [Group G]
    (A' : (v' : V') → LocalConfig Λ'.src Λ'.dst D' v' → P' v' → ℂ)
    (B' : (e' : E') → K' e' → Matrix (D' e') (D' e') ℂ)
    (Q' : (v' : V') → G →* Matrix (P' v') (P' v') ℂ)
    (Lk' Rk' : (e' : E') → G →* Matrix (K' e') (K' e') ℂ)
    (hcomm : ∀ e, Φ.rev e = true → ∀ g h : G, Commute (Lk' (Φ.link e) g) (Rk' (Φ.link e) h))
    (hinv : ∀ k', gaugeOp Λ' Q' Lk' Rk' k' (gpeps Λ' D' A' B') = gpeps Λ' D' A' B')
    (k : V → G) :
    gaugeOp Λ (fun v ↦ Q' (Φ.vertex v)) (Φ.pullSrcRep Lk' Rk') (Φ.pullDstRep Lk' Rk') k
        (gpeps Λ (fun e ↦ D' (Φ.link e)) (Φ.pullVertexTensor A') (Φ.pullLinkTensor B')) =
      gpeps Λ (fun e ↦ D' (Φ.link e)) (Φ.pullVertexTensor A') (Φ.pullLinkTensor B') := by
  have := Φ.gaugeOp_pull A' B' Q' Lk' Rk' hcomm (fun v' ↦ k (Φ.vertex.symm v')) (hinv _)
  simpa only [Equiv.symm_apply_apply] using this

end State

/-! ### Regions -/

/-- The bijection of the sites of the barycentric subdivision (arXiv:2410.18947, lines
755–805). -/
def siteEquiv : V ⊕ E ≃ V' ⊕ E' :=
  Equiv.sumCongr Φ.vertex Φ.link

/-- A region of `Λ'` pulled back to `Λ` (the regions of `def:inj-nbhd`, arXiv:2410.18947, lines
836–852). -/
def pullRegion (R' : Finset (V' ⊕ E')) : Finset (V ⊕ E) :=
  R'.map Φ.siteEquiv.symm.toEmbedding

/-- A site lies in a pulled-back region exactly when its image lies in the region
(arXiv:2410.18947, `def:inj-nbhd`, lines 836–852). -/
theorem mem_pullRegion {R' : Finset (V' ⊕ E')} {x : V ⊕ E} :
    x ∈ Φ.pullRegion R' ↔ Φ.siteEquiv x ∈ R' := by
  simp [pullRegion, Finset.mem_map_equiv]

/-- The vertex site of the image of a link end is the image of its vertex site
(arXiv:2410.18947, `eq:7`, lines 1164–1168). -/
theorem endSite_endpoint (p : Endpoint E) :
    endSite Λ' (Φ.endpoint p) = Φ.siteEquiv (endSite Λ p) := by
  rw [endSite, endSite, Φ.endpointVertex_endpoint]
  rfl

/-- A link end touches a pulled-back region exactly when its image touches the region
(arXiv:2410.18947, `lem:blocking`, lines 701–728). -/
theorem touches_pull_iff (R' : Finset (V' ⊕ E')) (p : Endpoint E) :
    Touches Λ (Φ.pullRegion R') p ↔ Touches Λ' R' (Φ.endpoint p) := by
  rw [Touches, Touches, Φ.mem_pullRegion, Φ.mem_pullRegion, Φ.endSite_endpoint]
  rfl

/-- A link end is inner to a pulled-back region exactly when its image is inner to the region
(arXiv:2410.18947, `lem:blocking`, lines 701–728). -/
theorem isInner_pull_iff (R' : Finset (V' ⊕ E')) (p : Endpoint E) :
    IsInner Λ (Φ.pullRegion R') p ↔ IsInner Λ' R' (Φ.endpoint p) := by
  rw [IsInner, IsInner, Φ.mem_pullRegion, Φ.mem_pullRegion, Φ.endSite_endpoint]
  rfl

/-- A link end is on the boundary of a pulled-back region exactly when its image is on the
boundary of the region (arXiv:2410.18947, `lem:blocking`, lines 701–728). -/
theorem isBoundary_pull_iff (R' : Finset (V' ⊕ E')) (p : Endpoint E) :
    IsBoundary Λ (Φ.pullRegion R') p ↔ IsBoundary Λ' R' (Φ.endpoint p) := by
  rw [IsBoundary, IsBoundary, Φ.touches_pull_iff, Φ.isInner_pull_iff]

variable (P' K') in
/-- The physical alphabet at a site of the barycentric subdivision and at its image
(arXiv:2410.18947, lines 755–785). -/
def sitePhysEquiv : (x : V ⊕ E) →
    SitePhys (fun v ↦ P' (Φ.vertex v)) (fun e ↦ K' (Φ.link e)) x ≃ SitePhys P' K' (Φ.siteEquiv x)
  | .inl _ => Equiv.refl _
  | .inr _ => Equiv.refl _

variable (P' K') in
/-- The physical configurations of a pulled-back region (arXiv:2410.18947, `lem:blocking`, lines
701–728). -/
def regionPhysEquiv (R' : Finset (V' ⊕ E')) :
    RegionPhys (fun v ↦ P' (Φ.vertex v)) (fun e ↦ K' (Φ.link e)) (Φ.pullRegion R') ≃
      RegionPhys P' K' R' :=
  Equiv.piCongr (Φ.siteEquiv.subtypeEquiv fun _ ↦ Φ.mem_pullRegion) fun x ↦
    Φ.sitePhysEquiv P' K' x.val

/-- The transported physical configuration at the image of a site (arXiv:2410.18947,
`lem:blocking`, lines 701–728). -/
theorem regionPhysEquiv_apply (R' : Finset (V' ⊕ E'))
    (φ : RegionPhys (fun v ↦ P' (Φ.vertex v)) (fun e ↦ K' (Φ.link e)) (Φ.pullRegion R'))
    (x : {x // x ∈ Φ.pullRegion R'}) :
    Φ.regionPhysEquiv P' K' R' φ (Φ.siteEquiv.subtypeEquiv (fun _ ↦ Φ.mem_pullRegion) x) =
      Φ.sitePhysEquiv P' K' x.val (φ x) :=
  Equiv.piCongr_apply_apply _ _ _ _

section Blocked

variable [DecidableEq V] [DecidableEq E] [DecidableEq V'] [DecidableEq E']

/-- The labels touching a pulled-back region glued from boundary and inner labels are those of
the region, pulled back (arXiv:2410.18947, `lem:blocking`, lines 701–710). -/
theorem labelsEquiv_glue (R' : Finset (V' ⊕ E'))
    (γ : BoundaryConfig Λ (fun e ↦ D' (Φ.link e)) (Φ.pullRegion R'))
    (ι : InnerConfig Λ (fun e ↦ D' (Φ.link e)) (Φ.pullRegion R')) :
    Φ.labelsEquiv D' (Φ.touches_pull_iff R') (glue γ ι) =
      glue (Φ.labelsEquiv D' (Φ.isBoundary_pull_iff R') γ)
        (Φ.labelsEquiv D' (Φ.isInner_pull_iff R') ι) := by
  funext q
  obtain ⟨⟨p, hp⟩, rfl⟩ := (Φ.endpoint.subtypeEquiv (Φ.touches_pull_iff R')).surjective q
  refine (Φ.labelsEquiv_apply_subtypeEquiv D' (Φ.touches_pull_iff R') _ ⟨p, hp⟩).trans ?_
  unfold glue
  by_cases h : IsInner Λ (Φ.pullRegion R') p
  · have h' : IsInner Λ' R' ((Φ.endpoint.subtypeEquiv (Φ.touches_pull_iff R')) ⟨p, hp⟩).val :=
      (Φ.isInner_pull_iff R' p).1 h
    rw [dite_eq_left_of_eq_true (eq_true h), dite_eq_left_of_eq_true (eq_true h')]
    exact (Φ.labelsEquiv_apply D' (Φ.isInner_pull_iff R') ι p _).symm
  · have h' : ¬ IsInner Λ' R' ((Φ.endpoint.subtypeEquiv (Φ.touches_pull_iff R')) ⟨p, hp⟩).val :=
      mt (Φ.isInner_pull_iff R' p).2 h
    rw [dite_eq_right_of_eq_false (eq_false h), dite_eq_right_of_eq_false (eq_false h')]
    exact (Φ.labelsEquiv_apply D' (Φ.isBoundary_pull_iff R') γ p _).symm

variable [Fintype E] [Fintype E'] [∀ e', Fintype (D' e')]

/-- **Blocked tensors pull back**: the blocked tensor of a pulled-back region is that of the
region at the transported physical configurations and boundary labels (arXiv:2410.18947,
`lem:blocking`, lines 701–710). -/
theorem blocked_pull (A' : (v' : V') → LocalConfig Λ'.src Λ'.dst D' v' → P' v' → ℂ)
    (B' : (e' : E') → K' e' → Matrix (D' e') (D' e') ℂ) (R' : Finset (V' ⊕ E'))
    (φ : RegionPhys (fun v ↦ P' (Φ.vertex v)) (fun e ↦ K' (Φ.link e)) (Φ.pullRegion R'))
    (γ : BoundaryConfig Λ (fun e ↦ D' (Φ.link e)) (Φ.pullRegion R')) :
    blocked Λ (fun e ↦ D' (Φ.link e)) (Φ.pullVertexTensor A') (Φ.pullLinkTensor B')
        (Φ.pullRegion R') φ γ =
      blocked Λ' D' A' B' R' (Φ.regionPhysEquiv P' K' R' φ)
        (Φ.labelsEquiv D' (Φ.isBoundary_pull_iff R') γ) := by
  unfold blocked
  refine Fintype.sum_equiv (Φ.labelsEquiv D' (Φ.isInner_pull_iff R')) _ _ fun ι ↦ ?_
  rw [← Φ.labelsEquiv_glue]
  refine Fintype.prod_equiv (Φ.siteEquiv.subtypeEquiv fun _ ↦ Φ.mem_pullRegion) _ _ fun x ↦ ?_
  rw [regionPhysEquiv_apply]
  set c := glue γ ι
  rcases x with ⟨v | e, hx⟩
  · change Φ.pullVertexTensor A' v _ (φ ⟨.inl v, hx⟩) = A' (Φ.vertex v) _ (φ ⟨.inl v, hx⟩)
    unfold pullVertexTensor
    congr 1
    funext q
    obtain ⟨p, rfl⟩ := (Φ.endpoint.subtypeEquiv (Φ.incident_iff v)).surjective q
    exact (Φ.labelsEquiv_apply_subtypeEquiv D' (Φ.incident_iff v) _ p).trans
      (Φ.labelsEquiv_apply D' (Φ.touches_pull_iff R') c p.val _).symm
  · have ht : ∀ b, Touches Λ (Φ.pullRegion R') (e, b) := fun _ ↦ Or.inl hx
    have key : ∀ b (h : Touches Λ' R' (Φ.link e, b)),
        Φ.labelsEquiv D' (Φ.touches_pull_iff R') c ⟨(Φ.link e, b), h⟩ =
          c ⟨(e, xor (Φ.rev e) b), ht _⟩ := by
      intro b h
      have hb : b = xor (Φ.rev e) (xor (Φ.rev e) b) := by simp
      have hq : Touches Λ' R' (Φ.endpoint (e, xor (Φ.rev e) b)) := by
        simpa only [endpoint_apply, ← hb] using h
      refine (show ∀ b' (hb' : b = b') h', Φ.labelsEquiv D' (Φ.touches_pull_iff R') c
          ⟨(Φ.link e, b), h⟩ = Φ.labelsEquiv D' (Φ.touches_pull_iff R') c ⟨(Φ.link e, b'), h'⟩
        from fun _ hb' _ ↦ by subst hb'; rfl) _ hb hq |>.trans ?_
      exact Φ.labelsEquiv_apply D' (Φ.touches_pull_iff R') c _ hq
    have hL : ∀ t : K' (Φ.link e), Φ.pullLinkTensor B' e t (c ⟨(e, true), ht _⟩)
        (c ⟨(e, false), ht _⟩) =
          B' (Φ.link e) t
            (Φ.labelsEquiv D' (Φ.touches_pull_iff R') c
              ⟨(Φ.link e, true), Or.inl (Φ.mem_pullRegion.1 hx)⟩)
            (Φ.labelsEquiv D' (Φ.touches_pull_iff R') c
              ⟨(Φ.link e, false), Or.inl (Φ.mem_pullRegion.1 hx)⟩) := by
      intro t
      refine Eq.trans ?_ (congrArg₂ (B' (Φ.link e) t) (key true _) (key false _)).symm
      unfold pullLinkTensor
      generalize Φ.rev e = r
      cases r <;> rfl
    exact hL _

/-- **Injective regions pull back** (arXiv:2410.18947, `lem:blocking`, lines 711–728). -/
theorem isInjectiveRegion_pull {A' : (v' : V') → LocalConfig Λ'.src Λ'.dst D' v' → P' v' → ℂ}
    {B' : (e' : E') → K' e' → Matrix (D' e') (D' e') ℂ} {R' : Finset (V' ⊕ E')}
    (h : IsInjectiveRegion Λ' D' A' B' R') :
    IsInjectiveRegion Λ (fun e ↦ D' (Φ.link e)) (Φ.pullVertexTensor A') (Φ.pullLinkTensor B')
      (Φ.pullRegion R') := by
  intro c₁ c₂ hc
  set eb := Φ.labelsEquiv D' (Φ.isBoundary_pull_iff R')
  have key : ∀ (c : BoundaryConfig Λ (fun e ↦ D' (Φ.link e)) (Φ.pullRegion R') → ℂ) φ',
      ∑ γ', c (eb.symm γ') * blocked Λ' D' A' B' R' φ' γ' =
        ∑ γ, c γ * blocked Λ (fun e ↦ D' (Φ.link e)) (Φ.pullVertexTensor A')
          (Φ.pullLinkTensor B') (Φ.pullRegion R') ((Φ.regionPhysEquiv P' K' R').symm φ') γ := by
    intro c φ'
    rw [← eb.sum_comp]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    rw [Equiv.symm_apply_apply, blocked_pull, Equiv.apply_symm_apply]
  have := h (a₁ := fun γ' ↦ c₁ (eb.symm γ')) (a₂ := fun γ' ↦ c₂ (eb.symm γ'))
    (funext fun φ' ↦ (key c₁ φ').trans ((congrFun hc _).trans (key c₂ φ').symm))
  funext γ
  simpa using congrFun this (eb γ)

end Blocked

/-! ### Vertices -/

section Vertex

variable [Fintype E] [Fintype E'] [DecidableEq V] [DecidableEq V']

/-- **Matrices on the virtual legs pull back**: the matrices `Yh'`, `Yt'` at the ends of the
links at `Φ v` act on the labels at `Φ v` as their pullbacks act on the labels at `v` (the
operators of `eq:13`, arXiv:2410.18947, lines 447–486). -/
theorem endpointAction_pull (Yh' Yt' : (e' : E') → Matrix (D' e') (D' e') ℂ) (v : V)
    (η η'' : LocalConfig Λ.src Λ.dst (fun e ↦ D' (Φ.link e)) v) :
    endpointAction Λ (fun e ↦ D' (Φ.link e)) (Φ.pullDstMatrix Yh' Yt') (Φ.pullSrcMatrix Yh' Yt')
        v η η'' =
      endpointAction Λ' D' Yh' Yt' (Φ.vertex v) (Φ.localEquiv D' v η)
        (Φ.localEquiv D' v η'') := by
  unfold endpointAction
  refine Fintype.prod_equiv (Φ.endpoint.subtypeEquiv (Φ.incident_iff v)) _ _ fun p ↦ ?_
  rw [show Φ.localEquiv D' v η (Φ.endpoint.subtypeEquiv (Φ.incident_iff v) p) = η p from
      Equiv.piCongrLeft_apply_apply _ _ _ p,
    show Φ.localEquiv D' v η'' (Φ.endpoint.subtypeEquiv (Φ.incident_iff v) p) = η'' p from
      Equiv.piCongrLeft_apply_apply _ _ _ p]
  obtain ⟨⟨e, b⟩, hp⟩ := p
  change _ = if xor (Φ.rev e) b = true then Yh' (Φ.link e) _ _ else Yt' (Φ.link e) _ _
  unfold pullDstMatrix pullSrcMatrix
  cases b <;> cases Φ.rev e <;> simp

variable [DecidableEq E] [DecidableEq E'] [∀ e', Fintype (D' e')] [∀ v', Fintype (P' v')]

/-- **The vertex relation pulls back**: the pulled-back vertex tensor at `v` satisfies the
relation `U A = Y A` of `eq:13` (arXiv:2410.18947, lines 447–486) for the pulled-back matrices
on its legs exactly when the vertex tensor at `Φ v` satisfies it for the matrices. -/
theorem vertexRelation_pull_iff (A' : (v' : V') → LocalConfig Λ'.src Λ'.dst D' v' → P' v' → ℂ)
    (v : V) (U : Matrix (P' (Φ.vertex v)) (P' (Φ.vertex v)) ℂ)
    (Yh' Yt' : (e' : E') → Matrix (D' e') (D' e') ℂ) :
    (∀ η s, ∑ s', U s s' * Φ.pullVertexTensor A' v η s' =
      ∑ η', endpointAction Λ (fun e ↦ D' (Φ.link e)) (Φ.pullDstMatrix Yh' Yt')
        (Φ.pullSrcMatrix Yh' Yt') v η η' * Φ.pullVertexTensor A' v η' s) ↔
    ∀ η s, ∑ s', U s s' * A' (Φ.vertex v) η s' =
      ∑ η', endpointAction Λ' D' Yh' Yt' (Φ.vertex v) η η' * A' (Φ.vertex v) η' s := by
  have key : ∀ η s, ∑ η', endpointAction Λ (fun e ↦ D' (Φ.link e)) (Φ.pullDstMatrix Yh' Yt')
      (Φ.pullSrcMatrix Yh' Yt') v η η' * Φ.pullVertexTensor A' v η' s =
        ∑ η', endpointAction Λ' D' Yh' Yt' (Φ.vertex v) (Φ.localEquiv D' v η) η' *
          A' (Φ.vertex v) η' s := fun η s ↦
    Fintype.sum_equiv (Φ.localEquiv D' v) _ _ fun η' ↦ by rw [Φ.endpointAction_pull]; rfl
  simp only [key]
  refine ⟨fun h η s ↦ ?_, fun h η s ↦ h _ s⟩
  obtain ⟨η₀, rfl⟩ := (Φ.localEquiv D' v).surjective η
  exact h η₀ s

variable [∀ e', DecidableEq (D' e')] [∀ v', DecidableEq (P' v')]

/-- **The vertex relation `eq:13` transports** (arXiv:2410.18947, `eq:13`, lines 447–486, the
conclusion of `thm:2`, lines 955–971): the pulled-back vertex tensor at `v` satisfies `eq:13`
for some representations on the virtual legs exactly when the vertex tensor at `Φ v` does. On a
reversed link the representation at one end is the contragredient of that at the other end of the
image link. -/
theorem exists_gaugeAction_pull_iff {G : Type*} [Group G]
    (A' : (v' : V') → LocalConfig Λ'.src Λ'.dst D' v' → P' v' → ℂ) (v : V)
    (Q : G →* Matrix (P' (Φ.vertex v)) (P' (Φ.vertex v)) ℂ) :
    (∃ ρt ρo : (e : E) → G →* Matrix (D' (Φ.link e)) (D' (Φ.link e)) ℂ, ∀ g η s,
      ∑ s', Q g s s' * Φ.pullVertexTensor A' v η s' =
        ∑ η', gaugeAction Λ (fun e ↦ D' (Φ.link e)) (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g v
          η η' * Φ.pullVertexTensor A' v η' s) ↔
    ∃ ρt ρo : (e' : E') → G →* Matrix (D' e') (D' e') ℂ, ∀ g η s,
      ∑ s', Q g s s' * A' (Φ.vertex v) η s' =
        ∑ η', gaugeAction Λ' D' (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g (Φ.vertex v) η η' *
          A' (Φ.vertex v) η' s := by
  have hpull : ∀ (ρt ρo : (e : E) → G →* Matrix (D' (Φ.link e)) (D' (Φ.link e)) ℂ)
      (ρt' ρo' : (e' : E') → G →* Matrix (D' e') (D' e') ℂ),
      (∀ e g, ρt' (Φ.link e) g = if Φ.rev e then contragredient (ρo e) g else ρt e g) →
      (∀ e g, ρo' (Φ.link e) g = if Φ.rev e then contragredient (ρt e) g else ρo e g) → ∀ g,
      gaugeAction Λ (fun e ↦ D' (Φ.link e)) (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g v =
        endpointAction Λ (fun e ↦ D' (Φ.link e)) (Φ.pullDstMatrix (fun e' ↦ ρt' e' g)
          (fun e' ↦ ρo' e' g⁻¹)) (Φ.pullSrcMatrix (fun e' ↦ ρt' e' g) (fun e' ↦ ρo' e' g⁻¹)) v := by
    intro ρt ρo ρt' ρo' ht ho g
    unfold gaugeAction
    congr 1 <;> funext e <;> cases hr : Φ.rev e <;>
      simp [pullDstMatrix, pullSrcMatrix, hr, ht, ho]
  constructor
  · rintro ⟨ρt, ρo, h⟩
    obtain ⟨ρt', hρt'⟩ : ∃ ρt' : (e' : E') → G →* Matrix (D' e') (D' e') ℂ,
        ∀ e, ρt' (Φ.link e) = if Φ.rev e then contragredient (ρo e) else ρt e :=
      ⟨Equiv.piCongrLeft (fun e' ↦ G →* Matrix (D' e') (D' e') ℂ) Φ.link _,
        fun e ↦ Equiv.piCongrLeft_apply_apply _ _ _ e⟩
    obtain ⟨ρo', hρo'⟩ : ∃ ρo' : (e' : E') → G →* Matrix (D' e') (D' e') ℂ,
        ∀ e, ρo' (Φ.link e) = if Φ.rev e then contragredient (ρt e) else ρo e :=
      ⟨Equiv.piCongrLeft (fun e' ↦ G →* Matrix (D' e') (D' e') ℂ) Φ.link _,
        fun e ↦ Equiv.piCongrLeft_apply_apply _ _ _ e⟩
    refine ⟨ρt', ρo', fun g ↦ ?_⟩
    have h' := h g
    rw [hpull ρt ρo ρt' ρo' (fun e g ↦ by rw [hρt' e]; split_ifs <;> rfl)
      (fun e g ↦ by rw [hρo' e]; split_ifs <;> rfl) g] at h'
    exact (Φ.vertexRelation_pull_iff A' v (Q g) (fun e' ↦ ρt' e' g) (fun e' ↦ ρo' e' g⁻¹)).1 h'
  · rintro ⟨ρt', ρo', h⟩
    refine ⟨fun e ↦ if Φ.rev e then contragredient (ρo' (Φ.link e)) else ρt' (Φ.link e),
      fun e ↦ if Φ.rev e then contragredient (ρt' (Φ.link e)) else ρo' (Φ.link e), fun g ↦ ?_⟩
    rw [hpull _ _ ρt' ρo' (fun e g ↦ by cases Φ.rev e <;> simp)
      (fun e g ↦ by cases Φ.rev e <;> simp) g]
    exact (Φ.vertexRelation_pull_iff A' v (Q g) (fun e' ↦ ρt' e' g) (fun e' ↦ ρo' e' g⁻¹)).2 (h g)

end Vertex

end Iso

end Lattice

end LGT
