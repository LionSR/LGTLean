/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.GaugeNecessityVertex

/-!
# The corollaries of `thm:2` for gauge-invariant projected entangled pair states

The two corollaries after `thm:2` of Blanik, Garre-Rubio, Molnár, Pérez-García, Zohar and Cirac
(arXiv:2410.18947, lines 1011–1041).

* **Unital link tensors** (lines 1011–1025). For a normal state on a *big enough* graph with
  unital link tensors (`Σ_i x_i B^i = 1`, `def:lri` (i), lines 201–229), gauge invariance forces
  the intertwiner relations of `thm:1` on every link and `eq:13` at every vertex. The proof
  (lines 1020–1024) reads "big enough" as: the injective regions given by normality do not
  overlap and form invertible neighbourhoods (`def:inj-nbhd`, lines 836–852) of every link, so
  that `thm:2` applies at every vertex. The representations of `thm:2` at the two ends of a link
  are chosen once, so that the relations hold on all links and at all vertices at the same time.
* **Local on-site symmetry** (lines 1026–1041). A normal state with a local on-site symmetry
  `U_v(g) Ψ = Ψ` on a big enough graph has `U_v(g) A_v = A_v`. As in the source's proof, the
  state is the gauge-invariant state with trivial link spaces, link tensors `B_e = 1` and trivial
  link transformations; `thm:2` then gives `eq:13` with representations that the trivial link
  tensors force to be trivial.

Normality is taken with respect to a family `𝒩` of sets of vertices, the regions "in which
blocking results in injective tensors" (Molnár, Garre-Rubio, Pérez-García, Schuch and Cirac,
arXiv:1804.04964, Section `sec:normal`; the `2 × 2` squares of arXiv:2410.18947, line 372): the
blocked tensor of the full subgraph on every member of `𝒩` in the state `Ψ_Γ(A)` of the vertex
tensors is injective (`LGT.PEPS.IsNormal`). The graph is big enough for `𝒩` if the two ends of
every link lie in disjoint members of `𝒩` (`LGT.PEPS.IsBigEnough`). The full regions of these
members are invertible neighbourhoods of the link
(`LGT.PEPS.hasInvertibleNeighbourhoods_of_isNormal`): unital link tensors keep them injective,
since the functional `x` on the links turns their blocked tensors into those of `Ψ_Γ(A)`, and a
full region contains no link at a vertex outside it, so the far region of each end contains no
link at that end, as the corrected form of `def:inj-nbhd` requires
(`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`).

## Deviations from the source

**Local fix (normal, big enough):** the source defines neither a normal projected entangled pair
state on a general graph nor a big enough graph; its proof (lines 1020–1024) uses them through
the injective regions that normality gives around the two ends of each link and that "big
enough" makes disjoint. The definitions `LGT.PEPS.IsNormal` and `LGT.PEPS.IsBigEnough` above are
the reading adopted here. See `docs/paper-gaps/bgmpzc24_big_enough.tex`.

**Local fix (nonzero state):** the state is assumed nonzero, as in `thm:2`
(`LGT.PEPS.exists_gaugeAction_vertexTensor_of_gaugeOp_eq`); see
`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`.

**Scope restriction (finite virtual and physical alphabets):** as in `LGT.PEPS.gaugeOp_gpeps`;
see `docs/paper-gaps/zb15_finite_alphabets.tex`.

## Main definitions

* `LGT.PEPS.HasInvertibleNeighbourhoods` — invertible neighbourhoods of every link, with the far
  region of each end containing no link at that end.
* `LGT.PEPS.trivialLinkTensor` — the link tensor `B_e = 1` on a trivial link space.
* `LGT.PEPS.fullRegion` — the full subgraph on a set of vertices.
* `LGT.PEPS.IsNormal` — normality of the vertex tensors with respect to a family of regions.
* `LGT.PEPS.IsBigEnough` — a graph big enough for a family of regions.

## Main results

* `LGT.PEPS.isLeftInjective_of_sum_smul_eq_one`, `LGT.PEPS.isRightInjective_of_sum_smul_eq_one`
  — unital link tensors are left and right injective (remark at lines 230–232).
* `LGT.PEPS.exists_intertwiners_of_gaugeOp_eq` — the relations of `thm:1` and `thm:2` everywhere,
  for invertible neighbourhoods of every link and left and right injective link tensors;
  `LGT.PEPS.exists_intertwiners_of_gaugeOp_eq_of_unital` for unital link tensors.
* `LGT.PEPS.vertexTensor_invariant_of_onsite_symmetry` — the on-site symmetry acts trivially on a
  vertex tensor, for invertible neighbourhoods of the links at the vertex.
* `LGT.PEPS.IsInjectiveRegion.of_linkWeight`, `LGT.PEPS.IsNormal.isInjectiveRegion` — injective
  regions of `Ψ_Γ(A)` stay injective for unital link tensors.
* `LGT.PEPS.hasInvertibleNeighbourhoods_of_isNormal` — a normal state on a big enough graph has
  invertible neighbourhoods of every link.
* `LGT.PEPS.exists_intertwiners_of_gaugeOp_eq_of_isNormal` — the first corollary.
* `LGT.PEPS.vertexTensor_invariant_of_onsite_symmetry_of_isNormal` — the second corollary.
-/

open TNLean.Network.DependentBondNetwork

namespace LGT

namespace PEPS

universe u

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {D : E → Type*}
  {P : V → Type u} {K : E → Type u}

/-! ### Unital link tensors -/

/-- A **unital** family of matrices, `Σ_t x_t M_t = 1`, is left injective. Source:
arXiv:2410.18947, `def:lri` (i) and the remark at lines 230–232. -/
theorem isLeftInjective_of_sum_smul_eq_one {κ n : Type*} [Fintype κ] [Fintype n]
    [DecidableEq n] {M : κ → Matrix n n ℂ} {x : κ → ℂ} (hx : ∑ t, x t • M t = 1) :
    IsLeftInjective M := by
  intro v hv
  calc v = (∑ t, x t • M t).mulVec v := by rw [hx, Matrix.one_mulVec]
    _ = 0 := by simp [Matrix.sum_mulVec, Matrix.smul_mulVec, hv]

/-- A **unital** family of matrices, `Σ_t x_t M_t = 1`, is right injective. Source:
arXiv:2410.18947, `def:lri` (i) and the remark at lines 230–232. -/
theorem isRightInjective_of_sum_smul_eq_one {κ n : Type*} [Fintype κ] [Fintype n]
    [DecidableEq n] {M : κ → Matrix n n ℂ} {x : κ → ℂ} (hx : ∑ t, x t • M t = 1) :
    IsRightInjective M := by
  intro v hv
  calc v = Matrix.vecMul v (∑ t, x t • M t) := by rw [hx, Matrix.vecMul_one]
    _ = 0 := by simp [Matrix.vecMul_sum, Matrix.vecMul_smul, hv]

/-! ### Invertible neighbourhoods of every link -/

variable [Fintype V] [Fintype E] [∀ e, Fintype (D e)]

variable (Λ D) in
/-- **Invertible neighbourhoods of every link**, what a normal state on a big enough graph gives in
arXiv:2410.18947 (proof of the corollary, lines 1020–1024,
`LGT.PEPS.hasInvertibleNeighbourhoods_of_isNormal`): for every link `e`, disjoint injective regions
`Rt e ∋ t(e)` and `Ro e ∋ o(e)` not containing `e` (`def:inj-nbhd`, lines 836–852), where the
far region of each end contains no link at that end: `Ro e` contains no link at `t(e)` and
`Rt e` none at `o(e)`. The last condition is the correction of `def:inj-nbhd` that `thm:1` and
`thm:2` need (`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`). -/
structure HasInvertibleNeighbourhoods (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (Rt Ro : E → Finset (V ⊕ E)) : Prop where
  /-- The two regions of a link are disjoint. -/
  disjoint : ∀ e, Disjoint (Rt e) (Ro e)
  /-- The region at the target does not contain the link. -/
  link_notMem_dst : ∀ e, Sum.inr e ∉ Rt e
  /-- The region at the source does not contain the link. -/
  link_notMem_src : ∀ e, Sum.inr e ∉ Ro e
  /-- The region at the target contains the target. -/
  dst_mem : ∀ e, Sum.inl (Λ.dst e) ∈ Rt e
  /-- The region at the source contains the source. -/
  src_mem : ∀ e, Sum.inl (Λ.src e) ∈ Ro e
  /-- The region at the target is injective. -/
  injective_dst : ∀ e, IsInjectiveRegion Λ D A B (Rt e)
  /-- The region at the source is injective. -/
  injective_src : ∀ e, IsInjectiveRegion Λ D A B (Ro e)
  /-- The region at the source contains no link at the target. -/
  far_src : ∀ e e', (Λ.src e' = Λ.dst e ∨ Λ.dst e' = Λ.dst e) → Sum.inr e' ∉ Ro e
  /-- The region at the target contains no link at the source. -/
  far_dst : ∀ e e', (Λ.src e' = Λ.src e ∨ Λ.dst e' = Λ.src e) → Sum.inr e' ∉ Rt e

omit [Fintype V] [DecidableEq E] [∀ e, Fintype (D e)] in
/-- Matrices on the virtual legs at a vertex depend only on the matrices of the link ends at that
vertex. -/
theorem endpointAction_congr {Yh Yt Yh' Yt' : (e : E) → Matrix (D e) (D e) ℂ} {v : V}
    (hh : ∀ e, Λ.dst e = v → Yh e = Yh' e) (ht : ∀ e, Λ.src e = v → Yt e = Yt' e) :
    endpointAction Λ D Yh Yt v = endpointAction Λ D Yh' Yt' v := by
  funext η η'
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  have hp := p.property
  unfold endpointVertex at hp
  split_ifs at hp ⊢
  · rw [hh _ hp]
  · rw [ht _ hp]

variable [∀ v, Fintype (P v)] [∀ e, Fintype (K e)] [∀ v, DecidableEq (P v)]
  [∀ e, DecidableEq (K e)] {G : Type*} [Group G]

/-- **The intertwiner relations everywhere**, for left and right injective link tensors. If every
link has invertible neighbourhoods and the state is nonzero and invariant under the gauge
transformation at every vertex, then there are representations `ρt e` on the target legs and
`ρo e` on the source legs of all links with

* `Σ_τ' Rk_e(g)_{ττ'} B_e(τ') = ρt_e(g)⁻¹ B_e(τ)` and `Σ_τ' Lk_e(g)_{ττ'} B_e(τ') = B_e(τ) ρo_e(g)`
  on every link (`thm:1`, `eqB`), and
* `Q_v(g) A_v = gaugeAction ρt ρo⁻¹ g A_v` at every vertex (`thm:2`, `eq:13`).

These are the relations of `LGT.PEPS.gaugeOp_gpeps`, which conversely give the invariance.
Source: arXiv:2410.18947, `thm:2` (lines 955–997) at every vertex, as in the proof of the
corollary at lines 1020–1024. -/
theorem exists_intertwiners_of_gaugeOp_eq [∀ e, DecidableEq (D e)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {Rt Ro : E → Finset (V ⊕ E)}
    (hN : HasInvertibleNeighbourhoods Λ D A B Rt Ro)
    (hlri : ∀ e, IsLeftInjective (B e) ∧ IsRightInjective (B e)) (hΨ : gpeps Λ D A B ≠ 0)
    (hinv : ∀ v g, gaugeOp Λ Q Lk Rk (Pi.mulSingle v g) (gpeps Λ D A B) = gpeps Λ D A B) :
    ∃ ρt ρo : (e : E) → G →* Matrix (D e) (D e) ℂ,
      (∀ e g t, ∑ t', Rk e g t t' • B e t' = ρt e g⁻¹ * B e t) ∧
      (∀ e g t, ∑ t', Lk e g t t' • B e t' = B e t * ρo e g) ∧
      ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
        ∑ η', gaugeAction Λ D (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g v η η' * A v η' s := by
  have h := fun v : V ↦ exists_gaugeAction_vertexTensor_of_gaugeOp_eq (v₀ := v) Q Lk Rk Rt Ro
    (fun e _ ↦ hN.disjoint e) (fun e _ ↦ hN.link_notMem_dst e) (fun e _ ↦ hN.link_notMem_src e)
    (fun e _ ↦ hN.dst_mem e) (fun e _ ↦ hN.src_mem e) (fun e _ ↦ hN.injective_dst e)
    (fun e _ ↦ hN.injective_src e) (fun e he e' h' ↦ hN.far_src e e' (by rwa [he]))
    (fun e he e' h' ↦ hN.far_dst e e' (by rwa [he])) (fun e _ ↦ hlri e) hΨ (hinv v)
  choose ρt ρo hρt hρo hA using h
  refine ⟨fun e ↦ ρt (Λ.dst e) e, fun e ↦ ρo (Λ.src e) e, fun e ↦ hρt (Λ.dst e) e rfl,
    fun e ↦ hρo (Λ.src e) e rfl, fun v g η s ↦ ?_⟩
  rw [hA v g η s]
  unfold gaugeAction
  beta_reduce
  rw [endpointAction_congr (Yh' := fun e ↦ ρt (Λ.dst e) e g) (Yt' := fun e ↦ ρo (Λ.src e) e g⁻¹)
    (fun e he ↦ by rw [he]) (fun e he ↦ by rw [he])]

/-- **The intertwiner relations everywhere, for unital link tensors.** If every link has
invertible neighbourhoods, the link tensors are unital (`Σ_τ x_τ B_e(τ) = 1`), and the state is
nonzero and gauge invariant, then all link and vertex tensors satisfy their intertwiner
relations, as in `exists_intertwiners_of_gaugeOp_eq`. Source: arXiv:2410.18947, the corollary at
lines 1011–1025, with "normal" and "big enough" replaced by the invertible neighbourhoods that its
proof derives from them (lines 1020–1024); the corollary itself is
`LGT.PEPS.exists_intertwiners_of_gaugeOp_eq_of_isNormal`.

**Local fix (nonzero state):** as in `thm:2`; see
`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`. -/
theorem exists_intertwiners_of_gaugeOp_eq_of_unital [∀ e, DecidableEq (D e)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {Rt Ro : E → Finset (V ⊕ E)}
    (hN : HasInvertibleNeighbourhoods Λ D A B Rt Ro)
    (hunital : ∀ e, ∃ x : K e → ℂ, ∑ t, x t • B e t = 1) (hΨ : gpeps Λ D A B ≠ 0)
    (hinv : ∀ v g, gaugeOp Λ Q Lk Rk (Pi.mulSingle v g) (gpeps Λ D A B) = gpeps Λ D A B) :
    ∃ ρt ρo : (e : E) → G →* Matrix (D e) (D e) ℂ,
      (∀ e g t, ∑ t', Rk e g t t' • B e t' = ρt e g⁻¹ * B e t) ∧
      (∀ e g t, ∑ t', Lk e g t t' • B e t' = B e t * ρo e g) ∧
      ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
        ∑ η', gaugeAction Λ D (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g v η η' * A v η' s :=
  exists_intertwiners_of_gaugeOp_eq Q Lk Rk hN
    (fun e ↦ ⟨isLeftInjective_of_sum_smul_eq_one (hunital e).choose_spec,
      isRightInjective_of_sum_smul_eq_one (hunital e).choose_spec⟩) hΨ hinv

/-! ### Local on-site symmetry -/

variable (D) in
/-- The **trivial link tensor** `B_e = 1` on the trivial link space: a projected entangled pair
state without gauge field, read as a gauge-invariant one. Source: arXiv:2410.18947, proof of the
second corollary, lines 1036–1038. -/
def trivialLinkTensor [∀ e, DecidableEq (D e)] (e : E) (_ : PUnit.{u + 1}) :
    Matrix (D e) (D e) ℂ :=
  1

omit [DecidableEq V] [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)] in
/-- The gauge-invariant state of the trivial link tensors is the projected entangled pair state
with identity bond matrices. -/
theorem gpeps_trivialLinkTensor [∀ e, DecidableEq (D e)]
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ) (σ : (v : V) → P v)
    (τ : (e : E) → PUnit.{u + 1}) :
    gpeps Λ D A (trivialLinkTensor D) σ τ = network Λ.src Λ.dst D A (fun _ ↦ 1) σ :=
  gpeps_eq_network _ _ _ _ _ _

/-- A product of operators on the sites, acting on the state of the trivial link tensors with
trivial link transformations, acts on the projected entangled pair state with identity bond
matrices. -/
theorem gaugeOp_trivialLinkTensor [∀ e, DecidableEq (D e)]
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ) (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (k : V → G) (σ : (v : V) → P v) (τ : (e : E) → PUnit.{u + 1}) :
    gaugeOp Λ Q (fun _ ↦ (1 : G →* Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ))
      (fun _ ↦ 1) k (gpeps Λ D A (trivialLinkTensor D)) σ τ =
      ∑ σ', (∏ v, Q v (k v) (σ v) (σ' v)) * network Λ.src Λ.dst D A (fun _ ↦ 1) σ' := by
  simp [gaugeOp_eq_applyProduct, applyProduct_apply, gpeps_trivialLinkTensor]

/-- **A local on-site symmetry acts trivially on the vertex tensors, for invertible
neighbourhoods.** Let `ψ(A)` be the projected entangled pair state of the vertex tensors `A` with
identity bond matrices, nonzero and invariant under the on-site transformation `Q_{v₀}(g)` for
every `g`. If every link at `v₀` has invertible neighbourhoods in the state of the trivial link
tensors, as in `thm:2`, then `Q_{v₀}(g) A_{v₀} = A_{v₀}` for every `g`. Source:
arXiv:2410.18947, the corollary at lines 1026–1041 and its proof: `ψ(A)` is the gauge-invariant
state with `B = 1` and trivial link spaces, and `thm:2` applies. Here "normal" and "big enough"
are replaced by the invertible neighbourhoods of the links at `v₀` that the proof uses; the
corollary itself is `LGT.PEPS.vertexTensor_invariant_of_onsite_symmetry_of_isNormal`.

**Local fix (nonzero state):** as in `thm:2`; see
`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`. -/
theorem vertexTensor_invariant_of_onsite_symmetry [∀ e, DecidableEq (D e)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    {v₀ : V} (Rt Ro : E → Finset (V ⊕ E))
    (hdisj : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) → Disjoint (Rt e) (Ro e))
    (ht : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) → Sum.inr e ∉ Rt e)
    (ho : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) → Sum.inr e ∉ Ro e)
    (htv : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) → Sum.inl (Λ.dst e) ∈ Rt e)
    (hov : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) → Sum.inl (Λ.src e) ∈ Ro e)
    (hinjt : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) →
      IsInjectiveRegion Λ D A (trivialLinkTensor D) (Rt e))
    (hinjo : ∀ e, (Λ.src e = v₀ ∨ Λ.dst e = v₀) →
      IsInjectiveRegion Λ D A (trivialLinkTensor D) (Ro e))
    (hfart : ∀ e, Λ.dst e = v₀ → ∀ e', (Λ.src e' = v₀ ∨ Λ.dst e' = v₀) → Sum.inr e' ∉ Ro e)
    (hfaro : ∀ e, Λ.src e = v₀ → ∀ e', (Λ.src e' = v₀ ∨ Λ.dst e' = v₀) → Sum.inr e' ∉ Rt e)
    (hψ : network Λ.src Λ.dst D A (fun _ ↦ 1) ≠ 0)
    (hsym : ∀ g σ, ∑ σ', (∏ v, Q v (Pi.mulSingle v₀ g v) (σ v) (σ' v)) *
      network Λ.src Λ.dst D A (fun _ ↦ 1) σ' = network Λ.src Λ.dst D A (fun _ ↦ 1) σ)
    (g : G) (η : LocalConfig Λ.src Λ.dst D v₀) (s : P v₀) :
    ∑ s', Q v₀ g s s' * A v₀ η s' = A v₀ η s := by
  have hunit : ∀ e, ∑ t : PUnit.{u + 1}, (1 : ℂ) • trivialLinkTensor D e t = 1 := fun e ↦ by
    simp [trivialLinkTensor]
  have hΨ : gpeps Λ D A (trivialLinkTensor D) ≠ 0 := fun h ↦ hψ <| funext fun σ ↦ by
    rw [← gpeps_trivialLinkTensor A σ (fun _ ↦ PUnit.unit), h]
    rfl
  obtain ⟨ρt, ρo, hρt, hρo, hA⟩ := exists_gaugeAction_vertexTensor_of_gaugeOp_eq
    (K := fun _ ↦ PUnit.{u + 1}) Q (fun _ ↦ 1) (fun _ ↦ 1) Rt Ro hdisj ht ho htv hov hinjt hinjo
    hfart hfaro
    (fun e _ ↦ ⟨isLeftInjective_of_sum_smul_eq_one (hunit e),
      isRightInjective_of_sum_smul_eq_one (hunit e)⟩) hΨ
    fun g ↦ funext fun σ ↦ funext fun τ ↦ by
      rw [gaugeOp_trivialLinkTensor, hsym, gpeps_trivialLinkTensor]
  -- the trivial link tensors force the representations at `v₀` to be trivial
  have hone : ∀ (e : E) (g : G), (∑ t' : PUnit.{u + 1}, ((fun _ ↦ 1 : (e : E) →
      G →* Matrix PUnit.{u + 1} PUnit.{u + 1} ℂ) e) g PUnit.unit t' • trivialLinkTensor D e t') =
        1 := fun e g ↦ by simp [trivialLinkTensor]
  have ht1 : ∀ e, Λ.dst e = v₀ → ρt e g = 1 := fun e he ↦ by
    have h := hρt e he g⁻¹ PUnit.unit
    rw [hone, inv_inv, trivialLinkTensor, Matrix.mul_one] at h
    exact h.symm
  have ho1 : ∀ e, Λ.src e = v₀ → ρo e g⁻¹ = 1 := fun e he ↦ by
    have h := hρo e he g⁻¹ PUnit.unit
    rw [hone, trivialLinkTensor, Matrix.one_mul] at h
    exact h.symm
  rw [hA g η s]
  unfold gaugeAction
  rw [endpointAction_congr (Yh' := fun _ ↦ 1) (Yt' := fun _ ↦ 1) ht1 ho1, endpointAction_one]
  simp [Matrix.one_apply]

/-! ### Link tensors related by a linear map -/

section LinkMap

variable {K' : E → Type u}

/-- The weight relating the physical configurations of a region for two families of link tensors
`B' e t' = Σ_t W_e(t', t) B_e(t)`: the identity at a vertex and `W_e` at a link. -/
def linkWeight (W : (e : E) → K' e → K e → ℂ) :
    (x : V ⊕ E) → SitePhys P K' x → SitePhys P K x → ℂ
  | .inl v, s', s => (1 : Matrix (P v) (P v) ℂ) s' s
  | .inr e, t', t => W e t' t

omit [Fintype V] [∀ e, DecidableEq (K e)] in
/-- **Link tensors related by a linear map.** If `B' e t' = Σ_t W_e(t', t) B_e(t)` at every link
of a region, the blocked tensor of the region for `B'` is that for `B` with the weights
`linkWeight W` applied to its physical configurations. -/
theorem blocked_eq_sum_linkWeight (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} {B' : (e : E) → K' e → Matrix (D e) (D e) ℂ}
    (W : (e : E) → K' e → K e → ℂ) {R : Finset (V ⊕ E)}
    (hB : ∀ e, Sum.inr e ∈ R → ∀ t', B' e t' = ∑ t, W e t' t • B e t)
    (φ' : RegionPhys P K' R) (γ : BoundaryConfig Λ D R) :
    blocked Λ D A B' R φ' γ =
      ∑ φ : RegionPhys P K R, (∏ x, linkWeight W x.val (φ' x) (φ x)) * blocked Λ D A B R φ γ := by
  unfold blocked
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum
    (fun x s ↦ linkWeight W x.val (φ' x) s * siteFactor Λ D A B R x s (glue γ ι))]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rcases x with ⟨v | e, h⟩
  · simp only [siteFactor, linkWeight]
    change _ = (1 : Matrix (P v) (P v) ℂ).mulVec (A v _) _
    rw [Matrix.one_mulVec]
  · simp only [siteFactor, linkWeight]
    rw [hB e h (φ' ⟨.inr e, h⟩)]
    simp [Matrix.sum_apply]

omit [Fintype V] [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)] in
/-- **Injectivity passes back along a linear map of the link tensors.** If the region is injective
for link tensors `B' e t' = Σ_t W_e(t', t) B_e(t)`, it is injective for `B`. -/
theorem IsInjectiveRegion.of_linkWeight [∀ v, Finite (P v)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} {B' : (e : E) → K' e → Matrix (D e) (D e) ℂ}
    {R : Finset (V ⊕ E)} (hinj : IsInjectiveRegion Λ D A B' R) (W : (e : E) → K' e → K e → ℂ)
    (hB : ∀ e, Sum.inr e ∈ R → ∀ t', B' e t' = ∑ t, W e t' t • B e t) :
    IsInjectiveRegion Λ D A B R := by
  classical
  have : ∀ v, Fintype (P v) := fun v ↦ Fintype.ofFinite (P v)
  intro c c' hcc
  refine hinj (funext fun φ' ↦ ?_)
  have hc : ∀ c : BoundaryConfig Λ D R → ℂ, ∑ γ, c γ * blocked Λ D A B' R φ' γ =
      ∑ φ : RegionPhys P K R,
        (∏ x, linkWeight W x.val (φ' x) (φ x)) * ∑ γ, c γ * blocked Λ D A B R φ γ := by
    intro c
    simp_rw [blocked_eq_sum_linkWeight A W hB φ', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    ring
  simp only
  rw [hc, hc]
  simp_rw [fun φ ↦ congrFun hcc φ]

end LinkMap

/-! ### Normal vertex tensors on a big enough graph -/

section Normal

omit [Fintype V] [∀ e, Fintype (D e)] in
variable (Λ) in
/-- The **full region** of a set `S` of vertices: the vertices of `S` and the links with both ends
in `S`, the full subgraph on `S` in the barycentric subdivision. Source: arXiv:2410.18947,
lines 729–735 (blocking along full subgraphs). -/
def fullRegion (S : Finset V) : Finset (V ⊕ E) :=
  S.disjSum (Finset.univ.filter fun e ↦ Λ.src e ∈ S ∧ Λ.dst e ∈ S)

omit [DecidableEq E] [Fintype V] [∀ e, Fintype (D e)] in
@[simp]
theorem inl_mem_fullRegion {S : Finset V} {v : V} : Sum.inl v ∈ fullRegion Λ S ↔ v ∈ S :=
  Finset.inl_mem_disjSum

omit [DecidableEq E] [Fintype V] [∀ e, Fintype (D e)] in
@[simp]
theorem inr_mem_fullRegion {S : Finset V} {e : E} :
    Sum.inr e ∈ fullRegion Λ S ↔ Λ.src e ∈ S ∧ Λ.dst e ∈ S := by
  simp [fullRegion]

omit [DecidableEq E] [Fintype V] [∀ e, Fintype (D e)] in
/-- The full regions of disjoint sets of vertices are disjoint. -/
theorem disjoint_fullRegion {S S' : Finset V} (h : Disjoint S S') :
    Disjoint (fullRegion Λ S) (fullRegion Λ S') := by
  rw [Finset.disjoint_left]
  rintro (v | e) h₁ h₂
  · simp only [inl_mem_fullRegion] at h₁ h₂
    exact Finset.disjoint_left.mp h h₁ h₂
  · simp only [inr_mem_fullRegion] at h₁ h₂
    exact Finset.disjoint_left.mp h h₁.1 h₂.1

variable (Λ D) in
/-- **Normal vertex tensors**, with respect to a family `𝒩` of sets of vertices: the projected
entangled pair state `Ψ_Γ(A)` of the vertex tensors becomes injective after blocking each region
of `𝒩`. The state `Ψ_Γ(A)` is read as the gauge-invariant state of the trivial link tensors
(`LGT.PEPS.trivialLinkTensor`), as in the proof of the second corollary (arXiv:2410.18947,
lines 1036–1038), and a region `S` as its full subgraph (`fullRegion`, lines 729–735), whose
blocked tensor is `𝕋_S(A)` of `lem:blocking` (lines 701–728).

Source: arXiv:2410.18947, line 372 ("the vertex tensors become injective after blocking
rectangular (say `2 × 2`) regions, i.e. `A` is normal"), and Molnár, Garre-Rubio,
Pérez-García, Schuch and Cirac, arXiv:1804.04964, Section `sec:normal` ("We call a PEPS normal,
if blocking tensors in certain regions results in injective tensors"). The family `𝒩` is the
family of "certain regions": the `2 × 2` squares of the square lattice, the `L × K` rectangles of
arXiv:1804.04964, or the balls of a fixed radius of a general graph.

**Local fix (normal, big enough):** arXiv:2410.18947 does not define a normal state on a
general graph; this definition, with `LGT.PEPS.IsBigEnough`, is the reading adopted here. See
`docs/paper-gaps/bgmpzc24_big_enough.tex`. -/
def IsNormal [∀ e, DecidableEq (D e)] (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (𝒩 : Set (Finset V)) : Prop :=
  ∀ S ∈ 𝒩, IsInjectiveRegion Λ D A (trivialLinkTensor D) (fullRegion Λ S)

variable (Λ) in
/-- A graph is **big enough** for a family `𝒩` of sets of vertices if at every link `e` there are
two disjoint members of `𝒩`, one containing the target `t(e)` and the other the source `o(e)`.
For normal vertex tensors with respect to `𝒩` these are "the injective regions, which can be
constructed for each edge by the normality of the vertex tensors" and which "do not overlap"
(arXiv:2410.18947, proof of the corollary, lines 1020–1024). Their full regions are invertible
neighbourhoods of `e` (`def:inj-nbhd`, lines 836–852) in which the far region contains no link at
the near end (`LGT.PEPS.hasInvertibleNeighbourhoods_of_isNormal`).

**Local fix (normal, big enough):** see `LGT.PEPS.IsNormal` and
`docs/paper-gaps/bgmpzc24_big_enough.tex`. -/
def IsBigEnough (𝒩 : Set (Finset V)) : Prop :=
  ∀ e : E, ∃ St ∈ 𝒩, ∃ So ∈ 𝒩, Λ.dst e ∈ St ∧ Λ.src e ∈ So ∧ Disjoint St So

omit [Fintype V] [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)] in
/-- **The regions of a normal state stay injective for unital link tensors.** If the vertex
tensors are normal with respect to `𝒩` and the link tensors are unital, `Σ_t x_t B_e(t) = 1`,
then the full region of every member of `𝒩` is injective in the gauge-invariant state of `A` and
`B`: the functional `x` on the links of the region turns its blocked tensor into that of the
trivial link tensors. Source: arXiv:2410.18947, proof of the corollary at lines 1020–1024, and
the caption at lines 945–950. -/
theorem IsNormal.isInjectiveRegion [∀ e, DecidableEq (D e)] [∀ v, Finite (P v)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} {𝒩 : Set (Finset V)} (hN : IsNormal Λ D A 𝒩)
    (hunital : ∀ e, ∃ x : K e → ℂ, ∑ t, x t • B e t = 1) {S : Finset V} (hS : S ∈ 𝒩) :
    IsInjectiveRegion Λ D A B (fullRegion Λ S) :=
  (hN S hS).of_linkWeight (fun e _ t ↦ (hunital e).choose t)
    fun e _ _ ↦ (hunital e).choose_spec.symm

omit [Fintype V] [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)] in
/-- **A normal state on a big enough graph has invertible neighbourhoods of every link.** If the
vertex tensors are normal with respect to `𝒩`, the graph is big enough for `𝒩`, and the link
tensors are unital, then the full regions of the two members of `𝒩` at the ends of each link are
invertible neighbourhoods of the link in which the far region contains no link at the near end.
Source: arXiv:2410.18947, proof of the corollary at lines 1020–1024. -/
theorem hasInvertibleNeighbourhoods_of_isNormal [∀ e, DecidableEq (D e)] [∀ v, Finite (P v)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} {𝒩 : Set (Finset V)} (hN : IsNormal Λ D A 𝒩)
    (hbig : IsBigEnough Λ 𝒩) (hunital : ∀ e, ∃ x : K e → ℂ, ∑ t, x t • B e t = 1) :
    ∃ Rt Ro : E → Finset (V ⊕ E), HasInvertibleNeighbourhoods Λ D A B Rt Ro := by
  choose St hSt So hSo ht ho hd using hbig
  have hno : ∀ e v, v ∈ St e → v ∉ So e := fun e _ h ↦ Finset.disjoint_left.mp (hd e) h
  refine ⟨fun e ↦ fullRegion Λ (St e), fun e ↦ fullRegion Λ (So e),
    { disjoint := fun e ↦ disjoint_fullRegion (hd e)
      link_notMem_dst := fun e h ↦ hno e _ (inr_mem_fullRegion.mp h).1 (ho e)
      link_notMem_src := fun e h ↦ hno e _ (ht e) (inr_mem_fullRegion.mp h).2
      dst_mem := fun e ↦ inl_mem_fullRegion.mpr (ht e)
      src_mem := fun e ↦ inl_mem_fullRegion.mpr (ho e)
      injective_dst := fun e ↦ hN.isInjectiveRegion hunital (hSt e)
      injective_src := fun e ↦ hN.isInjectiveRegion hunital (hSo e)
      far_src := fun e e' he' h ↦ ?_
      far_dst := fun e e' he' h ↦ ?_ }⟩
  · obtain ⟨h₁, h₂⟩ := inr_mem_fullRegion.mp h
    rcases he' with he' | he'
    · exact hno e _ (ht e) (he' ▸ h₁)
    · exact hno e _ (ht e) (he' ▸ h₂)
  · obtain ⟨h₁, h₂⟩ := inr_mem_fullRegion.mp h
    rcases he' with he' | he'
    · exact hno e _ (he' ▸ h₁) (ho e)
    · exact hno e _ (he' ▸ h₂) (ho e)

/-- **First corollary of `thm:2`.** Let the vertex tensors be normal on a big enough graph
(with respect to the same family of regions), the link tensors unital (`Σ_τ x_τ B_e(τ) = 1`), and
the state nonzero and gauge invariant. Then all link and vertex tensors satisfy their intertwiner
relations: there are representations `ρt e` on the target and `ρo e` on the source legs of all
links with `Σ_τ' Rk_e(g)_{ττ'} B_e(τ') = ρt_e(g)⁻¹ B_e(τ)` and
`Σ_τ' Lk_e(g)_{ττ'} B_e(τ') = B_e(τ) ρo_e(g)` on every link (`thm:1`) and
`Q_v(g) A_v = gaugeAction ρt ρo⁻¹ g A_v` at every vertex (`thm:2`, `eq:13`).
Source: arXiv:2410.18947, the corollary at lines 1011–1025.

**Local fix (normal, big enough):** the definitions `LGT.PEPS.IsNormal` and
`LGT.PEPS.IsBigEnough`; see `docs/paper-gaps/bgmpzc24_big_enough.tex`.

**Local fix (nonzero state):** as in `thm:2`; see
`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`. -/
theorem exists_intertwiners_of_gaugeOp_eq_of_isNormal [∀ e, DecidableEq (D e)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (Lk Rk : (e : E) → G →* Matrix (K e) (K e) ℂ) {𝒩 : Set (Finset V)} (hN : IsNormal Λ D A 𝒩)
    (hbig : IsBigEnough Λ 𝒩) (hunital : ∀ e, ∃ x : K e → ℂ, ∑ t, x t • B e t = 1)
    (hΨ : gpeps Λ D A B ≠ 0)
    (hinv : ∀ v g, gaugeOp Λ Q Lk Rk (Pi.mulSingle v g) (gpeps Λ D A B) = gpeps Λ D A B) :
    ∃ ρt ρo : (e : E) → G →* Matrix (D e) (D e) ℂ,
      (∀ e g t, ∑ t', Rk e g t t' • B e t' = ρt e g⁻¹ * B e t) ∧
      (∀ e g t, ∑ t', Lk e g t t' • B e t' = B e t * ρo e g) ∧
      ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
        ∑ η', gaugeAction Λ D (fun e g ↦ ρt e g) (fun e g ↦ ρo e g⁻¹) g v η η' * A v η' s :=
  let ⟨_, _, hNb⟩ := hasInvertibleNeighbourhoods_of_isNormal hN hbig hunital
  exists_intertwiners_of_gaugeOp_eq_of_unital Q Lk Rk hNb hunital hΨ hinv

/-- **Second corollary of `thm:2`: a local on-site symmetry of a normal state acts trivially on
the vertex tensors.** Let `ψ(A)` be the projected entangled pair state of the vertex tensors `A`,
normal on a big enough graph (with respect to the same family of regions), nonzero and invariant
under the on-site transformation `Q_{v₀}(g)` for every `g`. Then `Q_{v₀}(g) A_{v₀} = A_{v₀}`
for every `g`. The source assumes the invariance at every vertex and concludes at every vertex;
here the invariance at `v₀` gives the conclusion at `v₀`. Source: arXiv:2410.18947, the corollary
at lines 1026–1041.

**Local fix (normal, big enough):** the definitions `LGT.PEPS.IsNormal` and
`LGT.PEPS.IsBigEnough`; see `docs/paper-gaps/bgmpzc24_big_enough.tex`.

**Local fix (nonzero state):** as in `thm:2`; see
`docs/paper-gaps/bgmpzc24_invertible_neighbourhoods.tex`. -/
theorem vertexTensor_invariant_of_onsite_symmetry_of_isNormal [∀ e, DecidableEq (D e)]
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ} (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    {𝒩 : Set (Finset V)} (hN : IsNormal Λ D A 𝒩) (hbig : IsBigEnough Λ 𝒩) {v₀ : V}
    (hψ : network Λ.src Λ.dst D A (fun _ ↦ 1) ≠ 0)
    (hsym : ∀ g σ, ∑ σ', (∏ v, Q v (Pi.mulSingle v₀ g v) (σ v) (σ' v)) *
      network Λ.src Λ.dst D A (fun _ ↦ 1) σ' = network Λ.src Λ.dst D A (fun _ ↦ 1) σ)
    (g : G) (η : LocalConfig Λ.src Λ.dst D v₀) (s : P v₀) :
    ∑ s', Q v₀ g s s' * A v₀ η s' = A v₀ η s := by
  obtain ⟨Rt, Ro, h⟩ := hasInvertibleNeighbourhoods_of_isNormal (K := fun _ ↦ PUnit.{u + 1})
    (B := trivialLinkTensor D) hN hbig fun e ↦ ⟨1, by simp [trivialLinkTensor]⟩
  exact vertexTensor_invariant_of_onsite_symmetry Q Rt Ro (fun e _ ↦ h.disjoint e)
    (fun e _ ↦ h.link_notMem_dst e) (fun e _ ↦ h.link_notMem_src e) (fun e _ ↦ h.dst_mem e)
    (fun e _ ↦ h.src_mem e) (fun e _ ↦ h.injective_dst e) (fun e _ ↦ h.injective_src e)
    (fun e he e' h' ↦ h.far_src e e' (by rwa [he])) (fun e he e' h' ↦ h.far_dst e e' (by rwa [he]))
    hψ hsym g η s

end Normal

end PEPS

end LGT
