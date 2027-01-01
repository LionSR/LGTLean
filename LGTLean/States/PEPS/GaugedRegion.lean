/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.BlockedRegion
import LGTLean.States.PEPS.GaugedRegionMap
import LGTLean.States.PEPS.Gauging

/-!
# The blocked tensor of a gauged projected entangled pair state

Let `B_v`, `B_e` be the tensors of the gauged state of a projected entangled pair state with vertex
tensors `A_v` (`LGT.PEPS.gaugedVertex`, `LGT.PEPS.gaugedLink`), and `Γ` a region that contains both
ends of each of its links; the links on its boundary are not in it. This file computes the
blocked tensor of `Γ` for the gauged state (`LGT.PEPS.blocked_gaugedVertex`) and identifies it
with the map of `LGTLean/States/PEPS/GaugedRegionMap.lean`
(`LGT.PEPS.curryPhys_comp_blockedMap`). The hypotheses there on the whole region follow from those
of the source on the tensors: if `Q_v(g) A_v = V(g) A_v` at every vertex, with inverse matrices on
the two ends of a bond, then `U_Γ(g) A_Γ = A_Γ V_∂Γ(g)` (`LGT.PEPS.regionGauge_matterMap`); and if
`A_Γ` is injective, `V_∂Γ` is a representation, also when the matrices on the single legs are a
projective one (`LGT.PEPS.matterBoundaryRep`).

For `Γ` connected through its own links and `A_Γ` injective this gives:

* the blocked tensor of the gauged state is `G`-injective for `V(g) ⊗ R'(g)` on the boundary legs
  if and only if no vertex of `Γ` has two boundary legs
  (`LGT.PEPS.isGInjective_blockedMap_gauged_iff`);
* with one label in `G` for every boundary vertex, copied to its legs, it is always `G`-injective
  (`LGT.PEPS.isGInjective_blockedMap_gauged_comp_mergeLabels`);
* its rank is `|G|^{|ΔΓ|-1} dim 𝕍_∂Γ`, with `ΔΓ` the vertices with a boundary leg
  (`LGT.PEPS.finrank_range_blockedMap_gauged`).

The first statement without corners is the claim of the source; the corners are the case that its
footnote sets aside. **Scope restriction (finite gauge group):** the source allows a compact group.
See `docs/paper-gaps/hvscv15_corners.tex`.

Source: arXiv:1407.1025v2, lines 173–209 and 1273; the footnote is on line 193. The same claim, with
a proof that assumes only that the region is connected, is in arXiv:1412.5604v3, lines 1339–1370.

## Main definitions

* `LGT.PEPS.LinkClosed`, `LGT.PEPS.regionLattice` — regions with both ends of their links.
* `LGT.PEPS.legFoot` — the vertex of a boundary leg.
* `LGT.PEPS.blockedMap` — a blocked tensor as a linear map.
* `LGT.PEPS.gaugedBoundaryRep` — the representation `V(g) ⊗ R'(g)` on the boundary legs.
* `LGT.PEPS.copyLabels` — the isometry copying a label to the legs at a vertex.
-/

open TNLean.Network.DependentBondNetwork TNLean.PEPS
open scoped Kronecker

namespace LGT

namespace PEPS

universe u

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} {D : E → Type*}
  {P : V → Type u} {R : Finset (V ⊕ E)}

/-! ### Regions closed under the ends of their links -/

variable (Λ R) in
/-- The region contains both ends of each of its links. -/
def LinkClosed : Prop :=
  ∀ e, Sum.inr e ∈ R → Sum.inl (Λ.src e) ∈ R ∧ Sum.inl (Λ.dst e) ∈ R

/-- The lattice of the vertices and links in a region. -/
def regionLattice (hR : LinkClosed Λ R) :
    Lattice {v : V // Sum.inl v ∈ R} {e : E // Sum.inr e ∈ R} where
  src e := ⟨Λ.src e.val, (hR e.val e.property).1⟩
  dst e := ⟨Λ.dst e.val, (hR e.val e.property).2⟩

omit [DecidableEq V] [DecidableEq E] in
theorem endSite_mem (hR : LinkClosed Λ R) {p : Endpoint E} (h : Touches Λ R p) :
    Sum.inl (endpointVertex Λ.src Λ.dst p) ∈ R := by
  rcases h with h | h
  · obtain ⟨e, _ | _⟩ := p
    exacts [(hR e h).1, (hR e h).2]
  · exact h

/-- The vertex of an endpoint touching the region. -/
def touchVertex (hR : LinkClosed Λ R) (p : {p // Touches Λ R p}) : {v : V // Sum.inl v ∈ R} :=
  ⟨endpointVertex Λ.src Λ.dst p.val, endSite_mem hR p.property⟩

/-- **The vertex of a boundary leg** of the region. -/
def legFoot (hR : LinkClosed Λ R) (p : {p // IsBoundary Λ R p}) : {v : V // Sum.inl v ∈ R} :=
  touchVertex hR ⟨p.val, p.property.1⟩

/-- Boundary and inner labels are the labels of all endpoints touching the region. -/
def glueEquiv (Λ : Lattice V E) (D : E → Type*) (R : Finset (V ⊕ E)) :
    BoundaryConfig Λ D R × InnerConfig Λ D R ≃ TouchConfig Λ D R where
  toFun c := glue c.1 c.2
  invFun c := (fun p ↦ c ⟨p.val, p.property.1⟩, fun p ↦ c ⟨p.val, Or.inl p.property.1⟩)
  left_inv c := by
    refine Prod.ext (funext fun p ↦ ?_) (funext fun p ↦ ?_)
    · simp [glue, p.property.2]
    · simp [glue, p.property]
  right_inv c := by
    funext p
    by_cases h : IsInner Λ R p.val <;> simp [glue, h]

/-- The labels at one vertex of the region. -/
def atVertex (c : TouchConfig Λ D R) (v : {v : V // Sum.inl v ∈ R}) :
    LocalConfig Λ.src Λ.dst D v.val :=
  fun q ↦ c ⟨q.val, Or.inr (by rw [endSite, q.property]; exact v.property)⟩

/-- Labels on the endpoints touching the region are labels at each of its vertices. -/
def atVertexEquiv (D : E → Type*) (hR : LinkClosed Λ R) :
    TouchConfig Λ D R ≃ ((v : {v : V // Sum.inl v ∈ R}) → LocalConfig Λ.src Λ.dst D v.val) where
  toFun := atVertex
  invFun x p := x (touchVertex hR p) ⟨p.val, rfl⟩
  left_inv _ := rfl
  right_inv x := by
    funext ⟨v, hv⟩ ⟨p, hp⟩
    dsimp only at hp
    subst hp
    rfl

/-- The two ends of a link of the region. -/
def linkEnd (c : TouchConfig Λ D R) (e : {e : E // Sum.inr e ∈ R}) (b : Bool) : D e.val :=
  c ⟨(e.val, b), Or.inl e.property⟩

omit [DecidableEq V] [DecidableEq E] in
/-- A product over the sites of a region is a product over its vertices and one over its links. -/
theorem prod_region [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (F : {x // x ∈ R} → ℂ) :
    ∏ x, F x = (∏ v : {v : V // Sum.inl v ∈ R}, F ⟨.inl v.val, v.property⟩) *
      ∏ e : {e : E // Sum.inr e ∈ R}, F ⟨.inr e.val, e.property⟩ := by
  rw [← (Equiv.subtypeSum (p := fun x ↦ x ∈ R)).symm.prod_comp, Fintype.prod_sum_type]
  rfl

/-! ### The contraction of the vertex tensors of a region -/

variable [Fintype V] [Fintype E] [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)]

/-- The matter configurations of a region. -/
abbrev RegionMatter (P : V → Type u) (R : Finset (V ⊕ E)) :=
  (v : {v : V // Sum.inl v ∈ R}) → P v.val

/-- The physical configuration of a region with matter `σ` and link labels `τ`. -/
def regionPhys {K : E → Type u} (σ : RegionMatter P R)
    (τ : (e : {e : E // Sum.inr e ∈ R}) → K e.val) : RegionPhys P K R
  | ⟨.inl v, h⟩ => σ ⟨v, h⟩
  | ⟨.inr e, h⟩ => τ ⟨e, h⟩

variable (Λ D R) in
/-- The blocked tensor of the region for the state without gauge field: the link tensors are
identity bonds, and a link carries no physical degree of freedom. -/
noncomputable def matterBlocked (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (σ : RegionMatter P R) (γ : BoundaryConfig Λ D R) : ℂ :=
  blocked Λ D A (K := fun _ ↦ PUnit.{u + 1}) (fun _ _ ↦ 1) R (regionPhys σ fun _ ↦ ⟨⟩) γ

theorem matterBlocked_eq (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (σ : RegionMatter P R) (γ : BoundaryConfig Λ D R) :
    matterBlocked Λ D R A σ γ = ∑ ι : InnerConfig Λ D R,
      (∏ v, A v.val (atVertex (glue γ ι) v) (σ v)) *
        ∏ e, (1 : Matrix (D e.val) (D e.val) ℂ) (linkEnd (glue γ ι) e true)
          (linkEnd (glue γ ι) e false) :=
  Finset.sum_congr rfl fun _ _ ↦ prod_region _

/-! ### The virtual action on the boundary of a region -/

/-- The matrix entry on one virtual leg of `Yh e` at the target of `e`, acting by its transpose,
and of `Yt e` at the source. -/
def legFactor (Yh Yt : (e : E) → Matrix (D e) (D e) ℂ) (p : Endpoint E) (a b : D p.1) : ℂ :=
  if p.2 then Yh p.1 b a else Yt p.1 a b

variable (Λ D R) in
/-- The matrix on the boundary labels of a region of `Yh e` on the legs at the targets of the links
and `Yt e` on those at the sources; the analogue of `LGT.PEPS.endpointAction` for a region. -/
def boundaryMatrix (Yh Yt : (e : E) → Matrix (D e) (D e) ℂ) :
    Matrix (BoundaryConfig Λ D R) (BoundaryConfig Λ D R) ℂ :=
  fun γ γ' ↦ ∏ p, legFactor Yh Yt p.val (γ p) (γ' p)

/-- An endpoint touching the region is on the boundary or inner. -/
def touchEquiv (Λ : Lattice V E) (R : Finset (V ⊕ E)) :
    {p // Touches Λ R p} ≃ {p // IsBoundary Λ R p} ⊕ {p // IsInner Λ R p} where
  toFun p := if h : IsInner Λ R p.val then .inr ⟨p.val, h⟩ else .inl ⟨p.val, p.property, h⟩
  invFun := Sum.elim (fun p ↦ ⟨p.val, p.property.1⟩) fun p ↦ ⟨p.val, Or.inl p.property.1⟩
  left_inv p := by
    by_cases h : IsInner Λ R p.val <;> simp [h]
  right_inv := by
    rintro (p | p)
    · simp [p.property.2]
    · simp [p.property]

/-- Endpoints touching the region, by vertex. -/
def touchSigmaEquiv (hR : LinkClosed Λ R) :
    {p // Touches Λ R p} ≃
      Σ v : {v : V // Sum.inl v ∈ R}, IncidentEndpoint Λ.src Λ.dst v.val where
  toFun p := ⟨touchVertex hR p, ⟨p.val, rfl⟩⟩
  invFun x := ⟨x.2.val, Or.inr (by rw [endSite, x.2.property]; exact x.1.property)⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨v, hv⟩, ⟨p, hp⟩⟩
    dsimp only at hp
    subst hp
    rfl

/-- The inner labels are the labels at the two ends (target, source) of each link of the
region. -/
def innerEndsEquiv (D : E → Type*) (hR : LinkClosed Λ R) :
    InnerConfig Λ D R ≃ ((e : {e : E // Sum.inr e ∈ R}) → D e.val × D e.val) where
  toFun ι e := (ι ⟨(e.val, true), e.property, endSite_mem hR (Or.inl e.property)⟩,
    ι ⟨(e.val, false), e.property, endSite_mem hR (Or.inl e.property)⟩)
  invFun x
    | ⟨(e, true), h⟩ => (x ⟨e, h.1⟩).1
    | ⟨(e, false), h⟩ => (x ⟨e, h.1⟩).2
  left_inv ι := by
    funext ⟨⟨e, b⟩, h⟩
    cases b <;> rfl
  right_inv _ := rfl

/-- The inner endpoints are the two ends of the links of the region. -/
def innerEquivBool (hR : LinkClosed Λ R) :
    {e : E // Sum.inr e ∈ R} × Bool ≃ {p // IsInner Λ R p} where
  toFun x := ⟨(x.1.val, x.2), x.1.property, endSite_mem hR (Or.inl x.1.property)⟩
  invFun p := (⟨p.val.1, p.property.1⟩, p.val.2)
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype V] in
/-- Matrices on the inner legs cancel in the bonds when those of the two ends of a link are
inverse. -/
theorem sum_inner_legFactor (hR : LinkClosed Λ R) {Yh Yt : (e : E) → Matrix (D e) (D e) ℂ}
    (hY : ∀ e, Yh e * Yt e = 1) (γ γ' : BoundaryConfig Λ D R) (ι' : InnerConfig Λ D R) :
    ∑ ι : InnerConfig Λ D R, (∏ p, legFactor Yh Yt p.val (ι p) (ι' p)) *
        ∏ e, (1 : Matrix (D e.val) (D e.val) ℂ) (linkEnd (glue γ ι) e true)
          (linkEnd (glue γ ι) e false) =
      ∏ e, (1 : Matrix (D e.val) (D e.val) ℂ) (linkEnd (glue γ' ι') e true)
        (linkEnd (glue γ' ι') e false) := by
  have hin : ∀ (e : {e : E // Sum.inr e ∈ R}) (b : Bool), IsInner Λ R (e.val, b) :=
    fun e b ↦ ⟨e.property, endSite_mem hR (Or.inl e.property)⟩
  have hl : ∀ (γ : BoundaryConfig Λ D R) (ι : InnerConfig Λ D R) (e) (b : Bool),
      linkEnd (glue γ ι) e b = ι ⟨(e.val, b), hin e b⟩ := fun γ ι e b ↦ by
    simp [linkEnd, glue, hin e b]
  have hone : ∀ (γ : BoundaryConfig Λ D R) (ι : InnerConfig Λ D R) (e),
      (1 : Matrix (D e.val) (D e.val) ℂ) (linkEnd (glue γ ι) e true)
        (linkEnd (glue γ ι) e false) =
      (1 : Matrix (D e.val) (D e.val) ℂ) (ι ⟨(e.val, true), hin e true⟩)
        (ι ⟨(e.val, false), hin e false⟩) := fun γ ι e ↦
    congrArg₂ (fun a b : D e.val ↦ (1 : Matrix (D e.val) (D e.val) ℂ) a b)
      (hl γ ι e true) (hl γ ι e false)
  simp only [hone]
  rw [← (innerEndsEquiv D hR).symm.sum_comp]
  have : ∀ x : (e : {e : E // Sum.inr e ∈ R}) → D e.val × D e.val,
      (∏ p, legFactor Yh Yt p.val ((innerEndsEquiv D hR).symm x p) (ι' p)) *
        ∏ e, (1 : Matrix (D e.val) (D e.val) ℂ)
          ((innerEndsEquiv D hR).symm x ⟨(e.val, true), hin e true⟩)
          ((innerEndsEquiv D hR).symm x ⟨(e.val, false), hin e false⟩) =
      ∏ e, Yh e.val (ι' ⟨(e.val, true), hin e true⟩) (x e).1 *
        Yt e.val (x e).2 (ι' ⟨(e.val, false), hin e false⟩) *
          (1 : Matrix (D e.val) (D e.val) ℂ) (x e).1 (x e).2 := by
    intro x
    rw [← (innerEquivBool hR).prod_comp, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [Fintype.prod_bool]
    rfl
  simp only [this]
  rw [← Fintype.prod_sum (fun (e : {e : E // Sum.inr e ∈ R}) (y : D e.val × D e.val) ↦
    Yh e.val (ι' ⟨(e.val, true), hin e true⟩) y.1 *
        Yt e.val y.2 (ι' ⟨(e.val, false), hin e false⟩) *
          (1 : Matrix (D e.val) (D e.val) ℂ) y.1 y.2)]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Fintype.sum_prod_type]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]
  rw [← Matrix.mul_apply, hY, Matrix.one_apply]

/-- **Virtual matrices at the vertices of a region move to its boundary.** -/
theorem matterBlocked_endpointAction (hR : LinkClosed Λ R)
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    {Yh Yt : (e : E) → Matrix (D e) (D e) ℂ} (hY : ∀ e, Yh e * Yt e = 1)
    (σ : RegionMatter P R) (γ : BoundaryConfig Λ D R) :
    matterBlocked Λ D R (fun v η s ↦ ∑ η', endpointAction Λ D Yh Yt v η η' * A v η' s) σ γ =
      ∑ γ', boundaryMatrix Λ D R Yh Yt γ γ' * matterBlocked Λ D R A σ γ' := by
  have hv : ∀ ι : InnerConfig Λ D R,
      ∏ v : {v : V // Sum.inl v ∈ R}, ∑ η', endpointAction Λ D Yh Yt v.val
        (atVertex (glue γ ι) v) η' * A v.val η' (σ v) =
      ∑ γ', ∑ ι', boundaryMatrix Λ D R Yh Yt γ γ' *
        (∏ p, legFactor Yh Yt p.val (ι p) (ι' p)) *
          ∏ v, A v.val (atVertex (glue γ' ι') v) (σ v) := by
    intro ι
    rw [Fintype.prod_sum, ← (atVertexEquiv D hR).sum_comp, ← (glueEquiv Λ D R).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun γ' _ ↦ Finset.sum_congr rfl fun ι' _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    have h1 : ∏ v : {v : V // Sum.inl v ∈ R}, endpointAction Λ D Yh Yt v.val
        (atVertex (glue γ ι) v) (atVertex (glue γ' ι') v) =
        ∏ p, legFactor Yh Yt p.val (glue γ ι p) (glue γ' ι' p) := by
      rw [← (touchSigmaEquiv hR).symm.prod_comp, Fintype.prod_sigma]
      rfl
    refine h1.trans ?_
    rw [← (touchEquiv Λ R).symm.prod_comp, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      simp [touchEquiv, glue, p.property.2]
    · refine Finset.prod_congr rfl fun p _ ↦ ?_
      simp [touchEquiv, glue, p.property]
  simp only [matterBlocked_eq, hv, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ' _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι' _ ↦ ?_
  rw [← sum_inner_legFactor hR hY γ γ' ι', Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  ring

/-! ### The blocked tensor of the gauged state -/

section Gauged

variable [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)] {G : Type u} [Group G]
  [Fintype G] [DecidableEq G]
  (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)

/-- Labels in `D_e × G` as pairs of labels. -/
def labelsProdEquiv {S : Type*} (D : S → Type*) (X : Type*) :
    ((p : S) → D p × X) ≃ ((p : S) → D p) × (S → X) where
  toFun c := (fun p ↦ (c p).1, fun p ↦ (c p).2)
  invFun c p := (c.1 p, c.2 p)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Matter operators `Q_v(k_v)` on the vertices of a region, as a matrix. -/
def regionMatrix (Q : (v : V) → G →* Matrix (P v) (P v) ℂ)
    (k : {v : V // Sum.inl v ∈ R} → G) : Matrix (RegionMatter P R) (RegionMatter P R) ℂ :=
  fun σ σ' ↦ ∏ v, Q v.val (k v) (σ v) (σ' v)

/-- **The blocked tensor of the gauged state** at matter `σ`, link labels `τ` and boundary labels
`(γ, κ)`: the sum over the labellings `k` of the vertices of the region that agree with `κ` on the
legs and with `τ` on the links, of `|G|^{-|Γ|} ⟨σ| U(k) A_Γ |γ⟩`. No symmetry of `A` is needed.
Source: arXiv:1407.1025v2, lines 194–199. -/
theorem blocked_gaugedVertex (hR : LinkClosed Λ R)
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ) (σ : RegionMatter P R)
    (τ : {e : E // Sum.inr e ∈ R} → G) (γ : BoundaryConfig Λ D R)
    (κ : {p // IsBoundary Λ R p} → G) :
    blocked Λ (fun e ↦ D e × G) (gaugedVertex Λ D A Q) (gaugedLink D G) R (regionPhys σ τ)
        (fun p ↦ (γ p, κ p)) =
      (Fintype.card G : ℂ)⁻¹ ^ Fintype.card {v : V // Sum.inl v ∈ R} *
        ∑ k : {v : V // Sum.inl v ∈ R} → G,
          if κ = k ∘ legFoot hR ∧ τ = GroupElement.gaugeAct (Λ := regionLattice hR) k 1 then
            ∑ σ', regionMatrix Q k σ σ' * matterBlocked Λ D R A σ' γ else 0 := by
  -- The labels in `G`: the vertex tensors force every label at `v` to be `k v`.
  have key : ∀ (ι : InnerConfig Λ D R) (ζ : {p // IsInner Λ R p} → G)
      (k : {v : V // Sum.inl v ∈ R} → G),
      (∀ v, ∀ q, (atVertex (D := fun e ↦ D e × G) (R := R)
        (glue (fun p ↦ (γ p, κ p)) fun p ↦ (ι p, ζ p)) v q).2 = k v) ↔
      κ = k ∘ legFoot hR ∧ ζ = fun p ↦ k (touchVertex hR ⟨p.val, Or.inl p.property.1⟩) := by
    intro ι ζ k
    constructor
    · intro h
      refine ⟨funext fun p ↦ ?_, funext fun p ↦ ?_⟩
      · have := h (legFoot hR p) ⟨p.val, rfl⟩
        simpa [atVertex, glue, p.property.2] using this
      · have := h (touchVertex hR ⟨p.val, Or.inl p.property.1⟩) ⟨p.val, rfl⟩
        simpa [atVertex, glue, p.property] using this
    · rintro ⟨rfl, rfl⟩ ⟨v, hv⟩ ⟨p, hp⟩
      dsimp only at hp
      subst hp
      by_cases h : IsInner Λ R p <;> simp [atVertex, glue, h, legFoot, touchVertex]
  have hfst : ∀ (ι : InnerConfig Λ D R) (ζ : {p // IsInner Λ R p} → G) (p),
      (glue (D := fun e ↦ D e × G) (R := R) (Λ := Λ) (fun p ↦ (γ p, κ p))
        (fun p ↦ (ι p, ζ p)) p).1 = glue γ ι p := by
    intro ι ζ p
    unfold glue
    split_ifs <;> rfl
  have hlink : ∀ (ι : InnerConfig Λ D R) (k : {v : V // Sum.inl v ∈ R} → G)
      (e : {e : E // Sum.inr e ∈ R}) (b : Bool),
      (glue (D := fun e ↦ D e × G) (R := R) (Λ := Λ) (fun p ↦ (γ p, κ p))
        (fun p ↦ (ι p, k (touchVertex hR ⟨p.val, Or.inl p.property.1⟩)))
          ⟨(e.val, b), Or.inl e.property⟩).2 =
        k (if b then (regionLattice hR).dst e else (regionLattice hR).src e) := by
    intro ι k e b
    have hin : IsInner Λ R (e.val, b) := ⟨e.property, endSite_mem hR (Or.inl e.property)⟩
    cases b <;> simp [glue, hin, touchVertex, regionLattice, endpointVertex]
  -- The sum over the `G`-labels, at fixed labels in `D`.
  have hterm : ∀ ι : InnerConfig Λ D R,
      ∑ ζ : {p // IsInner Λ R p} → G, ∏ x, siteFactor Λ (fun e ↦ D e × G) (gaugedVertex Λ D A Q)
        (gaugedLink D G) R x (regionPhys σ τ x)
          (glue (fun p ↦ (γ p, κ p)) fun p ↦ (ι p, ζ p)) =
      ∑ k : {v : V // Sum.inl v ∈ R} → G,
        if κ = k ∘ legFoot hR ∧ τ = GroupElement.gaugeAct (Λ := regionLattice hR) k 1 then
          (Fintype.card G : ℂ)⁻¹ ^ Fintype.card {v : V // Sum.inl v ∈ R} *
            ∑ σ', regionMatrix Q k σ σ' * ((∏ v, A v.val (atVertex (glue γ ι) v) (σ' v)) *
              ∏ e, (1 : Matrix (D e.val) (D e.val) ℂ) (linkEnd (glue γ ι) e true)
                (linkEnd (glue γ ι) e false)) else 0 := by
    intro ι
    have hv : ∀ ζ : {p // IsInner Λ R p} → G,
        ∏ v : {v : V // Sum.inl v ∈ R}, gaugedVertex Λ D A Q v.val
          (atVertex (glue (D := fun e ↦ D e × G) (R := R)
            (fun p ↦ (γ p, κ p)) fun p ↦ (ι p, ζ p)) v) (σ v) =
        ∑ k : {v : V // Sum.inl v ∈ R} → G,
          if κ = k ∘ legFoot hR ∧
              ζ = fun p ↦ k (touchVertex hR ⟨p.val, Or.inl p.property.1⟩) then
            (Fintype.card G : ℂ)⁻¹ ^ Fintype.card {v : V // Sum.inl v ∈ R} *
              ∑ σ', regionMatrix Q k σ σ' * ∏ v, A v.val (atVertex (glue γ ι) v) (σ' v)
          else 0 := by
      intro ζ
      unfold gaugedVertex copyProdTensor
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases h : κ = k ∘ legFoot hR ∧
          ζ = fun p ↦ k (touchVertex hR ⟨p.val, Or.inl p.property.1⟩)
      swap
      · rw [ite_eq_right h]
        rw [← key ι ζ k] at h
        push Not at h
        obtain ⟨v, q, hq⟩ := h
        exact Finset.prod_eq_zero (Finset.mem_univ v) (ite_eq_right fun h' ↦ hq (h' q))
      rw [ite_eq_left h]
      refine (Finset.prod_congr rfl fun v _ ↦ ite_eq_left ((key ι ζ k).mpr h v)).trans ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.prod_sum]
      simp only [regionMatrix, ← Finset.prod_mul_distrib]
      congr 1
      refine Finset.sum_congr rfl fun σ' _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
      congr 2
      funext q
      exact hfst ι ζ _
    have hsplit : ∀ ζ : {p // IsInner Λ R p} → G, ∏ x, siteFactor Λ (fun e ↦ D e × G)
        (gaugedVertex Λ D A Q) (gaugedLink D G) R x (regionPhys σ τ x)
          (glue (fun p ↦ (γ p, κ p)) fun p ↦ (ι p, ζ p)) =
        (∏ v : {v : V // Sum.inl v ∈ R}, gaugedVertex Λ D A Q v.val
          (atVertex (glue (D := fun e ↦ D e × G) (R := R)
            (fun p ↦ (γ p, κ p)) fun p ↦ (ι p, ζ p)) v) (σ v)) *
        ∏ e : {e : E // Sum.inr e ∈ R}, gaugedLink D G e.val (τ e)
          (glue (D := fun e ↦ D e × G) (R := R) (Λ := Λ) (fun p ↦ (γ p, κ p))
            (fun p ↦ (ι p, ζ p)) ⟨(e.val, true), Or.inl e.property⟩)
          (glue (D := fun e ↦ D e × G) (R := R) (Λ := Λ) (fun p ↦ (γ p, κ p))
            (fun p ↦ (ι p, ζ p)) ⟨(e.val, false), Or.inl e.property⟩) :=
      fun ζ ↦ prod_region _
    simp only [hsplit, hv, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [ite_and]
    split_ifs with h1 h2
    · rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
      simp only [gaugedLink, Matrix.kroneckerMap_apply, linkCopy, Matrix.of_apply, hlink,
        Finset.prod_mul_distrib]
      rw [Finset.prod_eq_one (f := fun e : {e : E // Sum.inr e ∈ R} ↦ ite _ (1 : ℂ) 0)
        fun e _ ↦ ite_eq_left (by simp [h2, GroupElement.gaugeAct]), mul_one, mul_assoc,
        Finset.sum_mul]
      simp only [mul_assoc]
      refine congrArg ((Fintype.card G : ℂ)⁻¹ ^ Fintype.card {v : V // Sum.inl v ∈ R} * ·) ?_
      refine Finset.sum_congr rfl fun σ' _ ↦ ?_
      refine congrArg (_ * ·) (congrArg (_ * ·) ?_)
      exact Finset.prod_congr rfl fun e _ ↦ congrArg₂ _ (hfst ι _ _) (hfst ι _ _)
    · rw [Finset.sum_ite_eq' Finset.univ, ite_eq_left (Finset.mem_univ _)]
      obtain ⟨e, he⟩ : ∃ e, τ e ≠ GroupElement.gaugeAct (Λ := regionLattice hR) k 1 e := by
        by_contra hcon
        push Not at hcon
        exact h2 (funext hcon)
      rw [Finset.prod_eq_zero (Finset.mem_univ e), mul_zero]
      simp only [gaugedLink, Matrix.kroneckerMap_apply, linkCopy, Matrix.of_apply, hlink]
      rw [ite_eq_right, mul_zero]
      simpa [GroupElement.gaugeAct] using he
    · simp
  unfold blocked
  rw [← (labelsProdEquiv (fun p : {p // IsInner Λ R p} ↦ D p.val.1) G).symm.sum_comp,
    Fintype.sum_prod_type]
  refine (Finset.sum_congr rfl fun ι _ ↦ hterm ι).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs
  · rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [matterBlocked_eq, Finset.mul_sum]
  · simp

/-! ### `G`-injectivity of the blocked tensor -/

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [∀ e, Fintype (D e)]
  [∀ e, DecidableEq (D e)] [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)] [Fintype G]
  [DecidableEq G] in
/-- `G`-injectivity is invariant under equivalences of the two spaces. -/
theorem isGInjective_congr {W W' N N' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']
    {ρ : Representation ℂ G W} {ρ' : Representation ℂ G W'} {T : W →ₗ[ℂ] N} {T' : W' →ₗ[ℂ] N'}
    (e : W ≃ₗ[ℂ] W') (S : N ≃ₗ[ℂ] N') (hT : ∀ c, S (T c) = T' (e c))
    (hρ : ∀ g c, e (ρ g c) = ρ' g (e c)) : IsGInjective ρ T ↔ IsGInjective ρ' T' := by
  constructor
  · refine fun h ↦ ⟨fun g ↦ LinearMap.ext fun f ↦ ?_, fun f hf h0 ↦ ?_⟩
    · obtain ⟨c, rfl⟩ := e.surjective f
      rw [LinearMap.comp_apply, ← hρ, ← hT, ← hT]
      exact congrArg S (LinearMap.congr_fun (h.invariant g) c)
    · obtain ⟨c, rfl⟩ := e.surjective f
      rw [h.injOn_invariants c (fun g ↦ e.injective (by rw [hρ, hf g]))
        (S.injective (by rw [hT, h0, map_zero])), map_zero]
  · refine fun h ↦ ⟨fun g ↦ LinearMap.ext fun c ↦ S.injective ?_, fun c hc h0 ↦ e.injective ?_⟩
    · rw [LinearMap.comp_apply, hT, hT, hρ]
      exact LinearMap.congr_fun (h.invariant g) _
    · rw [map_zero]
      exact h.injOn_invariants _ (fun g ↦ by rw [← hρ, hc g]) (by rw [← hT, h0, map_zero])

omit [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] [∀ e, Fintype (D e)]
  [∀ e, DecidableEq (D e)] [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)] [Fintype G]
  [DecidableEq G] [Group G] in
/-- The rank is invariant under equivalences of the two spaces. -/
theorem finrank_range_congr {W W' N N' : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] [AddCommGroup N] [Module ℂ N] [AddCommGroup N'] [Module ℂ N']
    {T : W →ₗ[ℂ] N} {T' : W' →ₗ[ℂ] N'}
    (e : W ≃ₗ[ℂ] W') (S : N ≃ₗ[ℂ] N') (hT : ∀ c, S (T c) = T' (e c)) :
    Module.finrank ℂ (LinearMap.range T) = Module.finrank ℂ (LinearMap.range T') := by
  have : LinearMap.range T' = (LinearMap.range T).map S.toLinearMap := by
    ext Ψ
    constructor
    · rintro ⟨f, rfl⟩
      exact ⟨_, ⟨e.symm f, rfl⟩, (hT _).trans (by rw [e.apply_symm_apply])⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨e c, (hT c).symm⟩
  rw [this, LinearEquiv.finrank_map_eq]

omit [Fintype G] [DecidableEq G] in
/-- Matter operators at the vertices of a region move into the blocked tensor. -/
theorem sum_regionMatrix_mul_matterBlocked (k : V → G)
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ) (σ : RegionMatter P R)
    (γ : BoundaryConfig Λ D R) :
    ∑ σ', regionMatrix Q (fun v ↦ k v.val) σ σ' * matterBlocked Λ D R A σ' γ =
      matterBlocked Λ D R (fun v η s ↦ ∑ s', Q v (k v) s s' * A v η s') σ γ := by
  simp only [matterBlocked_eq, Finset.mul_sum, Fintype.prod_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ ↦ Finset.sum_congr rfl fun σ' _ ↦ ?_
  rw [← mul_assoc, regionMatrix, ← Finset.prod_mul_distrib]

variable (R) in
/-- The gauge transformations of the matter of a region. -/
noncomputable def regionGauge :
    ({v : V // Sum.inl v ∈ R} → G) →* Module.End ℂ (RegionMatter P R → ℂ) where
  toFun k := (regionMatrix Q k).mulVecLin
  map_one' := by
    have : regionMatrix Q (1 : {v : V // Sum.inl v ∈ R} → G) = 1 := by
      ext σ σ'
      simp [regionMatrix, Matrix.one_apply, Finset.prod_ite_zero, funext_iff]
    rw [this, Matrix.mulVecLin_one]
    rfl
  map_mul' k k' := by
    have : regionMatrix Q (k * k') = regionMatrix Q k * regionMatrix (R := R) Q k' := by
      ext σ σ'
      simp only [regionMatrix, Matrix.mul_apply, Pi.mul_apply, map_mul, Fintype.prod_sum,
        Finset.prod_mul_distrib]
    rw [this, Matrix.mulVecLin_mul]
    rfl

variable (Λ D R) in
/-- The blocked tensor of a region as a linear map from boundary vectors to the bulk; a region is
injective (`LGT.PEPS.IsInjectiveRegion`) if it is injective. -/
noncomputable def blockedMap {K : E → Type u} (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) :
    (BoundaryConfig Λ D R → ℂ) →ₗ[ℂ] (RegionPhys P K R → ℂ) where
  toFun c φ := ∑ γ, c γ * blocked Λ D A B R φ γ
  map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_assoc, Finset.mul_sum]

variable (Λ D R) in
/-- The blocked tensor without gauge field as a linear map. -/
noncomputable def matterMap (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ) :
    (BoundaryConfig Λ D R → ℂ) →ₗ[ℂ] (RegionMatter P R → ℂ) where
  toFun c σ := ∑ γ, c γ * matterBlocked Λ D R A σ γ
  map_add' _ _ := by ext; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [mul_assoc, Finset.mul_sum]

variable (Λ D R) in
/-- The action of virtual matrices on boundary vectors. -/
noncomputable def boundaryAction (Yh Yt : (e : E) → Matrix (D e) (D e) ℂ) :
    Module.End ℂ (BoundaryConfig Λ D R → ℂ) :=
  (boundaryMatrix Λ D R Yh Yt).vecMulLinear

omit [Fintype G] [DecidableEq G] in
theorem regionGauge_matterMap (hR : LinkClosed Λ R)
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ} (hW : ∀ e g, Wh e g * Wt e g = 1)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s)
    (g : G) (c : BoundaryConfig Λ D R → ℂ) :
    regionGauge R Q (fun _ ↦ g) (matterMap Λ D R A c) =
      matterMap Λ D R A (boundaryAction Λ D R (fun e ↦ Wh e g) (fun e ↦ Wt e g) c) := by
  funext σ
  have h : ∀ γ, ∑ σ', regionMatrix Q (fun _ ↦ g) σ σ' * matterBlocked Λ D R A σ' γ =
      ∑ γ', boundaryMatrix Λ D R (fun e ↦ Wh e g) (fun e ↦ Wt e g) γ γ' *
        matterBlocked Λ D R A σ γ' := by
    intro γ
    rw [sum_regionMatrix_mul_matterBlocked Q (fun _ ↦ g)]
    simp only [hA]
    exact matterBlocked_endpointAction hR A (fun e ↦ hW e g) σ γ
  change ∑ σ', regionMatrix Q (fun _ ↦ g) σ σ' * ∑ γ, c γ * matterBlocked Λ D R A σ' γ =
    ∑ γ', (∑ γ, c γ * boundaryMatrix Λ D R (fun e ↦ Wh e g) (fun e ↦ Wt e g) γ γ') *
      matterBlocked Λ D R A σ γ'
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [← h γ, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

/-- On an injective region the virtual action on the boundary is a representation, also when the
matrices on the single legs form a projective one. -/
noncomputable def matterBoundaryRep (hR : LinkClosed Λ R)
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ} (hW : ∀ e g, Wh e g * Wt e g = 1)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s)
    (hinj : Function.Injective (matterMap Λ D R A)) :
    Representation ℂ G (BoundaryConfig Λ D R → ℂ) where
  toFun g := boundaryAction Λ D R (fun e ↦ Wh e g) (fun e ↦ Wt e g)
  map_one' := LinearMap.ext fun c ↦ hinj <| by
    rw [← regionGauge_matterMap Q hR hW hA]
    exact LinearMap.congr_fun (map_one (regionGauge R Q)) _
  map_mul' g h := LinearMap.ext fun c ↦ hinj <| by
    rw [mul_apply_eq_comp, ← regionGauge_matterMap Q hR hW hA,
      ← regionGauge_matterMap Q hR hW hA, ← regionGauge_matterMap Q hR hW hA]
    exact LinearMap.congr_fun (map_mul (regionGauge R Q) (fun _ ↦ g) (fun _ ↦ h)) _

/-- Boundary vectors of the gauged state as functions of the `G`-labels. -/
def curryBoundary : (BoundaryConfig Λ (fun e ↦ D e × G) R → ℂ) ≃ₗ[ℂ]
    (({p // IsBoundary Λ R p} → G) → BoundaryConfig Λ D R → ℂ) where
  toFun c κ γ := c fun p ↦ (γ p, κ p)
  invFun f c := f (fun p ↦ (c p).2) fun p ↦ (c p).1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The blocked tensor of the gauged state is the gauged map of the region.** -/
theorem blockedMap_gauged_apply (hR : LinkClosed Λ R)
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (c : BoundaryConfig Λ (fun e ↦ D e × G) R → ℂ) (σ : RegionMatter P R)
    (τ : {e : E // Sum.inr e ∈ R} → G) :
    blockedMap Λ (fun e ↦ D e × G) R (gaugedVertex Λ D A Q) (gaugedLink D G) c (regionPhys σ τ) =
      gaugedRegionMap (regionLattice hR) (regionGauge R Q) (matterMap Λ D R A) (legFoot hR)
        (curryBoundary c) τ σ := by
  change ∑ γ, c γ * blocked Λ _ _ _ R _ γ = _
  rw [← (labelsProdEquiv (fun p : {p // IsBoundary Λ R p} ↦ D p.val.1) G).symm.sum_comp,
    Fintype.sum_prod_type]
  have h : ∀ (γ : BoundaryConfig Λ D R) (κ : {p // IsBoundary Λ R p} → G),
      blocked Λ (fun e ↦ D e × G) (gaugedVertex Λ D A Q) (gaugedLink D G) R (regionPhys σ τ)
        ((labelsProdEquiv (fun p : {p // IsBoundary Λ R p} ↦ D p.val.1) G).symm (γ, κ)) = _ :=
    fun γ κ ↦ blocked_gaugedVertex Q hR A σ τ γ κ
  simp only [h, ite_and, Finset.mul_sum, mul_ite, mul_zero]
  rw [gaugedRegionMap_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  conv_lhs =>
    enter [2, γ]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs with hτ
  · change _ = _ * ∑ σ', regionMatrix Q k σ σ' * ∑ γ, c _ * matterBlocked Λ D R A σ' γ
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ' _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    change c (fun p ↦ (γ p, k (legFoot hR p))) * _ =
      _ * (_ * (c (fun p ↦ (γ p, k (legFoot hR p))) * _))
    ring
  · simp

/-- Bulk vectors as functions of the link labels. -/
def curryPhys : (RegionPhys P (fun _ : E ↦ G) R → ℂ) ≃ₗ[ℂ]
    (({e : E // Sum.inr e ∈ R} → G) → RegionMatter P R → ℂ) where
  toFun Ψ τ σ := Ψ (regionPhys σ τ)
  invFun Ψ φ := Ψ (fun e ↦ φ ⟨.inr e.val, e.property⟩) fun v ↦ φ ⟨.inl v.val, v.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv Ψ := by
    funext φ
    refine congrArg Ψ (funext ?_)
    rintro ⟨v | e, h⟩ <;> rfl
  right_inv _ := rfl

/-- The blocked tensor of the gauged state is the gauged map of the region, as linear maps. -/
theorem curryPhys_comp_blockedMap (hR : LinkClosed Λ R)
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (c : BoundaryConfig Λ (fun e ↦ D e × G) R → ℂ) :
    curryPhys (blockedMap Λ (fun e ↦ D e × G) R (gaugedVertex Λ D A Q) (gaugedLink D G) c) =
      gaugedRegionMap (regionLattice hR) (regionGauge R Q) (matterMap Λ D R A) (legFoot hR)
        (curryBoundary c) :=
  funext fun τ ↦ funext fun σ ↦ blockedMap_gauged_apply Q hR A c σ τ

omit [Fintype V] [∀ v, Fintype (P v)] [∀ v, DecidableEq (P v)] in
/-- The boundary-to-bulk map without gauge field is injective when the region is. -/
theorem injective_matterMap_iff (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ) :
    Function.Injective (matterMap Λ D R A) ↔
      IsInjectiveRegion Λ D A (K := fun _ ↦ PUnit.{u + 1}) (fun _ _ ↦ 1) R := by
  refine ⟨fun h c c' hc ↦ h (funext fun σ ↦ congrFun hc _), fun h c c' hc ↦ h (funext fun φ ↦ ?_)⟩
  have hφ : φ = regionPhys (fun v ↦ φ ⟨.inl v.val, v.property⟩) fun _ ↦ ⟨⟩ := by
    funext ⟨x, hx⟩
    rcases x with v | e <;> rfl
  rw [hφ]
  exact congrFun hc _

omit [Fintype V] [∀ e, DecidableEq (D e)] in
/-- The virtual action `V(g) ⊗ R'(g)` on the boundary legs of the gauged state, with `R'(g)` on
the legs at the targets of the links and `R'(g⁻¹)` on those at the sources, moves the
`G`-labels as `LGT.PEPS.boundaryRep`. -/
theorem curryBoundary_boundaryAction (Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ) (g : G)
    (c : BoundaryConfig Λ (fun e ↦ D e × G) R → ℂ) (κ : {p // IsBoundary Λ R p} → G) :
    curryBoundary (boundaryAction Λ (fun e ↦ D e × G) R (fun e ↦ Wh e g ⊗ₖ rightRegular G g)
      (fun e ↦ Wt e g ⊗ₖ rightRegular G g⁻¹) c) κ =
      boundaryAction Λ D R (fun e ↦ Wh e g) (fun e ↦ Wt e g)
        (curryBoundary c fun p ↦ κ p * g) := by
  funext γ'
  change ∑ x, c x * boundaryMatrix Λ (fun e ↦ D e × G) R _ _ x (fun p ↦ (γ' p, κ p)) =
    ∑ γ, c (fun p ↦ (γ p, κ p * g)) * boundaryMatrix Λ D R _ _ γ γ'
  rw [← (labelsProdEquiv (fun p : {p // IsBoundary Λ R p} ↦ D p.val.1) G).symm.sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have h : ∀ κ' : {p // IsBoundary Λ R p} → G,
      boundaryMatrix Λ (fun e ↦ D e × G) R (fun e ↦ Wh e g ⊗ₖ rightRegular G g)
        (fun e ↦ Wt e g ⊗ₖ rightRegular G g⁻¹) (fun p ↦ (γ p, κ' p)) (fun p ↦ (γ' p, κ p)) =
      boundaryMatrix Λ D R (fun e ↦ Wh e g) (fun e ↦ Wt e g) γ γ' *
        if κ' = fun p ↦ κ p * g then 1 else 0 := by
    intro κ'
    have hp : ∀ p : {p // IsBoundary Λ R p},
        legFactor (D := fun e ↦ D e × G) (fun e ↦ Wh e g ⊗ₖ rightRegular G g)
          (fun e ↦ Wt e g ⊗ₖ rightRegular G g⁻¹) p.val (γ p, κ' p) (γ' p, κ p) =
        legFactor (fun e ↦ Wh e g) (fun e ↦ Wt e g) p.val (γ p) (γ' p) *
          if κ' p = κ p * g then 1 else 0 := by
      intro p
      unfold legFactor
      cases p.val.2
      · simp [rightRegular_apply]
      · simp [rightRegular_apply']
    simp only [boundaryMatrix, hp, Finset.prod_mul_distrib, Finset.prod_boole, Finset.mem_univ,
      true_implies, funext_iff]
  change ∑ κ' : {p // IsBoundary Λ R p} → G, c (fun p ↦ (γ p, κ' p)) *
    boundaryMatrix Λ (fun e ↦ D e × G) R _ _ (fun p ↦ (γ p, κ' p)) (fun p ↦ (γ' p, κ p)) = _
  simp only [h, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- **The representation `V(g) ⊗ R'(g)` on the boundary legs of the gauged state.** -/
noncomputable def gaugedBoundaryRep (hR : LinkClosed Λ R)
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ} (hW : ∀ e g, Wh e g * Wt e g = 1)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s)
    (hinj : IsInjectiveRegion Λ D A (K := fun _ ↦ PUnit.{u + 1}) (fun _ _ ↦ 1) R) :
    Representation ℂ G (BoundaryConfig Λ (fun e ↦ D e × G) R → ℂ) where
  toFun g := boundaryAction Λ (fun e ↦ D e × G) R (fun e ↦ Wh e g ⊗ₖ rightRegular G g)
    (fun e ↦ Wt e g ⊗ₖ rightRegular G g⁻¹)
  map_one' := LinearMap.ext fun c ↦ curryBoundary.injective <| funext fun κ ↦ by
    rw [curryBoundary_boundaryAction]
    simp only [mul_one]
    exact LinearMap.congr_fun (map_one (matterBoundaryRep Q hR hW hA
      ((injective_matterMap_iff A).mpr hinj))) (curryBoundary c κ)
  map_mul' g h := LinearMap.ext fun c ↦ curryBoundary.injective <| funext fun κ ↦ by
    rw [mul_apply_eq_comp, curryBoundary_boundaryAction, curryBoundary_boundaryAction,
      curryBoundary_boundaryAction]
    simp only [mul_assoc]
    exact LinearMap.congr_fun (map_mul (matterBoundaryRep Q hR hW hA
      ((injective_matterMap_iff A).mpr hinj)) g h) (curryBoundary c fun p ↦ κ p * (g * h))

theorem curryBoundary_gaugedBoundaryRep (hR : LinkClosed Λ R)
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ} (hW : ∀ e g, Wh e g * Wt e g = 1)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s)
    (hinj : IsInjectiveRegion Λ D A (K := fun _ ↦ PUnit.{u + 1}) (fun _ _ ↦ 1) R) (g : G)
    (c : BoundaryConfig Λ (fun e ↦ D e × G) R → ℂ) :
    curryBoundary (gaugedBoundaryRep Q hR hW hA hinj g c) =
      boundaryRep _ (matterBoundaryRep Q hR hW hA ((injective_matterMap_iff A).mpr hinj)) g
        (curryBoundary c) :=
  funext fun κ ↦ curryBoundary_boundaryAction Wh Wt g c κ

/-- **`G`-injectivity of the gauged projected entangled pair state on a connected region** with
injective `A_Γ`: the blocked tensor of the gauged state is `G`-injective for `V(g) ⊗ R'(g)` on the
boundary legs if and only if no vertex has two boundary legs. The "if" part is the claim of
arXiv:1407.1025v2, lines 189–209; the "only if" part shows that the case set aside in its footnote
(line 193) has to be excluded, or treated as in
`LGT.PEPS.isGInjective_blockedMap_gauged_comp_mergeLabels`. -/
theorem isGInjective_blockedMap_gauged_iff (hR : LinkClosed Λ R)
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ} (hW : ∀ e g, Wh e g * Wt e g = 1)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s)
    (hinj : IsInjectiveRegion Λ D A (K := fun _ ↦ PUnit.{u + 1}) (fun _ _ ↦ 1) R)
    [Nontrivial G] [∀ e, Nonempty (D e)]
    [Nonempty {v : V // Sum.inl v ∈ R}]
    (hconn : ∀ x y, Nonempty ((regionLattice hR).Path x y)) :
    IsGInjective (gaugedBoundaryRep Q hR hW hA hinj)
        (blockedMap Λ (fun e ↦ D e × G) R (gaugedVertex Λ D A Q) (gaugedLink D G)) ↔
      Function.Injective (legFoot hR) := by
  have hT := (injective_matterMap_iff A).mpr hinj
  have hU : ∀ g w, regionGauge R Q (fun _ ↦ g) (matterMap Λ D R A w) =
      matterMap Λ D R A (matterBoundaryRep Q hR hW hA hT g w) :=
    fun g w ↦ regionGauge_matterMap Q hR hW hA g w
  exact (isGInjective_congr curryBoundary curryPhys (curryPhys_comp_blockedMap Q hR A)
    (curryBoundary_gaugedBoundaryRep Q hR hW hA hinj)).trans
    (isGInjective_gaugedRegionMap_iff hconn hU hT)

/-- The isometry that puts one label in `G` for every `s : S` on all boundary legs over `s`,
`α ⊗ |κ⟩ ↦ α ⊗ |κ ∘ r⟩`. -/
noncomputable def copyLabels {S : Type*} [Fintype S] [DecidableEq S]
    (r : {p // IsBoundary Λ R p} → S) :
    ((S → G) → BoundaryConfig Λ D R → ℂ) →ₗ[ℂ] (BoundaryConfig Λ (fun e ↦ D e × G) R → ℂ) where
  toFun f := curryBoundary.symm (mergeLabels r f)
  map_add' f f' := by rw [map_add, map_add]
  map_smul' a f := by rw [map_smul, map_smul, RingHom.id_apply]

omit [Group G] [Fintype V] [∀ e, Fintype (D e)] [∀ e, DecidableEq (D e)] in
theorem curryBoundary_copyLabels {S : Type*} [Fintype S] [DecidableEq S]
    (r : {p // IsBoundary Λ R p} → S) (f : (S → G) → BoundaryConfig Λ D R → ℂ) :
    curryBoundary (copyLabels r f) = mergeLabels r f :=
  rfl

/-- **`G`-injectivity with corners.** On every connected region with injective `A_Γ`, the blocked
tensor of the gauged state preceded by the isometry that copies one label for every boundary vertex
to its legs is `G`-injective. Here `S` indexes the vertices with a boundary leg: `r` sends a leg to
its vertex and `foot'` is the inclusion. -/
theorem isGInjective_blockedMap_gauged_comp_mergeLabels (hR : LinkClosed Λ R)
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ} (hW : ∀ e g, Wh e g * Wt e g = 1)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s)
    (hinj : IsInjectiveRegion Λ D A (K := fun _ ↦ PUnit.{u + 1}) (fun _ _ ↦ 1) R)
    [Nonempty {v : V // Sum.inl v ∈ R}]
    (hconn : ∀ x y, Nonempty ((regionLattice hR).Path x y))
    {S : Type*} [Fintype S] [DecidableEq S] {r : {p // IsBoundary Λ R p} → S}
    (hr : Function.Surjective r) {foot' : S → {v : V // Sum.inl v ∈ R}}
    (hf : foot' ∘ r = legFoot hR) (hfoot' : Function.Injective foot') :
    IsGInjective
      (boundaryRep S (matterBoundaryRep Q hR hW hA ((injective_matterMap_iff A).mpr hinj)))
      (blockedMap Λ (fun e ↦ D e × G) R (gaugedVertex Λ D A Q) (gaugedLink D G) ∘ₗ
        copyLabels r) := by
  have hT := (injective_matterMap_iff A).mpr hinj
  have h := isGInjective_gaugedRegionMap_comp_mergeLabels (Λ := regionLattice hR)
    (ρ := matterBoundaryRep Q hR hW hA hT) hconn (regionGauge_matterMap Q hR hW hA) hT hr hf hfoot'
  refine (isGInjective_congr (LinearEquiv.refl ℂ _) curryPhys (fun f ↦ ?_) fun _ _ ↦ rfl).mpr h
  rw [LinearMap.comp_apply, curryPhys_comp_blockedMap Q hR, curryBoundary_copyLabels]
  rfl

/-- **The rank of the blocked tensor of the gauged state** on a connected region with a boundary
leg is `|G|^{|ΔΓ|-1}` times the dimension of the boundary space of `A`. -/
theorem finrank_range_blockedMap_gauged (hR : LinkClosed Λ R)
    {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {Wh Wt : (e : E) → G → Matrix (D e) (D e) ℂ} (hW : ∀ e g, Wh e g * Wt e g = 1)
    (hA : ∀ v g η s, ∑ s', Q v g s s' * A v η s' =
      ∑ η', gaugeAction Λ D Wh Wt g v η η' * A v η' s)
    (hinj : IsInjectiveRegion Λ D A (K := fun _ ↦ PUnit.{u + 1}) (fun _ _ ↦ 1) R)
    [Nonempty {p // IsBoundary Λ R p}]
    (hconn : ∀ x y, Nonempty ((regionLattice hR).Path x y)) :
    Module.finrank ℂ (LinearMap.range
        (blockedMap Λ (fun e ↦ D e × G) R (gaugedVertex Λ D A Q) (gaugedLink D G))) =
      Fintype.card G ^ ((Set.range (legFoot hR)).ncard - 1) *
        Fintype.card (BoundaryConfig Λ D R) := by
  have hT := (injective_matterMap_iff A).mpr hinj
  have h1 := finrank_range_congr curryBoundary curryPhys (curryPhys_comp_blockedMap Q hR A)
  have h2 := finrank_range_gaugedRegionMap (foot := legFoot hR) hconn
    (ρ := matterBoundaryRep Q hR hW hA hT) (regionGauge_matterMap Q hR hW hA) hT
  have h3 : Module.finrank ℂ (BoundaryConfig Λ D R → ℂ) = Fintype.card (BoundaryConfig Λ D R) :=
    Module.finrank_fintype_fun_eq_card ℂ
  exact h1.trans (h2.trans (congrArg _ h3))

end Gauged

end PEPS

end LGT
