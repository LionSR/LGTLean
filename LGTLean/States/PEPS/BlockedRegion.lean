/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.GaugeInvariance

/-!
# Blocked tensors of regions of a gauge-invariant projected entangled pair state

A gauge-invariant projected entangled pair state lives on the barycentric subdivision of the
lattice: its sites are the vertices and the links (`V ⊕ E`), and its bonds are the endpoints
`(e, b)` of the links, each joining the link `e` to the vertex at that end. A region is a finite
set of sites. An endpoint is *inner* to a region if both of its sites lie in it, and on its
*boundary* if exactly one does. The *blocked tensor* of a region contracts the tensors of its
sites over the inner endpoints; it is a function of the physical configuration on the region and
of the labels on the boundary. The region is *injective* if the blocked tensor is injective as a
map from the boundary labels to the physical configurations of the region.

The state is the contraction of the blocked tensors of the parts of any partition of the sites
over the endpoints between different parts (`LGT.PEPS.gpeps_eq_sum_prod_blocked`). Invertible
operators on the sites of a region move into its blocked tensor and keep it injective.

Sources: Blanik, Garre-Rubio, Molnár, Pérez-García, Zohar and Cirac, arXiv:2410.18947,
definition `lem:blocking` (lines 701–728) for blocked tensors and injective regions, the
definition of gPEPS on the barycentric subdivision (lines 755–805), and the decomposition of the
state into blocked tensors in the proof of `thm:1` (lines 886–900).

The source allows regions that are not full subgraphs, with both ends of an internal boundary
edge as inputs of the blocked tensor. Here a region is a set of sites and every endpoint with both
sites in it is contracted, which is the full subgraph on those sites; the proof of `thm:1` makes
the same choice (lines 872–876).

## Main definitions

* `LGT.PEPS.blocked` — the blocked tensor of a region.
* `LGT.PEPS.IsInjectiveRegion` — injectivity of the blocked tensor.

## Main results

* `LGT.PEPS.gpeps_eq_sum_prod_blocked` — the state as a contraction of blocked tensors.
* `LGT.PEPS.blocked_singleton_inr`, `LGT.PEPS.blocked_singleton_inl` — the blocked tensor of one
  link is its link tensor, and that of one vertex its vertex tensor.
* `LGT.PEPS.blocked_transform` — operators on the sites of a region move into its blocked tensor.
* `LGT.PEPS.IsInjectiveRegion.transform` — invertible operators keep a region injective.
-/

open TNLean.Network.DependentBondNetwork

namespace LGT

namespace PEPS

universe u

variable {V E : Type*} (Λ : Lattice V E) (D : E → Type*) {P : V → Type u} {K : E → Type u}

/-- The physical alphabet at a site of the barycentric subdivision: `P v` at a vertex and `K e`
at a link. -/
abbrev SitePhys (P : V → Type u) (K : E → Type u) : V ⊕ E → Type u := Sum.elim P K

instance [∀ v, Fintype (P v)] [∀ e, Fintype (K e)] (x : V ⊕ E) : Fintype (SitePhys P K x) := by
  cases x <;> dsimp [SitePhys] <;> infer_instance

instance [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)] (x : V ⊕ E) :
    DecidableEq (SitePhys P K x) := by
  cases x <;> dsimp [SitePhys] <;> infer_instance

/-- The site at the vertex end of an endpoint. -/
def endSite (p : Endpoint E) : V ⊕ E := .inl (endpointVertex Λ.src Λ.dst p)

/-- An endpoint touches a region if its link or its vertex lies in the region. -/
def Touches (R : Finset (V ⊕ E)) (p : Endpoint E) : Prop :=
  Sum.inr p.1 ∈ R ∨ endSite Λ p ∈ R

/-- An endpoint is inner to a region if its link and its vertex both lie in the region. -/
def IsInner (R : Finset (V ⊕ E)) (p : Endpoint E) : Prop :=
  Sum.inr p.1 ∈ R ∧ endSite Λ p ∈ R

/-- An endpoint is on the boundary of a region if exactly one of its two sites lies in it. -/
def IsBoundary (R : Finset (V ⊕ E)) (p : Endpoint E) : Prop :=
  Touches Λ R p ∧ ¬ IsInner Λ R p

variable [DecidableEq V] [DecidableEq E]

instance (R : Finset (V ⊕ E)) : DecidablePred (Touches Λ R) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∨ _))

instance (R : Finset (V ⊕ E)) : DecidablePred (IsInner Λ R) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance (R : Finset (V ⊕ E)) : DecidablePred (IsBoundary Λ R) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Labels on the inner endpoints of a region. -/
abbrev InnerConfig (R : Finset (V ⊕ E)) := (p : {p // IsInner Λ R p}) → D p.val.1

/-- Labels on the boundary endpoints of a region. -/
abbrev BoundaryConfig (R : Finset (V ⊕ E)) := (p : {p // IsBoundary Λ R p}) → D p.val.1

/-- Labels on the endpoints touching a region. -/
abbrev TouchConfig (R : Finset (V ⊕ E)) := (p : {p // Touches Λ R p}) → D p.val.1

/-- The physical configurations of a region. -/
abbrev RegionPhys (P : V → Type u) (K : E → Type u) (R : Finset (V ⊕ E)) :=
  (x : {x // x ∈ R}) → SitePhys P K x.val

variable {Λ D} in
/-- Boundary and inner labels together label every endpoint touching the region. -/
def glue {R : Finset (V ⊕ E)} (γ : BoundaryConfig Λ D R) (ι : InnerConfig Λ D R) :
    TouchConfig Λ D R :=
  fun p ↦ if h : IsInner Λ R p.val then ι ⟨p.val, h⟩ else γ ⟨p.val, p.property, h⟩

/-- The tensor at a site of a region, read on the labels touching the region: the vertex tensor
`A_v` at a vertex and the link matrix `B_e(t)` at a link, its row at the target of the link. -/
def siteFactor (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (R : Finset (V ⊕ E)) :
    (x : {x // x ∈ R}) → SitePhys P K x.val → TouchConfig Λ D R → ℂ
  | ⟨.inl v, h⟩, s, c => A v (fun q ↦ c ⟨q.val, Or.inr (by rw [endSite, q.property]; exact h)⟩) s
  | ⟨.inr e, h⟩, s, c => B e s (c ⟨(e, true), Or.inl h⟩) (c ⟨(e, false), Or.inl h⟩)

/-- The entry of a link matrix read from one of its ends: the row index at the target (`true`)
or the column index at the source (`false`) comes first. -/
def linkEntry {n : Type*} : Bool → Matrix n n ℂ → n → n → ℂ
  | true, M, a, b => M a b
  | false, M, a, b => M b a

section Blocked

variable [Fintype E] [∀ e, Fintype (D e)]

/-- The **blocked tensor** of a region: the contraction of the tensors of its sites over its inner
endpoints, at a physical configuration of the region and boundary labels `γ`.
Source: arXiv:2410.18947, `lem:blocking`, lines 701–710. -/
noncomputable def blocked (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (R : Finset (V ⊕ E)) (φ : RegionPhys P K R)
    (γ : BoundaryConfig Λ D R) : ℂ :=
  ∑ ι : InnerConfig Λ D R, ∏ x, siteFactor Λ D A B R x (φ x) (glue γ ι)

/-- A region is **injective** if its blocked tensor is injective as a linear map from the labels
on its boundary to the physical configurations of the region.
Source: arXiv:2410.18947, `lem:blocking`, lines 711–728. -/
def IsInjectiveRegion (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (R : Finset (V ⊕ E)) : Prop :=
  Function.Injective fun (c : BoundaryConfig Λ D R → ℂ) (φ : RegionPhys P K R) ↦
    ∑ γ, c γ * blocked Λ D A B R φ γ

/-- The blocked tensor of a region depends only on the tensors at its sites. -/
theorem blocked_congr {A A' : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B B' : (e : E) → K e → Matrix (D e) (D e) ℂ} {R : Finset (V ⊕ E)}
    (hA : ∀ v, Sum.inl v ∈ R → A' v = A v) (hB : ∀ e, Sum.inr e ∈ R → B' e = B e) :
    blocked Λ D A' B' R = blocked Λ D A B R := by
  funext φ γ
  refine Finset.sum_congr rfl fun ι _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
  rcases x with ⟨v | e, h⟩
  · simp only [siteFactor, hA v h]
  · simp only [siteFactor, hB e h]

/-- The blocked tensor of a single link is its link matrix. -/
theorem blocked_singleton_inr (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (e : E) (φ : RegionPhys P K {.inr e})
    (γ : BoundaryConfig Λ D {.inr e}) :
    blocked Λ D A B {.inr e} φ γ =
      B e (φ ⟨.inr e, Finset.mem_singleton_self _⟩)
        (γ ⟨(e, true), Or.inl (Finset.mem_singleton_self _), fun h ↦ by
          simp [IsInner, endSite] at h⟩)
        (γ ⟨(e, false), Or.inl (Finset.mem_singleton_self _), fun h ↦ by
          simp [IsInner, endSite] at h⟩) := by
  have : IsEmpty {p // IsInner Λ {Sum.inr e} p} := ⟨fun p ↦ by
    obtain ⟨p, -, h⟩ := p
    simp [endSite] at h⟩
  unfold blocked
  rw [Fintype.sum_subsingleton _ isEmptyElim,
    Fintype.prod_subsingleton _ ⟨.inr e, Finset.mem_singleton_self _⟩]
  simp [siteFactor, glue, IsInner, endSite]

/-- The blocked tensor of a single vertex is its vertex tensor, read on the labels of the
endpoints at the vertex. -/
theorem blocked_singleton_inl (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (v : V) (φ : RegionPhys P K {.inl v})
    (γ : BoundaryConfig Λ D {.inl v}) :
    blocked Λ D A B {.inl v} φ γ =
      A v (fun q ↦ γ ⟨q.val,
          Or.inr (by rw [endSite, q.property]; exact Finset.mem_singleton_self _),
          fun h ↦ by simp [IsInner] at h⟩)
        (φ ⟨.inl v, Finset.mem_singleton_self _⟩) := by
  have : IsEmpty {p // IsInner Λ {Sum.inl v} p} := ⟨fun p ↦ by
    obtain ⟨p, h, -⟩ := p
    simp at h⟩
  unfold blocked
  rw [Fintype.sum_subsingleton _ isEmptyElim,
    Fintype.prod_subsingleton _ ⟨.inl v, Finset.mem_singleton_self _⟩]
  simp only [siteFactor, glue]
  congr 1

end Blocked

/-! ### The state as a contraction of blocked tensors -/

section Glue

variable {ι : Type*} [Fintype ι] (R : ι → Finset (V ⊕ E))

/-- An endpoint is cut by a family of regions if it is inner to none of them. -/
def IsCut (p : Endpoint E) : Prop := ∀ i, ¬ IsInner Λ (R i) p

instance : DecidablePred (IsCut Λ R) :=
  fun _ ↦ inferInstanceAs (Decidable (∀ _, _))

/-- Labels on the endpoints cut by a family of regions. -/
abbrev CutConfig := (p : {p // IsCut Λ R p}) → D p.val.1

omit [DecidableEq V] [DecidableEq E] [Fintype ι] in
variable {Λ R} in
/-- For a partition of the sites, an endpoint on the boundary of one part is cut. -/
theorem isCut_of_isBoundary (hR : ∀ x, ∃! i, x ∈ R i) {i : ι} {p : Endpoint E}
    (h : IsBoundary Λ (R i) p) : IsCut Λ R p := by
  intro j hj
  rcases h with ⟨hside | hside, hni⟩
  · obtain rfl := (hR _).unique hside hj.1
    exact hni hj
  · obtain rfl := (hR _).unique hside hj.2
    exact hni hj

variable {Λ D R} in
/-- The labels of a cut configuration on the boundary of one part. -/
def restrictCut (hR : ∀ x, ∃! i, x ∈ R i) (γ : CutConfig Λ D R) (i : ι) :
    BoundaryConfig Λ D (R i) :=
  fun q ↦ γ ⟨q.val, isCut_of_isBoundary hR q.property⟩

omit [DecidableEq V] [DecidableEq E] [Fintype ι] in
variable {Λ R} in
/-- The part to which an endpoint that is not cut is inner. -/
noncomputable def innerIdx {p : Endpoint E} (h : ¬ IsCut Λ R p) : ι :=
  Classical.choose (not_forall_not.mp h)

omit [DecidableEq V] [DecidableEq E] [Fintype ι] in
variable {Λ R} in
theorem isInner_innerIdx {p : Endpoint E} (h : ¬ IsCut Λ R p) :
    IsInner Λ (R (innerIdx h)) p :=
  Classical.choose_spec (not_forall_not.mp h)

omit [DecidableEq V] [DecidableEq E] [Fintype ι] in
variable {Λ D R} in
theorem inner_apply_congr (c : (i : ι) → InnerConfig Λ D (R i)) {i j : ι} (hij : i = j)
    (p : Endpoint E) (hi : IsInner Λ (R i) p) (hj : IsInner Λ (R j) p) :
    c i ⟨p, hi⟩ = c j ⟨p, hj⟩ := by
  subst hij
  rfl

omit [DecidableEq V] [Fintype ι] in
variable {Λ D R} in
/-- Changing a cut label off the boundary of a part does not change the labels of the part. -/
theorem restrictCut_update_of_not (hR : ∀ x, ∃! i, x ∈ R i) (γ : CutConfig Λ D R)
    (p : {p // IsCut Λ R p}) (a : D p.val.1) (i : ι) (hp : ¬ IsBoundary Λ (R i) p.val) :
    restrictCut hR (Function.update γ p a) i = restrictCut hR γ i := by
  funext q
  simp only [restrictCut]
  rw [Function.update_of_ne]
  rintro rfl
  exact hp q.property

omit [DecidableEq V] [Fintype ι] in
variable {Λ D R} in
/-- Changing a cut label on the boundary of a part changes the same label of the part. -/
theorem restrictCut_update (hR : ∀ x, ∃! i, x ∈ R i) (γ : CutConfig Λ D R) (i : ι)
    (q : {p // IsBoundary Λ (R i) p}) (a : D q.val.1) :
    restrictCut hR (Function.update γ ⟨q.val, isCut_of_isBoundary hR q.property⟩ a) i =
      Function.update (restrictCut hR γ i) q a := by
  funext r
  by_cases hr : r = q
  · subst hr
    simp [restrictCut]
  · rw [Function.update_of_ne hr]
    simp only [restrictCut]
    rw [Function.update_of_ne]
    intro h
    have h' : r.val = q.val := congrArg (fun s : {p // IsCut Λ R p} ↦ s.val) h
    exact hr (Subtype.ext h')

variable [Fintype E] [∀ e, Fintype (D e)]

/-- For a partition of the sites, the labels on all endpoints are the labels on the cut endpoints
together with the labels on the inner endpoints of every part. -/
noncomputable def cutInnerEquiv (hR : ∀ x, ∃! i, x ∈ R i) :
    EndpointConfig D ≃ CutConfig Λ D R × ((i : ι) → InnerConfig Λ D (R i)) where
  toFun β := (fun p ↦ β p.val, fun _ p ↦ β p.val)
  invFun c p := if h : IsCut Λ R p then c.1 ⟨p, h⟩ else c.2 (innerIdx h) ⟨p, isInner_innerIdx h⟩
  left_inv β := by
    funext p
    by_cases h : IsCut Λ R p <;> simp [h]
  right_inv c := by
    refine Prod.ext (funext fun p ↦ by simp [p.property]) (funext fun i ↦ funext fun p ↦ ?_)
    have hp : ¬ IsCut Λ R p.val := fun h ↦ h i p.property
    simp only [hp, ↓reduceDIte]
    exact inner_apply_congr c.2 ((hR _).unique (isInner_innerIdx hp).1 p.property.1) p.val _ _

/-- **The state is the contraction of the blocked tensors of a partition.** For a partition of the
sites into regions `R i`, the coefficient of the state at the physical configuration `ω` is the
sum over the labels `γ` of the cut endpoints of the product of the blocked tensors of the parts.
Source: arXiv:2410.18947, proof of `thm:1`, lines 886–900. -/
theorem gpeps_eq_sum_prod_blocked (hR : ∀ x, ∃! i, x ∈ R i)
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) [Fintype V] (ω : (x : V ⊕ E) → SitePhys P K x) :
    gpeps Λ D A B (fun v ↦ ω (.inl v)) (fun e ↦ ω (.inr e)) =
      ∑ γ : CutConfig Λ D R, ∏ i, blocked Λ D A B (R i) (fun x ↦ ω x.val) (restrictCut hR γ i) := by
  classical
  -- the factor of a site at a full configuration of endpoint labels
  let F : EndpointConfig D → V ⊕ E → ℂ := fun β x ↦ match x with
    | .inl v => A v (fun q ↦ β q.val) (ω (.inl v))
    | .inr e => B e (ω (.inr e)) (β (e, true)) (β (e, false))
  have hdisj : (Set.univ : Set ι).PairwiseDisjoint R := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun x hi hj ↦ hij ((hR x).unique hi hj)
  have hcover : Finset.univ.biUnion R = Finset.univ := by
    refine Finset.eq_univ_of_forall fun x ↦ ?_
    obtain ⟨i, hi, -⟩ := hR x
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hsplit : ∀ β, ∏ x, F β x = ∏ i, ∏ x : {x // x ∈ R i}, F β x.val := by
    intro β
    rw [← hcover, Finset.prod_biUnion (by simpa using hdisj)]
    exact Finset.prod_congr rfl fun i _ ↦ (Finset.prod_coe_sort (R i) (F β)).symm
  have hsite : ∀ β i (x : {x // x ∈ R i}),
      F β x.val = siteFactor Λ D A B (R i) x (ω x.val) (fun p ↦ β p.val) := by
    rintro β i ⟨v | e, h⟩ <;> rfl
  have hglue : ∀ (β : EndpointConfig D) i,
      glue (restrictCut hR (fun p ↦ β p.val) i) (fun p ↦ β p.val) =
        (fun p : {p // Touches Λ (R i) p} ↦ β p.val) := by
    intro β i
    funext p
    unfold glue restrictCut
    split_ifs <;> rfl
  refine (gpeps_eq_network Λ D A B _ _).trans ?_
  unfold network bondWeight
  simp only [blocked, Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (cutInnerEquiv Λ D R hR) _ _ fun β ↦ ?_
  calc (∏ e, B e (ω (.inr e)) (β (e, true)) (β (e, false))) *
        ∏ v, A v (endpointSiteEquiv Λ.src Λ.dst D β v) (ω (.inl v))
      = ∏ x, F β x := by rw [Fintype.prod_sum_type, mul_comm]; rfl
    _ = _ := by
      rw [hsplit]
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun x _ ↦ ?_
      rw [hsite]
      simp only [cutInnerEquiv, Equiv.coe_fn_mk]
      rw [hglue]

end Glue

/-! ### Operators on the sites of a region -/

section Transform

variable [Fintype E] [∀ e, Fintype (D e)] [∀ v, Fintype (P v)] [∀ e, Fintype (K e)]
  [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)]

/-- Operators on the matter and on the links, as operators on the sites of the barycentric
subdivision. -/
def siteOp (U : (v : V) → Matrix (P v) (P v) ℂ) (W : (e : E) → Matrix (K e) (K e) ℂ) :
    (x : V ⊕ E) → Matrix (SitePhys P K x) (SitePhys P K x) ℂ
  | .inl v => U v
  | .inr e => W e

omit [∀ v, DecidableEq (P v)] [∀ e, DecidableEq (K e)] in
/-- **Operators on the sites move into the blocked tensor.** -/
theorem blocked_transform (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (U : (v : V) → Matrix (P v) (P v) ℂ)
    (W : (e : E) → Matrix (K e) (K e) ℂ) (R : Finset (V ⊕ E)) (φ : RegionPhys P K R)
    (γ : BoundaryConfig Λ D R) :
    blocked Λ D (fun v η s ↦ ∑ s', U v s s' * A v η s') (fun e t ↦ ∑ t', W e t t' • B e t') R φ γ =
      ∑ φ' : RegionPhys P K R, (∏ x, siteOp U W x.val (φ x) (φ' x)) * blocked Λ D A B R φ' γ := by
  unfold blocked
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι _ ↦ ?_
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun x s ↦ siteOp U W x.val (φ x) s * siteFactor Λ D A B R x s (glue γ ι))]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rcases x with ⟨v | e, h⟩
  · rfl
  · simp [siteFactor, siteOp, Matrix.sum_apply]

omit [Fintype E] in
/-- Invertible operators on the sites cancel: if `Σ_φ' ∏ M (φ, φ') f φ'` agrees for two
functions `f`, `f'` at every `φ`, and each `M x` has a left inverse, then `f = f'`. -/
theorem eq_of_prod_siteOp_sum_eq {R : Finset (V ⊕ E)}
    (M N : (x : V ⊕ E) → Matrix (SitePhys P K x) (SitePhys P K x) ℂ)
    (hNM : ∀ x ∈ R, N x * M x = 1) {f f' : RegionPhys P K R → ℂ}
    (h : ∀ φ : RegionPhys P K R, ∑ φ' : RegionPhys P K R, (∏ x, M x.val (φ x) (φ' x)) * f φ' =
      ∑ φ' : RegionPhys P K R, (∏ x, M x.val (φ x) (φ' x)) * f' φ') : f = f' := by
  have key : ∀ (g : RegionPhys P K R → ℂ) (φ'' : RegionPhys P K R),
      ∑ φ : RegionPhys P K R, (∏ x, N x.val (φ'' x) (φ x)) *
        ∑ φ' : RegionPhys P K R, (∏ x, M x.val (φ x) (φ' x)) * g φ' = g φ'' := by
    intro g φ''
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, ← Finset.prod_mul_distrib]
    rw [Finset.sum_eq_single φ'']
    · rw [← Fintype.prod_sum (fun (x : {x // x ∈ R}) s ↦ N x.val (φ'' x) s * M x.val s (φ'' x))]
      have : ∀ x : {x // x ∈ R}, ∑ s, N x.val (φ'' x) s * M x.val s (φ'' x) = 1 := by
        intro x
        rw [← Matrix.mul_apply, hNM x.val x.property, Matrix.one_apply_eq]
      simp [this]
    · intro φ' _ hne
      rw [← Fintype.prod_sum (fun (x : {x // x ∈ R}) s ↦ N x.val (φ'' x) s * M x.val s (φ' x))]
      have : ∀ x : {x // x ∈ R}, ∑ s, N x.val (φ'' x) s * M x.val s (φ' x) =
          if φ'' x = φ' x then 1 else 0 := by
        intro x
        rw [← Matrix.mul_apply, hNM x.val x.property, Matrix.one_apply]
      have hne' : ¬ ∀ x, φ'' x = φ' x := fun h ↦ hne (funext h).symm
      simp_rw [this, Fintype.prod_boole]
      simp only [hne', ↓reduceIte, zero_mul]
    · simp
  funext φ''
  rw [← key f φ'', ← key f' φ'']
  simp_rw [h]

/-- **Invertible operators keep a region injective.** -/
theorem IsInjectiveRegion.transform {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
    {B : (e : E) → K e → Matrix (D e) (D e) ℂ} {R : Finset (V ⊕ E)}
    (hinj : IsInjectiveRegion Λ D A B R) (U : (v : V) → Matrix (P v) (P v) ℂ)
    (W : (e : E) → Matrix (K e) (K e) ℂ)
    (N : (x : V ⊕ E) → Matrix (SitePhys P K x) (SitePhys P K x) ℂ)
    (hNM : ∀ x ∈ R, N x * siteOp U W x = 1) :
    IsInjectiveRegion Λ D (fun v η s ↦ ∑ s', U v s s' * A v η s')
      (fun e t ↦ ∑ t', W e t t' • B e t') R := by
  intro c c' hcc
  refine hinj (eq_of_prod_siteOp_sum_eq (siteOp U W) N hNM fun φ ↦ ?_)
  have hc : ∀ c : BoundaryConfig Λ D R → ℂ,
      ∑ γ, c γ * blocked Λ D (fun v η s ↦ ∑ s', U v s s' * A v η s')
        (fun e t ↦ ∑ t', W e t t' • B e t') R φ γ =
      ∑ φ' : RegionPhys P K R,
        (∏ x, siteOp U W x.val (φ x) (φ' x)) * ∑ γ, c γ * blocked Λ D A B R φ' γ := by
    intro c
    simp_rw [blocked_transform Λ D A B U W R, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun φ' _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
    ring
  rw [← hc, ← hc]
  exact congrFun hcc φ

end Transform

end PEPS

end LGT
