/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.States.PEPS.BlockedRegion

/-!
# Unions of injective regions

The blocked tensor of the union of two disjoint regions is the contraction of their blocked
tensors over the endpoints between them (`LGT.PEPS.blocked_union`). From this:

* **adding a link** (Lemma `lem:injective` of Blanik, Garre-Rubio, Molnár, Pérez-García, Zohar and
  Cirac, arXiv:2410.18947, lines 245–269): if a region is injective and a link outside it has an
  end in it, the region with the link is injective as soon as the link tensor is injective on its
  other leg, the left or right injectivity of `def:lri` (lines 201–229). If both ends of the link
  lie in the region it suffices that the link tensor is nonzero;
* **unions** (Lemma `lem:union-injective`, lines 740–746, after Molnár, Garre-Rubio,
  Pérez-García, Schuch and Cirac, Lemma 4): the union of two injective regions, disjoint or not,
  is injective.

The source states `lem:union-injective` without proof. The proof here goes through injectivity
*relative to a set of legs* (`LGT.PEPS.IsInjectiveRel`): the blocked tensor of `R₂` is injective
on its remaining legs for every fixed value of the legs it shares with `R₁`. A union `R₁ ∪ R₂` of
disjoint regions is injective when `R₁` is injective and `R₂` is injective relative to its legs at
`R₁`; conversely each part of an injective union is injective relative to its legs at the other
part. For overlapping regions `A`, `B` one writes `A ∪ B = A ∪ (B \ A)` and
`B = (A ∩ B) ∪ (B \ A)`.

The statements on unions use that every virtual alphabet is nonempty: if a virtual space at a leg
between two regions is zero, the regions are injective for trivial reasons and their union is
not. A nonzero state has nonempty virtual alphabets (`LGT.PEPS.nonempty_of_gpeps_ne_zero`), and
this is the setting of the source. Adding a link to an injective region needs only that the
alphabet of that link is nonempty.

## Main definitions

* `LGT.PEPS.Labels` — labels on a set of endpoints.
* `LGT.PEPS.IsInjectiveRel` — injectivity of a region relative to some of its legs.
* `LGT.PEPS.IsLeftInjective`, `LGT.PEPS.IsRightInjective` — `def:lri` (ii) and (iii).

## Main results

* `LGT.PEPS.blocked_union` — the blocked tensor of a union of disjoint regions.
* `LGT.PEPS.IsInjectiveRegion.union_link_iff_of_dst`,
  `LGT.PEPS.IsInjectiveRegion.union_link_iff_of_src` — `lem:injective`.
* `LGT.PEPS.IsInjectiveRegion.union_link` — adding a left and right injective link.
* `LGT.PEPS.IsInjectiveRegion.union_links` — adding finitely many links.
* `LGT.PEPS.IsInjectiveRegion.union` — `lem:union-injective`.
* `LGT.PEPS.IsInjectiveRegion.biUnion` — finite unions.
-/

open TNLean.Network.DependentBondNetwork

namespace LGT

namespace PEPS

universe u

variable {V E : Type*} {Λ : Lattice V E} {D : E → Type*} {P : V → Type u} {K : E → Type u}

/-! ### Labels on sets of endpoints -/

variable (D) in
/-- Labels on the endpoints satisfying `S`. -/
abbrev Labels (S : Endpoint E → Prop) := (p : {p // S p}) → D p.val.1

/-- Labels on `S` assembled from labels `y` on `G`, read where `F` holds, and labels `z` on `H`,
read where `F` fails. -/
def Labels.join {S F G H : Endpoint E → Prop} [DecidablePred F]
    (hG : ∀ p, S p → F p → G p) (hH : ∀ p, S p → ¬ F p → H p) (y : Labels D G)
    (z : Labels D H) : Labels D S :=
  fun p ↦ if h : F p.val then y ⟨p.val, hG _ p.property h⟩ else z ⟨p.val, hH _ p.property h⟩

/-- `Labels.join` is a bijection when `G` and `H` are the parts of `S` where `F` holds and where it
fails. -/
def Labels.joinEquiv {S F G H : Endpoint E → Prop} [DecidablePred F]
    (hG : ∀ p, S p → F p → G p) (hH : ∀ p, S p → ¬ F p → H p)
    (hG' : ∀ p, G p → S p ∧ F p) (hH' : ∀ p, H p → S p ∧ ¬ F p) :
    Labels D G × Labels D H ≃ Labels D S where
  toFun c := Labels.join hG hH c.1 c.2
  invFun c := (fun q ↦ c ⟨q.val, (hG' _ q.property).1⟩, fun q ↦ c ⟨q.val, (hH' _ q.property).1⟩)
  left_inv c := by
    refine Prod.ext (funext fun q ↦ ?_) (funext fun q ↦ ?_)
    · simp only [Labels.join, (hG' _ q.property).2, ↓reduceDIte]
    · simp only [Labels.join, (hH' _ q.property).2, ↓reduceDIte]
  right_inv c := by
    funext p
    by_cases h : F p.val
    · simp only [Labels.join, h, ↓reduceDIte]
    · simp only [Labels.join, h, ↓reduceDIte]

/-- The equivalence `Labels.joinEquiv` is `Labels.join`. -/
@[simp]
theorem Labels.joinEquiv_apply {S F G H : Endpoint E → Prop} [DecidablePred F]
    (hG : ∀ p, S p → F p → G p) (hH : ∀ p, S p → ¬ F p → H p)
    (hG' : ∀ p, G p → S p ∧ F p) (hH' : ∀ p, H p → S p ∧ ¬ F p) (c : Labels D G × Labels D H) :
    Labels.joinEquiv hG hH hG' hH' c = Labels.join hG hH c.1 c.2 := rfl

/-- Labels on a set consisting of the one endpoint `q` are labels at `q`. -/
def Labels.singleEquiv {S : Endpoint E → Prop} (q : Endpoint E) (hS : ∀ p, S p ↔ p = q) :
    Labels D S ≃ D q.1 where
  toFun c := c ⟨q, (hS q).2 rfl⟩
  invFun a p := cast (congrArg (fun r : Endpoint E ↦ D r.1) ((hS p.val).1 p.property).symm) a
  left_inv c := by
    funext p
    obtain ⟨p, hp⟩ := p
    obtain rfl := (hS p).1 hp
    exact cast_eq _ _
  right_inv a := cast_eq _ _

/-- Labels on endpoints of the link `e`, given by one label at each end. -/
def Labels.ofLink {S : Endpoint E → Prop} (e : E) (hS : ∀ p, S p → p.1 = e)
    (f : Bool → D e) : Labels D S :=
  fun q ↦ cast (congrArg D (hS q.val q.property).symm) (f q.val.2)

/-- The labels `Labels.ofLink e f` take the value `f b` at the end `(e, b)`. -/
theorem Labels.ofLink_apply {S : Endpoint E → Prop} (e : E) (hS : ∀ p, S p → p.1 = e)
    (f : Bool → D e) (b : Bool) (h : S (e, b)) : Labels.ofLink e hS f ⟨(e, b), h⟩ = f b :=
  cast_eq _ _

/-! ### Two disjoint regions -/

/-- An endpoint touching a subregion touches the region. -/
theorem touches_mono {R R' : Finset (V ⊕ E)} (h : R' ⊆ R) {p : Endpoint E}
    (hp : Touches Λ R' p) : Touches Λ R p :=
  hp.imp (fun h' ↦ h h') fun h' ↦ h h'

variable (Λ) in
/-- The boundary endpoints of `R₁` that do not touch `R₂`. -/
abbrev outer (R₁ R₂ : Finset (V ⊕ E)) (p : Endpoint E) : Prop :=
  IsBoundary Λ R₁ p ∧ ¬ Touches Λ R₂ p

variable (Λ) in
/-- The endpoints between `R₁` and `R₂`: on the boundary of `R₂` and touching `R₁`. -/
abbrev bridge (R₁ R₂ : Finset (V ⊕ E)) (p : Endpoint E) : Prop :=
  IsBoundary Λ R₂ p ∧ Touches Λ R₁ p

/-- Propositional bookkeeping of the two sites of an endpoint and two disjoint regions. -/
local macro "region_tauto" Λ:term:max hd:term:max p:term:max : tactic => `(tactic| (
  have h₀ := Finset.disjoint_left.mp $hd
  have h₁ := @h₀ (Sum.inr (Prod.fst $p))
  have h₂ := @h₀ (endSite $Λ $p)
  clear h₀
  simp only [outer, bridge, IsBoundary, Touches, IsInner, Finset.mem_union] at *
  tauto))

variable [DecidableEq V] [DecidableEq E] {R₁ R₂ : Finset (V ⊕ E)}

section Facts

variable (hd : Disjoint R₁ R₂) (p : Endpoint E)
include hd

/-- A boundary endpoint of `R₁ ∪ R₂` touching `R₁` is an outer endpoint of `R₁`. -/
theorem outer_of_isBoundary_union (h : IsBoundary Λ (R₁ ∪ R₂) p) (h' : Touches Λ R₁ p) :
    outer Λ R₁ R₂ p := by
  region_tauto Λ hd p

/-- A boundary endpoint of `R₁ ∪ R₂` not touching `R₁` is an outer endpoint of `R₂`. -/
theorem outer_of_isBoundary_union' (h : IsBoundary Λ (R₁ ∪ R₂) p) (h' : ¬ Touches Λ R₁ p) :
    outer Λ R₂ R₁ p := by
  region_tauto Λ hd p

/-- An outer endpoint of `R₁` is a boundary endpoint of `R₁ ∪ R₂` touching `R₁`. -/
theorem isBoundary_union_of_outer (h : outer Λ R₁ R₂ p) :
    IsBoundary Λ (R₁ ∪ R₂) p ∧ Touches Λ R₁ p := by
  region_tauto Λ hd p

/-- An outer endpoint of `R₂` is a boundary endpoint of `R₁ ∪ R₂` not touching `R₁`. -/
theorem isBoundary_union_of_outer' (h : outer Λ R₂ R₁ p) :
    IsBoundary Λ (R₁ ∪ R₂) p ∧ ¬ Touches Λ R₁ p := by
  region_tauto Λ hd p

omit [DecidableEq V] [DecidableEq E] in
/-- A boundary endpoint of `R₁` touching `R₂` lies on the bridge. -/
theorem bridge_of_isBoundary (h : IsBoundary Λ R₁ p) (h' : Touches Λ R₂ p) :
    bridge Λ R₁ R₂ p := by
  region_tauto Λ hd p

omit [DecidableEq V] [DecidableEq E] in
/-- An endpoint on the bridge is a boundary endpoint of `R₁` touching `R₂`. -/
theorem isBoundary_of_bridge (h : bridge Λ R₁ R₂ p) : IsBoundary Λ R₁ p ∧ Touches Λ R₂ p := by
  region_tauto Λ hd p

/-- An inner endpoint of `R₁ ∪ R₂` inner to neither region lies on the bridge. -/
theorem bridge_of_isInner_union (h : IsInner Λ (R₁ ∪ R₂) p ∧ ¬ IsInner Λ R₁ p)
    (h' : ¬ IsInner Λ R₂ p) : bridge Λ R₁ R₂ p := by
  region_tauto Λ hd p

/-- An inner endpoint of `R₂` is an inner endpoint of `R₁ ∪ R₂` not inner to `R₁`. -/
theorem isInner_union_of_isInner_right (h : IsInner Λ R₂ p) :
    (IsInner Λ (R₁ ∪ R₂) p ∧ ¬ IsInner Λ R₁ p) ∧ IsInner Λ R₂ p := by
  region_tauto Λ hd p

/-- An endpoint on the bridge is inner to `R₁ ∪ R₂` and to neither region. -/
theorem isInner_union_of_bridge (h : bridge Λ R₁ R₂ p) :
    (IsInner Λ (R₁ ∪ R₂) p ∧ ¬ IsInner Λ R₁ p) ∧ ¬ IsInner Λ R₂ p := by
  region_tauto Λ hd p

/-- An inner endpoint of `R₁ ∪ R₂` on the boundary of `R₁` touches `R₂` without being inner to
it. -/
theorem touches_of_isInner_union (h : Touches Λ R₁ p) (h₁ : ¬ IsInner Λ R₁ p)
    (h' : IsInner Λ (R₁ ∪ R₂) p) : ¬ IsInner Λ R₂ p ∧ Touches Λ R₂ p := by
  region_tauto Λ hd p

/-- An inner endpoint of `R₁ ∪ R₂` on the boundary of `R₂` touches `R₁` without being inner to
it. -/
theorem touches_of_isInner_union' (h : Touches Λ R₂ p) (h₂ : ¬ IsInner Λ R₂ p)
    (h' : IsInner Λ (R₁ ∪ R₂) p) : ¬ IsInner Λ R₁ p ∧ Touches Λ R₁ p := by
  region_tauto Λ hd p

/-- A boundary endpoint of `R₁ ∪ R₂` touching `R₁` does not touch `R₂`. -/
theorem not_touches_of_not_isInner_union (h : Touches Λ R₁ p)
    (h' : ¬ IsInner Λ (R₁ ∪ R₂) p) : ¬ Touches Λ R₂ p := by
  region_tauto Λ hd p

/-- A boundary endpoint of `R₁ ∪ R₂` touching `R₂` does not touch `R₁`. -/
theorem not_touches_of_not_isInner_union' (h : Touches Λ R₂ p)
    (h' : ¬ IsInner Λ (R₁ ∪ R₂) p) : ¬ Touches Λ R₁ p := by
  region_tauto Λ hd p

omit hd in
/-- An inner endpoint of `R₁` is an inner endpoint of `R₁ ∪ R₂`. -/
theorem isInner_union_of_isInner_left (h : IsInner Λ R₁ p) :
    IsInner Λ (R₁ ∪ R₂) p ∧ IsInner Λ R₁ p :=
  ⟨⟨Finset.mem_union_left _ h.1, Finset.mem_union_left _ h.2⟩, h⟩

end Facts


/-- Boundary labels of `R₁ ∪ R₂` from the outer labels of the two regions. -/
def unionJoin (hd : Disjoint R₁ R₂) (x : Labels D (outer Λ R₁ R₂))
    (z : Labels D (outer Λ R₂ R₁)) : BoundaryConfig Λ D (R₁ ∪ R₂) :=
  Labels.join (F := Touches Λ R₁) (outer_of_isBoundary_union hd)
    (outer_of_isBoundary_union' hd) x z

/-- `unionJoin` as a bijection. -/
def unionEquiv (hd : Disjoint R₁ R₂) :
    Labels D (outer Λ R₁ R₂) × Labels D (outer Λ R₂ R₁) ≃ BoundaryConfig Λ D (R₁ ∪ R₂) :=
  Labels.joinEquiv (F := Touches Λ R₁) (outer_of_isBoundary_union hd)
    (outer_of_isBoundary_union' hd) (isBoundary_union_of_outer hd)
    (isBoundary_union_of_outer' hd)

/-- The equivalence `unionEquiv` is `unionJoin`. -/
theorem unionEquiv_apply (hd : Disjoint R₁ R₂) (c : Labels D (outer Λ R₁ R₂) ×
    Labels D (outer Λ R₂ R₁)) : unionEquiv hd c = unionJoin hd c.1 c.2 := rfl

/-- Boundary labels of `R₁` from its outer labels and the labels between the two regions. -/
def leftJoin (hd : Disjoint R₁ R₂) (x : Labels D (outer Λ R₁ R₂))
    (y : Labels D (bridge Λ R₁ R₂)) : BoundaryConfig Λ D R₁ :=
  Labels.join (F := Touches Λ R₂) (bridge_of_isBoundary hd) (fun _ hp h ↦ ⟨hp, h⟩) y x

/-- `leftJoin` as a bijection. -/
def leftEquiv (hd : Disjoint R₁ R₂) :
    Labels D (bridge Λ R₁ R₂) × Labels D (outer Λ R₁ R₂) ≃ BoundaryConfig Λ D R₁ :=
  Labels.joinEquiv (F := Touches Λ R₂) (bridge_of_isBoundary hd) (fun _ hp h ↦ ⟨hp, h⟩)
    (isBoundary_of_bridge hd) (fun _ hp ↦ hp)

/-- The equivalence `leftEquiv` is `leftJoin`. -/
theorem leftEquiv_apply (hd : Disjoint R₁ R₂)
    (c : Labels D (bridge Λ R₁ R₂) × Labels D (outer Λ R₁ R₂)) :
    leftEquiv hd c = leftJoin hd c.2 c.1 := rfl

variable (Λ) in
/-- Boundary labels of `R` from labels `y` on its boundary endpoints where `F` holds and labels
`z` where it fails. -/
def relJoin (R : Finset (V ⊕ E)) (F : Endpoint E → Prop) [DecidablePred F]
    (y : Labels D (fun p ↦ IsBoundary Λ R p ∧ F p))
    (z : Labels D (fun p ↦ IsBoundary Λ R p ∧ ¬ F p)) : BoundaryConfig Λ D R :=
  Labels.join (F := F) (fun _ h hF ↦ ⟨h, hF⟩) (fun _ h hF ↦ ⟨h, hF⟩) y z

/-- The inner labels of `R₁ ∪ R₂` are those of `R₁`, those of `R₂`, and the labels between the
two regions. -/
def innerEquiv (hd : Disjoint R₁ R₂) :
    InnerConfig Λ D R₁ × (InnerConfig Λ D R₂ × Labels D (bridge Λ R₁ R₂)) ≃
      InnerConfig Λ D (R₁ ∪ R₂) :=
  (Equiv.prodCongr (Equiv.refl _)
    (Labels.joinEquiv (S := fun p ↦ IsInner Λ (R₁ ∪ R₂) p ∧ ¬ IsInner Λ R₁ p)
      (F := IsInner Λ R₂) (fun _ _ h ↦ h) (bridge_of_isInner_union hd)
      (isInner_union_of_isInner_right hd) (isInner_union_of_bridge hd))).trans
    (Labels.joinEquiv (S := IsInner Λ (R₁ ∪ R₂)) (F := IsInner Λ R₁) (fun _ _ h ↦ h)
      (fun _ hp h ↦ ⟨hp, h⟩) (isInner_union_of_isInner_left) (fun _ hp ↦ hp))

omit [DecidableEq V] [DecidableEq E] in
/-- A site factor depends only on the labels of the endpoints at its site. -/
theorem siteFactor_eq_of_subset {R R' : Finset (V ⊕ E)} (hRR' : R' ⊆ R)
    (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) {a : V ⊕ E} (ha : a ∈ R) (ha' : a ∈ R')
    (s : SitePhys P K a) (c : TouchConfig Λ D R) (c' : TouchConfig Λ D R')
    (hc : ∀ p (hp : Touches Λ R' p), c ⟨p, touches_mono hRR' hp⟩ = c' ⟨p, hp⟩) :
    siteFactor Λ D A B R ⟨a, ha⟩ s c = siteFactor Λ D A B R' ⟨a, ha'⟩ s c' := by
  rcases a with v | e
  · simp only [siteFactor]
    congr 1
    funext q
    exact hc _ _
  · simp only [siteFactor]
    rw [hc (e, true) (Or.inl ha'), hc (e, false) (Or.inl ha')]

variable [Fintype E] [∀ e, Fintype (D e)]

/-- **The blocked tensor of a union of disjoint regions** is the contraction of the blocked
tensors of the two regions over the labels between them. Source: arXiv:2410.18947, the blocking
of `lem:blocking` (lines 701–710) applied to a union, as in the proof of `thm:1` (lines
886–900). -/
theorem blocked_union (hd : Disjoint R₁ R₂) (A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ)
    (B : (e : E) → K e → Matrix (D e) (D e) ℂ) (φ : RegionPhys P K (R₁ ∪ R₂))
    (x : Labels D (outer Λ R₁ R₂)) (z : Labels D (outer Λ R₂ R₁)) :
    blocked Λ D A B (R₁ ∪ R₂) φ (unionJoin hd x z) =
      ∑ y, blocked Λ D A B R₁ (fun a ↦ φ ⟨a.val, Finset.mem_union_left _ a.property⟩)
          (leftJoin hd x y) *
        blocked Λ D A B R₂ (fun a ↦ φ ⟨a.val, Finset.mem_union_right _ a.property⟩)
          (relJoin Λ R₂ (Touches Λ R₁) y z) := by
  unfold blocked
  rw [← (innerEquiv hd).sum_comp]
  simp only [Fintype.sum_prod_type, Finset.sum_mul_sum]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι₁ _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ι₂ _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  symm
  rw [← (Equiv.Finset.union R₁ R₂ hd).prod_comp, Fintype.prod_sum_type]
  congr 1
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp only [Equiv.Finset.union_inl]
    refine siteFactor_eq_of_subset Finset.subset_union_left A B _ a.property _ _ _ fun p hp ↦ ?_
    simp only [glue, unionJoin, leftJoin, innerEquiv, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.coe_refl, id, Prod.map, Labels.joinEquiv_apply, Labels.join]
    by_cases h1 : IsInner Λ R₁ p
    · have hU : IsInner Λ (R₁ ∪ R₂) p := (isInner_union_of_isInner_left p h1).1
      simp only [hU, h1, ↓reduceDIte]
    by_cases hU : IsInner Λ (R₁ ∪ R₂) p
    · obtain ⟨h2, ht2⟩ := touches_of_isInner_union hd p hp h1 hU
      simp only [hU, h1, h2, ht2, ↓reduceDIte]
    · have ht2 := not_touches_of_not_isInner_union hd p hp hU
      simp only [hU, h1, hp, ht2, ↓reduceDIte]
  · refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp only [Equiv.Finset.union_inr]
    refine siteFactor_eq_of_subset Finset.subset_union_right A B _ a.property _ _ _ fun p hp ↦ ?_
    simp only [glue, unionJoin, relJoin, innerEquiv, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.coe_refl, id, Prod.map, Labels.joinEquiv_apply, Labels.join]
    by_cases h2 : IsInner Λ R₂ p
    · obtain ⟨⟨hU, h1⟩, -⟩ := isInner_union_of_isInner_right hd p h2
      simp only [hU, h1, h2, ↓reduceDIte]
    by_cases hU : IsInner Λ (R₁ ∪ R₂) p
    · obtain ⟨h1, ht1⟩ := touches_of_isInner_union' hd p hp h2 hU
      simp only [hU, h1, h2, ht1, ↓reduceDIte]
    · have ht1 := not_touches_of_not_isInner_union' hd p hp hU
      simp only [hU, h2, ht1, ↓reduceDIte]

/-! ### Injectivity -/

variable {A : (v : V) → LocalConfig Λ.src Λ.dst D v → P v → ℂ}
  {B : (e : E) → K e → Matrix (D e) (D e) ℂ}

/-- A region is injective if and only if no nonzero combination of its boundary labels is sent
to zero by its blocked tensor. -/
theorem isInjectiveRegion_iff {R : Finset (V ⊕ E)} :
    IsInjectiveRegion Λ D A B R ↔
      ∀ c : BoundaryConfig Λ D R → ℂ, (∀ φ, ∑ γ, c γ * blocked Λ D A B R φ γ = 0) → c = 0 := by
  constructor
  · intro h c hc
    exact h (funext fun φ ↦ by simp [hc φ])
  · intro h c c' hcc
    refine sub_eq_zero.mp (h (c - c') fun φ ↦ ?_)
    have := congrFun hcc φ
    simp only at this
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, this, sub_self]

variable (Λ D A B) in
/-- A region `R` is **injective relative to** the boundary endpoints where `F` holds if, for every
fixed value `y` of the labels there, its blocked tensor is injective as a map from the labels `z`
on the other boundary endpoints: no nonzero `c` has `Σ_z c(z) T(φ; y, z) = 0` for all `φ` and
`y`. For `F` empty this is injectivity of the region. -/
def IsInjectiveRel (R : Finset (V ⊕ E)) (F : Endpoint E → Prop) [DecidablePred F] : Prop :=
  ∀ c : Labels D (fun p ↦ IsBoundary Λ R p ∧ ¬ F p) → ℂ,
    (∀ φ y, ∑ z, c z * blocked Λ D A B R φ (relJoin Λ R F y z) = 0) → c = 0

/-- A physical configuration of `R₁ ∪ R₂` from configurations of the two regions. -/
def unionPhys (φ₁ : RegionPhys P K R₁) (φ₂ : RegionPhys P K R₂) : RegionPhys P K (R₁ ∪ R₂) :=
  fun a ↦ if h : a.val ∈ R₁ then φ₁ ⟨a.val, h⟩
    else φ₂ ⟨a.val, (Finset.mem_union.mp a.property).resolve_left h⟩

omit [Fintype E] [∀ e, Fintype (D e)] in
/-- The physical configuration `unionPhys φ₁ φ₂` restricts to `φ₁` on `R₁`. -/
theorem unionPhys_left (φ₁ : RegionPhys P K R₁) (φ₂ : RegionPhys P K R₂) :
    (fun a : {a // a ∈ R₁} ↦ unionPhys φ₁ φ₂ ⟨a.val, Finset.mem_union_left _ a.property⟩) = φ₁ :=
  funext fun a ↦ by simp [unionPhys, a.property]

omit [Fintype E] [∀ e, Fintype (D e)] in
/-- For disjoint regions, `unionPhys φ₁ φ₂` restricts to `φ₂` on `R₂`. -/
theorem unionPhys_right (hd : Disjoint R₁ R₂) (φ₁ : RegionPhys P K R₁)
    (φ₂ : RegionPhys P K R₂) :
    (fun a : {a // a ∈ R₂} ↦ unionPhys φ₁ φ₂ ⟨a.val, Finset.mem_union_right _ a.property⟩) = φ₂ :=
  funext fun a ↦ by simp [unionPhys, Finset.disjoint_right.mp hd a.property]

/-- **Gluing an injective region to a relatively injective one.** If `R₁` is injective and `R₂`,
disjoint from it, is injective relative to its endpoints at `R₁`, then `R₁ ∪ R₂` is injective.
Source: arXiv:2410.18947, `lem:union-injective` (lines 740–746), cited there without proof. -/
theorem IsInjectiveRegion.union_of_isInjectiveRel (hd : Disjoint R₁ R₂)
    (h₁ : IsInjectiveRegion Λ D A B R₁) (h₂ : IsInjectiveRel Λ D A B R₂ (Touches Λ R₁)) :
    IsInjectiveRegion Λ D A B (R₁ ∪ R₂) := by
  rw [isInjectiveRegion_iff] at h₁ ⊢
  intro c hc
  have key : ∀ x z, c (unionJoin hd x z) = 0 := by
    intro x
    refine congrFun (h₂ (fun z ↦ c (unionJoin hd x z)) fun φ₂ y ↦ ?_)
    let c₁ : BoundaryConfig Λ D R₁ → ℂ := fun γ₁ ↦
      ∑ z, c (unionJoin hd ((leftEquiv hd).symm γ₁).2 z) *
        blocked Λ D A B R₂ φ₂ (relJoin Λ R₂ (Touches Λ R₁) ((leftEquiv hd).symm γ₁).1 z)
    have hc₁ : c₁ = 0 := h₁ c₁ fun φ₁ ↦ by
      have h := hc (unionPhys φ₁ φ₂)
      rw [← (unionEquiv hd).sum_comp] at h
      rw [← (leftEquiv hd).sum_comp, Fintype.sum_prod_type]
      simp only [c₁, Equiv.symm_apply_apply]
      simp only [Fintype.sum_prod_type, unionEquiv_apply, leftEquiv_apply, blocked_union,
        unionPhys_left, unionPhys_right hd, Finset.mul_sum, Finset.sum_mul] at h ⊢
      rw [← h, Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y' _ ↦ ?_
      ring
    have := congrFun hc₁ (leftEquiv hd (y, x))
    simpa only [c₁, Equiv.symm_apply_apply, Pi.zero_apply] using this
  funext γ
  obtain ⟨⟨x, z⟩, rfl⟩ := (unionEquiv hd).surjective γ
  exact key x z

/-- **Each part of an injective union is relatively injective.** If `R₁ ∪ R₂` is injective, `R₁`
and `R₂` are disjoint and the virtual alphabets are nonempty, then `R₂` is injective relative to
its endpoints at `R₁`. -/
theorem IsInjectiveRel.of_union [∀ e, Nonempty (D e)] (hd : Disjoint R₁ R₂)
    (h : IsInjectiveRegion Λ D A B (R₁ ∪ R₂)) : IsInjectiveRel Λ D A B R₂ (Touches Λ R₁) := by
  classical
  rw [isInjectiveRegion_iff] at h
  intro c hc
  obtain ⟨x₀⟩ : Nonempty (Labels D (outer Λ R₁ R₂)) := inferInstance
  have h0 := h (fun γ ↦ if ((unionEquiv hd).symm γ).1 = x₀ then c ((unionEquiv hd).symm γ).2
      else 0) fun φ ↦ by
    rw [← (unionEquiv hd).sum_comp, Fintype.sum_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [Finset.sum_eq_single x₀ (fun x _ hx ↦ Finset.sum_eq_zero fun z _ ↦ by
      simp [hx]) (by simp)]
    simp only [ite_true, unionEquiv_apply, blocked_union, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have := hc (fun a ↦ φ ⟨a.val, Finset.mem_union_right _ a.property⟩) y
    calc _ = blocked Λ D A B R₁ (fun a ↦ φ ⟨a.val, Finset.mem_union_left _ a.property⟩)
          (leftJoin hd x₀ y) * ∑ z, c z * blocked Λ D A B R₂
            (fun a ↦ φ ⟨a.val, Finset.mem_union_right _ a.property⟩)
            (relJoin Λ R₂ (Touches Λ R₁) y z) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun z _ ↦ by ring
      _ = 0 := by rw [this, mul_zero]
  funext z
  have := congrFun h0 (unionEquiv hd (x₀, z))
  simpa only [Equiv.symm_apply_apply, ite_true, Pi.zero_apply] using this

/-- **Relative injectivity is monotone** in the set of fixed endpoints, for nonempty virtual
alphabets. -/
theorem IsInjectiveRel.mono [∀ e, Nonempty (D e)] {R : Finset (V ⊕ E)}
    {F F' : Endpoint E → Prop} [DecidablePred F] [DecidablePred F']
    (h : IsInjectiveRel Λ D A B R F) (hFF' : ∀ p, IsBoundary Λ R p → F p → F' p) :
    IsInjectiveRel Λ D A B R F' := by
  classical
  intro c' hc'
  let mid : Labels D (fun p ↦ IsBoundary Λ R p ∧ F' p ∧ ¬ F p) ×
      Labels D (fun p ↦ IsBoundary Λ R p ∧ ¬ F' p) ≃
        Labels D (fun p ↦ IsBoundary Λ R p ∧ ¬ F p) :=
    Labels.joinEquiv (F := F') (fun _ h h' ↦ ⟨h.1, h', h.2⟩) (fun _ h h' ↦ ⟨h.1, h'⟩)
      (fun _ h ↦ ⟨⟨h.1, h.2.2⟩, h.2.1⟩)
      (fun _ h ↦ ⟨⟨h.1, fun hF ↦ h.2 (hFF' _ h.1 hF)⟩, h.2⟩)
  obtain ⟨w₀⟩ : Nonempty (Labels D (fun p ↦ IsBoundary Λ R p ∧ F' p ∧ ¬ F p)) := inferInstance
  have h0 := h (fun z ↦ if (mid.symm z).1 = w₀ then c' (mid.symm z).2 else 0) fun φ y ↦ by
    rw [← mid.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    let y' : Labels D (fun p ↦ IsBoundary Λ R p ∧ F' p) := fun q ↦
      if hq : F q.val then y ⟨q.val, q.property.1, hq⟩
      else w₀ ⟨q.val, q.property.1, q.property.2, hq⟩
    rw [← hc' φ y']
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    congr 2
    funext p
    simp only [relJoin, Labels.join, mid, Labels.joinEquiv_apply, y']
    by_cases hF : F p.val
    · simp only [hF, hFF' _ p.property hF, ↓reduceDIte]
    · by_cases hF' : F' p.val <;> simp only [hF, hF', ↓reduceDIte]
  funext z
  have := congrFun h0 (mid (w₀, z))
  simpa using this

/-- The empty region is injective. -/
theorem isInjectiveRegion_empty : IsInjectiveRegion Λ D A B ∅ := by
  rw [isInjectiveRegion_iff]
  intro c hc
  have : IsEmpty {p // IsBoundary Λ (∅ : Finset (V ⊕ E)) p} :=
    ⟨fun p ↦ by simpa [IsBoundary, Touches] using p.property⟩
  have hI : IsEmpty {p // IsInner Λ (∅ : Finset (V ⊕ E)) p} :=
    ⟨fun p ↦ by simpa [IsInner] using p.property⟩
  funext γ
  have h := hc isEmptyElim
  rw [Fintype.sum_subsingleton _ γ] at h
  simpa [blocked, Fintype.sum_subsingleton _ (isEmptyElim : InnerConfig Λ D ∅)] using h

/-- **The union of two injective regions is injective**, disjoint or not, for nonempty virtual
alphabets. Source: arXiv:2410.18947, `lem:union-injective` (lines 740–746), cited there without
proof after Molnár, Garre-Rubio, Pérez-García, Schuch and Cirac, Lemma 4. Regions here are full
subgraphs of the barycentric subdivision. -/
theorem IsInjectiveRegion.union [∀ e, Nonempty (D e)] {R R' : Finset (V ⊕ E)}
    (h : IsInjectiveRegion Λ D A B R) (h' : IsInjectiveRegion Λ D A B R') :
    IsInjectiveRegion Λ D A B (R ∪ R') := by
  have hd₁ : Disjoint (R ∩ R') (R' \ R) :=
    Finset.disjoint_left.mpr fun x hx hx' ↦ (Finset.mem_sdiff.mp hx').2 (Finset.mem_inter.mp hx).1
  have hR' : R ∩ R' ∪ R' \ R = R' := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  have h₁ := IsInjectiveRel.of_union hd₁ (hR'.symm ▸ h')
  have h₂ := h₁.mono fun _ _ hp ↦ touches_mono Finset.inter_subset_left hp
  have := IsInjectiveRegion.union_of_isInjectiveRel Finset.disjoint_sdiff h h₂
  rwa [Finset.union_sdiff_self_eq_union] at this

/-- **A finite union of injective regions is injective**, for nonempty virtual alphabets. Source:
arXiv:2410.18947, `lem:union-injective` (lines 740–746), as used in the proof of `thm:2` (lines
975–982). -/
theorem IsInjectiveRegion.biUnion [∀ e, Nonempty (D e)] {ι : Type*} (s : Finset ι)
    (R : ι → Finset (V ⊕ E)) (h : ∀ i ∈ s, IsInjectiveRegion Λ D A B (R i)) :
    IsInjectiveRegion Λ D A B (s.biUnion R) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isInjectiveRegion_empty
  | insert a s _ ih =>
    rw [Finset.biUnion_insert]
    exact (h a (Finset.mem_insert_self _ _)).union
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-! ### Adding a link -/

/-- A link tensor is **left injective** if it is injective as a map from the virtual leg at the
source to the virtual leg at the target and the physical leg: no nonzero vector `v` has
`B(t) v = 0` for all `t`. Source: arXiv:2410.18947, `def:lri` (ii), lines 210–214, with the leg
`V_t` of an MPS tensor the leg at the source `e^o` of the link (lines 799–804). -/
def IsLeftInjective {κ n : Type*} [Fintype n] (B : κ → Matrix n n ℂ) : Prop :=
  ∀ v : n → ℂ, (∀ t, Matrix.mulVec (B t) v = 0) → v = 0

/-- A link tensor is **right injective** if it is injective as a map from the dual of the virtual
leg at the target to the physical leg and the dual of the leg at the source: no nonzero vector
`v` has `vᵀ B(t) = 0` for all `t`. Source: arXiv:2410.18947, `def:lri` (iii), lines 215–219. -/
def IsRightInjective {κ n : Type*} [Fintype n] (B : κ → Matrix n n ℂ) : Prop :=
  ∀ v : n → ℂ, (∀ t, Matrix.vecMul v (B t) = 0) → v = 0

/-- Left injectivity read on the leg at the source of a link. -/
theorem isLeftInjective_iff_linkEntry {κ n : Type*} [Fintype n] {M : κ → Matrix n n ℂ} :
    IsLeftInjective M ↔
      ∀ v : n → ℂ, (∀ t x, ∑ y, linkEntry true (M t) x y * v y = 0) → v = 0 :=
  forall_congr' fun _ ↦ imp_congr_left <| forall_congr' fun _ ↦ by
    simp [funext_iff, linkEntry, Matrix.mulVec, dotProduct]

/-- Right injectivity read on the leg at the target of a link. -/
theorem isRightInjective_iff_linkEntry {κ n : Type*} [Fintype n] {M : κ → Matrix n n ℂ} :
    IsRightInjective M ↔
      ∀ v : n → ℂ, (∀ t x, ∑ y, linkEntry false (M t) x y * v y = 0) → v = 0 :=
  forall_congr' fun _ ↦ imp_congr_left <| forall_congr' fun _ ↦ by
    simp [funext_iff, linkEntry, Matrix.vecMul, dotProduct, mul_comm]

omit [DecidableEq V] [DecidableEq E] [Fintype E] [∀ e, Fintype (D e)] in
/-- The boundary endpoints of the region of one link are its two ends. -/
theorem isBoundary_singleton_inr_iff (e : E) (p : Endpoint E) :
    IsBoundary Λ {(Sum.inr e : V ⊕ E)} p ↔ p.1 = e := by
  simp [IsBoundary, Touches, IsInner, endSite]

/-- A physical configuration of the region of one link. -/
def linkPhys (e : E) (t : K e) : RegionPhys P K {(Sum.inr e : V ⊕ E)} :=
  fun a ↦ cast (congrArg (SitePhys P K) (Finset.mem_singleton.mp a.property).symm) t

omit [DecidableEq V] [DecidableEq E] [Fintype E] [∀ e, Fintype (D e)] in
/-- The physical configuration `linkPhys e t` takes the value `t` at the link. -/
theorem linkPhys_apply (e : E) (t : K e) (h : (Sum.inr e : V ⊕ E) ∈ {Sum.inr e}) :
    linkPhys (P := P) e t ⟨Sum.inr e, h⟩ = t :=
  cast_eq _ _

/-- The blocked tensor of one link, read from either of its ends. -/
theorem blocked_singleton_inr_linkEntry (e : E) (b : Bool) (φ : RegionPhys P K {Sum.inr e})
    (γ : BoundaryConfig Λ D {(Sum.inr e : V ⊕ E)}) :
    blocked Λ D A B {Sum.inr e} φ γ =
      linkEntry b (B e (φ ⟨Sum.inr e, Finset.mem_singleton_self _⟩))
        (γ ⟨(e, b), (isBoundary_singleton_inr_iff e _).2 rfl⟩)
        (γ ⟨(e, !b), (isBoundary_singleton_inr_iff e _).2 rfl⟩) := by
  rw [blocked_singleton_inr]
  cases b <;> rfl

/-- **A link with one end in a region** is injective relative to that end if and only if its
tensor is injective on the other leg. -/
theorem isInjectiveRel_singleton_iff_of_end {R : Finset (V ⊕ E)} {e : E} {b : Bool}
    (he : Sum.inr e ∉ R) (hb : endSite Λ (e, b) ∈ R) (hnb : endSite Λ (e, !b) ∉ R) :
    IsInjectiveRel Λ D A B {Sum.inr e} (Touches Λ R) ↔
      ∀ v : D e → ℂ, (∀ t x, ∑ y, linkEntry b (B e t) x y * v y = 0) → v = 0 := by
  have hZ : ∀ p, (IsBoundary Λ {(Sum.inr e : V ⊕ E)} p ∧ ¬ Touches Λ R p) ↔ p = (e, !b) := by
    rintro ⟨e', c⟩
    rw [isBoundary_singleton_inr_iff]
    constructor
    · rintro ⟨rfl, h⟩
      cases b <;> cases c <;> simp_all [Touches]
    · rintro ⟨⟩
      exact ⟨rfl, fun h ↦ h.elim he hnb⟩
  have hY : ∀ p, (IsBoundary Λ {(Sum.inr e : V ⊕ E)} p ∧ Touches Λ R p) ↔ p = (e, b) := by
    rintro ⟨e', c⟩
    rw [isBoundary_singleton_inr_iff]
    constructor
    · rintro ⟨rfl, h⟩
      cases b <;> cases c <;> simp_all [Touches]
    · rintro ⟨⟩
      exact ⟨rfl, Or.inr hb⟩
  let eZ := Labels.singleEquiv (D := D) (e, !b) hZ
  let eY := Labels.singleEquiv (D := D) (e, b) hY
  have hT : Touches Λ R (e, b) := Or.inr hb
  have hn : ¬ Touches Λ R (e, !b) := fun h ↦ h.elim he hnb
  have key : ∀ (c : Labels D (fun p ↦ IsBoundary Λ {Sum.inr e} p ∧ ¬ Touches Λ R p) → ℂ)
      (φ : RegionPhys P K {Sum.inr e}) y,
      ∑ z, c z * blocked Λ D A B {Sum.inr e} φ (relJoin Λ {Sum.inr e} (Touches Λ R) y z) =
        ∑ a, linkEntry b (B e (φ ⟨Sum.inr e, Finset.mem_singleton_self _⟩)) (eY y) a *
          c (eZ.symm a) := by
    intro c φ y
    rw [← Equiv.sum_comp eZ.symm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [blocked_singleton_inr_linkEntry e b, mul_comm]
    congr 2
    · simp only [relJoin, Labels.join, hT, ↓reduceDIte]
      rfl
    · simp only [relJoin, Labels.join, hn, ↓reduceDIte]
      exact (eZ.apply_symm_apply a).symm
  constructor
  · intro hrel v hv
    have h0 := hrel (fun z ↦ v (eZ z)) fun φ y ↦ by
      rw [key]
      simpa using hv (φ ⟨Sum.inr e, Finset.mem_singleton_self _⟩) (eY y)
    funext a
    simpa using congrFun h0 (eZ.symm a)
  · intro hleg c hc
    have hv : (fun a ↦ c (eZ.symm a)) = 0 := hleg _ fun t x ↦ by
      have h := hc (linkPhys e t) (eY.symm x)
      rw [key, linkPhys_apply, Equiv.apply_symm_apply] at h
      exact h
    funext z
    simpa using congrFun hv (eZ z)

/-- **A link with both ends in a region** is injective relative to them when its tensor is not
zero. -/
theorem isInjectiveRel_singleton_of_both {R : Finset (V ⊕ E)} {e : E}
    (ht : endSite Λ (e, true) ∈ R) (hs : endSite Λ (e, false) ∈ R) (hB : ∃ t, B e t ≠ 0) :
    IsInjectiveRel Λ D A B {Sum.inr e} (Touches Λ R) := by
  have : IsEmpty {p // IsBoundary Λ {(Sum.inr e : V ⊕ E)} p ∧ ¬ Touches Λ R p} := by
    refine ⟨fun ⟨⟨e', c⟩, h, hn⟩ ↦ hn (Or.inr ?_)⟩
    obtain rfl := (isBoundary_singleton_inr_iff e _).1 h
    cases c
    · exact hs
    · exact ht
  intro c hc
  obtain ⟨t, ht'⟩ := hB
  obtain ⟨i, j, hij⟩ : ∃ i j, B e t i j ≠ 0 := by
    by_contra h
    push Not at h
    exact ht' (Matrix.ext h)
  let y : Labels D (fun p ↦ IsBoundary Λ {(Sum.inr e : V ⊕ E)} p ∧ Touches Λ R p) :=
    Labels.ofLink e (fun p hp ↦ (isBoundary_singleton_inr_iff e p).1 hp.1)
      fun b ↦ if b then i else j
  let z₀ : Labels D (fun p ↦ IsBoundary Λ {(Sum.inr e : V ⊕ E)} p ∧ ¬ Touches Λ R p) :=
    fun q ↦ isEmptyElim q
  have h := hc (linkPhys e t) y
  rw [Fintype.sum_subsingleton _ z₀, blocked_singleton_inr_linkEntry e true] at h
  have h1 : relJoin Λ {Sum.inr e} (Touches Λ R) y z₀
      ⟨(e, true), (isBoundary_singleton_inr_iff e _).2 rfl⟩ = i := by
    have hT : Touches Λ R (e, true) := Or.inr ht
    simp only [relJoin, Labels.join, hT, ↓reduceDIte, y]
    exact Labels.ofLink_apply _ _ _ true _
  have h2 : relJoin Λ {Sum.inr e} (Touches Λ R) y z₀
      ⟨(e, !true), (isBoundary_singleton_inr_iff e _).2 rfl⟩ = j := by
    have hT : Touches Λ R (e, !true) := Or.inr hs
    simp only [relJoin, Labels.join, hT, ↓reduceDIte, y]
    exact Labels.ofLink_apply _ _ _ (!true) _
  simp only [linkEntry] at h
  rw [h1, h2] at h
  funext z
  rw [Subsingleton.elim z z₀]
  exact (mul_eq_zero.mp h).resolve_right hij

/-- **Adding a link to an injective region.** If `R` is injective and the link `e` outside `R`
has an end in `R`, then `R ∪ {e}` is injective as soon as the link tensor is left and right
injective. Only the injectivity on the leg at the end outside `R` is used, or, if both ends lie
in `R`, only that the link tensor is not zero. Source: arXiv:2410.18947, `lem:injective` (lines
245–269), the implication from left or right injectivity, with `def:lri` (lines 201–229). -/
theorem IsInjectiveRegion.union_link {R : Finset (V ⊕ E)} {e : E} [Nonempty (D e)]
    (hR : IsInjectiveRegion Λ D A B R) (he : Sum.inr e ∉ R)
    (hend : endSite Λ (e, true) ∈ R ∨ endSite Λ (e, false) ∈ R) (hl : IsLeftInjective (B e))
    (hr : IsRightInjective (B e)) : IsInjectiveRegion Λ D A B (R ∪ {Sum.inr e}) := by
  refine hR.union_of_isInjectiveRel (Finset.disjoint_singleton_right.mpr he) ?_
  by_cases ht : endSite Λ (e, true) ∈ R
  · by_cases hs : endSite Λ (e, false) ∈ R
    · refine isInjectiveRel_singleton_of_both ht hs ?_
      by_contra h
      push Not at h
      have := congrFun (hl (fun _ ↦ 1) fun t ↦ by simp [h t]) (Classical.arbitrary _)
      simp at this
    · exact (isInjectiveRel_singleton_iff_of_end (b := true) he ht hs).2
        (isLeftInjective_iff_linkEntry.1 hl)
  · exact (isInjectiveRel_singleton_iff_of_end (b := false) he (hend.resolve_left ht) ht).2
      (isRightInjective_iff_linkEntry.1 hr)

/-- **`lem:injective`, left-injective case.** Let `R` be injective and let the link `e` outside
`R` have its target in `R` and its source outside. Then `R ∪ {e}` is injective if and only if the
link tensor is left injective. Source: arXiv:2410.18947, `lem:injective`, `eq:6` (lines 245–269),
for an injective region in place of one injective tensor. The forward implication uses that the
virtual alphabets are nonempty, see the module docstring. -/
theorem IsInjectiveRegion.union_link_iff_of_dst [∀ e, Nonempty (D e)] {R : Finset (V ⊕ E)}
    {e : E} (hR : IsInjectiveRegion Λ D A B R) (he : Sum.inr e ∉ R)
    (ht : endSite Λ (e, true) ∈ R) (hs : endSite Λ (e, false) ∉ R) :
    IsInjectiveRegion Λ D A B (R ∪ {Sum.inr e}) ↔ IsLeftInjective (B e) := by
  rw [isLeftInjective_iff_linkEntry,
    ← isInjectiveRel_singleton_iff_of_end (A := A) (b := true) he ht hs]
  exact ⟨IsInjectiveRel.of_union (Finset.disjoint_singleton_right.mpr he),
    hR.union_of_isInjectiveRel (Finset.disjoint_singleton_right.mpr he)⟩

/-- **`lem:injective`, right-injective case.** Let `R` be injective and let the link `e` outside
`R` have its source in `R` and its target outside. Then `R ∪ {e}` is injective if and only if the
link tensor is right injective. Source: arXiv:2410.18947, `lem:injective`, `eq:22` (lines
245–269), for an injective region in place of one injective tensor. -/
theorem IsInjectiveRegion.union_link_iff_of_src [∀ e, Nonempty (D e)] {R : Finset (V ⊕ E)}
    {e : E} (hR : IsInjectiveRegion Λ D A B R) (he : Sum.inr e ∉ R)
    (hs : endSite Λ (e, false) ∈ R) (ht : endSite Λ (e, true) ∉ R) :
    IsInjectiveRegion Λ D A B (R ∪ {Sum.inr e}) ↔ IsRightInjective (B e) := by
  rw [isRightInjective_iff_linkEntry,
    ← isInjectiveRel_singleton_iff_of_end (A := A) (b := false) he hs ht]
  exact ⟨IsInjectiveRel.of_union (Finset.disjoint_singleton_right.mpr he),
    hR.union_of_isInjectiveRel (Finset.disjoint_singleton_right.mpr he)⟩

/-- **Adding finitely many links to an injective region**, each with an end in the region and a
left and right injective tensor. Source: arXiv:2410.18947, `lem:injective` (lines 245–269) and
the remark after it (line 270). -/
theorem IsInjectiveRegion.union_links [∀ e, Nonempty (D e)] {R : Finset (V ⊕ E)}
    (hR : IsInjectiveRegion Λ D A B R) (L : Finset E)
    (hL : ∀ e ∈ L, endSite Λ (e, true) ∈ R ∨ endSite Λ (e, false) ∈ R)
    (hlri : ∀ e ∈ L, IsLeftInjective (B e) ∧ IsRightInjective (B e)) :
    IsInjectiveRegion Λ D A B (R ∪ L.image Sum.inr) := by
  induction L using Finset.induction_on with
  | empty => simpa using hR
  | insert a L _ ih =>
    have ih' := ih (fun e he ↦ hL e (Finset.mem_insert_of_mem he))
      fun e he ↦ hlri e (Finset.mem_insert_of_mem he)
    have heq : R ∪ (insert a L).image Sum.inr = (R ∪ L.image Sum.inr) ∪ {Sum.inr a} := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (h | ⟨e, rfl | h, rfl⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inr rfl
        · exact Or.inl (Or.inr ⟨e, h, rfl⟩)
      · rintro ((h | ⟨e, h, rfl⟩) | rfl)
        · exact Or.inl h
        · exact Or.inr ⟨e, Or.inr h, rfl⟩
        · exact Or.inr ⟨a, Or.inl rfl, rfl⟩
    rw [heq]
    by_cases ha : Sum.inr a ∈ R ∪ L.image Sum.inr
    · rwa [Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr ha)]
    · have hend := hL a (Finset.mem_insert_self _ _)
      exact ih'.union_link ha (hend.imp (Finset.mem_union_left _) (Finset.mem_union_left _))
        (hlri a (Finset.mem_insert_self _ _)).1 (hlri a (Finset.mem_insert_self _ _)).2

omit [DecidableEq V] [DecidableEq E] [∀ e, Fintype (D e)] in
/-- A nonzero state has nonempty virtual alphabets. -/
theorem nonempty_of_gpeps_ne_zero [Fintype V]
    (hΨ : gpeps Λ D A B ≠ 0) (e : E) : Nonempty (D e) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have : IsEmpty (EndpointConfig D) := ⟨fun β ↦ isEmptyElim (β (e, true))⟩
  exact hΨ (funext fun σ ↦ funext fun τ ↦ by
    rw [gpeps, contraction, finsum_of_isEmpty]
    rfl)

end PEPS

end LGT
