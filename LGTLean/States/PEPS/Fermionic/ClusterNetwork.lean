/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.ClusterSign
import LGTLean.States.PEPS.Fermionic.GraphNetwork

/-!
# The fermionic tensor network of a sum over disjoint clusters

Let the sites of a finite system be the vertices of a graph, with fermion modes `n s` at the site
`s`. Let the state `x_s` of the site be a partial function `st s` of the occupied modes, with the
parity of their number. Let `𝓙` be a set of connected sets `J` of sites, and let `K J y` be numbers
for the configurations `y` in `J` that vanish if the number of fermions of `y` is odd. Consider

`ψ(x) = Σ_𝒥 F(𝒥, x) ∏_{J ∈ 𝒥} K J x`,

the sum over the sets `𝒥 ⊆ 𝓙` of pairwise disjoint sets of sites that cover the excited sites of
`x`, with the sign `F` of the product of the creation operators of the clusters
(`LGT.ProductVacuum.CreationAlgebra.familyFactor`). This is the form of a truncated polymer
expansion (`LGT.ProductVacuum.truncatedVacuum_eq`).

**Then the vector `Σ_S ψ(st S) (c†)^S |0⟩`, summed over the `S` for which `st S` is defined, is the
state of a fermionic projected entangled pair
state** (`LGT.FermionicPEPS.projectedState_clusterTensor`). The label of a bond inside a cluster is
the cluster `J` together with its configuration `y`, that of any other bond is empty. The parity of
the virtual fermions on a bond is a function of the label. The tensor of a site depends on the
function `st s` of this site only. So if the state of a site has a part that is not fermionic, such
as the gauge field on a link, it enters as a parameter of the tensor of this site.

The parities and the virtual modes for the labels exist (`LGT.FermionicPEPS.exists_isClusterCode`),
with `m + 1` virtual modes on a bond, a bond space of dimension `2^(m+1)`, if every bond has less
than `2^m` labels. So the dimension is at most four times the number of labels, the empty one
included, for the least such `m`.

*Proof.* A nonzero term of the contraction is a choice of a label for every site such that the
labels at the two ends of a bond agree. By connectivity a label is constant on its cluster, so the
choices are the sets `𝒥`. The bonds of a cluster have parities `q_J` that make its tensors even
(`LGT.FermionicPEPS.exists_chain`). The sign of the contraction is a product of a sign for each
site, which is divided out in its tensor, and the sign of the interlaced bonds, which is the product
of a sign for each cluster, divided out at one of its sites, and of `F(𝒥, x)`
(`LGT.FermionicPEPS.pairSignValue_sum`).
-/

open ManyBody LGT.Lattice LGT.ProductVacuum LGT.FermionFock

noncomputable section

namespace LGT

namespace FermionicPEPS

variable {𝕊 𝔹 : Type*} [Fintype 𝕊] [LinearOrder 𝕊] [Fintype 𝔹] [LinearOrder 𝔹]
  {Λ : Lattice 𝕊 𝔹} {X : 𝕊 → Type*} [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] {o : Config X}
  {p : ∀ s, X s → ZMod 2} {n : 𝕊 → Type*} {M : Type*}

/-- The label of a cluster: its sites and its configuration. -/
abbrev SiteLabel (X : 𝕊 → Type*) := Finset 𝕊 × Config X

open Classical in
variable (Λ) in
/-- The label that a site with the label `g` shows on the bond `b`: the label itself if the bond is
inside the cluster. -/
def shownLabel (g : Option (SiteLabel X)) (b : 𝔹) : Option (SiteLabel X) :=
  g.bind fun l ↦ if BondIn Λ l.1 b then some l else none

omit [Fintype 𝕊] [Fintype 𝔹] [LinearOrder 𝔹] [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] in
theorem shownLabel_eq_some {g : Option (SiteLabel X)} {b : 𝔹} {l : SiteLabel X} :
    shownLabel Λ g b = some l ↔ g = some l ∧ BondIn Λ l.1 b := by
  classical
  unfold shownLabel
  cases g with
  | none => simp
  | some l' =>
    change (if BondIn Λ l'.1 b then some l' else none) = some l ↔ _
    split_ifs with h
    · constructor
      · rintro h'
        obtain rfl := Option.some_injective _ h'
        exact ⟨rfl, h⟩
      · exact fun h' ↦ h'.1
    · refine ⟨fun h' ↦ by simp at h', fun h' ↦ ?_⟩
      obtain rfl := Option.some_injective _ h'.1
      exact (h h'.2).elim

variable (Λ p) in
/-- **Parities and virtual modes for the labels**: `T l` are parities of the bonds inside the
cluster of `l` that leave the parities of the configuration of `l` at the sites, and `enc b g` are
the occupied virtual modes on the bond `b` for the label `g`. -/
structure IsClusterCode (𝓛 : Finset (SiteLabel X)) (T : SiteLabel X → 𝔹 → ZMod 2)
    (enc : 𝔹 → Option (SiteLabel X) → Finset M) : Prop where
  /-- The clusters are connected. -/
  connected : ∀ l ∈ 𝓛, IsSiteConnected Λ l.1
  /-- The clusters have an even number of fermions. -/
  even : ∀ l ∈ 𝓛, ∑ s ∈ l.1, p s (l.2 s) = 0
  /-- The odd bonds of a cluster are inside the cluster. -/
  bondIn : ∀ l ∈ 𝓛, ∀ b, T l b ≠ 0 → BondIn Λ l.1 b
  /-- The parities of the bonds leave those of the configuration at the sites. -/
  linkParity_eq : ∀ l ∈ 𝓛, ∀ s ∈ l.1, Λ.linkParity (T l) s = p s (l.2 s)
  /-- A bond without a label is even. -/
  card_none : ∀ b, ((enc b none).card : ZMod 2) = 0
  /-- The parity of a bond with a label. -/
  card_some : ∀ l ∈ 𝓛, ∀ b, BondIn Λ l.1 b → ((enc b (some l)).card : ZMod 2) = T l b
  /-- The virtual modes determine the label. -/
  injective : ∀ b g g', (∀ l, g = some l → l ∈ 𝓛 ∧ BondIn Λ l.1 b) →
    (∀ l, g' = some l → l ∈ 𝓛 ∧ BondIn Λ l.1 b) → enc b g = enc b g' → g = g'

/-- One site of a cluster. -/
def rootSite (J : Finset 𝕊) (s : 𝕊) : Prop := ∃ h : J.Nonempty, h.choose = s

variable (o) in
/-- The label `g` is possible at the site `s` in the state `a`. -/
def IsLabelAt (𝓛 : Finset (SiteLabel X)) (g : Option (SiteLabel X)) (s : 𝕊) (a : X s) : Prop :=
  (g = none → a = o s) ∧ ∀ l, g = some l → l ∈ 𝓛 ∧ s ∈ l.1 ∧ l.2 s = a

variable (Λ) in
/-- The sign of the interlaced bonds. -/
def bondSign (q : 𝔹 → ZMod 2) : ℂ :=
  pairSignValue Λ.interlacedPairs fun b ↦ paritySign (q b)

open Classical in
/-- The weight of a cluster, at one of its sites. -/
def rootWeight (w : SiteLabel X → ℂ) (g : Option (SiteLabel X)) (s : 𝕊) : ℂ :=
  g.elim 1 fun l ↦ if rootSite l.1 s then w l else 1

variable (Λ) in
/-- The parities of the bonds for the label `g`. -/
def labelParity (T : SiteLabel X → 𝔹 → ZMod 2) (g : Option (SiteLabel X)) : 𝔹 → ZMod 2 :=
  g.elim 0 T

open Classical in
variable (Λ o) in
/-- **The tensor of a site** for a partial function `st s` from the occupied modes to the states of
the site: zero if the state is not defined, and otherwise the sum over the possible labels `g` of
the site, for which the virtual modes on the bonds at the site are those of `g`. -/
def clusterTensor (𝓛 : Finset (SiteLabel X)) (T : SiteLabel X → 𝔹 → ZMod 2)
    (enc : 𝔹 → Option (SiteLabel X) → Finset M) (K : SiteLabel X → ℂ)
    (st : ∀ s, Finset (n s) → Option (X s)) (s : 𝕊) (S : Finset (n s))
    (B : 𝔹 × Bool → Finset M) : ℂ :=
  ∑ g ∈ 𝓛.insertNone, if (∃ a, st s S = some a ∧ IsLabelAt o 𝓛 g s a) ∧
      ∀ e, Λ.endVertex e = s → B e = enc e.1 (shownLabel Λ g e.1) then
    rootWeight (fun l ↦ K l * bondSign Λ (T l)) g s *
      paritySign (Λ.meetParity (labelParity T g) s) else 0

/-- The tensor of a site depends on the states of this site only. -/
theorem clusterTensor_congr {𝓛 : Finset (SiteLabel X)} {T : SiteLabel X → 𝔹 → ZMod 2}
    {enc : 𝔹 → Option (SiteLabel X) → Finset M} {K : SiteLabel X → ℂ}
    {st st' : ∀ s, Finset (n s) → Option (X s)} {s : 𝕊} (h : st s = st' s) :
    clusterTensor Λ o 𝓛 T enc K st s = clusterTensor Λ o 𝓛 T enc K st' s := by
  funext S B
  unfold clusterTensor
  rw [h]

namespace IsClusterCode

variable {𝓛 : Finset (SiteLabel X)} {T : SiteLabel X → 𝔹 → ZMod 2}
  {enc : 𝔹 → Option (SiteLabel X) → Finset M} (hc : IsClusterCode Λ p 𝓛 T enc)

include hc

theorem card_shownLabel {g : Option (SiteLabel X)} (hg : ∀ l, g = some l → l ∈ 𝓛) (b : 𝔹) :
    ((enc b (shownLabel Λ g b)).card : ZMod 2) = labelParity T g b := by
  cases g with
  | none => exact hc.card_none b
  | some l =>
    have hl := hg l rfl
    by_cases h : BondIn Λ l.1 b
    · rw [shownLabel_eq_some.2 ⟨rfl, h⟩, hc.card_some l hl b h]
      rfl
    · have h1 : shownLabel Λ (some l) b = none := by
        simp [shownLabel, h]
      rw [h1, hc.card_none]
      exact (not_not.1 fun h0 ↦ h (hc.bondIn l hl b h0)).symm

/-- **The tensor is even.** -/
theorem isEvenTensor (hp : ∀ s, p s (o s) = 0) (K : SiteLabel X → ℂ)
    {st : ∀ s, Finset (n s) → Option (X s)}
    (hst : ∀ s S a, st s S = some a → p s a = (S.card : ZMod 2)) :
    IsEvenTensor Λ (clusterTensor Λ o 𝓛 T enc K st) := fun s S B h ↦ by
  classical
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨⟨⟨a, ha, h1, h2⟩, h3⟩, -⟩ := ite_ne_right_iff.1 hg
  have h4 : ∀ l, g = some l → l ∈ 𝓛 := fun l hl ↦ (h2 l hl).1
  have h5 : (∑ a, if Λ.endVertex a = s then ((B a).card : ZMod 2) else 0) =
      Λ.linkParity (labelParity T g) s := Finset.sum_congr rfl fun a _ ↦ by
    split_ifs with ha
    · rw [h3 a ha, hc.card_shownLabel h4]
    · rfl
  rw [h5, ← hst s S a ha]
  cases g with
  | none =>
    rw [h1 rfl, hp]
    exact (Finset.sum_eq_zero fun a _ ↦ by split_ifs <;> rfl).symm
  | some l =>
    obtain ⟨hl, hs, h6⟩ := h2 l rfl
    rw [← h6]
    exact (hc.linkParity_eq l hl s hs).symm

/-- **A label is constant on its cluster**, if the labels at the two ends of a bond show the same
virtual modes. -/
theorem eq_some_of_mem {g : 𝕊 → Option (SiteLabel X)} (hg : ∀ s l, g s = some l → l ∈ 𝓛)
    (hb : ∀ b, enc b (shownLabel Λ (g (Λ.src b)) b) = enc b (shownLabel Λ (g (Λ.dst b)) b)) {s : 𝕊}
    {l : SiteLabel X} (hs : g s = some l) (hsl : s ∈ l.1) : ∀ t ∈ l.1, g t = some l := by
  classical
  have hshown : ∀ b, shownLabel Λ (g (Λ.src b)) b = shownLabel Λ (g (Λ.dst b)) b := fun b ↦
    hc.injective b _ _ (fun l h ↦ ⟨hg _ l (shownLabel_eq_some.1 h).1, (shownLabel_eq_some.1 h).2⟩)
      (fun l h ↦ ⟨hg _ l (shownLabel_eq_some.1 h).1, (shownLabel_eq_some.1 h).2⟩) (hb b)
  have hall : (l.1.filter fun t ↦ g t = some l) = l.1 := by
    by_contra hne
    obtain ⟨b, h | h⟩ := (hc.connected l (hg s l hs)).2 _ (Finset.filter_subset _ _)
      ⟨s, Finset.mem_filter.2 ⟨hsl, hs⟩⟩ hne
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h.1
      obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h.2
      have h5 := (hshown b).symm.trans (shownLabel_eq_some.2 ⟨h2, h1, h3⟩)
      exact h4 (Finset.mem_filter.2 ⟨h3, (shownLabel_eq_some.1 h5).1⟩)
    · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h.1
      obtain ⟨h3, h4⟩ := Finset.mem_sdiff.1 h.2
      have h5 := (hshown b).trans (shownLabel_eq_some.2 ⟨h2, h3, h1⟩)
      exact h4 (Finset.mem_filter.2 ⟨h3, (shownLabel_eq_some.1 h5).1⟩)
  intro t ht
  rw [← hall] at ht
  exact (Finset.mem_filter.1 ht).2

end IsClusterCode

/-! ### The labels of a set of disjoint clusters -/

section Labels

open Classical in
variable (o) in
/-- The label of a site for a set of disjoint clusters and the configuration `x`. -/
def familyLabel (𝒥 : Finset (Finset 𝕊)) (x : Config X) (s : 𝕊) : Option (SiteLabel X) :=
  if h : ∃ J ∈ 𝒥, s ∈ J then some (h.choose, keep o h.choose x) else none

variable {𝒥 : Finset (Finset 𝕊)} {x : Config X}

omit [Fintype 𝕊] [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] in
theorem familyLabel_of_mem (h𝒥 : (𝒥 : Set (Finset 𝕊)).PairwiseDisjoint id) {J : Finset 𝕊}
    (hJ : J ∈ 𝒥) {s : 𝕊} (hs : s ∈ J) : familyLabel o 𝒥 x s = some (J, keep o J x) := by
  have h : ∃ J ∈ 𝒥, s ∈ J := ⟨J, hJ, hs⟩
  have h1 : h.choose = J := by
    by_contra hne
    exact Finset.disjoint_left.1 (h𝒥 (Finset.mem_coe.2 h.choose_spec.1) (Finset.mem_coe.2 hJ) hne)
      h.choose_spec.2 hs
  rw [familyLabel, dite_eq_left h, h1]

omit [Fintype 𝕊] [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] in
theorem familyLabel_eq_some {s : 𝕊} {l : SiteLabel X} (h : familyLabel o 𝒥 x s = some l) :
    l.1 ∈ 𝒥 ∧ s ∈ l.1 ∧ l.2 = keep o l.1 x := by
  unfold familyLabel at h
  split_ifs at h with h1
  obtain rfl := Option.some_injective _ h
  exact ⟨h1.choose_spec.1, h1.choose_spec.2, rfl⟩

omit [Fintype 𝕊] [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] in
theorem familyLabel_eq_none {s : 𝕊} (h : familyLabel o 𝒥 x s = none) : ∀ J ∈ 𝒥, s ∉ J := by
  intro J hJ hs
  unfold familyLabel at h
  rw [dite_eq_left ⟨J, hJ, hs⟩] at h
  exact Option.some_ne_none _ h

omit [Fintype 𝕊] [Fintype 𝔹] [LinearOrder 𝔹] [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] in
/-- The labels at the two ends of a bond agree. -/
theorem shownLabel_familyLabel (h𝒥 : (𝒥 : Set (Finset 𝕊)).PairwiseDisjoint id) (b : 𝔹) :
    shownLabel Λ (familyLabel o 𝒥 x (Λ.src b)) b =
      shownLabel Λ (familyLabel o 𝒥 x (Λ.dst b)) b := by
  refine Option.ext fun l ↦ ?_
  rw [shownLabel_eq_some, shownLabel_eq_some]
  refine and_congr_left fun hb ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩ <;>
  · obtain ⟨h1, -, h2⟩ := familyLabel_eq_some h
    rw [familyLabel_of_mem h𝒥 h1 (by first | exact hb.1 | exact hb.2), ← h2]

end Labels

/-! ### The contraction -/

section Contraction

variable {𝓛 : Finset (SiteLabel X)} {T : SiteLabel X → 𝔹 → ZMod 2}
  {enc : 𝔹 → Option (SiteLabel X) → Finset M} {𝒥 : Finset (Finset 𝕊)} {x : Config X}

/-- The parities of the bonds of the labels of a set of disjoint clusters. -/
theorem labelParity_familyLabel (hc : IsClusterCode Λ p 𝓛 T enc)
    (h𝒥 : (𝒥 : Set (Finset 𝕊)).PairwiseDisjoint id) (hl : ∀ J ∈ 𝒥, (J, keep o J x) ∈ 𝓛)
    (b : 𝔹) {s : 𝕊} (hs : Λ.src b = s ∨ Λ.dst b = s) :
    labelParity T (familyLabel o 𝒥 x s) b = (∑ J ∈ 𝒥, T (J, keep o J x)) b := by
  have h0 : ∀ J ∈ 𝒥, s ∉ J → T (J, keep o J x) b = 0 := fun J hJ hsJ ↦ by
    by_contra h
    obtain ⟨h1, h2⟩ := hc.bondIn _ (hl J hJ) b h
    rcases hs with rfl | rfl
    exacts [hsJ h1, hsJ h2]
  rw [Finset.sum_apply]
  cases hg : familyLabel o 𝒥 x s with
  | none =>
    exact (Finset.sum_eq_zero fun J hJ ↦ h0 J hJ (familyLabel_eq_none hg J hJ)).symm
  | some l =>
    obtain ⟨h1, h2, h3⟩ := familyLabel_eq_some hg
    rw [Finset.sum_eq_single l.1 (fun J hJ hne ↦ h0 J hJ fun h ↦
      Finset.disjoint_left.1 (h𝒥 (Finset.mem_coe.2 hJ) (Finset.mem_coe.2 h1) hne) h h2)
      fun h ↦ (h h1).elim, ← h3]
    rfl

omit [Fintype 𝕊] [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)] in
/-- The product of the weights of the clusters over the sites. -/
theorem prod_rootWeight [Fintype 𝕊] (h𝒥 : (𝒥 : Set (Finset 𝕊)).PairwiseDisjoint id)
    (hne : ∀ J ∈ 𝒥, J.Nonempty) (w : SiteLabel X → ℂ) :
    ∏ s, rootWeight w (familyLabel o 𝒥 x s) s = ∏ J ∈ 𝒥, w (J, keep o J x) := by
  classical
  have hroot : ∀ {J : Finset 𝕊} {s}, rootSite J s → s ∈ J := by
    rintro J _ ⟨h, rfl⟩
    exact h.choose_spec
  have h1 : ∀ s, rootWeight w (familyLabel o 𝒥 x s) s =
      ∏ J ∈ 𝒥, if rootSite J s then w (J, keep o J x) else 1 := fun s ↦ by
    cases hg : familyLabel o 𝒥 x s with
    | none =>
      exact (Finset.prod_eq_one fun J hJ ↦ ite_eq_right fun h ↦
        familyLabel_eq_none hg J hJ (hroot h)).symm
    | some l =>
      obtain ⟨h1, h2, h3⟩ := familyLabel_eq_some hg
      symm
      refine (Finset.prod_eq_single l.1 (fun J hJ hne ↦ ite_eq_right fun h ↦
        Finset.disjoint_left.1 (h𝒥 (Finset.mem_coe.2 hJ) (Finset.mem_coe.2 h1) hne) (hroot h) h2)
        fun h ↦ (h h1).elim).trans ?_
      rw [← h3]
      rfl
  simp only [h1]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun J hJ ↦ ?_
  rw [Finset.prod_eq_single (hne J hJ).choose (fun s _ hs ↦ ite_eq_right fun ⟨h, h'⟩ ↦ hs h'.symm)
    fun h ↦ (h (Finset.mem_univ _)).elim]
  exact ite_eq_left ⟨hne J hJ, rfl⟩

theorem bondSign_mul_self (q : 𝔹 → ZMod 2) : bondSign Λ q * bondSign Λ q = 1 :=
  pairSignValue_mul_self _ fun _ ↦ paritySign_mul_self _

/-- **The value of the labels of a set of disjoint clusters.** -/
theorem prod_weight_familyLabel (hc : IsClusterCode Λ p 𝓛 T enc) (hp : ∀ s, p s (o s) = 0)
    (h𝒥 : (𝒥 : Set (Finset 𝕊)).PairwiseDisjoint id) (hl : ∀ J ∈ 𝒥, (J, keep o J x) ∈ 𝓛)
    (K : SiteLabel X → ℂ) :
    (∏ s, rootWeight (fun l ↦ K l * bondSign Λ (T l)) (familyLabel o 𝒥 x s) s *
        paritySign (Λ.meetParity (labelParity T (familyLabel o 𝒥 x s)) s)) *
      (bondSign Λ (∑ J ∈ 𝒥, T (J, keep o J x)) *
        ∏ s, paritySign (Λ.meetParity (∑ J ∈ 𝒥, T (J, keep o J x)) s)) =
      CreationAlgebra.familyFactor (siteFactor p hp) id 𝒥 x * ∏ J ∈ 𝒥, K (J, keep o J x) := by
  have hkeep : ∀ J ∈ 𝒥, ∀ s ∈ J, keep o J x s = x s := fun J _ s hs ↦ ite_eq_left hs
  have h1 : ∀ s, Λ.meetParity (labelParity T (familyLabel o 𝒥 x s)) s =
      Λ.meetParity (∑ J ∈ 𝒥, T (J, keep o J x)) s := fun s ↦
    Λ.meetParity_congr fun b hb ↦ labelParity_familyLabel hc h𝒥 hl b hb
  have h2 : (∏ s, paritySign (Λ.meetParity (∑ J ∈ 𝒥, T (J, keep o J x)) s)) *
      ∏ s, paritySign (Λ.meetParity (∑ J ∈ 𝒥, T (J, keep o J x)) s) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun s _ ↦ paritySign_mul_self _
  have h3 : bondSign Λ (∑ J ∈ 𝒥, T (J, keep o J x)) =
      (∏ J ∈ 𝒥, bondSign Λ (T (J, keep o J x))) *
        CreationAlgebra.familyFactor (siteFactor p hp) id 𝒥 x :=
    pairSignValue_sum hp h𝒥 x (q := fun J ↦ T (J, keep o J x))
      (fun J hJ ↦ hc.bondIn _ (hl J hJ))
      (fun J hJ s hs ↦ (hc.linkParity_eq _ (hl J hJ) s hs).trans (congrArg _ (hkeep J hJ s hs)))
      fun J hJ ↦ by
        rw [← hc.even _ (hl J hJ)]
        exact Finset.sum_congr rfl fun s hs ↦ congrArg _ (hkeep J hJ s hs).symm
  have h4 : (∏ J ∈ 𝒥, bondSign Λ (T (J, keep o J x))) *
      ∏ J ∈ 𝒥, bondSign Λ (T (J, keep o J x)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun J _ ↦ bondSign_mul_self _
  simp only [h1]
  rw [Finset.prod_mul_distrib, prod_rootWeight h𝒥 fun J hJ ↦ (hc.connected _ (hl J hJ)).1,
    Finset.prod_mul_distrib, h3]
  set a := ∏ J ∈ 𝒥, K (J, keep o J x)
  set b := ∏ J ∈ 𝒥, bondSign Λ (T (J, keep o J x))
  set c := ∏ s, paritySign (Λ.meetParity (∑ J ∈ 𝒥, T (J, keep o J x)) s)
  set f := CreationAlgebra.familyFactor (siteFactor p hp) id 𝒥 x
  calc _ = f * a * (b * b) * (c * c) := by ring
    _ = _ := by rw [h4, h2, mul_one, mul_one]

variable [Fintype M]

open Classical in
/-- **The contraction of the network is the sum over the sets of disjoint clusters.** -/
theorem sum_clusterTensor (hc : IsClusterCode Λ p 𝓛 T enc) (hp : ∀ s, p s (o s) = 0)
    {𝓙 : Finset (Finset 𝕊)} {K : SiteLabel X → ℂ}
    (h𝓛 : ∀ l : SiteLabel X, l ∈ 𝓛 ↔ l.1 ∈ 𝓙 ∧ K l ≠ 0 ∧ keep o l.1 l.2 = l.2)
    (st : ∀ s, Finset (n s) → Option (X s)) (S : ∀ s, Finset (n s))
    (hx : ∀ s, st s (S s) = some (x s)) :
    ∑ A : 𝔹 → Finset M,
      (∏ s, clusterTensor Λ o 𝓛 T enc K st s (S s) (restrictEnds Λ (fun a ↦ A a.1) s)) *
        (pairSignValue Λ.interlacedPairs (fun b ↦ paritySign ((A b).card : ZMod 2)) *
          ∏ s, paritySign (Λ.meetParity (fun b ↦ ((A b).card : ZMod 2)) s)) =
      ∑ 𝒥 ∈ 𝓙.powerset.filter
        fun 𝒥 : Finset (Finset 𝕊) ↦ (𝒥 : Set (Finset 𝕊)).PairwiseDisjoint id,
          (if excited o x ⊆ 𝒥.biUnion id then
            CreationAlgebra.familyFactor (siteFactor p hp) id 𝒥 x else 0) *
              ∏ J ∈ 𝒥, K (J, keep o J x) := by
  -- the terms of the contraction
  let C (g : 𝕊 → Option (SiteLabel X)) (A : 𝔹 → Finset M) (s : 𝕊) : Prop :=
    (∃ a, st s (S s) = some a ∧ IsLabelAt o 𝓛 (g s) s a) ∧ ∀ e, Λ.endVertex e = s →
      restrictEnds Λ (fun a ↦ A a.1) s e = enc e.1 (shownLabel Λ (g s) e.1)
  have hlab : ∀ {g A s}, C g A s → IsLabelAt o 𝓛 (g s) s (x s) := fun {g A s} h ↦ by
    obtain ⟨⟨a, ha, h1⟩, -⟩ := h
    rwa [← Option.some_injective _ ((hx s).symm.trans ha)] at h1
  let F (q : (𝔹 → Finset M) × (𝕊 → Option (SiteLabel X))) : ℂ :=
    (∏ s, if C q.2 q.1 s then rootWeight (fun l ↦ K l * bondSign Λ (T l)) (q.2 s) s *
      paritySign (Λ.meetParity (labelParity T (q.2 s)) s) else 0) *
        (pairSignValue Λ.interlacedPairs (fun b ↦ paritySign ((q.1 b).card : ZMod 2)) *
          ∏ s, paritySign (Λ.meetParity (fun b ↦ ((q.1 b).card : ZMod 2)) s))
  have hexp : ∀ A : 𝔹 → Finset M,
      (∏ s, clusterTensor Λ o 𝓛 T enc K st s (S s) (restrictEnds Λ (fun a ↦ A a.1) s)) *
        (pairSignValue Λ.interlacedPairs (fun b ↦ paritySign ((A b).card : ZMod 2)) *
          ∏ s, paritySign (Λ.meetParity (fun b ↦ ((A b).card : ZMod 2)) s)) =
        ∑ g ∈ Fintype.piFinset fun _ : 𝕊 ↦ 𝓛.insertNone, F (A, g) := fun A ↦ by
    simp only [clusterTensor]
    rw [Finset.prod_univ_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun A _ ↦ hexp A, ← Finset.sum_product']
  -- the end of a bond
  have hend : ∀ (A : 𝔹 → Finset M) e, restrictEnds Λ (fun a ↦ A a.1) (Λ.endVertex e) e = A e.1 :=
    fun A e ↦ ite_eq_left rfl
  -- the labels of a set of clusters
  let i (𝒥 : Finset (Finset 𝕊)) : (𝔹 → Finset M) × (𝕊 → Option (SiteLabel X)) :=
    (fun b ↦ enc b (shownLabel Λ (familyLabel o 𝒥 x (Λ.src b)) b), familyLabel o 𝒥 x)
  have hgood : ∀ 𝒥 ∈ 𝓙.powerset.filter
      (fun 𝒥 : Finset (Finset 𝕊) ↦ (𝒥 : Set (Finset 𝕊)).PairwiseDisjoint id),
      (if excited o x ⊆ 𝒥.biUnion id then
        CreationAlgebra.familyFactor (siteFactor p hp) id 𝒥 x else 0) *
          ∏ J ∈ 𝒥, K (J, keep o J x) ≠ 0 →
      (𝒥 : Set (Finset 𝕊)).PairwiseDisjoint id ∧ excited o x ⊆ 𝒥.biUnion id ∧
        ∀ J ∈ 𝒥, (J, keep o J x) ∈ 𝓛 := fun 𝒥 h1 h2 ↦ by
    obtain ⟨h3, h4⟩ := Finset.mem_filter.1 h1
    refine ⟨h4, (ite_ne_right_iff.1 (left_ne_zero_of_mul h2)).1, fun J hJ ↦ (h𝓛 _).2
      ⟨Finset.mem_powerset.1 h3 hJ, Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h2) J hJ, ?_⟩⟩
    exact CreationAlgebra.keep_keep_of_subset subset_rfl x
  symm
  refine Finset.sum_bij_ne_zero (fun 𝒥 _ _ ↦ i 𝒥) ?_ ?_ ?_ ?_
  · -- the labels are in the range of the sum
    intro 𝒥 h1 h2
    obtain ⟨-, -, hl⟩ := hgood 𝒥 h1 h2
    refine Finset.mem_product.2 ⟨Finset.mem_univ _, Fintype.mem_piFinset.2 fun s ↦ ?_⟩
    refine Finset.mem_insertNone.2 fun l h ↦ ?_
    obtain ⟨h3, -, h4⟩ := familyLabel_eq_some (Option.mem_def.1 h)
    have h5 := hl l.1 h3
    rwa [← h4] at h5
  · -- the labels determine the clusters
    intro 𝒥 h1 h2 𝒥' h1' h2' h
    have key : ∀ {𝒥 𝒥' : Finset (Finset 𝕊)}, (𝒥 : Set (Finset 𝕊)).PairwiseDisjoint id →
        (∀ J ∈ 𝒥, (J, keep o J x) ∈ 𝓛) → familyLabel o 𝒥 x = familyLabel o 𝒥' x → 𝒥 ⊆ 𝒥' := by
      intro 𝒥 𝒥' hd hl h J hJ
      obtain ⟨s, hs⟩ := (hc.connected _ (hl J hJ)).1
      have h3 := familyLabel_of_mem (o := o) (x := x) hd hJ hs
      rw [h] at h3
      exact (familyLabel_eq_some h3).1
    obtain ⟨hd, -, hl⟩ := hgood 𝒥 h1 h2
    obtain ⟨hd', -, hl'⟩ := hgood 𝒥' h1' h2'
    have h3 := congrArg Prod.snd h
    exact (key hd hl h3).antisymm (key hd' hl' h3.symm)
  · -- every term that does not vanish comes from a set of clusters
    rintro ⟨A, g⟩ - hF
    have hC : ∀ s, C g A s := fun s ↦ (ite_ne_right_iff.1
      (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul hF) s (Finset.mem_univ s))).1
    have hA : ∀ e, A e.1 = enc e.1 (shownLabel Λ (g (Λ.endVertex e)) e.1) := fun e ↦ by
      rw [← hend A e]
      exact (hC (Λ.endVertex e)).2 e rfl
    have hconst : ∀ s l, g s = some l → ∀ t ∈ l.1, g t = some l := fun s l h ↦
      hc.eq_some_of_mem (fun s l h ↦ ((hlab (hC s)).2 l h).1)
        (fun b ↦ (hA (b, false)).symm.trans (hA (b, true))) h ((hlab (hC s)).2 l h).2.1
    have hkeep : ∀ s l, g s = some l → l.2 = keep o l.1 x := fun s l h ↦ by
      rw [← ((h𝓛 l).1 ((hlab (hC s)).2 l h).1).2.2]
      funext t
      rw [keep, keep]
      split_ifs with ht
      · rw [((hlab (hC t)).2 l (hconst s l h t ht)).2.2]
      · rfl
    set 𝒥 := 𝓙.filter fun J ↦ ∃ s l, g s = some l ∧ l.1 = J with h𝒥def
    have hmem : ∀ s l, g s = some l → l.1 ∈ 𝒥 := fun s l h ↦ Finset.mem_filter.2
      ⟨((h𝓛 l).1 ((hlab (hC s)).2 l h).1).1, s, l, h, rfl⟩
    have hd : (𝒥 : Set (Finset 𝕊)).PairwiseDisjoint id := fun J hJ J' hJ' hne ↦ by
      obtain ⟨-, s, l, h, rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hJ)
      obtain ⟨-, s', l', h', rfl⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hJ')
      refine Finset.disjoint_left.2 fun t ht ht' ↦ hne ?_
      have h3 := (hconst s l h t ht).symm.trans (hconst s' l' h' t ht')
      rw [Option.some_injective _ h3]
    have hg : familyLabel o 𝒥 x = g := funext fun s ↦ by
      cases h : g s with
      | none =>
        cases h' : familyLabel o 𝒥 x s with
        | none => rfl
        | some l =>
          obtain ⟨h1, h2, -⟩ := familyLabel_eq_some h'
          obtain ⟨-, s', l', h3, h4⟩ := Finset.mem_filter.1 h1
          have h5 := hconst s' l' h3 s (h4 ▸ h2)
          exact (Option.some_ne_none _ (h5.symm.trans h)).elim
      | some l =>
        rw [familyLabel_of_mem hd (hmem s l h) ((hlab (hC s)).2 l h).2.1, ← hkeep s l h]
    have hl : ∀ J ∈ 𝒥, (J, keep o J x) ∈ 𝓛 := fun J hJ ↦ by
      obtain ⟨-, s, l, h, rfl⟩ := Finset.mem_filter.1 hJ
      have h1 := ((hlab (hC s)).2 l h).1
      have h2 : (l.1, keep o l.1 x) = l := Prod.ext rfl (hkeep s l h).symm
      rwa [h2]
    have hcov : excited o x ⊆ 𝒥.biUnion id := fun s hs ↦ by
      cases h : g s with
      | none => exact ((mem_excited o).1 hs ((hlab (hC s)).1 h)).elim
      | some l => exact Finset.mem_biUnion.2 ⟨l.1, hmem s l h, ((hlab (hC s)).2 l h).2.1⟩
    refine ⟨𝒥, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), hd⟩, ?_, ?_⟩
    · rw [ite_eq_left hcov]
      refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun J hJ ↦ ((h𝓛 _).1 (hl J hJ)).2.1)
      have h1 := pairSignValue_sum hp hd x (q := fun J ↦ T (J, keep o J x))
        (fun J hJ ↦ hc.bondIn _ (hl J hJ))
        (fun J hJ s hs ↦ by
          rw [hc.linkParity_eq _ (hl J hJ) s hs]
          exact congrArg _ (ite_eq_left hs))
        fun J hJ ↦ by
          rw [← hc.even _ (hl J hJ)]
          exact Finset.sum_congr rfl fun s hs ↦ congrArg _ (ite_eq_left hs).symm
      intro h0
      rw [h0, mul_zero] at h1
      have h2 := bondSign_mul_self (Λ := Λ) (∑ J ∈ 𝒥, T (J, keep o J x))
      rw [bondSign, h1, zero_mul] at h2
      exact zero_ne_one h2
    · refine Prod.ext (funext fun b ↦ ?_) hg
      change enc b (shownLabel Λ (familyLabel o 𝒥 x (Λ.src b)) b) = A b
      rw [hg]
      exact (hA (b, false)).symm
  · -- the values
    intro 𝒥 h1 h2
    obtain ⟨hd, hcov, hl⟩ := hgood 𝒥 h1 h2
    have hfam : ∀ s l, familyLabel o 𝒥 x s = some l → l ∈ 𝓛 := fun s l h ↦ by
      obtain ⟨h3, -, h4⟩ := familyLabel_eq_some h
      have h5 := hl l.1 h3
      rwa [← h4] at h5
    have hC : ∀ s, C (i 𝒥).2 (i 𝒥).1 s := fun s ↦ by
      refine ⟨⟨x s, hx s, fun h ↦ ?_, fun l h ↦ ?_⟩, ?_⟩
      · by_contra h3
        obtain ⟨J, hJ, h4⟩ := Finset.mem_biUnion.1 (hcov ((mem_excited o).2 h3))
        exact familyLabel_eq_none h J hJ h4
      · obtain ⟨-, h3, h4⟩ := familyLabel_eq_some h
        refine ⟨hfam s l h, h3, ?_⟩
        rw [h4]
        exact ite_eq_left h3
      · rintro ⟨b, c⟩ rfl
        rw [hend]
        cases c
        · rfl
        · exact congrArg (enc b) (shownLabel_familyLabel hd b)
    have hcard : (fun b ↦ (((i 𝒥).1 b).card : ZMod 2)) = ∑ J ∈ 𝒥, T (J, keep o J x) :=
      funext fun b ↦ by
        rw [← labelParity_familyLabel hc hd hl b (.inl rfl)]
        exact hc.card_shownLabel (hfam _) b
    change _ = (∏ s, if C (i 𝒥).2 (i 𝒥).1 s then _ else 0) * _
    have hsign : pairSignValue Λ.interlacedPairs
        (fun b ↦ paritySign (((i 𝒥).1 b).card : ZMod 2)) =
          bondSign Λ (∑ J ∈ 𝒥, T (J, keep o J x)) := by rw [bondSign, ← hcard]
    rw [Finset.prod_congr rfl fun s _ ↦ ite_eq_left (hC s), ite_eq_left hcov, hsign, hcard]
    exact (prod_weight_familyLabel hc hp hd hl K).symm

variable [∀ s, Fintype (n s)] [∀ s, LinearOrder (n s)] [LinearOrder M]

open Classical in
/-- **A sum over disjoint clusters with fermions is a fermionic projected entangled pair state.**
The sum runs over the occupied modes `S` for which all sites have a state. -/
theorem projectedState_clusterTensor (hc : IsClusterCode Λ p 𝓛 T enc) (hp : ∀ s, p s (o s) = 0)
    {𝓙 : Finset (Finset 𝕊)} {K : SiteLabel X → ℂ}
    (h𝓛 : ∀ l : SiteLabel X, l ∈ 𝓛 ↔ l.1 ∈ 𝓙 ∧ K l ≠ 0 ∧ keep o l.1 l.2 = l.2)
    {st : ∀ s, Finset (n s) → Option (X s)}
    (hst : ∀ s S a, st s S = some a → p s a = (S.card : ZMod 2)) {ψ : Config X → ℂ}
    (hψ : ∀ x, ψ x = ∑ 𝒥 ∈ 𝓙.powerset.filter
      fun 𝒥 : Finset (Finset 𝕊) ↦ (𝒥 : Set (Finset 𝕊)).PairwiseDisjoint id,
        (if excited o x ⊆ 𝒥.biUnion id then
          CreationAlgebra.familyFactor (siteFactor p hp) id 𝒥 x else 0) *
            ∏ J ∈ 𝒥, K (J, keep o J x)) {a : (∀ s, Finset (n s)) → ℂ}
    (ha : ∀ S x, (∀ s, st s (S s) = some (x s)) → a S = ψ x)
    (ha0 : ∀ S s, st s (S s) = none → a S = 0) :
    (ofTensors (clusterTensor Λ o 𝓛 T enc K st) (hc.isEvenTensor hp K hst)).projectedState 1 =
      ∑ S : ∀ s, Finset (n s), a S • occupiedState 𝔹 M S := by
  rw [projectedState_ofTensors]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  by_cases h : ∀ s, ∃ y, st s (S s) = some y
  · choose x hx using h
    rw [ha S x hx, hψ, ← sum_clusterTensor hc hp h𝓛 st S hx]
  · push Not at h
    obtain ⟨s, hs⟩ := h
    have h1 : st s (S s) = none := Option.eq_none_iff_forall_ne_some.2 hs
    rw [ha0 S s h1]
    refine Finset.sum_eq_zero fun A _ ↦ ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ s), zero_mul]
    refine Finset.sum_eq_zero fun g _ ↦ ite_eq_right ?_
    rintro ⟨⟨y, hy, -⟩, -⟩
    exact hs y hy

end Contraction

/-! ### Existence of the parities and of the encoding -/

section Existence

open Classical in
variable (Λ) in
/-- The labels that a bond can have, the empty one not counted. -/
def bondLabels (𝓛 : Finset (SiteLabel X)) (b : 𝔹) : Finset (SiteLabel X) :=
  𝓛.filter fun l ↦ BondIn Λ l.1 b

/-- **Parities and virtual modes exist** for every finite set of labels of connected clusters with
an even number of fermions, with `m + 1` virtual modes if every bond has less than `2^m` labels. -/
theorem exists_isClusterCode {𝓛 : Finset (SiteLabel X)}
    (hconn : ∀ l ∈ 𝓛, IsSiteConnected Λ l.1) (heven : ∀ l ∈ 𝓛, ∑ s ∈ l.1, p s (l.2 s) = 0) {m : ℕ}
    (hm : ∀ b, (bondLabels Λ 𝓛 b).card + 1 ≤ 2 ^ m) :
    ∃ (T : SiteLabel X → 𝔹 → ZMod 2) (enc : 𝔹 → Option (SiteLabel X) → Finset (Fin (m + 1))),
      IsClusterCode Λ p 𝓛 T enc := by
  classical
  choose! T hT1 hT2 using fun l hl ↦ exists_chain (hconn l hl) (fun s ↦ p s (l.2 s)) (heven l hl)
  have hcard : ∀ b, (bondLabels Λ 𝓛 b).insertNone.card ≤ 2 ^ m := fun b ↦ by
    rw [Finset.card_insertNone]
    exact hm b
  -- a number for every label of a bond
  let num (b : 𝔹) (g : Option (SiteLabel X)) : Fin (2 ^ m) :=
    if h : g ∈ (bondLabels Λ 𝓛 b).insertNone then
      Fin.castLE (hcard b) ((bondLabels Λ 𝓛 b).insertNone.equivFin ⟨g, h⟩) else ⟨0, by positivity⟩
  have hnum : ∀ b g g', g ∈ (bondLabels Λ 𝓛 b).insertNone → g' ∈ (bondLabels Λ 𝓛 b).insertNone →
      num b g = num b g' → g = g' := fun b g g' h h' he ↦ by
    simp only [num, dite_eq_left h, dite_eq_left h'] at he
    exact congrArg Subtype.val ((Finset.equivFin _).injective (Fin.castLE_injective _ he))
  refine ⟨T, fun b g ↦ withParity (labelParity T g b) ((Fintype.equivFinOfCardEq
    (by rw [Fintype.card_finset, Fintype.card_fin] : Fintype.card (Finset (Fin m)) = 2 ^ m)).symm
      (num b g)), hconn, heven, hT1, hT2, fun b ↦ card_withParity _ _,
      fun l _ b _ ↦ card_withParity _ _, fun b g g' hg hg' h ↦ ?_⟩
  have hmem : ∀ g : Option (SiteLabel X), (∀ l, g = some l → l ∈ 𝓛 ∧ BondIn Λ l.1 b) →
      g ∈ (bondLabels Λ 𝓛 b).insertNone := fun g hg ↦
    Finset.mem_insertNone.2 fun l hl ↦ Finset.mem_filter.2 (hg l (Option.mem_def.1 hl))
  have hpar := congrArg (fun A : Finset (Fin (m + 1)) ↦ (A.card : ZMod 2)) h
  simp only [card_withParity] at hpar
  rw [hpar] at h
  exact hnum b g g' (hmem g hg) (hmem g' hg') (Equiv.injective _ (withParity_injective _ h))

end Existence

end FermionicPEPS

end LGT

end
