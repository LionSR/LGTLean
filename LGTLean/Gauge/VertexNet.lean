/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Gauge.PathVertices
import LGTLean.Net.GeneratedNet

/-!
# The net of a gauge system over its vertices

The Gauss law at a vertex acts on the links that end there, so the Gauss laws of neighbouring
vertices act on a common link, although they commute. There is a net of local algebras in which
the Gauss law at `v` is localized in the single site `v`: its sites are the vertices, and

* a Gauss law `G_v` has the support `{v}`;
* an operator of the link `e` has the two ends of `e` as its support;
* an even matter operator at `v`, one that commutes with the string element `τ_v`, has the
  support `{v}`;
* a product of two odd operators at `x` and `y`, with their Jordan–Wigner strings, has the support
  `{x, y}`.

Operators with disjoint supports commute: the strings of two odd operators cancel. For `τ = 1`
all matter operators are even and this is the net of a system with bosonic matter; for the
parities `τ_v` it is the net of the even operators of a system with fermionic matter. All terms of
the Kogut–Susskind Hamiltonian are localized: a Wilson loop, or a hopping term, on the vertices
that its path visits.

A Gauss law is any family `G_v` with the locality of a generator of the gauge transformations at
`v` (`LGT.GaugeSystem.IsGaussLaw`): the electric charge `Σ_{e out} E_e - Σ_{e in} E_e + Q_v` of an
abelian theory, or `1 - P_v` with the projection `P_v` onto the states that are invariant at `v`
for a finite group.

Kogut–Susskind Hamiltonian: Zohar and Burrello, arXiv:1409.3085v2, `Hint` (lines 343–351), `mag`
(lines 387–390), `electricp` (lines 403–406).

## Main definitions

* `LGT.GaugeSystem.IsGaussLaw` — commuting operators `G_v` localized at the vertices.
* `LGT.GaugeSystem.vertexCharge` — the charge `q_v + Σ_{e out} l_e + Σ_{e in} r_e`.
* `LGT.GaugeSystem.vertexNet` — the net.
* `LGT.GaugeSystem.KogutSusskind.vertexSupport` — the supports of the terms of the Hamiltonian.

## Main results

* `LGT.GaugeSystem.isGaussLaw_vertexCharge`.
* `LGT.GaugeSystem.wilsonLoop_mem_vertexNet`, `LGT.GaugeSystem.fermionHopping_mem_vertexNet`,
  `LGT.GaugeSystem.hopping_mem_vertexNet`.
* `LGT.GaugeSystem.commute_linkEmb_of_mem_vertexNet`.
* `LGT.GaugeSystem.KogutSusskind.fermionicTerm_mem_vertexNet` — every term of the Hamiltonian is
  localized in its support.
-/

open Matrix ManyBody Finset

namespace LGT

section InnerSites

variable {V E : Type*} [Fintype E] [DecidableEq V]

/-- The links with both ends in a set of vertices, together with these vertices. -/
def Lattice.innerSites (Λ : Lattice V E) (Z : Finset V) : Finset (E ⊕ V) :=
  ({e | Λ.linkEnds e ⊆ Z} : Finset E).disjSum Z

theorem Lattice.disjoint_innerSites (Λ : Lattice V E) {Z Z' : Finset V} (h : Disjoint Z Z') :
    Disjoint (Λ.innerSites Z) (Λ.innerSites Z') := by
  rw [disjoint_left]
  rintro (e | v) h1 h2
  · simp only [innerSites, inl_mem_disjSum, mem_filter, mem_univ, true_and] at h1 h2
    exact disjoint_left.1 h (h1 (Λ.mem_linkEnds.2 (.inl rfl))) (h2 (Λ.mem_linkEnds.2 (.inl rfl)))
  · simp only [innerSites, inr_mem_disjSum] at h1 h2
    exact disjoint_left.1 h h1 h2

end InnerSites

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v)

/-- **Gauss laws localized at the vertices**: commuting operators `Q_v` such that `Q_v` commutes
with the operators of the links that do not end at `v`, with the matter operators of the other
vertices, and with the string element at `v`. -/
structure IsGaussLaw (Q : V → 𝒜) : Prop where
  /-- The Gauss laws commute. -/
  commute : ∀ u v, Commute (Q u) (Q v)
  /-- `Q_v` commutes with the links that do not end at `v`. -/
  commute_link : ∀ v e, Λ.src e ≠ v → Λ.dst e ≠ v → ∀ a, Commute (S.linkEmb e a) (Q v)
  /-- `Q_v` commutes with the matter at the other vertices. -/
  commute_matter : ∀ v w, w ≠ v → ∀ a, Commute (S.matterEmb w a) (Q v)
  /-- `Q_v` commutes with the string element at `v`. -/
  commute_string : ∀ v, Commute (S.matterEmb v (τ v)) (Q v)

variable {S τ}

theorem IsGaussLaw.commute_jwStringOn {Q : V → 𝒜} (hQ : S.IsGaussLaw τ Q) (s : Finset V) (v : V) :
    Commute (S.jwStringOn τ s) (Q v) :=
  (noncommProd_commute _ _ _ _ fun l _ ↦ by
    by_cases h : l = v
    · subst h
      exact (hQ.commute_string l).symm
    · exact (hQ.commute_matter v l h _).symm).symm

section Charge

variable [Fintype E] [DecidableEq V]

variable (S) in
/-- **The charge at a vertex**, `Q_v = q_v + Σ_{e out} l_e + Σ_{e in} r_e`, for a matter operator
`q_v` and operators `l_e`, `r_e` of the links. With `l_e = E_e` and `r_e = -E_e` it is the lattice
divergence of the electric field plus the charge of the matter, the Gauss law of an abelian
theory. -/
def vertexCharge (q : ∀ v, AM v) (l r : ∀ e, AL e) (v : V) : 𝒜 :=
  S.matterEmb v (q v) + (∑ e with Λ.src e = v, S.linkEmb e (l e) +
    ∑ e with Λ.dst e = v, S.linkEmb e (r e))

/-- **The charges are Gauss laws localized at the vertices** if `l_e` and `r_e` commute and `q_v`
is even. -/
theorem isGaussLaw_vertexCharge {q : ∀ v, AM v} {l r : ∀ e, AL e}
    (hlr : ∀ e, Commute (l e) (r e)) (hq : ∀ v, Commute (τ v) (q v)) :
    S.IsGaussLaw τ (S.vertexCharge q l r) := by
  have hm : ∀ v w, w ≠ v → ∀ a, Commute (S.matterEmb w a) (S.vertexCharge q l r v) :=
    fun v w h a ↦ (S.matter_commute h _ _).add_right <| Commute.add_right
      (Commute.sum_right _ _ _ fun e _ ↦ (S.link_matter_commute e w _ a).symm)
      (Commute.sum_right _ _ _ fun e _ ↦ (S.link_matter_commute e w _ a).symm)
  have hl : ∀ v e, Λ.src e ≠ v → Λ.dst e ≠ v → ∀ a,
      Commute (S.linkEmb e a) (S.vertexCharge q l r v) := fun v e hs hd a ↦
    (S.link_matter_commute e v a _).add_right <| Commute.add_right
      (Commute.sum_right _ _ _ fun e' he ↦ S.link_commute
        (by rintro rfl; exact hs (mem_filter.mp he).2) _ _)
      (Commute.sum_right _ _ _ fun e' he ↦ S.link_commute
        (by rintro rfl; exact hd (mem_filter.mp he).2) _ _)
  refine ⟨fun u v ↦ ?_, hl, hm, fun v ↦ ((hq v).map _).add_right <| Commute.add_right
    (Commute.sum_right _ _ _ fun e _ ↦ (S.link_matter_commute e v _ _).symm)
    (Commute.sum_right _ _ _ fun e _ ↦ (S.link_matter_commute e v _ _).symm)⟩
  rcases eq_or_ne u v with rfl | huv
  · exact Commute.refl _
  have hll : ∀ (a b : ∀ e, AL e) (e e' : E), (e = e' → Commute (a e) (b e)) →
      Commute (S.linkEmb e (a e)) (S.linkEmb e' (b e')) := fun a b e e' h ↦ by
    by_cases he : e = e'
    · subst he
      exact (h rfl).map _
    · exact S.link_commute he _ _
  refine (hm v u huv _).add_left (Commute.add_left ?_ ?_)
  · refine Commute.sum_left _ _ _ fun e he ↦ (S.link_matter_commute e v _ _).add_right
      (Commute.add_right ?_ ?_)
    · exact Commute.sum_right _ _ _ fun e' _ ↦ hll l l e e' fun _ ↦ Commute.refl _
    · exact Commute.sum_right _ _ _ fun e' _ ↦ hll l r e e' fun _ ↦ hlr e
  · refine Commute.sum_left _ _ _ fun e he ↦ (S.link_matter_commute e v _ _).add_right
      (Commute.add_right ?_ ?_)
    · exact Commute.sum_right _ _ _ fun e' _ ↦ hll r l e e' fun _ ↦ (hlr e).symm
    · exact Commute.sum_right _ _ _ fun e' _ ↦ hll r r e e' fun _ ↦ Commute.refl _

end Charge

variable [LinearOrder V] [Fintype V]

variable (S τ) in
/-- The odd operator `(Π_{l < x} τ_l) a` for a matter operator `a` at `x`. -/
def dressed (x : V) (a : AM x) : 𝒜 := S.jwString τ x * S.matterEmb x a

variable (AL) in
/-- The local operators of a gauge system over the vertices: link operators, even matter operators
and pairs of odd matter operators. -/
abbrev LocalOp (τ : ∀ v, AM v) : Type _ :=
  (Σ e, AL e) ⊕ (Σ v, {a : AM v // Commute (τ v) a}) ⊕
    ((Σ v, {a : AM v // τ v * a = -(a * τ v)}) × (Σ v, {a : AM v // τ v * a = -(a * τ v)}))

variable (S τ) in
/-- The observable of a local operator: the pair of odd operators at `x` and `y` is the product of
the operators with their strings. -/
def localOp : LocalOp AL τ → 𝒜
  | .inl e => S.linkEmb e.1 e.2
  | .inr (.inl v) => S.matterEmb v.1 v.2.val
  | .inr (.inr p) => S.dressed τ p.1.1 p.1.2.val * S.dressed τ p.2.1 p.2.2.val

variable (Λ τ) in
/-- The vertices of a local operator: the ends of the link, the vertex of the matter operator, or
the two vertices of the pair. -/
def localSupport : LocalOp AL τ → Finset V
  | .inl e => Λ.linkEnds e.1
  | .inr (.inl v) => {v.1}
  | .inr (.inr p) => {p.1.1, p.2.1}

/-- An odd operator with its string commutes with an even operator at another vertex. -/
theorem commute_matterEmb_dressed {v x : V} (hvx : v ≠ x) {a : AM v} (ha : Commute (τ v) a)
    (b : AM x) : Commute (S.matterEmb v a) (S.dressed τ x b) :=
  (S.commute_jwStringOn_matterEmb_of_commute τ ha).symm.mul_right (S.matter_commute hvx _ _)

theorem commute_linkEmb_dressed (e : E) (a : AL e) (x : V) (b : AM x) :
    Commute (S.linkEmb e a) (S.dressed τ x b) :=
  (S.commute_linkEmb_jwStringOn (τ := τ) e a _).mul_right (S.link_matter_commute e x a b)

/-- **Two pairs of odd operators at different vertices commute.** -/
theorem commute_dressed_mul_dressed (hτ : ∀ v, τ v * τ v = 1) {x y z w : V} (hxz : x ≠ z)
    (hxw : x ≠ w) (hyz : y ≠ z) (hyw : y ≠ w) {a : AM x} {b : AM y} {c : AM z} {d : AM w}
    (ha : τ x * a = -(a * τ x)) (hb : τ y * b = -(b * τ y)) (hc : τ z * c = -(c * τ z))
    (hd : τ w * d = -(d * τ w)) :
    Commute (S.dressed τ x a * S.dressed τ y b) (S.dressed τ z c * S.dressed τ w d) := by
  have h1 := eq_neg_of_add_eq_zero_left (S.jw_anticomm τ hτ hxz a c ha hc)
  have h2 := eq_neg_of_add_eq_zero_left (S.jw_anticomm τ hτ hxw a d ha hd)
  have h3 := eq_neg_of_add_eq_zero_left (S.jw_anticomm τ hτ hyz b c hb hc)
  have h4 := eq_neg_of_add_eq_zero_left (S.jw_anticomm τ hτ hyw b d hb hd)
  simp only [Commute, SemiconjBy, dressed]
  set a' := S.jwString τ x * S.matterEmb x a
  set b' := S.jwString τ y * S.matterEmb y b
  set c' := S.jwString τ z * S.matterEmb z c
  set d' := S.jwString τ w * S.matterEmb w d
  calc a' * b' * (c' * d') = a' * (b' * c') * d' := by noncomm_ring
    _ = -((a' * c') * (b' * d')) := by rw [h3]; noncomm_ring
    _ = -(c' * (a' * d') * b') := by rw [h1, h4]; noncomm_ring
    _ = c' * d' * (a' * b') := by rw [h2]; noncomm_ring

/-- Local operators with disjoint supports commute. -/
theorem commute_localOp (hτ : ∀ v, τ v * τ v = 1) (i j : LocalOp AL τ)
    (h : Disjoint (localSupport Λ τ i) (localSupport Λ τ j)) :
    Commute (S.localOp τ i) (S.localOp τ j) := by
  have key : ∀ (e : Σ e, AL e) (j : LocalOp AL τ),
      Disjoint (localSupport Λ τ (.inl e)) (localSupport Λ τ j) →
      Commute (S.localOp τ (.inl e)) (S.localOp τ j) := by
    rintro ⟨e, a⟩ (⟨e', b⟩ | ⟨v, b⟩ | ⟨p, q⟩) h
    · refine S.link_commute ?_ a b
      rintro rfl
      exact disjoint_left.mp h (mem_insert_self _ _) (mem_insert_self _ _)
    · exact S.link_matter_commute e v a b.val
    · exact (commute_linkEmb_dressed e a _ _).mul_right (commute_linkEmb_dressed e a _ _)
  have key' : ∀ (v : V) (a : {a : AM v // Commute (τ v) a})
      (p : (Σ v, {a : AM v // τ v * a = -(a * τ v)}) × (Σ v, {a : AM v // τ v * a = -(a * τ v)})),
      Disjoint ({v} : Finset V) {p.1.1, p.2.1} →
      Commute (S.localOp τ (.inr (.inl ⟨v, a⟩))) (S.localOp τ (.inr (.inr p))) := by
    intro v a p h
    simp only [disjoint_singleton_left, mem_insert, mem_singleton, not_or] at h
    exact (commute_matterEmb_dressed h.1 a.property _).mul_right
      (commute_matterEmb_dressed h.2 a.property _)
  rcases i with e | ⟨v, a⟩ | p
  · exact key e j h
  · rcases j with e | ⟨w, b⟩ | q
    · exact (key e _ h.symm).symm
    · exact S.matter_commute (by simpa [localSupport] using h) _ _
    · exact key' v a q h
  · rcases j with e | ⟨w, b⟩ | q
    · exact (key e _ h.symm).symm
    · exact (key' w b p h.symm).symm
    · simp only [localSupport, disjoint_insert_left, disjoint_singleton_left, mem_insert,
        mem_singleton, not_or] at h
      exact commute_dressed_mul_dressed hτ h.1.1 h.1.2 h.2.1 h.2.2 p.1.2.property p.2.2.property
        q.1.2.property q.2.2.property

/-- A local operator commutes with the Gauss laws of the vertices outside its support. -/
theorem IsGaussLaw.commute_localOp {Q : V → 𝒜} (hQ : S.IsGaussLaw τ Q) (i : LocalOp AL τ) {v : V}
    (hv : v ∉ localSupport Λ τ i) : Commute (S.localOp τ i) (Q v) := by
  have h1 : ∀ x (a : AM x), v ≠ x → Commute (S.dressed τ x a) (Q v) := fun x a h ↦
    (hQ.commute_jwStringOn _ v).mul_left (hQ.commute_matter v x h.symm a)
  rcases i with ⟨e, a⟩ | ⟨w, a⟩ | ⟨p, q⟩
  · simp only [localSupport, Lattice.linkEnds, mem_insert, mem_singleton, not_or] at hv
    exact hQ.commute_link v e (Ne.symm hv.1) (Ne.symm hv.2) a
  · exact hQ.commute_matter v w (Ne.symm (by simpa [localSupport] using hv)) _
  · simp only [localSupport, mem_insert, mem_singleton, not_or] at hv
    exact (h1 _ _ hv.1).mul_left (h1 _ _ hv.2)

/-- **The net of a gauge system over its vertices**, with the Gauss law `Q_v` localized in
`{v}`. -/
def vertexNet (hτ : ∀ v, τ v * τ v = 1) {Q : V → 𝒜} (hQ : S.IsGaussLaw τ Q) : LocalNet 𝕜 V 𝒜 :=
  LocalNet.generate 𝕜 (Sum.elim Q (S.localOp τ)) (Sum.elim (fun v ↦ {v}) (localSupport Λ τ)) (by
    rintro (u | i) (v | j) h
    · exact hQ.commute u v
    · exact (hQ.commute_localOp j (disjoint_singleton_left.mp h)).symm
    · exact hQ.commute_localOp i (disjoint_singleton_right.mp h)
    · exact GaugeSystem.commute_localOp hτ i j h)

section Mem

variable (hτ : ∀ v, τ v * τ v = 1) {Q : V → 𝒜} (hQ : S.IsGaussLaw τ Q) {Z : Finset V}

/-- The Gauss law at `v` is localized in `{v}`. -/
theorem gaussLaw_mem_vertexNet (v : V) : Q v ∈ (S.vertexNet hτ hQ).region {v} :=
  LocalNet.mem_generate (a := Sum.elim Q (S.localOp τ)) (Sum.inl v)

theorem localOp_mem_vertexNet (i : LocalOp AL τ) (h : localSupport Λ τ i ⊆ Z) :
    S.localOp τ i ∈ (S.vertexNet hτ hQ).region Z :=
  LocalNet.mem_region_of_subset _ h
    (LocalNet.mem_generate (a := Sum.elim Q (S.localOp τ)) (Sum.inr i))

/-- **An operator of a region commutes with the operators of the links that are not contained in the
region**, if these commute with the Gauss laws. -/
theorem commute_linkEmb_of_mem_vertexNet {X : 𝒜} (hX : X ∈ (S.vertexNet hτ hQ).region Z) {e : E}
    (he : ¬Λ.linkEnds e ⊆ Z) {a : AL e} (ha : ∀ v, Commute (S.linkEmb e a) (Q v)) :
    Commute X (S.linkEmb e a) := by
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hX ?_).symm
  rintro _ ⟨v | ⟨e', b⟩ | ⟨v, b⟩ | ⟨p, q⟩, hi, rfl⟩
  · exact ha v
  · refine S.link_commute ?_ a b
    rintro rfl
    exact he hi
  · exact S.link_matter_commute e v a b.val
  · exact (commute_linkEmb_dressed e a _ _).mul_right (commute_linkEmb_dressed e a _ _)

/-- **An operator of a region commutes with the even matter operators of the vertices outside the
region**, if these commute with the Gauss laws. -/
theorem commute_matterEmb_of_mem_vertexNet {X : 𝒜} (hX : X ∈ (S.vertexNet hτ hQ).region Z) {v : V}
    (hv : v ∉ Z) {a : AM v} (ha : Commute (τ v) a)
    (haQ : ∀ w, Commute (S.matterEmb v a) (Q w)) : Commute X (S.matterEmb v a) := by
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hX ?_).symm
  rintro _ ⟨w | ⟨e, b⟩ | ⟨w, b⟩ | ⟨p, q⟩, hi, rfl⟩
  · exact haQ w
  · exact (S.link_matter_commute e v b a).symm
  · refine S.matter_commute ?_ a b.val
    rintro rfl
    exact hv (hi (mem_singleton_self _))
  · obtain ⟨h1, h2⟩ := insert_subset_iff.1 (show ({p.1, q.1} : Finset V) ⊆ Z from hi)
    exact (commute_matterEmb_dressed (fun h ↦ hv (by rw [h]; exact h1)) ha _).mul_right
      (commute_matterEmb_dressed (fun h ↦ hv (by rw [h]; exact singleton_subset_iff.1 h2)) ha _)

/-- An operator of a link is localized in the two ends of the link. -/
theorem linkEmb_mem_vertexNet {e : E} (h : Λ.linkEnds e ⊆ Z) (a : AL e) :
    S.linkEmb e a ∈ (S.vertexNet hτ hQ).region Z :=
  localOp_mem_vertexNet hτ hQ (.inl ⟨e, a⟩) h

/-- An even matter operator is localized in its vertex. -/
theorem matterEmb_mem_vertexNet {v : V} (h : v ∈ Z) {a : AM v} (ha : Commute (τ v) a) :
    S.matterEmb v a ∈ (S.vertexNet hτ hQ).region Z :=
  localOp_mem_vertexNet hτ hQ (.inr (.inl ⟨v, a, ha⟩)) (singleton_subset_iff.mpr h)

/-- A product of two odd operators with their strings is localized in their vertices. -/
theorem dressed_mul_dressed_mem_vertexNet {x y : V} (hx : x ∈ Z) (hy : y ∈ Z) {a : AM x} {b : AM y}
    (ha : τ x * a = -(a * τ x)) (hb : τ y * b = -(b * τ y)) :
    S.dressed τ x a * S.dressed τ y b ∈ (S.vertexNet hτ hQ).region Z :=
  localOp_mem_vertexNet hτ hQ (.inr (.inr (⟨x, a, ha⟩, ⟨y, b, hb⟩)))
    (insert_subset hx (singleton_subset_iff.mpr hy))

/-- The entries of the Wilson line of a path are localized in the vertices of the path. -/
theorem wilsonLine_apply_mem_vertexNet : ∀ {x y : V} (p : Λ.Path x y), p.vertices ⊆ Z →
    ∀ i j, S.wilsonLine p i j ∈ (S.vertexNet hτ hQ).region Z
  | _, _, .nil _, _, i, j => by
    rw [wilsonLine_nil, Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  | _, _, .forward e p, h, i, j => by
    rw [wilsonLine_forward]
    obtain ⟨h1, h2⟩ := insert_subset_iff.mp h
    exact Subalgebra.matrix_mul_apply_mem (fun i j ↦ linkEmb_mem_vertexNet hτ hQ
      (insert_subset h1 (singleton_subset_iff.mpr (h2 p.fst_mem_vertices))) _)
      (wilsonLine_apply_mem_vertexNet p h2) i j
  | _, _, .backward e p, h, i, j => by
    rw [wilsonLine_backward]
    obtain ⟨h1, h2⟩ := insert_subset_iff.mp h
    exact Subalgebra.matrix_mul_apply_mem (fun i j ↦ linkEmb_mem_vertexNet hτ hQ
      (insert_subset (h2 p.fst_mem_vertices) (singleton_subset_iff.mpr h1)) _)
      (wilsonLine_apply_mem_vertexNet p h2) i j

/-- A Wilson loop is localized in the vertices of its path. -/
theorem wilsonLoop_mem_vertexNet {x : V} (p : Λ.Path x x) (h : p.vertices ⊆ Z) :
    S.wilsonLoop p ∈ (S.vertexNet hτ hQ).region Z :=
  sum_mem fun i _ ↦ wilsonLine_apply_mem_vertexNet hτ hQ p h i i

/-- **A fermionic hopping term is localized in the vertices of its path**: the strings of
`ψ†_x W ψ_y` cancel outside. -/
theorem fermionHopping_mem_vertexNet (hJ : ∀ v, (S.matter v).IsJWString (τ v)) {x y : V}
    (p : Λ.Path x y) (h : p.vertices ⊆ Z) :
    S.fermionHopping τ p ∈ (S.vertexNet hτ hQ).region Z := by
  have h1 : S.fermionHopping τ p = ∑ a, ∑ b, S.wilsonLine p a b *
      (S.dressed τ x ((S.matter x).ψdag a) * S.dressed τ y ((S.matter y).ψ b)) := by
    simp only [fermionHopping, dotProduct, mulVec, mul_sum]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
    have h3 : Commute (S.wilsonLine p a b) (S.jwString τ x) := by
      unfold jwString jwStringOn
      exact noncommProd_commute _ _ _ _ fun l _ ↦
        (S.commute_matterEmb_wilsonLine l (τ l) p a b).symm
    have h2 : Commute (S.wilsonLine p a b) (S.jwCreation τ x a) :=
      h3.mul_right (S.commute_matterEmb_wilsonLine x _ p a b).symm
    rw [← mul_assoc, ← h2.eq, mul_assoc]
    rfl
  rw [h1]
  exact sum_mem fun a _ ↦ sum_mem fun b _ ↦ mul_mem
    (wilsonLine_apply_mem_vertexNet hτ hQ p h a b)
    (dressed_mul_dressed_mem_vertexNet hτ hQ (h p.fst_mem_vertices) (h p.snd_mem_vertices)
      ((hJ x).anticomm_ψdag a) ((hJ y).anticomm_ψ b))

/-- **A hopping term of even matter is localized in the vertices of its path.** For `τ = 1` this is
the hopping term of bosonic matter. -/
theorem hopping_mem_vertexNet (hψ : ∀ v a, Commute (τ v) ((S.matter v).ψ a))
    (hψ' : ∀ v a, Commute (τ v) ((S.matter v).ψdag a)) {x y : V} (p : Λ.Path x y)
    (h : p.vertices ⊆ Z) : S.hopping p ∈ (S.vertexNet hτ hQ).region Z :=
  sum_mem fun a _ ↦ mul_mem (matterEmb_mem_vertexNet hτ hQ (h p.fst_mem_vertices) (hψ' x a))
    (sum_mem fun b _ ↦ mul_mem (wilsonLine_apply_mem_vertexNet hτ hQ p h a b)
      (matterEmb_mem_vertexNet hτ hQ (h p.snd_mem_vertices) (hψ y b)))

end Mem

namespace KogutSusskind

variable {P H : Type*} (K : S.KogutSusskind P H)

omit [Fintype V] in
/-- **The vertices of the terms of a Kogut–Susskind Hamiltonian**: the ends of the link of an
electric term, the vertex of a mass term, and the vertices of the path of a magnetic or of a
hopping term. -/
def vertexSupport : E ⊕ V ⊕ P ⊕ H → Finset V
  | .inl e => Λ.linkEnds e
  | .inr (.inl v) => {v}
  | .inr (.inr (.inl p)) => (K.plaquette p).2.vertices
  | .inr (.inr (.inr h)) => (K.hop h).2.2.vertices

omit [Fintype V] in
theorem vertexSupport_nonempty (i : E ⊕ V ⊕ P ⊕ H) : (K.vertexSupport i).Nonempty := by
  rcases i with e | v | p | h
  · exact insert_nonempty _ _
  · exact singleton_nonempty _
  · exact ⟨_, Lattice.Path.fst_mem_vertices _⟩
  · exact ⟨_, Lattice.Path.fst_mem_vertices _⟩

/-- **Every term of the Kogut–Susskind Hamiltonian with fermionic matter is localized in its
vertices**, if the string elements are parities and commute with the mass terms. -/
theorem fermionicTerm_mem_vertexNet (hJ : ∀ v, (S.matter v).IsJWString (τ v))
    (hM : ∀ v, Commute (τ v) (K.mass v)) {Q : V → 𝒜} (hQ : S.IsGaussLaw τ Q)
    (i : E ⊕ V ⊕ P ⊕ H) : K.fermionicTerm τ i ∈
      (S.vertexNet (fun v ↦ (hJ v).mul_self) hQ).region (K.vertexSupport i) := by
  rcases i with e | v | p | h
  · exact linkEmb_mem_vertexNet _ hQ subset_rfl _
  · exact matterEmb_mem_vertexNet _ hQ (mem_singleton_self v) (hM v)
  · exact Subalgebra.smul_mem _ (wilsonLoop_mem_vertexNet _ hQ _ subset_rfl) _
  · exact Subalgebra.smul_mem _ (fermionHopping_mem_vertexNet _ hQ hJ _ subset_rfl) _

/-- **Every term of the Kogut–Susskind Hamiltonian with bosonic matter is localized in its
vertices.** -/
theorem term_mem_vertexNet {Q : V → 𝒜} (hQ : S.IsGaussLaw (fun _ ↦ 1) Q) (i : E ⊕ V ⊕ P ⊕ H) :
    K.term i ∈ (S.vertexNet (fun _ ↦ one_mul 1) hQ).region (K.vertexSupport i) := by
  rcases i with e | v | p | h
  · exact linkEmb_mem_vertexNet _ hQ subset_rfl _
  · exact matterEmb_mem_vertexNet _ hQ (mem_singleton_self v) (Commute.one_left _)
  · exact Subalgebra.smul_mem _ (wilsonLoop_mem_vertexNet _ hQ _ subset_rfl) _
  · exact Subalgebra.smul_mem _ (hopping_mem_vertexNet _ hQ (fun _ _ ↦ Commute.one_left _)
      (fun _ _ ↦ Commute.one_left _) _ subset_rfl) _

end KogutSusskind

end GaugeSystem

end LGT
