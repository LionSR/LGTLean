/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FermionicKogutSusskind
import LGTLean.Reduction.Digital.TrotterGauge
import LGTLean.Reduction.Digital.TrotterSplitting

/-!
# Trotter errors with fermionic matter

The digital simulation of a lattice gauge theory with fermionic matter splits the Hamiltonian as
`H_LGT = H_B + H_E + H_M + Σ_i H_{GM,i}`, the gauge–matter part divided into classes of hops that
are applied together. This file bounds the first- and second-order Trotter errors of this
splitting for the fermionic Kogut–Susskind Hamiltonian of this library, on any lattice and for
any gauge group, by local commutators.

A *bond* collects hopping terms, typically a hop `ψ†_x U ψ_y` and its reverse, so that its term
is the Hermitian `ψ†_x U ψ_y + H.c.`; a class of bonds gives `H_{GM,i}`. Two bond terms commute
when they share no end point and no link, since the Jordan–Wigner strings of a fermion pair
cancel; a bond term commutes with the electric term of a link outside it, with the mass term of a
vertex outside it and with the Wilson loop of a plaquette that shares no link with it. So local
terms that share no vertex and no link commute (`KogutSusskind.commute_splitTerm`).

The two main theorems hold for every relation `r` such that local terms which are not related
commute, and for all bounds `ν` on the commutators, or nested commutators, of related terms. For
`r = KogutSusskind.TermsMeet` and `ν = 2 w w'`, respectively `ν = 4 w w' w''`, with bounds `w` on
the norms of the local terms, they need no property of the matter or link algebras beyond the
strings (`ProductFormula.norm_lie_le_of_le`, `ProductFormula.norm_lie_lie_le_of_le`); with a
uniform bound on `ν` and on the number of terms related to a given one, the count is
`ProductFormula.nestedCommutatorSum_le_of_degree`. The sharp constants of the source, for unitary
link variables, are in `LGTLean.Reduction.Digital.TrotterFermionic`.

Source: Bender, Zohar, Farace and Cirac, arXiv:1804.02082, `main.tex`: the splitting `Trott`
(line 560) with the classes of line 401, the formulas `Firstorder`, `ZweiteOrdnung` and
`Secondorder` (lines 536–555), and Appendix `App:error` (lines 1099–1182).

## Main definitions

* `LGT.GaugeSystem.KogutSusskind.bondTerm` — the sum of the hopping terms of a bond.
* `LGT.GaugeSystem.KogutSusskind.gaugeMatter` — `H_{GM,i}`, the sum of the bond terms of a
  class.
* `LGT.GaugeSystem.KogutSusskind.splitTerm` — the local terms of the splitting.
* `LGT.GaugeSystem.KogutSusskind.fermionicParts` — the parts `H_B, H_E, H_M, H_{GM,i}`.

## Main results

* `LGT.GaugeSystem.commute_fermionHopping_fermionHopping` — hopping terms with disjoint end
  points and links commute.
* `LGT.GaugeSystem.KogutSusskind.commute_splitTerm` — local terms that share no vertex and no link
  commute.
* `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_trotter_fermionic_le`,
  `LGT.GaugeSystem.KogutSusskind.norm_exp_sub_symmetricTrotter_fermionic_le` — the first- and
  second-order Trotter errors of the fermionic Kogut–Susskind Hamiltonian from local commutators.
-/

open Matrix NormedSpace ProductFormula
open scoped Matrix.Norms.L2Operator

namespace LGT

namespace GaugeSystem

section Commute

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- Operators localized on disjoint sets of vertices and disjoint sets of links commute. -/
theorem commute_of_mem_region_of_disjoint {Vs Vs' : Finset V} {Es Es' : Finset E}
    (hV : Disjoint Vs Vs') (hE : Disjoint Es Es') {a b : 𝒜} (ha : a ∈ S.region Vs Es)
    (hb : b ∈ S.region Vs' Es') : Commute a b :=
  S.siteAlgebras.commute_of_mem_region_of_disjoint (by
    rw [Finset.disjoint_left]
    rintro (v | e) h h'
    · simp only [Finset.inl_mem_disjSum] at h h'
      exact Finset.disjoint_left.mp hV h h'
    · simp only [Finset.inr_mem_disjSum] at h h'
      exact Finset.disjoint_left.mp hE h h') ha hb

/-- Entries of the Wilson lines of link-disjoint paths commute. -/
theorem commute_wilsonLine_apply_of_disjoint [DecidableEq E] {x y x' y' : V} {p : Λ.Path x y}
    {q : Λ.Path x' y'} (h : Disjoint p.links q.links) (i j k l : n) :
    Commute (S.wilsonLine p i j) (S.wilsonLine q k l) :=
  S.commute_of_mem_region_of_disjoint (Vs := ∅) (Vs' := ∅) (Finset.disjoint_empty_left _) h
    (S.wilsonLine_apply_mem_region p subset_rfl i j)
    (S.wilsonLine_apply_mem_region q subset_rfl k l)

/-- An operator of a link outside a path commutes with the entries of its Wilson line. -/
theorem commute_linkEmb_wilsonLine_apply [DecidableEq E] {e : E} (a : AL e) {x y : V}
    {p : Λ.Path x y} (he : e ∉ p.links) (i j : n) :
    Commute (S.linkEmb e a) (S.wilsonLine p i j) :=
  S.commute_of_mem_region_of_disjoint (Vs := ∅) (Vs' := ∅) (Finset.disjoint_empty_left _)
    (Finset.disjoint_singleton_left.mpr he)
    (S.linkEmb_mem_region (Finset.mem_singleton_self e) a)
    (S.wilsonLine_apply_mem_region p subset_rfl i j)

variable (τ : ∀ v, AM v)

theorem commute_wilsonLine_jwStringOn {x y : V} (p : Λ.Path x y) (i j : n) (s : Finset V) :
    Commute (S.wilsonLine p i j) (S.jwStringOn τ s) :=
  Finset.noncommProd_commute _ _ _ _ fun l _ ↦
    (S.commute_matterEmb_wilsonLine l (τ l) p i j).symm

variable [LinearOrder V] [Fintype V]

theorem commute_wilsonLine_jwCreation {x y : V} (p : Λ.Path x y) (i j : n) (z : V) (c : n) :
    Commute (S.wilsonLine p i j) (S.jwCreation τ z c) :=
  (S.commute_wilsonLine_jwStringOn τ p i j _).mul_right
    (S.commute_matterEmb_wilsonLine z _ p i j).symm

theorem commute_wilsonLine_jwAnnihilation {x y : V} (p : Λ.Path x y) (i j : n) (z : V)
    (c : n) : Commute (S.wilsonLine p i j) (S.jwAnnihilation τ z c) :=
  (S.commute_wilsonLine_jwStringOn τ p i j _).mul_right
    (S.commute_matterEmb_wilsonLine z _ p i j).symm

theorem commute_matterEmb_jwCreation {N : ∀ v, AM v} (hN : ∀ v, Commute (N v) (τ v)) {v x : V}
    (hx : v ≠ x) (c : n) : Commute (S.matterEmb v (N v)) (S.jwCreation τ x c) :=
  (S.commute_matterEmb_jwStringOn τ N hN v _).mul_right (S.matter_commute hx _ _)

theorem commute_matterEmb_jwAnnihilation {N : ∀ v, AM v} (hN : ∀ v, Commute (N v) (τ v))
    {v y : V} (hy : v ≠ y) (c : n) : Commute (S.matterEmb v (N v)) (S.jwAnnihilation τ y c) :=
  (S.commute_matterEmb_jwStringOn τ N hN v _).mul_right (S.matter_commute hy _ _)

/-- The fermionic hopping term as a double sum `Σ_{ab} ψ†_{x a} W(p)_{ab} ψ_{y b}`. -/
theorem fermionHopping_eq_sum {x y : V} (p : Λ.Path x y) :
    S.fermionHopping τ p = ∑ a, ∑ b,
      S.jwCreation τ x a * (S.wilsonLine p a b * S.jwAnnihilation τ y b) := by
  simp only [fermionHopping, dotProduct, mulVec, Finset.mul_sum]

/-- An operator commuting with the global multiplets at the end points of a path and with the
entries of its Wilson line commutes with the fermionic hopping term. -/
theorem commute_fermionHopping_of_forall {Z : 𝒜} {x y : V} {p : Λ.Path x y}
    (h₁ : ∀ a, Commute Z (S.jwCreation τ x a)) (h₂ : ∀ a b, Commute Z (S.wilsonLine p a b))
    (h₃ : ∀ b, Commute Z (S.jwAnnihilation τ y b)) : Commute Z (S.fermionHopping τ p) := by
  rw [fermionHopping_eq_sum]
  exact Commute.sum_right _ _ _ fun a _ ↦ Commute.sum_right _ _ _ fun b _ ↦
    (h₁ a).mul_right ((h₂ a b).mul_right (h₃ b))

/-- An operator of a link outside a path commutes with the fermionic hopping term along it. -/
theorem commute_linkEmb_fermionHopping [DecidableEq E] {e : E} (a : AL e) {x y : V} {p : Λ.Path x y}
    (he : e ∉ p.links) : Commute (S.linkEmb e a) (S.fermionHopping τ p) :=
  S.commute_fermionHopping_of_forall τ (S.commute_linkEmb_jwCreation (τ := τ) e a x)
    (S.commute_linkEmb_wilsonLine_apply a he) (S.commute_linkEmb_jwAnnihilation (τ := τ) e a y)

/-- A family of vertex operators commuting with the string elements: the operator of a vertex
other than the end points commutes with the fermionic hopping term. -/
theorem commute_matterEmb_fermionHopping {N : ∀ v, AM v} (hN : ∀ v, Commute (N v) (τ v))
    {v x y : V} (hx : v ≠ x) (hy : v ≠ y) (p : Λ.Path x y) :
    Commute (S.matterEmb v (N v)) (S.fermionHopping τ p) :=
  S.commute_fermionHopping_of_forall τ (S.commute_matterEmb_jwCreation τ hN hx)
    (S.commute_matterEmb_wilsonLine v _ p) (S.commute_matterEmb_jwAnnihilation τ hN hy)

/-- The Wilson loop of a closed path commutes with the fermionic hopping term along a path
sharing no link with it. -/
theorem commute_wilsonLoop_fermionHopping [DecidableEq E] {z : V} (l : Λ.Path z z) {x y : V}
    (p : Λ.Path x y) (h : Disjoint l.links p.links) :
    Commute (S.wilsonLoop l) (S.fermionHopping τ p) := by
  unfold wilsonLoop Matrix.trace
  exact S.commute_fermionHopping_of_forall τ
    (fun a ↦ Commute.sum_left _ _ _ fun i _ ↦ S.commute_wilsonLine_jwCreation τ l i i x a)
    (fun a b ↦ Commute.sum_left _ _ _ fun i _ ↦
      S.commute_wilsonLine_apply_of_disjoint h i i a b)
    (fun b ↦ Commute.sum_left _ _ _ fun i _ ↦ S.commute_wilsonLine_jwAnnihilation τ l i i y b)

omit [LinearOrder V] [Fintype V] in
private theorem commute_mul_mul_of_anticomm {P A W B : 𝒜} (hA : P * A = -(A * P))
    (hW : Commute P W) (hB : P * B = -(B * P)) : Commute P (A * (W * B)) := by
  calc P * (A * (W * B)) = P * A * W * B := by noncomm_ring
    _ = -(A * (P * W) * B) := by rw [hA]; noncomm_ring
    _ = -(A * W * (P * B)) := by rw [hW.eq]; noncomm_ring
    _ = A * (W * B) * P := by rw [hB]; noncomm_ring

/-- An odd operator at a vertex other than the end points of a path commutes with every term
`ψ†_{x' c} W(q)_{cd} ψ_{y' d}` of the fermionic hopping term along it. -/
private theorem commute_jw_hopTerm (hτ : ∀ v, (S.matter v).IsJWString (τ v)) {x : V}
    {X : AM x} (hX : τ x * X = -(X * τ x)) {x' y' : V} (hx : x ≠ x') (hy : x ≠ y')
    (q : Λ.Path x' y') (c d : n) :
    Commute (S.jwString τ x * S.matterEmb x X)
      (S.jwCreation τ x' c * (S.wilsonLine q c d * S.jwAnnihilation τ y' d)) := by
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hτ v).mul_self
  refine commute_mul_mul_of_anticomm
    (eq_neg_of_add_eq_zero_left (S.jw_anticomm τ hτ2 hx X _ hX ((hτ x').anticomm_ψdag c)))
    ?_ (eq_neg_of_add_eq_zero_left (S.jw_anticomm τ hτ2 hy X _ hX ((hτ y').anticomm_ψ d)))
  exact ((S.commute_wilsonLine_jwStringOn τ q c d _).mul_right
    (S.commute_matterEmb_wilsonLine x X q c d).symm).symm

/-- **Fermionic hopping terms with disjoint end points and link-disjoint paths commute.** -/
theorem commute_fermionHopping_fermionHopping [DecidableEq E]
    (hτ : ∀ v, (S.matter v).IsJWString (τ v)) {x y x' y' : V} (p : Λ.Path x y)
    (q : Λ.Path x' y')
    (hV : Disjoint ({x, y} : Finset V) {x', y'}) (hL : Disjoint p.links q.links) :
    Commute (S.fermionHopping τ p) (S.fermionHopping τ q) := by
  have hx : x ∉ ({x', y'} : Finset V) := Finset.disjoint_left.mp hV (by simp)
  have hy : y ∉ ({x', y'} : Finset V) := Finset.disjoint_left.mp hV (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx hy
  rw [S.fermionHopping_eq_sum τ p, S.fermionHopping_eq_sum τ q]
  refine Commute.sum_left _ _ _ fun a _ ↦ Commute.sum_left _ _ _ fun b _ ↦
    Commute.sum_right _ _ _ fun c _ ↦ Commute.sum_right _ _ _ fun d _ ↦ ?_
  refine Commute.mul_left (S.commute_jw_hopTerm τ hτ ((hτ x).anticomm_ψdag a) hx.1 hx.2 q c d)
    (Commute.mul_left ?_ (S.commute_jw_hopTerm τ hτ ((hτ y).anticomm_ψ b) hy.1 hy.2 q c d))
  exact (S.commute_wilsonLine_jwCreation τ p a b x' c).mul_right
    ((S.commute_wilsonLine_apply_of_disjoint hL a b c d).mul_right
      (S.commute_wilsonLine_jwAnnihilation τ p a b y' d))

end Commute

/-- Wilson loops of closed paths sharing no link commute. -/
theorem commute_wilsonLoop_wilsonLoop {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G]
    {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*} {Λ : Lattice V E}
    {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)]
    [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜]
    (S : GaugeSystem Λ D AL AM 𝒜) [DecidableEq E] {x y : V} {p : Λ.Path x x} {q : Λ.Path y y}
    (h : Disjoint p.links q.links) : Commute (S.wilsonLoop p) (S.wilsonLoop q) := by
  unfold wilsonLoop Matrix.trace
  exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    S.commute_wilsonLine_apply_of_disjoint h i i j j

namespace KogutSusskind

section Bonds

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}
  (K : S.KogutSusskind P H) [LinearOrder V] [Fintype V] (τ : ∀ v, AM v) [Fintype H]
  {L : Type*} (grp : H → L) [DecidableEq L]

/-- The hopping term of a bond `l`: the sum of the fermionic hopping terms `h` with
`grp h = l`, for instance a hop and its reverse, which together form `ψ†_x U ψ_y + H.c.`. -/
def bondTerm (l : L) : 𝒜 :=
  ∑ h with grp h = l, K.hopCoupling h • S.fermionHopping τ (K.hop h).2.2

/-- The links of the paths of the hopping terms of a bond. -/
def bondLinks [DecidableEq E] (l : L) : Finset E :=
  (Finset.univ.filter fun h ↦ grp h = l).biUnion fun h ↦ (K.hop h).2.2.links

/-- The end points of the hopping terms of a bond. -/
def bondVertices (l : L) : Finset V :=
  (Finset.univ.filter fun h ↦ grp h = l).biUnion fun h ↦ {(K.hop h).1, (K.hop h).2.1}

/-- The gauge–matter Hamiltonian `H_{GM,i}` of the class `i`: the sum of the hopping terms of
the bonds `l` with `cls l = i`. arXiv:1804.02082, line 401 and `Trott` (line 560). -/
def gaugeMatter [Fintype L] {ι : Type*} [DecidableEq ι] (cls : L → ι) (i : ι) : 𝒜 :=
  ∑ l with cls l = i, K.bondTerm τ grp l

/-- The gauge–matter Hamiltonians of the classes add up to the sum of the hopping terms. -/
theorem sum_gaugeMatter [Fintype L] {ι : Type*} [Fintype ι] [DecidableEq ι] (cls : L → ι) :
    ∑ i, K.gaugeMatter τ grp cls i = ∑ h, K.hopCoupling h • S.fermionHopping τ (K.hop h).2.2 := by
  simp only [gaugeMatter, bondTerm]
  rw [Finset.sum_fiberwise Finset.univ cls, Finset.sum_fiberwise Finset.univ grp]

variable {K τ grp}

theorem commute_bondTerm_of_forall {Z : 𝒜} {l : L}
    (h : ∀ h, grp h = l → Commute Z (S.fermionHopping τ (K.hop h).2.2)) :
    Commute Z (K.bondTerm τ grp l) :=
  Commute.sum_right _ _ _ fun h' hh ↦ (h h' (Finset.mem_filter.mp hh).2).smul_right _

omit [LinearOrder V] [Fintype V] in
theorem mem_bondLinks [DecidableEq E] {h : H} {l : L} (hl : grp h = l) {e : E}
    (he : e ∈ (K.hop h).2.2.links) : e ∈ K.bondLinks grp l :=
  Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, he⟩

omit [Fintype V] in
theorem mem_bondVertices_fst {h : H} {l : L} (hl : grp h = l) :
    (K.hop h).1 ∈ K.bondVertices grp l :=
  Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, by simp⟩

omit [Fintype V] in
theorem mem_bondVertices_snd {h : H} {l : L} (hl : grp h = l) :
    (K.hop h).2.1 ∈ K.bondVertices grp l :=
  Finset.mem_biUnion.mpr ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl⟩, by simp⟩

/-- An operator of a link outside the paths of a bond commutes with its hopping term. -/
theorem commute_linkEmb_bondTerm [DecidableEq E] {e : E} (a : AL e) {l : L}
    (he : e ∉ K.bondLinks grp l) : Commute (S.linkEmb e a) (K.bondTerm τ grp l) :=
  commute_bondTerm_of_forall fun _ hl ↦
    S.commute_linkEmb_fermionHopping τ a fun he' ↦ he (mem_bondLinks hl he')

/-- The mass operator of a vertex other than the end points of a bond commutes with its
hopping term, when the mass operators commute with the string elements. -/
theorem commute_mass_bondTerm (hM : ∀ v, Commute (K.mass v) (τ v)) {v : V} {l : L}
    (hv : v ∉ K.bondVertices grp l) :
    Commute (S.matterEmb v (K.mass v)) (K.bondTerm τ grp l) :=
  commute_bondTerm_of_forall fun h hl ↦
    S.commute_matterEmb_fermionHopping τ hM (by rintro rfl; exact hv (mem_bondVertices_fst hl))
      (by rintro rfl; exact hv (mem_bondVertices_snd hl)) _

/-- A Wilson loop sharing no link with the paths of a bond commutes with its hopping term. -/
theorem commute_wilsonLoop_bondTerm [DecidableEq E] {z : V} (q : Λ.Path z z) {l : L}
    (hq : Disjoint q.links (K.bondLinks grp l)) :
    Commute (S.wilsonLoop q) (K.bondTerm τ grp l) :=
  commute_bondTerm_of_forall fun _ hl ↦
    S.commute_wilsonLoop_fermionHopping τ q _ (Finset.disjoint_left.mpr fun _ he he' ↦
      Finset.disjoint_left.mp hq he (mem_bondLinks hl he'))

/-- **Bonds with disjoint end points and disjoint links commute.** -/
theorem commute_bondTerm_bondTerm [DecidableEq E] (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    {l l' : L} (hV : Disjoint (K.bondVertices grp l) (K.bondVertices grp l'))
    (hL : Disjoint (K.bondLinks grp l) (K.bondLinks grp l')) :
    Commute (K.bondTerm τ grp l) (K.bondTerm τ grp l') :=
  Commute.sum_left _ _ _ fun h hh ↦ (commute_bondTerm_of_forall fun h' hl' ↦
    S.commute_fermionHopping_fermionHopping τ hτ _ _ (by
      have hl := (Finset.mem_filter.mp hh).2
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
      refine Finset.disjoint_left.mp hV (?_ : v ∈ K.bondVertices grp l) (?_ : v ∈ _)
      · rcases hv with rfl | rfl
        exacts [mem_bondVertices_fst hl, mem_bondVertices_snd hl]
      · rcases hv' with rfl | rfl
        exacts [mem_bondVertices_fst hl', mem_bondVertices_snd hl'])
      (Finset.disjoint_left.mpr fun _ he he' ↦ Finset.disjoint_left.mp hL
        (mem_bondLinks (Finset.mem_filter.mp hh).2 he) (mem_bondLinks hl' he'))).smul_left _

end Bonds

section Split

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}
  (K : S.KogutSusskind P H) [LinearOrder V] [Fintype V] (τ : ∀ v, AM v) [Fintype H]
  {L : Type*} (grp : H → L) [DecidableEq L]

/-- The local terms of the splitting `H_B + H_E + H_M + Σ_i H_{GM,i}` (arXiv:1804.02082, `Trott`,
line 560): the magnetic term of a plaquette, the electric term of a link, the mass term of a
vertex and the hopping term of a bond. -/
def splitTerm : P ⊕ E ⊕ V ⊕ L → 𝒜
  | .inl p => K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2
  | .inr (.inl e) => S.linkEmb e (K.electric e)
  | .inr (.inr (.inl v)) => S.matterEmb v (K.mass v)
  | .inr (.inr (.inr l)) => K.bondTerm τ grp l

/-- The vertices of a local term of the splitting: none for a magnetic or electric term, the
vertex of a mass term and the end points of a bond. -/
def splitVertices : P ⊕ E ⊕ V ⊕ L → Finset V
  | .inl _ => ∅
  | .inr (.inl _) => ∅
  | .inr (.inr (.inl v)) => {v}
  | .inr (.inr (.inr l)) => K.bondVertices grp l

/-- The links of a local term of the splitting: the links of a plaquette, the link of an electric
term, none for a mass term and the links of the paths of a bond. -/
def splitLinks [DecidableEq E] : P ⊕ E ⊕ V ⊕ L → Finset E
  | .inl p => (K.plaquette p).2.links
  | .inr (.inl e) => {e}
  | .inr (.inr (.inl _)) => ∅
  | .inr (.inr (.inr l)) => K.bondLinks grp l

/-- Two local terms of the splitting meet when they share a vertex or a link. Terms that do not
meet commute (`commute_splitTerm`), as used for the commutators of arXiv:1804.02082, Appendix
`App:error` (lines 1099–1182). -/
def TermsMeet [DecidableEq E] (a b : P ⊕ E ⊕ V ⊕ L) : Prop :=
  ¬Disjoint (K.splitVertices grp a) (K.splitVertices grp b) ∨
    ¬Disjoint (K.splitLinks grp a) (K.splitLinks grp b)

instance [DecidableEq E] : DecidableRel (K.TermsMeet grp) := fun _ _ ↦ by
  unfold TermsMeet
  infer_instance

/-- **Local terms that do not meet commute**, when the string elements make the global fermions
anticommute and the mass operators commute with them. -/
theorem commute_splitTerm [DecidableEq E] (hτ : ∀ v, (S.matter v).IsJWString (τ v))
    (hM : ∀ v, Commute (K.mass v) (τ v)) {a b : P ⊕ E ⊕ V ⊕ L} (h : ¬K.TermsMeet grp a b) :
    Commute (K.splitTerm τ grp a) (K.splitTerm τ grp b) := by
  rw [TermsMeet, not_or, not_not, not_not] at h
  obtain ⟨hV, hL⟩ := h
  have hpv : ∀ (p : P) (v : V), Commute (K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2)
      (S.matterEmb v (K.mass v)) := fun p v ↦ by
    refine Commute.smul_left ?_ _
    unfold wilsonLoop Matrix.trace
    exact Commute.sum_left _ _ _ fun i _ ↦ (S.commute_matterEmb_wilsonLine v _ _ i i).symm
  rcases a with p | e | v | l <;> rcases b with p' | e' | v' | l' <;>
    simp only [splitVertices, splitLinks, splitTerm, Finset.disjoint_singleton_left,
      Finset.disjoint_singleton_right] at hV hL ⊢
  · exact ((S.commute_wilsonLoop_wilsonLoop hL).smul_left _).smul_right _
  · exact (K.commute_electric_magnetic hL).symm
  · exact hpv p v'
  · exact (commute_wilsonLoop_bondTerm _ hL).smul_left _
  · exact K.commute_electric_magnetic hL
  · exact S.link_commute (fun h ↦ hL (Finset.mem_singleton.mpr h.symm)) _ _
  · exact S.link_matter_commute e v' _ _
  · exact commute_linkEmb_bondTerm _ hL
  · exact (hpv p' v).symm
  · exact (S.link_matter_commute e' v _ _).symm
  · exact S.matter_commute (fun h ↦ hV (Finset.mem_singleton.mpr h.symm)) _ _
  · exact commute_mass_bondTerm hM hV
  · exact ((commute_wilsonLoop_bondTerm _ hL.symm).smul_left _).symm
  · exact (commute_linkEmb_bondTerm _ hL).symm
  · exact (commute_mass_bondTerm hM hV).symm
  · exact commute_bondTerm_bondTerm hτ hV hL

variable [Fintype P] [Fintype E] [Fintype L] {q : ℕ} (cls : L → Fin q)

/-- **The parts `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,q}`** of the fermionic Kogut–Susskind
Hamiltonian, for a splitting of the bonds into `q` classes: `Trott` of arXiv:1804.02082
(line 560). -/
def fermionicParts : Fin (q + 3) → 𝒜 :=
  splitParts (∑ p, K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2)
    (S.electric K.electric) (∑ v, S.matterEmb v (K.mass v)) (K.gaugeMatter τ grp cls)

/-- The local terms of each part add up to it. -/
theorem sum_filter_splitTerm :
    (fun k ↦ ∑ a with splitGroup cls a = k, K.splitTerm τ grp a) =
      K.fermionicParts τ grp cls :=
  sum_filter_splitGroup cls _

/-- The local terms add up to the Hamiltonian. -/
theorem sum_splitTerm (cls : L → Fin q) :
    ∑ a, K.splitTerm τ grp a = K.fermionicHamiltonian τ := by
  rw [fermionicHamiltonian_eq, ← K.sum_gaugeMatter τ grp cls]
  simp only [Fintype.sum_sum_type, splitTerm, gaugeMatter]
  rw [Finset.sum_fiberwise Finset.univ cls]
  abel

end Split

section Trotter

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℂ 𝒜] [CompleteSpace 𝒜] {S : GaugeSystem Λ D AL AM 𝒜}
  {P H : Type*} (K : S.KogutSusskind P H) [LinearOrder V] [Fintype V] (τ : ∀ v, AM v)
  [Fintype H] [Fintype E] [Fintype P] {L : Type*} (grp : H → L) [DecidableEq L]
  [Fintype L] {q : ℕ} (cls : L → Fin q) (r : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → Prop)
  [DecidableRel r]
  (hr : ∀ a b, ¬r a b → Commute (K.splitTerm τ grp a) (K.splitTerm τ grp b))
  (hH : ∀ k (u : ℝ), ‖exp ((-Complex.I * u) • K.fermionicParts τ grp cls k)‖ ≤ 1)
include hr hH

/-- **The first-order Trotter error of the fermionic Kogut–Susskind Hamiltonian from local
commutators.** For the splitting `H_B + H_E + H_M + Σ_i H_{GM,i}` into parts with contractive
exponentials `e^{-iuH_k}` (self-adjoint parts in a C*-algebra, for instance), a relation
`r` such that local terms that are not related commute, and bounds `‖[f_a, f_b]‖ ≤ ν a b` for the
related pairs with `a` in an earlier part than `b`,
`‖𝒰(t) - 𝒰_N(t)‖ ≤ t²/(2N) Σ_a Σ_{b > a, r a b} ν a b`, for the parts applied in any order `σ`.
This is `Firstorder` of arXiv:1804.02082 (lines 536–541) for the splitting `Trott` (line 560). -/
theorem norm_exp_sub_trotter_fermionic_le {ν : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → ℝ}
    (hν : ∀ a b, splitGroup cls a < splitGroup cls b → r a b →
      ‖⁅K.splitTerm τ grp a, K.splitTerm τ grp b⁆‖ ≤ ν a b) (σ : Equiv.Perm (Fin (q + 3)))
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        trotter (K.fermionicParts τ grp cls ∘ σ) t N‖ ≤
      t ^ 2 / (2 * N) * ∑ a, ∑ b with splitGroup cls a < splitGroup cls b ∧ r a b, ν a b := by
  rw [← K.sum_splitTerm τ grp cls, ← sum_filter_splitTerm]
  exact norm_exp_sub_trotter_le_of_local _ _ r hr
    (fun k u ↦ by rw [congrFun (K.sum_filter_splitTerm τ grp cls) k]; exact hH k u) hν σ t hN

/-- **The second-order Trotter error of the fermionic Kogut–Susskind Hamiltonian from local nested
commutators.** For the splitting `H_B + H_E + H_M + Σ_i H_{GM,i}` into parts with contractive
exponentials `e^{-iuH_k}`, a relation `r` such that local terms that are not related commute, and
bounds `‖[[f_a, f_b], f_c]‖ ≤ ν a b c` for the triples of the second-order formula (`a` in an
earlier part than `b` and not in a later part than `c`, `a` related to `b`, and `c` to `a` or `b`),
the symmetric product formula in the order `H_B, H_E, H_M, H_{GM,1}, …, H_{GM,q}, …, H_M, H_E, H_B`
satisfies `‖𝒰(t) - 𝒰_{2,N}(t)‖ ≤ |t|³/(12N²) nestedCommutatorSum`. This is `Secondorder` of
arXiv:1804.02082 (lines 543–555) for the splitting `Trott` (line 560). -/
theorem norm_exp_sub_symmetricTrotter_fermionic_le
    {ν : P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → P ⊕ E ⊕ V ⊕ L → ℝ}
    (hν : ∀ a b c, splitGroup cls a < splitGroup cls b → splitGroup cls a ≤ splitGroup cls c →
      r a b → r a c ∨ r b c →
        ‖⁅⁅K.splitTerm τ grp a, K.splitTerm τ grp b⁆, K.splitTerm τ grp c⁆‖ ≤ ν a b c)
    (t : ℝ) {N : ℕ} (hN : 0 < N) :
    ‖exp ((-Complex.I * t) • K.fermionicHamiltonian τ) -
        symmetricTrotter (K.fermionicParts τ grp cls) t N‖ ≤
      |t| ^ 3 / (12 * N ^ 2) * nestedCommutatorSum (splitGroup cls) r ν := by
  rw [← K.sum_splitTerm τ grp cls, ← sum_filter_splitTerm]
  exact norm_exp_sub_symmetricTrotter_le_nestedCommutatorSum _ _ r hr
    (fun k u ↦ by rw [congrFun (K.sum_filter_splitTerm τ grp cls) k]; exact hH k u) hν t hN

end Trotter

end KogutSusskind

end GaugeSystem

end LGT
