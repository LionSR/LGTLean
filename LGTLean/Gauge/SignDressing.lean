/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.CentralParity
import LGTLean.Gauge.Interlacing
import LGTLean.Gauge.JordanWigner
import LGTLean.Net.PairSign

/-!
# The Jordan–Wigner strings of a gauge theory as signs of the links

Fermions in a gauge theory on a finite lattice are given by Jordan–Wigner strings
(`LGTLean/Gauge/JordanWigner.lean`), and a hopping term is not an operator on the sites near its
link. Suppose the gauge group has an element `z` with `z² = 1` and `D(z) = -1` that acts at every
vertex as the fermion parity, up to a constant sign (`LGT.GaugeSystem.IsParityElement`). Then a
string is a product of link operators times a gauge transformation, and the link operators can be
absorbed by a sign that is a function of the gauge field only:

`ψ†_x U_e ψ_y = ± W (ψ†_x U_e ψ_y)^{loc} P(e) W · 𝒢_e`.

Here `W` is the product of controlled signs of the links that interlace in the order of the vertices
(`LGTLean/Gauge/Interlacing.lean`, `LGTLean/Net/PairSign.lean`), `loc` means without strings, `P(e)`
is a product of the operators `P_{e'}` over links `e'` that touch `e`, and `𝒢_e` is a gauge
transformation. **This is an identity of operators.** On gauge-invariant states `𝒢_e` is one, so
there `W` maps the theory with fermions to a theory in which the matter operators at different
vertices commute, with local terms. `W` is an involution and commutes with the electric energies and
the matter operators.

## Main results

* `LGT.GaugeSystem.IsParityElement.jwStringOn_eq`: a string is `±` a product of the link parities
  over the links that cross it, times a gauge transformation.
* `LGT.GaugeSystem.exists_fermionHopping_eq`: the hopping term of fermions is `±` the one without
  strings times a string over the interval between the two vertices.
* `LGT.GaugeSystem.IsParityElement.exists_interlacingSign_mul_fermionHopping`: the identity above;
  `LGT.GaugeSystem.IsParityElement.exists_interlacingSign_mul_fermionHopping_path` is the one for
  the operator `ψ†_x U(p) ψ_y` of any path.
* `LGT.GaugeSystem.IsParityElement.exists_interlacingSign_mul_wilsonLoop`: `W` carries a Wilson loop
  to itself times link parities of links that touch the loop, up to a sign.

The transformation is in the spirit of Zohar and Cirac, arXiv:1805.05347, who use auxiliary
Majorana modes (`LGTLean/Reduction/FermionElimination/Global.lean`). Here there are none, and the
sign depends on the order of the vertices.
-/

open ManyBody
open scoped Matrix

namespace LGT

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*}
  {AM : V → Type*} {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜]
  (S : GaugeSystem Λ D AL AM 𝒜) (τ : ∀ v, AM v)

/-- **A gauge transformation that acts as the fermion parity**: `z` is central, `z² = 1`,
`D(z) = -1`, the left and the right translation by `z` are the same operator on every link, and `z`
acts on the matter of the vertex `v` as `c_v τ_v`, with a sign `c_v` and the Jordan–Wigner string
element `τ_v`. -/
structure IsParityElement (z : G) (c : V → 𝕜) : Prop where
  /-- The element is central. -/
  mem_center : z ∈ Subgroup.center G
  /-- The element has order two. -/
  mul_self : z * z = 1
  /-- It acts as `-1` in the representation of the link variable. -/
  neg_one : D z = -1
  /-- The left and the right translation agree. -/
  right_eq_left : ∀ e, (S.link e).right z = (S.link e).left z
  /-- The action on the matter. -/
  charge : ∀ v, ((S.matter v).charge z : AM v) = c v • τ v
  /-- The constants are signs. -/
  sign_mul_self : ∀ v, c v * c v = 1
  /-- The string elements are fermion parities. -/
  string : ∀ v, (S.matter v).IsJWString (τ v)

/-- The parity of a link: the translation by `z`. -/
def centralParity (z : G) (e : E) : 𝒜 :=
  S.linkEmb e ((S.link e).left z).val

theorem commute_centralParity (z : G) (e e' : E) :
    Commute (S.centralParity z e) (S.centralParity z e') := by
  by_cases h : e = e'
  · subst h; exact Commute.refl _
  · exact S.link_commute h _ _

/-- The product of the link parities over a set of links. -/
def centralParityOn (z : G) (s : Finset E) : 𝒜 :=
  involutionProd (S.commute_centralParity z) s

theorem commute_centralParityOn_matterEmb (z : G) (s : Finset E) (v : V) (a : AM v) :
    Commute (S.centralParityOn z s) (S.matterEmb v a) :=
  (commute_involutionProd _ fun e _ ↦ (S.link_matter_commute e v _ a).symm).symm

/-! ### Hopping terms with and without strings -/

section Order

variable [LinearOrder V] [Fintype V]

/-- **The hopping term of fermions is the term without strings times a string over the interval
between the two vertices**, up to a sign. -/
theorem exists_fermionHopping_eq (hτ : ∀ v, (S.matter v).IsJWString (τ v)) {x y : V} (hxy : x ≠ y)
    (p : Λ.Path x y) : ∃ ε : 𝕜, ε * ε = 1 ∧ S.fermionHopping τ p = ε • (S.hopping p *
      S.jwStringOn τ (Finset.univ.filter fun l ↦ min x y ≤ l ∧ l < max x y)) := by
  have hτ2 : ∀ v, τ v * τ v = 1 := fun v ↦ (hτ v).mul_self
  -- the entries of the Wilson line commute with strings
  have hW : ∀ (s : Finset V) i j, Commute (S.wilsonLine p i j) (S.jwStringOn τ s) := fun s i j ↦ by
    have h1 : ∀ {x y : V} (q : Λ.Path x y) i j,
        Commute (S.wilsonLine q i j) (S.jwStringOn τ s) := by
      intro x y q
      induction q with
      | nil v =>
        intro i j
        rw [wilsonLine_nil]
        by_cases hij : i = j
        · subst hij; rw [Matrix.one_apply_eq]; exact Commute.one_left _
        · rw [Matrix.one_apply_ne hij]; exact Commute.zero_left _
      | forward e q ih =>
        intro i j
        rw [wilsonLine_forward, Matrix.mul_apply]
        exact .sum_left _ _ _ fun k _ ↦ (S.commute_linkEmb_jwStringOn e _ s).mul_left (ih k j)
      | backward e q ih =>
        intro i j
        rw [wilsonLine_backward, Matrix.mul_apply]
        exact .sum_left _ _ _ fun k _ ↦ (S.commute_linkEmb_jwStringOn e _ s).mul_left (ih k j)
    exact h1 p i j
  set I := Finset.univ.filter fun l ↦ min x y ≤ l ∧ l < max x y with hI
  -- the product of the two strings is the string over the interval
  have hstr : S.jwString τ x * S.jwString τ y = S.jwStringOn τ I := by
    rcases lt_or_gt_of_ne hxy with h | h
    · rw [S.jwString_of_lt τ h, ← mul_assoc, ← mul_assoc, S.jwString_mul_self τ hτ2, one_mul,
        ← jwStringOn_singleton, ← S.jwStringOn_union τ (by simp)]
      congr 1
      ext l
      simp only [hI, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, min_eq_left h.le, max_eq_right h.le]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        exacts [⟨le_rfl, h⟩, ⟨h1.le, h2⟩]
      · rintro ⟨h1, h2⟩
        exact h1.eq_or_lt.imp Eq.symm fun h3 ↦ ⟨h3, h2⟩
    · rw [show S.jwString τ x * S.jwString τ y = S.jwString τ y * S.jwString τ x from
        (S.commute_jwStringOn_jwStringOn _ _).eq, S.jwString_of_lt τ h, ← mul_assoc, ← mul_assoc,
        S.jwString_mul_self τ hτ2, one_mul, ← jwStringOn_singleton,
        ← S.jwStringOn_union τ (by simp)]
      congr 1
      ext l
      simp only [hI, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ,
        true_and, min_eq_right h.le, max_eq_left h.le]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        exacts [⟨le_rfl, h⟩, ⟨h1.le, h2⟩]
      · rintro ⟨h1, h2⟩
        exact h1.eq_or_lt.imp Eq.symm fun h3 ↦ ⟨h3, h2⟩
  -- the string passes the annihilation operator up to a sign
  obtain ⟨ε, hε, hpass⟩ : ∃ ε : 𝕜, ε * ε = 1 ∧ ∀ a, S.jwStringOn τ I * S.annihilation y a =
      ε • (S.annihilation y a * S.jwStringOn τ I) := by
    rcases lt_or_gt_of_ne hxy with h | h
    · refine ⟨1, one_mul 1, fun a ↦ ?_⟩
      rw [one_smul]
      exact (S.commute_jwStringOn_matterEmb τ (by simp [hI, max_eq_right h.le]) _).eq
    · refine ⟨-1, by ring, fun a ↦ ?_⟩
      have h1 : IsPhased (τ y) (-1 : 𝕜) ((S.matter y).ψ a) := by
        rw [IsPhased, (hτ y).anticomm_ψ a, neg_smul, one_smul]
      exact S.isPhased_jwStringOn_matterEmb τ (by simp [hI, min_eq_right h.le, max_eq_left h.le, h])
        h1
  refine ⟨ε, hε, ?_⟩
  simp only [fermionHopping, hopping, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have h1 : S.jwCreation τ x i = S.creation x i * S.jwString τ x :=
    (S.commute_jwString_matterEmb τ le_rfl _).eq
  rw [h1, jwAnnihilation]
  calc S.creation x i * S.jwString τ x * (S.wilsonLine p i j *
        (S.jwString τ y * S.annihilation y j))
      = S.creation x i * (S.jwString τ x * S.wilsonLine p i j) * S.jwString τ y *
          S.annihilation y j := by simp only [mul_assoc]
    _ = S.creation x i * S.wilsonLine p i j * (S.jwString τ x * S.jwString τ y *
          S.annihilation y j) := by
        rw [← (show Commute (S.wilsonLine p i j) (S.jwString τ x) from hW _ i j).eq]
        simp only [mul_assoc]
    _ = _ := by rw [hstr, hpass, mul_smul_comm]; simp only [mul_assoc]

end Order

/-! ### Strings as gauge transformations -/

variable {S τ}

namespace IsParityElement

variable {z : G} {c : V → 𝕜} (h : S.IsParityElement τ z c)

include h

theorem centralParity_mul_self (e : E) : S.centralParity z e * S.centralParity z e = 1 := by
  rw [centralParity, ← map_mul, (S.link e).left_mul_self_of_sq_eq_one h.mul_self, map_one]

/-- **A string is a product of link parities times a gauge transformation**: up to a sign, the
product of `τ_v` over `v ∈ I` is the product of `P_e` over the links with exactly one end in `I`,
times the gauge transformation by `z` at the vertices in `I`. -/
theorem jwStringOn_eq [DecidableEq V] [Fintype V] [Fintype E] (I : Finset V) :
    S.jwStringOn τ I = (∏ v ∈ I, c v) • (S.centralParityOn z (Λ.crossing I) *
      (S.gauge fun v ↦ if v ∈ I then z else 1).val) := by
  classical
  set g : V → G := fun v ↦ if v ∈ I then z else 1 with hg
  -- the links
  have h1 : S.gaugeLinks g = S.centralParityOn z (Λ.crossing I) := by
    change Finset.univ.noncommProd (fun e ↦ S.linkUnitHom e (S.linkAct e g))
      (fun _ _ _ _ he ↦ S.linkUnitHom_pairwise he _ _) = _
    have h3 : ∀ e, S.linkUnitHom e (S.linkAct e g) =
        if e ∈ Λ.crossing I then S.centralParity z e else 1 := fun e ↦ by
      have h4 : (S.link e).left z * (S.link e).left z = 1 := by
        rw [← map_mul, h.mul_self, map_one]
      have h5 : S.linkAct e g = (S.link e).left (g (Λ.src e)) * (S.link e).right (g (Λ.dst e)) :=
        rfl
      rw [linkUnitHom_apply, h5]
      simp only [hg, Lattice.mem_crossing]
      by_cases h6 : Λ.src e ∈ I <;> by_cases h7 : Λ.dst e ∈ I <;>
        simp [h6, h7, h.right_eq_left, h4, centralParity]
    have h8 : ∀ s : Finset E, s.noncommProd (fun e ↦ S.linkUnitHom e (S.linkAct e g))
        (fun _ _ _ _ he ↦ S.linkUnitHom_pairwise he _ _) =
          S.centralParityOn z (s.filter (· ∈ Λ.crossing I)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => exact (Finset.noncommProd_empty _ _).trans (involutionProd_empty _).symm
      | insert e s he ih =>
        refine (Finset.noncommProd_insert_of_notMem _ _ _ _ he).trans ?_
        rw [ih, h3, Finset.filter_insert]
        split_ifs with h9
        · exact (involutionProd_insert _ fun h' ↦ he (Finset.mem_filter.1 h').1).symm
        · exact one_mul _
    rw [h8 Finset.univ]
    congr 1
    ext e
    simp
  -- the matter
  have h2 : S.gaugeMatter g = (∏ v ∈ I, c v) • S.jwStringOn τ I := by
    change Finset.univ.noncommProd (fun v ↦ S.matterUnitHom v (S.matterAct v g))
      (fun _ _ _ _ he ↦ S.matterUnitHom_pairwise he _ _) = _
    have h3 : ∀ v, S.matterUnitHom v (S.matterAct v g) =
        if v ∈ I then c v • S.matterEmb v (τ v) else 1 := fun v ↦ by
      rw [matterUnitHom_apply, matterAct_apply]
      by_cases h6 : v ∈ I
      · simp only [hg, h6, ite_true, h.charge, map_smul]
      · simp [hg, h6]
    have h8 : ∀ s : Finset V, s.noncommProd (fun v ↦ S.matterUnitHom v (S.matterAct v g))
        (fun _ _ _ _ he ↦ S.matterUnitHom_pairwise he _ _) =
          (∏ v ∈ s.filter (· ∈ I), c v) • S.jwStringOn τ (s.filter (· ∈ I)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        refine (Finset.noncommProd_empty _ _).trans ?_
        simp [jwStringOn_empty]
      | insert v s hv ih =>
        refine (Finset.noncommProd_insert_of_notMem _ _ _ _ hv).trans ?_
        rw [ih, h3, Finset.filter_insert]
        split_ifs with h9
        · have h10 : v ∉ s.filter (· ∈ I) := fun h' ↦ hv (Finset.mem_filter.1 h').1
          rw [Finset.prod_insert h10, Finset.insert_eq,
            S.jwStringOn_union τ (Finset.disjoint_singleton_left.2 h10), jwStringOn_singleton,
            smul_mul_smul_comm]
        · exact one_mul _
    rw [h8 Finset.univ]
    have h9 : Finset.univ.filter (· ∈ I) = I := by ext v; simp
    rw [h9]
  have h3 : (∏ v ∈ I, c v) * ∏ v ∈ I, c v = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦ h.sign_mul_self v
  have h4 : S.centralParityOn z (Λ.crossing I) * S.centralParityOn z (Λ.crossing I) = 1 :=
    involutionProd_mul_self _ h.centralParity_mul_self _
  rw [coe_gauge, h1, h2, ← mul_assoc, h4, one_mul, smul_smul, h3, one_smul]

end IsParityElement

/-! ### The sign -/

section Sign

variable [LinearOrder V] [Fintype V] [Fintype E] [DecidableEq E] [Invertible (2 : 𝕜)]

variable (S) in
/-- **The sign that absorbs the strings**: the product of the controlled signs of the parities of
the pairs of links that interlace in the order of the vertices. It is a function of the gauge field
only. -/
def interlacingSign (z : G) : 𝒜 :=
  pairSign 𝕜 (S.commute_centralParity z) Λ.interlacedPairs

theorem commute_interlacingSign_matterEmb (z : G) (v : V) (a : AM v) :
    Commute (S.interlacingSign z) (S.matterEmb v a) :=
  (commute_pairSign 𝕜 _ fun _ _ e _ ↦ (S.link_matter_commute e v _ a).symm).symm

theorem commute_interlacingSign_centralParityOn (z : G) (s : Finset E) :
    Commute (S.interlacingSign z) (S.centralParityOn z s) :=
  commute_pairSign_involutionProd 𝕜 _ _ _

/-- The sign commutes with the link operators that commute with the parity of their link, for
example the electric energy. -/
theorem commute_interlacingSign_linkEmb (z : G) (e : E) {a : AL e}
    (ha : Commute a ((S.link e).left z).val) :
    Commute (S.interlacingSign z) (S.linkEmb e a) :=
  (commute_pairSign 𝕜 _ fun _ _ e' _ ↦ by
    by_cases h : e = e'
    · subst h; exact ha.map (S.linkEmb e)
    · exact S.link_commute h _ _).symm

namespace IsParityElement

variable {z : G} {c : V → 𝕜} (h : S.IsParityElement τ z c)

include h

theorem interlacingSign_mul_self : S.interlacingSign z * S.interlacingSign z = 1 :=
  pairSign_mul_self 𝕜 _ h.centralParity_mul_self _

/-- **The sign commutes with the gauge transformations.** -/
theorem commute_interlacingSign_gauge (g : V → G) :
    Commute (S.interlacingSign z) (S.gauge g).val := by
  rw [coe_gauge]
  refine Commute.mul_right ?_ ?_
  · refine MonoidHom.commute_noncommPiCoprod_apply S.linkUnitHom
      (hcomm := S.linkUnitHom_pairwise) _ _ fun e ↦ commute_interlacingSign_linkEmb z e ?_
    change Commute (((S.link e).left (g (Λ.src e)) * (S.link e).right (g (Λ.dst e)) :
      (AL e)ˣ) : AL e) _
    rw [Units.val_mul]
    exact ((S.link e).commute_left_of_mem_center h.mem_center _).symm.mul_left
      ((S.link e).commute_left_right z _).symm
  · exact MonoidHom.commute_noncommPiCoprod_apply S.matterUnitHom
      (hcomm := S.matterUnitHom_pairwise) _ _ fun v ↦ commute_interlacingSign_matterEmb z v _

omit [LinearOrder V] [Invertible (2 : 𝕜)] in
/-- The parities of links commute with the gauge transformations. -/
theorem commute_centralParityOn_gauge (s : Finset E) (g : V → G) :
    Commute (S.centralParityOn z s) (S.gauge g).val := by
  refine (commute_involutionProd _ fun e _ ↦ ?_).symm
  rw [coe_gauge]
  refine Commute.mul_left ?_ ?_
  · refine (MonoidHom.commute_noncommPiCoprod_apply S.linkUnitHom
      (hcomm := S.linkUnitHom_pairwise) _ (S.centralParity z e) fun e' ↦ ?_).symm
    by_cases h' : e = e'
    · subst h'
      refine Commute.map (f := S.linkEmb e) (?_ : Commute _ (((S.link e).left (g (Λ.src e)) *
        (S.link e).right (g (Λ.dst e)) : (AL e)ˣ) : AL e))
      rw [Units.val_mul]
      exact ((S.link e).commute_left_of_mem_center h.mem_center _).mul_right
        ((S.link e).commute_left_right z _)
    · exact S.link_commute h' _ _
  · exact (MonoidHom.commute_noncommPiCoprod_apply S.matterUnitHom
      (hcomm := S.matterUnitHom_pairwise) _ _ fun v ↦ S.link_matter_commute e v _ _).symm

/-- **The sign and a Wilson line**: `W W_p = ± W_p P(p) W`, with `P(p)` the product of the parities
of the links that interlace with an odd number of links of the path. -/
theorem exists_interlacingSign_mul_wilsonLine {x y : V} (p : Λ.Path x y) :
    ∃ ε : 𝕜, ε * ε = 1 ∧ ∀ i j, S.interlacingSign z * S.wilsonLine p i j =
      ε • (S.wilsonLine p i j * S.centralParityOn z p.interlaced * S.interlacingSign z) := by
  -- the products of parities pass a Wilson line up to a sign
  have hpass : ∀ (s : Finset E) {x y : V} (q : Λ.Path x y), ∃ ε : 𝕜, ε * ε = 1 ∧ ∀ i j,
      S.centralParityOn z s * S.wilsonLine q i j =
        ε • (S.wilsonLine q i j * S.centralParityOn z s) := by
    intro s x y q
    have hstep : ∀ (e : E) {W : Matrix n n (AL e)} {L L' : Matrix n n 𝒜} {ε : 𝕜}, ε * ε = 1 →
        (∀ i j, ((S.link e).left z : AL e) * W i j = -(W i j * (S.link e).left z)) →
        (∀ i j, S.centralParityOn z s * L i j = ε • (L i j * S.centralParityOn z s)) →
        L' = (S.linkEmb e).mapMatrix W * L →
        ∃ ε' : 𝕜, ε' * ε' = 1 ∧ ∀ i j,
          S.centralParityOn z s * L' i j = ε' • (L' i j * S.centralParityOn z s) := by
      intro e W L L' ε hε hW hL hL'
      have h1 : ∀ i j, S.centralParityOn z s * S.linkEmb e (W i j) =
          (if e ∈ s then (-1 : 𝕜) else 1) • (S.linkEmb e (W i j) * S.centralParityOn z s) := by
        intro i j
        have h2 := involutionProd_mul_of_anticommute (S.commute_centralParity z) (e := e)
          (X := S.linkEmb e (W i j)) (by
            rw [centralParity, ← map_mul, hW, map_neg, map_mul])
          (fun e' he' ↦ S.link_commute (Ne.symm he') _ _) s
        rw [centralParityOn, h2]
        split_ifs <;> simp
      refine ⟨(if e ∈ s then -1 else 1) * ε, ?_, fun i j ↦ ?_⟩
      · rw [mul_mul_mul_comm, hε]
        split_ifs <;> simp
      · rw [hL', Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        change S.centralParityOn z s * (S.linkEmb e (W i k) * L k j) = _ • (S.linkEmb e (W i k) *
          L k j * S.centralParityOn z s)
        rw [← mul_assoc, h1, smul_mul_assoc, mul_assoc, hL, mul_smul_comm, smul_smul, mul_assoc]
    induction q with
    | nil v =>
      refine ⟨1, one_mul 1, fun i j ↦ ?_⟩
      rw [wilsonLine_nil, one_smul]
      by_cases hij : i = j
      · subst hij; rw [Matrix.one_apply_eq, mul_one, one_mul]
      · rw [Matrix.one_apply_ne hij, mul_zero, zero_mul]
    | forward e q ih =>
      obtain ⟨ε, hε, ih⟩ := ih
      exact hstep e hε ((S.link e).left_mul_U_of_eq_neg_one h.neg_one) ih
        (S.wilsonLine_forward e q)
    | backward e q ih =>
      obtain ⟨ε, hε, ih⟩ := ih
      exact hstep e hε ((S.link e).left_mul_Urev_of_eq_neg_one h.neg_one) ih
        (S.wilsonLine_backward e q)
  have hstep : ∀ (e : E) {W : Matrix n n (AL e)} {x y : V} (q : Λ.Path x y) {L' : Matrix n n 𝒜}
      {ε : 𝕜}, ε * ε = 1 →
      (∀ i j, ((S.link e).left z : AL e) * W i j = -(W i j * (S.link e).left z)) →
      (∀ i j, S.interlacingSign z * S.wilsonLine q i j =
        ε • (S.wilsonLine q i j * S.centralParityOn z q.interlaced * S.interlacingSign z)) →
      L' = (S.linkEmb e).mapMatrix W * S.wilsonLine q →
      ∃ ε' : 𝕜, ε' * ε' = 1 ∧ ∀ i j, S.interlacingSign z * L' i j =
        ε' • (L' i j * S.centralParityOn z (symmDiff (Λ.interlaced e) q.interlaced) *
          S.interlacingSign z) := by
    intro e W x y q L' ε hε hW hq hL'
    obtain ⟨ε₁, hε₁, h1⟩ := hpass (Λ.interlaced e) q
    have h2 : ∀ i j, S.interlacingSign z * S.linkEmb e (W i j) =
        S.linkEmb e (W i j) * S.centralParityOn z (Λ.interlaced e) * S.interlacingSign z :=
      fun i j ↦ pairSign_mul_of_anticommute 𝕜 (S.commute_centralParity z) h.centralParity_mul_self
        (by rw [centralParity, ← map_mul, hW, map_neg, map_mul])
        (fun e' he' ↦ S.link_commute (Ne.symm he') _ _) _
        (fun h' ↦ Lattice.self_notMem_interlaced e (Lattice.mem_interlacedPairs.1 h')) _
        fun e' ↦ Lattice.mem_interlacedPairs.symm
    refine ⟨ε * ε₁, by rw [mul_mul_mul_comm, hε, hε₁, one_mul], fun i j ↦ ?_⟩
    rw [hL', Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change S.interlacingSign z * (S.linkEmb e (W i k) * S.wilsonLine q k j) =
      _ • (S.linkEmb e (W i k) * S.wilsonLine q k j * _ * _)
    have h3 : S.centralParityOn z (Λ.interlaced e) * S.centralParityOn z q.interlaced =
        S.centralParityOn z (symmDiff (Λ.interlaced e) q.interlaced) :=
      involutionProd_mul _ h.centralParity_mul_self _ _
    calc S.interlacingSign z * (S.linkEmb e (W i k) * S.wilsonLine q k j)
        = S.linkEmb e (W i k) * S.centralParityOn z (Λ.interlaced e) *
            (S.interlacingSign z * S.wilsonLine q k j) := by rw [← mul_assoc, h2, mul_assoc]
      _ = ε • (S.linkEmb e (W i k) * (S.centralParityOn z (Λ.interlaced e) * S.wilsonLine q k j) *
            (S.centralParityOn z q.interlaced * S.interlacingSign z)) := by
          rw [hq, mul_smul_comm]; simp only [mul_assoc]
      _ = _ := by
          rw [h1, mul_smul_comm, smul_mul_assoc, smul_smul, ← h3]; simp only [mul_assoc]
  induction p with
  | nil v =>
    refine ⟨1, one_mul 1, fun i j ↦ ?_⟩
    have h1 : S.centralParityOn z (Lattice.Path.nil v : Λ.Path v v).interlaced = 1 :=
      involutionProd_empty _
    rw [wilsonLine_nil, one_smul, h1, mul_one]
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, mul_one, one_mul]
    · rw [Matrix.one_apply_ne hij, mul_zero, zero_mul]
  | forward e q ih =>
    obtain ⟨ε, hε, ih⟩ := ih
    exact hstep e q hε ((S.link e).left_mul_U_of_eq_neg_one h.neg_one) ih
      (S.wilsonLine_forward e q)
  | backward e q ih =>
    obtain ⟨ε, hε, ih⟩ := ih
    exact hstep e q hε ((S.link e).left_mul_Urev_of_eq_neg_one h.neg_one) ih
      (S.wilsonLine_backward e q)

/-- **The sign and a Wilson loop**: `W tr W_p W = ± tr W_p P(p)`, with `P(p)` a product of parities
of links that touch the loop (`LGT.Lattice.Path.exists_touches_of_mem_interlaced`). -/
theorem exists_interlacingSign_mul_wilsonLoop {x : V} (p : Λ.Path x x) :
    ∃ ε : 𝕜, ε * ε = 1 ∧ S.interlacingSign z * S.wilsonLoop p * S.interlacingSign z =
      ε • (S.wilsonLoop p * S.centralParityOn z p.interlaced) := by
  obtain ⟨ε, hε, h1⟩ := h.exists_interlacingSign_mul_wilsonLine p
  refine ⟨ε, hε, ?_⟩
  have h2 := h.interlacingSign_mul_self
  rw [wilsonLoop, Matrix.trace, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diag_apply, h1, smul_mul_assoc, mul_assoc, h2, mul_one]

/-- **The hopping term of fermions along a path is a dressed local term**, up to the sign `W` and a
gauge transformation `𝒢_p`: `W (ψ†_x U(p) ψ_y) W = ± (ψ†_x U(p) ψ_y)^{loc} P(p) 𝒢_p`, with `P(p)` a
product of parities of links that touch the path
(`LGT.Lattice.Path.exists_touches_of_mem_dressing`). -/
theorem exists_interlacingSign_mul_fermionHopping_path {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) :
    ∃ ε : 𝕜, ε * ε = 1 ∧ S.interlacingSign z * S.fermionHopping τ p * S.interlacingSign z =
      ε • (S.hopping p * S.centralParityOn z (p.dressing) *
        (S.gauge fun v ↦ if v ∈ p.interval then z else 1).val) := by
  obtain ⟨ε₁, hε₁, h1⟩ := S.exists_fermionHopping_eq τ h.string hxy p
  obtain ⟨ε₂, hε₂, h2⟩ := h.exists_interlacingSign_mul_wilsonLine p
  change _ = ε₁ • (_ * S.jwStringOn τ p.interval) at h1
  rw [h.jwStringOn_eq] at h1
  set c₀ := ∏ v ∈ p.interval, c v with hc₀
  have hc : c₀ * c₀ = 1 := by
    rw [hc₀, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun v _ ↦ h.sign_mul_self v
  set 𝒢 := (S.gauge fun v ↦ if v ∈ p.interval then z else 1).val with h𝒢
  set W := S.interlacingSign z with hW
  have h3 : W * S.hopping p = ε₂ • (S.hopping p * S.centralParityOn z (p.interlaced) * W) := by
    simp only [hopping, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have h4 : Commute W (S.creation x i) := commute_interlacingSign_matterEmb z x _
    have h5 : Commute W (S.annihilation y j) := commute_interlacingSign_matterEmb z y _
    have h6 : Commute (S.centralParityOn z (p.interlaced)) (S.annihilation y j) :=
      S.commute_centralParityOn_matterEmb z _ y _
    rw [← mul_assoc, h4.eq, mul_assoc, ← mul_assoc W, h2, smul_mul_assoc, mul_smul_comm]
    congr 1
    calc S.creation x i * (S.wilsonLine p i j * S.centralParityOn z (p.interlaced) * W *
          S.annihilation y j)
        = S.creation x i * (S.wilsonLine p i j * (S.centralParityOn z (p.interlaced) *
            (W * S.annihilation y j))) := by simp only [mul_assoc]
      _ = S.creation x i * (S.wilsonLine p i j * (S.centralParityOn z (p.interlaced) *
            S.annihilation y j * W)) := by rw [h5.eq, mul_assoc]
      _ = _ := by rw [h6.eq]; simp only [mul_assoc]
  have h4 : S.centralParityOn z (p.interlaced) * S.centralParityOn z (Λ.crossing (p.interval)) =
      S.centralParityOn z (p.dressing) := by
    rw [centralParityOn, centralParityOn, involutionProd_mul _ h.centralParity_mul_self]
    rfl
  have h5 : Commute W 𝒢 := h.commute_interlacingSign_gauge _
  have h6 : Commute W (S.centralParityOn z (Λ.crossing (p.interval))) :=
    commute_interlacingSign_centralParityOn z _
  refine ⟨ε₁ * c₀ * ε₂, by
    rw [mul_mul_mul_comm, mul_mul_mul_comm ε₁, hε₁, hc, hε₂, one_mul, one_mul], ?_⟩
  calc W * S.fermionHopping τ p * W
      = (ε₁ * c₀) • (W * S.hopping p *
          (S.centralParityOn z (Λ.crossing (p.interval)) * 𝒢 * W)) := by
        rw [h1, mul_smul_comm, smul_mul_assoc, mul_smul_comm, mul_smul_comm, smul_mul_assoc,
          smul_smul]
        simp only [mul_assoc]
    _ = (ε₁ * c₀ * ε₂) • (S.hopping p * S.centralParityOn z (p.interlaced) *
          (W * W * (S.centralParityOn z (Λ.crossing (p.interval)) * 𝒢))) := by
        rw [h3, ← (h6.mul_right h5).eq, smul_mul_assoc, smul_smul]; simp only [mul_assoc]
    _ = _ := by
        rw [h.interlacingSign_mul_self, one_mul, ← h4]; simp only [mul_assoc]

/-- **The hopping term of fermions is a dressed local term**, up to the sign `W` and a gauge
transformation `𝒢_e`: for a path along one link `e`, forwards or backwards,
`W (ψ†_x U ψ_y) W = ± (ψ†_x U ψ_y)^{loc} P(e) 𝒢_e`, with `P(e)` the product of the parities of the
links that touch `e` and cross its interval. -/
theorem exists_interlacingSign_mul_fermionHopping {x y : V} (hxy : x ≠ y) (p : Λ.Path x y) (e : E)
    (hp : p.interlaced = Λ.interlaced e)
    (he : ∀ l, (min x y ≤ l ∧ l < max x y) ↔ l ∈ Λ.interval e) :
    ∃ ε : 𝕜, ε * ε = 1 ∧ S.interlacingSign z * S.fermionHopping τ p * S.interlacingSign z =
      ε • (S.hopping p * S.centralParityOn z (Λ.dressing e) *
        (S.gauge fun v ↦ if v ∈ Λ.interval e then z else 1).val) := by
  have h1 : p.interval = Λ.interval e := by
    ext l; rw [Lattice.Path.mem_interval, he]
  have h2 : p.dressing = Λ.dressing e := by
    rw [Lattice.Path.dressing, hp, h1, ← Lattice.dressing_union_interlaced]
    have h5 := Lattice.disjoint_dressing_interlaced (Λ := Λ) e
    ext e'
    have h6 : e' ∈ Λ.dressing e → e' ∉ Λ.interlaced e := fun h' ↦ Finset.disjoint_left.1 h5 h'
    simp only [Finset.mem_symmDiff, Finset.mem_union]
    tauto
  have h3 := h.exists_interlacingSign_mul_fermionHopping_path hxy p
  rwa [h1, h2] at h3

end IsParityElement

end Sign

end GaugeSystem

end LGT
