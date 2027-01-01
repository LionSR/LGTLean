/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.OperatorNetwork
import Mathlib.Data.Fintype.BigOperators

/-!
# Sums over disjoint polymers are tensor networks

Let `R C` be nonempty sets of sites, labelled by finitely many polymers `C`, let `a s` be a matrix
of the site `s`, and let `w C` be a matrix between configurations whose entry `⟨u, w C v⟩` depends
only on `u` and `v` on `R C`. The matrix with the entries

`⟨u, ρ v⟩ = ∑_𝒮 (∏_{s ∉ ⋃ 𝒮} (a s)_{u_s v_s}) ∏_{C ∈ 𝒮} ⟨u, w C v⟩`,

the sum over the sets `𝒮` of polymers with pairwise disjoint `R C` (`ManyBody.polymerMatrix`), is a
tensor network, if every `R C` is connected by the bonds that lie in it
(`ManyBody.hasOperatorNetwork_polymerMatrix`). The bond dimension at `b` is

`1 + ∑_{C ∋ b} ∏_{s ∈ R C} |X s| |Y s|`,

the sum over the polymers with all ends of `b` in `R C`. **It does not depend on the number of the
polymers elsewhere.** A label of `b` is one of these polymers with the states of its sites. The
tensor of a site checks that the bonds of its polymer have the same label and that the other bonds
do not have a label.

An operator of the form `1 + (O - 1)` with a single polymer is the case of one operator that acts on
a connected set of sites (`ManyBody.hasOperatorNetwork_of_local`).

The theorem mentions no gauge theory and belongs in QICLean. Similar networks:
`ManyBody.ClusterExpansion.clusterProductForm` there, with coefficients that depend on all sites
near a site, and `LGT.PEPS.gpeps_eq_clusterSum` for states.
-/

open Finset

noncomputable section

namespace ManyBody

variable {S B Λ : Type*} {X Y : S → Type*}

/-- The set `R` of sites is connected by the bonds that have all their ends in `R`: from every
nonempty proper subset such a bond leads to the rest. -/
def IsBondConnected (inc : S → B → Prop) (R : Finset S) : Prop :=
  ∀ U ⊆ R, U.Nonempty → U ≠ R →
    ∃ b, (∀ s, inc s b → s ∈ R) ∧ (∃ s ∈ U, inc s b) ∧ ∃ s ∈ R, s ∉ U ∧ inc s b

open Classical in
/-- **The sum over the sets of polymers with disjoint regions**, with the matrices `a s` on the
sites outside. -/
def polymerMatrix [Fintype S] [DecidableEq S] [Fintype Λ] (R : Λ → Finset S)
    (a : ∀ s, Matrix (X s) (Y s) ℂ)
    (w : Λ → Matrix (∀ s, X s) (∀ s, Y s) ℂ) : Matrix (∀ s, X s) (∀ s, Y s) ℂ :=
  Matrix.of fun u v ↦ ∑ 𝒮 ∈ (univ : Finset (Finset Λ)).filter fun 𝒮 : Finset Λ ↦
      (𝒮 : Set Λ).PairwiseDisjoint R,
    (∏ s ∈ (𝒮.biUnion R)ᶜ, a s (u s) (v s)) * ∏ C ∈ 𝒮, w C u v

namespace PolymerNetwork

variable (X Y) in
/-- A polymer with states of its sites. -/
abbrev Label (R : Λ → Finset S) := Σ C : Λ, ((s : R C) → X s × Y s)

variable (X Y) in
/-- The labels of a bond: none, or a polymer that contains its ends. -/
abbrev BondLabel (inc : S → B → Prop) (R : Λ → Finset S) (b : B) :=
  Option {l : Label X Y R // ∀ s, inc s b → s ∈ R l.1}

variable {inc : S → B → Prop} {R : Λ → Finset S} {a : ∀ s, Matrix (X s) (Y s) ℂ}
  {w : Λ → Matrix (∀ s, X s) (∀ s, Y s) ℂ}

open Classical in
/-- The label of a bond at a site with the label `o`. -/
def toBond (inc : S → B → Prop) (b : B) : Option (Label X Y R) → BondLabel X Y inc R b
  | none => none
  | some l => if h : ∀ s, inc s b → s ∈ R l.1 then some ⟨l, h⟩ else none

theorem toBond_eq_some {b : B} {o : Option (Label X Y R)}
    {l : {l : Label X Y R // ∀ s, inc s b → s ∈ R l.1}} :
    toBond inc b o = some l ↔ o = some l.val := by
  classical
  rcases o with _ | l'
  · exact ⟨fun h ↦ absurd h.symm (Option.some_ne_none _), fun h ↦
      absurd h.symm (Option.some_ne_none _)⟩
  · unfold toBond
    dsimp only
    split_ifs with h
    · rw [Option.some_inj, Option.some_inj, Subtype.ext_iff]
    · refine ⟨fun h' ↦ by simp at h', fun h' ↦ absurd l.prop ?_⟩
      rw [← Option.some.inj h']
      exact h

open Classical in
/-- The matrix element of `w` at the states of a label. -/
def value (w : Λ → Matrix (∀ s, X s) (∀ s, Y s) ℂ) (l : Label X Y R) : ℂ :=
  if h : ∃ p : (∀ s, X s) × (∀ s, Y s), ∀ s : R l.1, l.2 s = (p.1 s, p.2 s) then
    w l.1 h.choose.1 h.choose.2 else 0

open Classical in
/-- The weight of a site with a given label. One site of a polymer carries the matrix element. -/
def weight (a : ∀ s, Matrix (X s) (Y s) ℂ) (w : Λ → Matrix (∀ s, X s) (∀ s, Y s) ℂ)
    (root : Λ → S) (s : S) (x : X s) (y : Y s) : Option (Label X Y R) → ℂ
  | none => a s x y
  | some l => if h : s ∈ R l.1 then
      if l.2 ⟨s, h⟩ = (x, y) then if s = root l.1 then value w l else 1 else 0 else 0

/-- The labels of the bonds at `s` are those of the label `o` of the site. -/
def IsCompatible (inc : S → B → Prop) (s : S) (i : (b : B) → BondLabel X Y inc R b)
    (o : Option (Label X Y R)) : Prop :=
  ∀ b, inc s b → i b = toBond inc b o

open Classical in
/-- The tensor of a site. -/
def tensor [Fintype Λ] [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)] (inc : S → B → Prop) (a : ∀ s,
    Matrix (X s) (Y s) ℂ)
    (w : Λ → Matrix (∀ s, X s) (∀ s, Y s) ℂ) (root : Λ → S) (s : S)
    (i : (b : B) → BondLabel X Y inc R b) : Matrix (X s) (Y s) ℂ :=
  Matrix.of fun x y ↦ ∑ o : Option (Label X Y R),
    if IsCompatible inc s i o then weight a w root s x y o else 0

/-- The label of a polymer in given configurations. -/
def labelOf (R : Λ → Finset S) (u : ∀ s, X s) (v : ∀ s, Y s) (C : Λ) : Label X Y R :=
  ⟨C, fun s ↦ (u s, v s)⟩

theorem value_labelOf
    (hw : ∀ C u u' v v', (∀ s ∈ R C, u s = u' s) → (∀ s ∈ R C, v s = v' s) → w C u v = w C u' v')
    (u : ∀ s, X s) (v : ∀ s, Y s) (C : Λ) : value w (labelOf R u v C) = w C u v := by
  classical
  have h : ∃ p : (∀ s, X s) × (∀ s, Y s), ∀ s : R C, (labelOf R u v C).2 s = (p.1 s, p.2 s) :=
    ⟨(u, v), fun _ ↦ rfl⟩
  refine (dite_eq_left h).trans ?_
  exact hw C _ _ _ _ (fun s hs ↦ (congrArg Prod.fst (h.choose_spec ⟨s, hs⟩)).symm)
    fun s hs ↦ (congrArg Prod.snd (h.choose_spec ⟨s, hs⟩)).symm

/-- The labels of the sites that contribute at the configurations `u`, `v`. -/
def IsAssignment (R : Λ → Finset S) (u : ∀ s, X s) (v : ∀ s, Y s)
    (o : S → Option (Label X Y R)) : Prop :=
  ∀ s l, o s = some l → s ∈ R l.1 ∧ l = labelOf R u v l.1 ∧ ∀ s' ∈ R l.1, o s' = some l

open Classical in
/-- The labels of the sites of a family of polymers. -/
def assignment (R : Λ → Finset S) (u : ∀ s, X s) (v : ∀ s, Y s) (𝒮 : Finset Λ) (s : S) :
    Option (Label X Y R) :=
  if h : ∃ C ∈ 𝒮, s ∈ R C then some (labelOf R u v h.choose) else none

theorem assignment_of_mem {u : ∀ s, X s} {v : ∀ s, Y s} {𝒮 : Finset Λ}
    (h𝒮 : (𝒮 : Set Λ).PairwiseDisjoint R) {C : Λ} (hC : C ∈ 𝒮) {s : S} (hs : s ∈ R C) :
    assignment R u v 𝒮 s = some (labelOf R u v C) := by
  classical
  have h : ∃ C ∈ 𝒮, s ∈ R C := ⟨C, hC, hs⟩
  rw [assignment, dite_eq_left h]
  by_contra hne
  exact disjoint_left.1 (h𝒮 h.choose_spec.1 hC fun h' ↦ hne (by rw [h'])) h.choose_spec.2 hs

theorem assignment_eq_some {u : ∀ s, X s} {v : ∀ s, Y s} {𝒮 : Finset Λ} {s : S}
    {l : Label X Y R} (h : assignment R u v 𝒮 s = some l) :
    l.1 ∈ 𝒮 ∧ s ∈ R l.1 ∧ l = labelOf R u v l.1 := by
  classical
  unfold assignment at h
  split_ifs at h with hex
  obtain rfl := Option.some.inj h
  exact ⟨hex.choose_spec.1, hex.choose_spec.2, rfl⟩

theorem isAssignment_assignment {u : ∀ s, X s} {v : ∀ s, Y s} {𝒮 : Finset Λ}
    (h𝒮 : (𝒮 : Set Λ).PairwiseDisjoint R) : IsAssignment R u v (assignment R u v 𝒮) := by
  intro s l h
  obtain ⟨h1, h2, h3⟩ := assignment_eq_some h
  exact ⟨h2, h3, fun s' hs' ↦ by rw [assignment_of_mem h𝒮 h1 hs', ← h3]⟩

open Classical in
/-- The polymers of the labels of the sites. -/
def polymersOf [Fintype Λ] (o : S → Option (Label X Y R)) : Finset Λ := {C | ∃ s l, o s = some l
    ∧ l.1 = C}

theorem mem_polymersOf [Fintype Λ] {u : ∀ s, X s} {v : ∀ s, Y s} {o : S → Option (Label X Y R)}
    (ho : IsAssignment R u v o) {C : Λ} :
    C ∈ polymersOf o ↔ ∃ s, o s = some (labelOf R u v C) := by
  classical
  rw [polymersOf, mem_filter, and_iff_right (mem_univ _)]
  constructor
  · rintro ⟨s, l, h, rfl⟩
    exact ⟨s, by rw [h, ← (ho s l h).2.1]⟩
  · rintro ⟨s, h⟩
    exact ⟨s, _, h, rfl⟩

theorem pairwiseDisjoint_polymersOf [Fintype Λ] {u : ∀ s, X s} {v : ∀ s, Y s} {o : S → Option
    (Label X Y R)}
    (ho : IsAssignment R u v o) : (polymersOf o : Set Λ).PairwiseDisjoint R := by
  intro C hC C' hC' hne
  obtain ⟨s, hs⟩ := (mem_polymersOf ho).1 hC
  obtain ⟨s', hs'⟩ := (mem_polymersOf ho).1 hC'
  refine disjoint_left.2 fun x hx hx' ↦ hne ?_
  exact congrArg Sigma.fst (Option.some.inj
    (((ho s _ hs).2.2 x hx).symm.trans ((ho s' _ hs').2.2 x hx')))

theorem assignment_polymersOf [Fintype Λ] {u : ∀ s, X s} {v : ∀ s, Y s} {o : S → Option
    (Label X Y R)}
    (ho : IsAssignment R u v o) : assignment R u v (polymersOf o) = o := by
  classical
  funext s
  rcases h : o s with _ | l
  · rcases h' : assignment R u v (polymersOf o) s with _ | l
    · rfl
    obtain ⟨h1, h2, -⟩ := assignment_eq_some h'
    obtain ⟨s', hs'⟩ := (mem_polymersOf ho).1 h1
    rw [(ho s' _ hs').2.2 s h2] at h
    exact absurd h (Option.some_ne_none _)
  · obtain ⟨h1, h2, -⟩ := ho s l h
    rw [assignment_of_mem (pairwiseDisjoint_polymersOf ho)
      ((mem_polymersOf ho).2 ⟨s, by rw [h, ← h2]⟩) h1, ← h2]

theorem polymersOf_assignment [Fintype Λ] {u : ∀ s, X s} {v : ∀ s, Y s} {𝒮 : Finset Λ}
    (hR : ∀ C, (R C).Nonempty) (h𝒮 : (𝒮 : Set Λ).PairwiseDisjoint R) :
    polymersOf (assignment R u v 𝒮) = 𝒮 := by
  ext C
  rw [mem_polymersOf (isAssignment_assignment h𝒮)]
  constructor
  · rintro ⟨s, h⟩
    exact (assignment_eq_some h).1
  · intro h
    obtain ⟨s, hs⟩ := hR C
    exact ⟨s, assignment_of_mem h𝒮 h hs⟩

/-- The labels of the bonds of an assignment. -/
theorem IsAssignment.exists_bonds (hinc : ∀ b, ∃ s, inc s b) {u : ∀ s, X s} {v : ∀ s, Y s}
    {o : S → Option (Label X Y R)} (ho : IsAssignment R u v o) :
    ∃ i : (b : B) → BondLabel X Y inc R b, ∀ s, IsCompatible inc s i (o s) := by
  have key : ∀ (b : B) (s s' : S), inc s b → inc s' b →
      ∀ l, toBond inc b (o s) = some l → toBond inc b (o s') = some l := by
    intro b s s' _ hs' l h
    rw [toBond_eq_some] at h ⊢
    exact (ho s _ h).2.2 s' (l.prop s' hs')
  refine ⟨fun b ↦ toBond inc b (o (hinc b).choose), fun s b hs ↦ ?_⟩
  rcases h : toBond inc b (o s) with _ | l
  · rcases h' : toBond inc b (o (hinc b).choose) with _ | l
    · exact h'
    · rw [key b _ s (hinc b).choose_spec hs l h'] at h
      exact absurd h (Option.some_ne_none _)
  · exact key b s _ hs (hinc b).choose_spec l h

/-- Labels of the sites with compatible bonds and a weight that is not zero. -/
theorem isAssignment_of_ne_zero [Fintype S] {root : Λ → S} (hconn : ∀ C, IsBondConnected inc (R C))
    {u : ∀ s, X s} {v : ∀ s, Y s} {o : S → Option (Label X Y R)}
    {i : (b : B) → BondLabel X Y inc R b} (hi : ∀ s, IsCompatible inc s i (o s))
    (h0 : ∏ s, weight a w root s (u s) (v s) (o s) ≠ 0) : IsAssignment R u v o := by
  classical
  have h1 : ∀ s l, o s = some l → ∃ h : s ∈ R l.1, l.2 ⟨s, h⟩ = (u s, v s) := by
    intro s l h
    have h2 := prod_ne_zero_iff.1 h0 s (mem_univ s)
    rw [h] at h2
    simp only [weight] at h2
    split_ifs at h2 with h3 h4 h5
    exacts [⟨h3, h4⟩, ⟨h3, h4⟩, (h2 rfl).elim, (h2 rfl).elim]
  intro s l h
  have hall : ∀ s' ∈ R l.1, o s' = some l := by
    by_contra hn
    push Not at hn
    obtain ⟨t, ht, hto⟩ := hn
    obtain ⟨b, hb, ⟨s₁, hs₁, hb₁⟩, s₂, hs₂, hs₂', hb₂⟩ := hconn l.1 {s' ∈ R l.1 | o s' = some l}
      (filter_subset _ _) ⟨s, mem_filter.2 ⟨(h1 s l h).1, h⟩⟩
      fun h' ↦ hto (mem_filter.1 (h'.symm ▸ ht : t ∈ {s' ∈ R l.1 | o s' = some l})).2
    have h2 : toBond inc b (o s₁) = some ⟨l, hb⟩ := toBond_eq_some.2 (mem_filter.1 hs₁).2
    rw [← hi s₁ b hb₁, hi s₂ b hb₂, toBond_eq_some] at h2
    exact hs₂' (mem_filter.2 ⟨hs₂, h2⟩)
  refine ⟨(h1 s l h).1, Sigma.ext rfl (heq_of_eq (funext fun s' ↦ ?_)), hall⟩
  exact (h1 s' l (hall s' s'.prop)).2

/-- The weight of a family of polymers. -/
theorem prod_weight_assignment [Fintype S] [DecidableEq S] {root : Λ → S}
    (hroot : ∀ C, root C ∈ R C)
    (hw : ∀ C u u' v v', (∀ s ∈ R C, u s = u' s) → (∀ s ∈ R C, v s = v' s) → w C u v = w C u' v')
    (u : ∀ s, X s) (v : ∀ s, Y s) {𝒮 : Finset Λ} (h𝒮 : (𝒮 : Set Λ).PairwiseDisjoint R) :
    ∏ s, weight a w root s (u s) (v s) (assignment R u v 𝒮 s) =
      (∏ s ∈ (𝒮.biUnion R)ᶜ, a s (u s) (v s)) * ∏ C ∈ 𝒮, w C u v := by
  classical
  rw [← Finset.prod_mul_prod_compl (𝒮.biUnion R), mul_comm]
  congr 1
  · refine prod_congr rfl fun s hs ↦ ?_
    have h : assignment R u v 𝒮 s = none := by
      rcases h : assignment R u v 𝒮 s with _ | l
      · rfl
      · obtain ⟨h1, h2, -⟩ := assignment_eq_some h
        exact absurd (mem_biUnion.2 ⟨_, h1, h2⟩) (mem_compl.1 hs)
    rw [h, weight]
  · rw [Finset.prod_biUnion h𝒮]
    refine prod_congr rfl fun C hC ↦ ?_
    have h : ∀ s ∈ R C, weight a w root s (u s) (v s) (assignment R u v 𝒮 s) =
        if s = root C then w C u v else 1 := by
      intro s hs
      rw [assignment_of_mem h𝒮 hC hs, ← value_labelOf hw u v C]
      have h1 : s ∈ R (labelOf R u v C).1 := hs
      have h2 : (labelOf R u v C).2 ⟨s, h1⟩ = (u s, v s) := rfl
      simp only [weight, h1, h2, dite_true, ite_true]
      by_cases h3 : s = root C
      · rw [ite_eq_left h3]
        exact ite_eq_left h3
      · rw [ite_eq_right h3]
        exact ite_eq_right h3
    rw [prod_congr rfl h, prod_ite_eq' (R C), ite_eq_left (hroot C)]

end PolymerNetwork

open PolymerNetwork

/-- **A sum over sets of disjoint polymers is a tensor network.** The bond dimension at `b` is one
plus the number of the polymers around `b`, each with all states of its sites. -/
theorem hasOperatorNetwork_polymerMatrix [Fintype S] [hS : DecidableEq S] [Fintype B]
    [DecidableEq B] [Fintype Λ] [∀ s, Fintype (X s)] [∀ s, Fintype (Y s)]
    {inc : S → B → Prop} (hinc : ∀ b, ∃ s, inc s b) {R : Λ → Finset S} (hR : ∀ C, (R C).Nonempty)
    (hconn : ∀ C, IsBondConnected inc (R C)) (a : ∀ s, Matrix (X s) (Y s) ℂ)
    {w : Λ → Matrix (∀ s, X s) (∀ s, Y s) ℂ}
    (hw : ∀ C u u' v v', (∀ s ∈ R C, u s = u' s) → (∀ s ∈ R C, v s = v' s) →
      w C u v = w C u' v') :
    open Classical in
    HasOperatorNetwork inc (fun b ↦ 1 + ∑ C with ∀ s, inc s b → s ∈ R C,
      ∏ s ∈ R C, Fintype.card (X s) * Fintype.card (Y s)) (polymerMatrix R a w) := by
  classical
  obtain rfl : hS = fun a b ↦ Classical.propDecidable (a = b) := Subsingleton.elim _ _
  set root : Λ → S := fun C ↦ (hR C).choose
  have hroot : ∀ C, root C ∈ R C := fun C ↦ (hR C).choose_spec
  have key := hasOperatorNetwork_of_fintype (inc := inc) (I := BondLabel X Y inc R)
    (ρ := polymerMatrix R a w) (tensor inc a w root)
    (fun s i j hij ↦ by
      ext x y
      simp only [tensor, Matrix.of_apply]
      refine sum_congr rfl fun o _ ↦ if_congr (forall₂_congr fun b hb ↦ by rw [hij b hb]) rfl rfl)
    fun u v ↦ by
      simp only [tensor, Matrix.of_apply, Finset.prod_univ_sum, Fintype.piFinset_univ]
      rw [Finset.sum_comm]
      have h1 : ∀ o : S → Option (Label X Y R),
          (∑ i : (b : B) → BondLabel X Y inc R b, ∏ s,
            if IsCompatible inc s i (o s) then
              weight a w root s (u s) (v s) (o s) else 0) =
            if IsAssignment R u v o then ∏ s, weight a w root s (u s) (v s) (o s) else 0 := by
        intro o
        have h2 : ∀ i : (b : B) → BondLabel X Y inc R b, (∏ s,
            if IsCompatible inc s i (o s) then
              weight a w root s (u s) (v s) (o s) else 0) =
            if ∀ s, IsCompatible inc s i (o s) then
              ∏ s, weight a w root s (u s) (v s) (o s) else 0 := by
          intro i
          split_ifs with h
          · exact prod_congr rfl fun s _ ↦ ite_eq_left (h s)
          · push Not at h
            obtain ⟨s, hs⟩ := h
            exact prod_eq_zero (mem_univ s) (ite_eq_right hs)
        rw [sum_congr rfl fun i _ ↦ h2 i]
        by_cases ho : IsAssignment R u v o
        · obtain ⟨i, hi⟩ := ho.exists_bonds (inc := inc) hinc
          rw [ite_eq_left ho, sum_eq_single i, ite_eq_left hi]
          · intro j _ hj
            refine ite_eq_right fun h ↦ hj (funext fun b ↦ ?_)
            obtain ⟨s, hs⟩ := hinc b
            rw [h s b hs, hi s b hs]
          · exact fun h ↦ absurd (mem_univ _) h
        · rw [ite_eq_right ho]
          refine sum_eq_zero fun i _ ↦ ?_
          split_ifs with h
          · by_contra h0
            exact ho (isAssignment_of_ne_zero hconn h h0)
          · rfl
      rw [sum_congr rfl fun o _ ↦ h1 o, ← sum_filter, polymerMatrix, Matrix.of_apply]
      refine sum_nbij' (assignment R u v) polymersOf ?_ ?_ ?_ ?_ ?_
      · exact fun 𝒮 h ↦ mem_filter.2 ⟨mem_univ _, isAssignment_assignment (mem_filter.1 h).2⟩
      · exact fun o h ↦ mem_filter.2 ⟨mem_univ _, pairwiseDisjoint_polymersOf (mem_filter.1 h).2⟩
      · exact fun 𝒮 h ↦ polymersOf_assignment hR (mem_filter.1 h).2
      · exact fun o h ↦ assignment_polymersOf (mem_filter.1 h).2
      · intro 𝒮 h
        have h3 := prod_weight_assignment (a := a) hroot hw u v (mem_filter.1 h).2
        exact h3.symm
  have hcard : ∀ b, Fintype.card (BondLabel X Y inc R b) =
      1 + ∑ C with ∀ s, inc s b → s ∈ R C,
        ∏ s ∈ R C, Fintype.card (X s) * Fintype.card (Y s) := by
    intro b
    rw [Fintype.card_option, add_comm, Fintype.card_subtype]
    congr 1
    rw [card_eq_sum_ones, sum_filter, Fintype.sum_sigma, sum_filter]
    refine sum_congr rfl fun C _ ↦ ?_
    split_ifs with h
    · rw [sum_const, smul_eq_mul, mul_one, card_univ, Fintype.card_pi, ← prod_coe_sort (R C)
        fun s ↦ Fintype.card (X s) * Fintype.card (Y s)]
      exact prod_congr rfl fun s _ ↦ Fintype.card_prod _ _
    · simp
  simpa only [hcard] using key

/-- **An operator that acts on a connected set `R` of sites** is a tensor network whose bond
dimension is one at every bond with an end outside `R`. -/
theorem hasOperatorNetwork_of_local [Fintype S] [Fintype B] [DecidableEq B]
    [∀ s, Fintype (X s)] {inc : S → B → Prop} (hinc : ∀ b, ∃ s, inc s b) {R : Finset S}
    (hR : R.Nonempty) (hconn : IsBondConnected inc R) {O : Matrix (∀ s, X s) (∀ s, X s) ℂ}
    (h0 : ∀ u v, ∀ s ∉ R, u s ≠ v s → O u v = 0)
    (hO : ∀ u u' v v', (∀ s ∈ R, u s = u' s) → (∀ s ∈ R, v s = v' s) → (∀ s ∉ R, u s = v s) →
      (∀ s ∉ R, u' s = v' s) → O u v = O u' v') :
    open Classical in
    HasOperatorNetwork inc (fun b ↦ if ∀ s, inc s b → s ∈ R then
      1 + ∏ s ∈ R, Fintype.card (X s) * Fintype.card (X s) else 1) O := by
  classical
  set w : Unit → Matrix (∀ s, X s) (∀ s, X s) ℂ := fun _ ↦ Matrix.of fun u v ↦
    O u (fun s ↦ if s ∈ R then v s else u s) - ∏ s ∈ R, if u s = v s then 1 else 0 with hw
  have h := hasOperatorNetwork_polymerMatrix (inc := inc) hinc (R := fun _ : Unit ↦ R)
    (fun _ ↦ hR) (fun _ ↦ hconn) (fun s ↦ (1 : Matrix (X s) (X s) ℂ)) (w := w)
    (fun _ u u' v v' hu hv ↦ by
      simp only [hw, Matrix.of_apply]
      congr 1
      · refine hO _ _ _ _ hu (fun s hs ↦ by simp [hs, hv s hs]) (fun s hs ↦ by simp [hs])
          fun s hs ↦ by simp [hs]
      · exact prod_congr rfl fun s hs ↦ by rw [hu s hs, hv s hs])
  convert h using 1
  · funext b
    split_ifs with hb
    · rw [filter_true_of_mem fun _ _ ↦ hb]
      simp
    · rw [filter_false_of_mem fun _ _ ↦ hb]
      simp
  · ext u v
    have h1 : ((univ : Finset (Finset Unit)).filter fun 𝒮 : Finset Unit ↦
        (𝒮 : Set Unit).PairwiseDisjoint fun _ ↦ R) = {∅, {()}} := by
      ext 𝒮
      have : 𝒮 = ∅ ∨ 𝒮 = {()} := by
        rcases 𝒮.eq_empty_or_nonempty with h | ⟨x, hx⟩
        · exact .inl h
        · exact .inr (eq_singleton_iff_unique_mem.2 ⟨hx, fun _ _ ↦ rfl⟩)
      rcases this with rfl | rfl <;> simp
    rw [polymerMatrix, Matrix.of_apply, h1, sum_pair (by simp)]
    simp only [biUnion_empty, compl_empty, prod_empty, mul_one, singleton_biUnion, prod_singleton,
      Matrix.one_apply, hw, Matrix.of_apply]
    rw [mul_sub, mul_comm (∏ s ∈ Rᶜ, _) (∏ s ∈ R, _), Finset.prod_mul_prod_compl, add_sub_cancel]
    by_cases hoff : ∀ s ∉ R, u s = v s
    · rw [prod_eq_one fun s hs ↦ ite_eq_left (hoff s (mem_compl.1 hs)), one_mul]
      congr 1
      funext s
      split_ifs with hs
      exacts [rfl, (hoff s hs).symm]
    · push Not at hoff
      obtain ⟨s, hs, hne⟩ := hoff
      rw [h0 u v s hs hne, prod_eq_zero (mem_compl.2 hs) (ite_eq_right hne), zero_mul]

end ManyBody

end
