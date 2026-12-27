/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClusterLinking
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel

/-!
# Chains on a graph with coefficients in any abelian group

A graph with the edges `i ∈ ι` from `a i` to `b i`, and an abelian group `A`. A chain is a function
`ι → A`; it is paired with an integer function `g` on the vertices by
`Σ_i (g(b i) - g(a i)) c_i`, and it is a cycle if all these sums vanish.

* `LGT.GroupChains.cut_mem_cycles`: the part of a cycle on a part of the graph without a common
  vertex with the rest is a cycle.
* `LGT.GroupChains.exists_chain_of_sum_eq_zero`: **a function on a connected set of vertices with
  the sum zero is the boundary of a chain in this set.**
* `LGT.GroupChains.cycles_attached_le`: clusters that are attached to a set of edges.
* `LGT.GroupChains.cycles_eq_bot`: **a graph without cycles modulo two has no cycle with
  coefficients in any abelian group, except zero.**

`LGTLean/Net/ClusterLinking.lean` has the first three over a field, where the chains are vector
spaces; here they are groups. The statements mention no gauge theory; the file moves to QICLean.
-/

open Finset

set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT

namespace GroupChains

open Linking (ends Joined)

variable {A : Type*} [AddCommGroup A] {ι X : Type*}

/-! ### Functions on a set -/

variable (A) in
/-- The chains that vanish outside `E`. -/
def supportedOn (E : Set ι) : AddSubgroup (ι → A) where
  carrier := {f | ∀ i, i ∉ E → f i = 0}
  zero_mem' _ _ := rfl
  add_mem' hf hg i hi := by rw [Pi.add_apply, hf i hi, hg i hi, add_zero]
  neg_mem' hf i hi := by rw [Pi.neg_apply, hf i hi, neg_zero]

theorem mem_supportedOn {E : Set ι} {f : ι → A} :
    f ∈ supportedOn A E ↔ ∀ i, i ∉ E → f i = 0 := Iff.rfl

theorem supportedOn_mono {E F : Set ι} (h : E ⊆ F) : supportedOn A E ≤ supportedOn A F :=
  fun _ hf i hi ↦ hf i fun g ↦ hi (h g)

open Classical in
/-- The part of a chain on a set. -/
def cut (E : Set ι) (f : ι → A) (i : ι) : A := if i ∈ E then f i else 0

theorem cut_of_mem {E : Set ι} (f : ι → A) {i : ι} (h : i ∈ E) : cut E f i = f i := ite_eq_left h

theorem cut_of_notMem {E : Set ι} (f : ι → A) {i : ι} (h : i ∉ E) : cut E f i = 0 :=
  ite_eq_right h

theorem cut_mem (E : Set ι) (f : ι → A) : cut E f ∈ supportedOn A E := fun _ hi ↦
  cut_of_notMem f hi

theorem cut_add_cut {E F : Set ι} (h : Disjoint E F) {f : ι → A}
    (hf : f ∈ supportedOn A (E ∪ F)) : cut E f + cut F f = f := by
  funext i
  rw [Pi.add_apply]
  by_cases hA : i ∈ E
  · rw [cut_of_mem f hA, cut_of_notMem f (Set.disjoint_left.1 h hA), add_zero]
  · by_cases hB : i ∈ F
    · rw [cut_of_notMem f hA, cut_of_mem f hB, zero_add]
    · rw [cut_of_notMem f hA, cut_of_notMem f hB, add_zero, hf i fun g ↦ g.elim hA hB]

/-! ### Cycles -/

variable [Fintype ι] (a b : ι → X)

/-- The pairing of the boundary of a chain with an integer function on the vertices. -/
def pairing (g : X → ℤ) : (ι → A) →+ A where
  toFun c := ∑ i, (g (b i) - g (a i)) • c i
  map_zero' := by simp
  map_add' c c' := by simp only [Pi.add_apply, smul_add, sum_add_distrib]

theorem pairing_apply (g : X → ℤ) (c : ι → A) :
    pairing a b g c = ∑ i, (g (b i) - g (a i)) • c i := rfl

variable (A) in
/-- The cycles of the graph with the edges in `E`. -/
def cycles (E : Set ι) : AddSubgroup (ι → A) where
  carrier := {c | c ∈ supportedOn A E ∧ ∀ g : X → ℤ, pairing a b g c = 0}
  zero_mem' := ⟨zero_mem _, fun _ ↦ map_zero _⟩
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun g ↦ by rw [map_add, h.2, h'.2, add_zero]⟩
  neg_mem' h := ⟨neg_mem h.1, fun g ↦ by rw [map_neg, h.2, neg_zero]⟩

theorem mem_cycles {E : Set ι} {c : ι → A} : c ∈ cycles A a b E ↔
    c ∈ supportedOn A E ∧ ∀ g : X → ℤ, pairing a b g c = 0 := Iff.rfl

theorem cycles_mono {E F : Set ι} (h : E ⊆ F) : cycles A a b E ≤ cycles A a b F :=
  fun _ hc ↦ ⟨supportedOn_mono h hc.1, hc.2⟩

/-- **A cycle in two parts without a common vertex** is a sum of cycles in the parts. -/
theorem cut_mem_cycles {E F : Set ι} (hV : Disjoint (ends a b E) (ends a b F)) {c : ι → A}
    (hc : c ∈ cycles A a b (E ∪ F)) : cut E c ∈ cycles A a b E := by
  classical
  refine ⟨cut_mem E c, fun g ↦ ?_⟩
  have h1 := hc.2 fun x ↦ if x ∈ ends a b E then g x else 0
  rw [← h1]
  refine sum_congr rfl fun i _ ↦ ?_
  beta_reduce
  by_cases hA : i ∈ E
  · rw [cut_of_mem c hA, ite_eq_left ⟨i, hA, .inr rfl⟩, ite_eq_left ⟨i, hA, .inl rfl⟩]
  · rw [cut_of_notMem c hA, smul_zero]
    by_cases hB : i ∈ F
    · rw [ite_eq_right fun h ↦ Set.disjoint_left.1 hV h ⟨i, hB, .inr rfl⟩,
        ite_eq_right fun h ↦ Set.disjoint_left.1 hV h ⟨i, hB, .inl rfl⟩, sub_self, zero_smul]
    · rw [hc.1 i fun h ↦ h.elim hA hB, smul_zero]

/-! ### Chains with a given boundary -/

omit [Fintype ι] in
theorem single_mem_supportedOn [DecidableEq ι] {F : Set ι} {i : ι} (hi : i ∈ F) (u : A) :
    Pi.single i u ∈ supportedOn A F := fun j hj ↦
  Pi.single_eq_of_ne (fun g ↦ hj (by rwa [g])) _

theorem pairing_single [DecidableEq ι] (g : X → ℤ) (i : ι) (u : A) :
    pairing a b g (Pi.single i u) = (g (b i) - g (a i)) • u := by
  rw [pairing_apply, sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, smul_zero])
    fun h ↦ (h (mem_univ i)).elim, Pi.single_eq_same]

/-- A path carries every coefficient. -/
theorem exists_path_chain {F : Set ι} {x y : X} (h : Relation.ReflTransGen (Joined a b F) x y)
    (u : A) : ∃ p ∈ supportedOn A F, ∀ g : X → ℤ, pairing a b g p = (g y - g x) • u := by
  classical
  induction h with
  | refl => exact ⟨0, zero_mem _, fun g ↦ by rw [map_zero, sub_self, zero_smul]⟩
  | tail _ h ih =>
    obtain ⟨p, hp, h1⟩ := ih
    obtain ⟨i, hi, h2⟩ := h
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨p + Pi.single i u, add_mem hp (single_mem_supportedOn hi u), fun g ↦ ?_⟩
      rw [map_add, h1, pairing_single, ← add_smul]
      congr 1
      ring
    · refine ⟨p + Pi.single i (-u), add_mem hp (single_mem_supportedOn hi _), fun g ↦ ?_⟩
      rw [map_add, h1, pairing_single, smul_neg, ← neg_smul, ← add_smul]
      congr 1
      ring

/-- **A chain of points with the sum zero in a connected set** is a boundary. -/
theorem exists_chain_of_sum_eq_zero [Fintype X] {F : Set ι} {Y : Set X}
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, Relation.ReflTransGen (Joined a b F) x y) {β : X → A}
    (hβ : ∀ x, x ∉ Y → β x = 0) (h0 : ∑ x, β x = 0) :
    ∃ e ∈ supportedOn A F, ∀ g : X → ℤ, pairing a b g e = ∑ x, g x • β x := by
  classical
  rcases Y.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · refine ⟨0, zero_mem _, fun g ↦ ?_⟩
    rw [map_zero, sum_eq_zero fun y _ ↦ by rw [hβ y (Set.notMem_empty y), smul_zero]]
  have h1 : ∀ y, ∃ p ∈ supportedOn A F, ∀ g : X → ℤ, pairing a b g p = (g y - g x) • β y :=
    fun y ↦ by
      by_cases hy : y ∈ Y
      · exact exists_path_chain a b (hY x hx y hy) (β y)
      · exact ⟨0, zero_mem _, fun g ↦ by rw [map_zero, hβ y hy, smul_zero]⟩
  choose p hp hpy using h1
  refine ⟨∑ y, p y, AddSubgroup.sum_mem _ fun y _ ↦ hp y, fun g ↦ ?_⟩
  rw [map_sum, sum_congr rfl fun y _ ↦ hpy y g]
  simp only [sub_smul]
  rw [sum_sub_distrib, ← smul_sum, h0, smul_zero, sub_zero]

/-- The pairing in terms of the boundary. -/
theorem pairing_eq_sum [Fintype X] [DecidableEq X] (g : X → ℤ) (c : ι → A) :
    pairing a b g c = ∑ x, g x • pairing a b (Pi.single x (1 : ℤ)) c := by
  simp only [pairing_apply, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  have h1 : ∀ y : X, ∑ x, g x * (Pi.single x (1 : ℤ) : X → ℤ) y = g y := fun y ↦ by
    simp [Pi.single_apply]
  simp only [smul_smul, mul_sub]
  rw [← sum_smul, sum_sub_distrib, h1, h1]

/-- **A chain with its boundary in a connected set** has the same boundary as a chain in this
set. -/
theorem exists_chain_eq_boundary [Fintype X] {F : Set ι} {Y : Set X}
    (hY : ∀ x ∈ Y, ∀ y ∈ Y, Relation.ReflTransGen (Joined a b F) x y) {c : ι → A}
    (hc : ∀ g : X → ℤ, (∀ y ∈ Y, g y = 0) → pairing a b g c = 0) :
    ∃ e ∈ supportedOn A F, ∀ g : X → ℤ, pairing a b g e = pairing a b g c := by
  classical
  obtain ⟨e, he, h⟩ := exists_chain_of_sum_eq_zero a b hY
    (β := fun x ↦ pairing a b (Pi.single x (1 : ℤ)) c) (fun x hx ↦ hc _ fun y hy ↦
      Pi.single_eq_of_ne (fun g : y = x ↦ hx (g ▸ hy)) _) (by
        have h2 := pairing_eq_sum a b (fun _ ↦ 1) c
        simp only [one_smul] at h2
        rw [← h2, pairing_apply]
        simp)
  exact ⟨e, he, fun g ↦ (h g).trans (pairing_eq_sum a b g c).symm⟩

/-- **Attached clusters.** Let `E j` be sets of edges without common vertices, and let the vertices
that `E j` has in common with `B` be connected in `B ∩ D j`, where `D j` contains `E j`. Then a
cycle in the union of `B` and of the sets `E j` is a sum of cycles in `B` and in the sets `D j`. -/
theorem cycles_attached_le [Fintype X] {κ : Type*} (J : Finset κ) (B : Set ι) {E D : κ → Set ι}
    (hE : ∀ j ∈ J, E j ⊆ D j)
    (hd : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (ends a b (E i)) (ends a b (E j)))
    (hB : ∀ j ∈ J, ∀ x ∈ ends a b B ∩ ends a b (E j), ∀ y ∈ ends a b B ∩ ends a b (E j),
      Relation.ReflTransGen (Joined a b (B ∩ D j)) x y) :
    cycles A a b (B ∪ ⋃ j ∈ J, E j) ≤ cycles A a b B ⊔ ⨆ j ∈ J, cycles A a b (D j) := by
  classical
  induction J using Finset.induction_on with
  | empty => exact (cycles_mono a b (by simp)).trans le_sup_left
  | insert i J _ ih =>
    intro c hc
    have hJ : ∀ j ∈ J, j ∈ insert i J := fun j hj ↦ mem_insert_of_mem hj
    have ih := ih (fun j hj ↦ hE j (hJ j hj))
      (fun j hj j' hj' ↦ hd j (hJ j hj) j' (hJ j' hj')) fun j hj ↦ hB j (hJ j hj)
    have hi := mem_insert_self i J
    rw [mem_cycles] at hc
    -- the part on `E i` has its boundary in `B`
    have hcut : ∀ g : X → ℤ, (∀ y ∈ ends a b B ∩ ends a b (E i), g y = 0) →
        pairing a b g (cut (E i) c) = 0 := fun g hg ↦ by
      have h1 := hc.2 fun x ↦ if x ∈ ends a b (E i) then g x else 0
      rw [← h1]
      refine sum_congr rfl fun l _ ↦ ?_
      beta_reduce
      by_cases hl : l ∈ E i
      · rw [cut_of_mem c hl, ite_eq_left ⟨l, hl, .inr rfl⟩, ite_eq_left ⟨l, hl, .inl rfl⟩]
      · rw [cut_of_notMem c hl, smul_zero]
        by_cases hcl : c l = 0
        · rw [hcl, smul_zero]
        · have h2 : ∀ x, a l = x ∨ b l = x →
              (if x ∈ ends a b (E i) then g x else 0) = 0 := fun x hx ↦ by
            by_cases hxi : x ∈ ends a b (E i)
            · rw [ite_eq_left hxi]
              have h3 : l ∈ B ∪ ⋃ j ∈ insert i J, E j := by
                by_contra h
                exact hcl (hc.1 l h)
              rcases h3 with h3 | h3
              · exact hg x ⟨⟨l, h3, hx⟩, hxi⟩
              · simp only [Set.mem_iUnion] at h3
                obtain ⟨j, hj, hlj⟩ := h3
                have hij : i ≠ j := fun h ↦ hl (h ▸ hlj)
                exact (Set.disjoint_left.1 (hd i hi j hj hij) hxi ⟨l, hlj, hx⟩).elim
            · exact ite_eq_right hxi
          rw [h2 _ (.inl rfl), h2 _ (.inr rfl), sub_zero, zero_smul]
    obtain ⟨e, he, heq⟩ := exists_chain_eq_boundary a b (hB i hi) hcut
    have h1 : cut (E i) c - e ∈ cycles A a b (D i) := by
      refine (mem_cycles _ _).2 ⟨sub_mem (supportedOn_mono (hE i hi) (cut_mem _ _))
        (supportedOn_mono Set.inter_subset_right he), fun g ↦ ?_⟩
      rw [map_sub, heq, sub_self]
    have h2 : c - (cut (E i) c - e) ∈ cycles A a b (B ∪ ⋃ j ∈ J, E j) := by
      refine (mem_cycles _ _).2 ⟨fun l hl ↦ ?_, fun g ↦ ?_⟩
      · have h3 : e l = 0 := he l fun h ↦ hl (.inl h.1)
        rw [Pi.sub_apply, Pi.sub_apply, h3, sub_zero]
        by_cases hli : l ∈ E i
        · rw [cut_of_mem c hli, sub_self]
        · rw [cut_of_notMem c hli, sub_zero]
          refine hc.1 l fun h ↦ hl ?_
          refine h.imp id fun h ↦ ?_
          simp only [Set.mem_iUnion] at h ⊢
          obtain ⟨j, hj, hlj⟩ := h
          exact ⟨j, (mem_insert.1 hj).resolve_left fun g ↦ hli (g ▸ hlj), hlj⟩
      · rw [map_sub, hc.2, ((mem_cycles _ _).1 h1).2, sub_zero]
    rw [← sub_add_cancel c (cut (E i) c - e)]
    have h3 : ⨆ j ∈ J, cycles A a b (D j) ≤ ⨆ j ∈ insert i J, cycles A a b (D j) :=
      iSup₂_le fun j hj ↦ le_iSup₂_of_le j (hJ j hj) le_rfl
    have h4 : cycles A a b (D i) ≤ ⨆ j ∈ insert i J, cycles A a b (D j) :=
      le_iSup₂_of_le i hi le_rfl
    exact add_mem (sup_le_sup_left h3 _ (ih h2)) (AddSubgroup.mem_sup_right (h4 h1))

/-! ### Forests -/

/-- **A graph without a cycle modulo two** has no cycle, except zero, with coefficients in any
abelian group. -/
theorem cycles_eq_bot {E : Set ι} (hE : Linking.cycles (ZMod 2) a b E = ⊥) :
    cycles A a b E = ⊥ := by
  classical
  refine (AddSubgroup.eq_bot_iff_forall _).2 fun c hc ↦ funext fun i ↦ ?_
  by_cases hi : i ∈ E
  swap
  · exact hc.1 i hi
  -- the edge `i` is not in a closed path
  have h1 : ¬Relation.ReflTransGen (Joined a b (E \ {i})) (a i) (b i) := fun h ↦ by
    obtain ⟨p, hp, h2⟩ := Linking.exists_path_chain (k := ZMod 2) a b h
    have h3 : Pi.single i 1 - p ∈ Linking.cycles (ZMod 2) a b E := by
      refine (Linking.mem_cycles _ _).2 ⟨sub_mem (fun j hj ↦ Pi.single_eq_of_ne
        (fun g ↦ hj (by rwa [g])) _) (Linking.supportedOn_mono Set.sdiff_subset hp), fun g ↦ ?_⟩
      rw [dotProduct_sub, h2, dotProduct_single, mul_one, Linking.diff_apply, sub_self]
    rw [hE, Submodule.mem_bot] at h3
    have h4 := congrFun h3 i
    rw [Pi.sub_apply, Pi.single_eq_same, hp i fun h ↦ h.2 rfl, sub_zero] at h4
    exact one_ne_zero h4
  -- the vertices that are joined to its end without it
  have h2 := hc.2 fun x ↦ if Relation.ReflTransGen (Joined a b (E \ {i})) (a i) x then 0 else 1
  rw [pairing_apply, sum_eq_single i, ite_eq_right h1, ite_eq_left .refl, sub_zero, one_smul] at h2
  · exact h2
  · intro j _ hj
    by_cases hjE : j ∈ E
    · have h3 : Relation.ReflTransGen (Joined a b (E \ {i})) (a i) (a j) ↔
          Relation.ReflTransGen (Joined a b (E \ {i})) (a i) (b j) :=
        ⟨fun h ↦ h.tail ⟨j, ⟨hjE, hj⟩, .inl ⟨rfl, rfl⟩⟩,
          fun h ↦ h.tail ⟨j, ⟨hjE, hj⟩, .inr ⟨rfl, rfl⟩⟩⟩
      rw [if_congr h3 rfl rfl, sub_self, zero_smul]
    · rw [hc.1 j hjE, smul_zero]
  · exact fun h ↦ (h (mem_univ i)).elim

/-! ### The span of the open elements -/

/-- The chains that are the boundary of a chain on `P` plus a chain on `E`. -/
def openSpan {Q : Type*} (d : (Q → A) →+ (ι → A)) (P : Set Q) (E : Set ι) : AddSubgroup (ι → A) :=
  (supportedOn A P).map d ⊔ supportedOn A E

end GroupChains

end LGT
