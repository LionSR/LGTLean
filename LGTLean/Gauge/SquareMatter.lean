/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CellHistories
import LGTLean.Net.ThreePhaseShare
import Mathlib.Tactic.FinCases

/-!
# Links, vertices and squares: the energy inequality for cells made of squares

A finite graph with square plaquettes is given by `LGT.Squares`: each `p ∈ P` has four different
links and four different vertices, in a circle. The variables are the links and the vertices, with
values in a group `G`; those on the vertices are matter variables. The constraints are

* a plaquette is *flat*: its holonomy is one;
* a link `e` from `x` to `y` is *aligned*: `U_e U_y = U_x`.

Each of them determines any of its variables. More generally the values are in a set with two such
conditions and an involution for the reversed links (`LGT.SquareValues`), and each condition allows
at most `κ` values of each of its variables (`LGT.Squares.card_sat_le`). A group is the case
`κ = 1`. Another one are finitely many labels for the elements of a compact group, with the
conditions that the holonomy, or `U_e U_y U_x⁻¹`, is in a set that is invariant under conjugation
and inversion (`LGTLean/Models/PureGauge/GroupLabels.lean`). In this case a plaquette with four aligned links need not be flat. The *cells* are sets of
plaquettes that hang together (`LGT.Squares.Cells`), for example single plaquettes or the cubes of a
lattice. They have three kinds of good states: all links constant and no vertex; nothing constant;
all links and vertices constant.

`LGT.Squares.weight_mul_le`: **the energy inequality**, in the form that is used in
`LGTLean/Net/RunSum.lean`. Let each link be in `k` plaquettes and each vertex in `n`. Let a flat
plaquette have the weight `β`, an aligned link `η ^ k`, a link or vertex that is not in the set `S`
of the bound variables `A ^ k` or `B ^ n`. If `Λ` is at least `β B⁴`, `A⁴ B⁴` and `β η⁴`, then the
weight of a configuration is at most `Λ ^ #P · w ^ (-#costly cells)`, where `w ^ (4 N) ≤ β`,
`w ^ N ≤ B`, and `N` bounds the number of the cells with a given plaquette.

*Proof.* Each link gives `1/k` of its factor to each of its plaquettes, and each vertex `1/n`. For
one plaquette the inequality is `LGT.MatterCells.share_pow_le`. A costly cell contains a costly
plaquette, since the types of the links, and those of the vertices, agree in a plaquette that is not
costly, and so in the whole cell.
-/

open Finset Function

noncomputable section

namespace LGT

/-- **The values of links and matter variables**, with the conditions of a flat plaquette and of an
aligned link. -/
class SquareValues (X : Type*) where
  /-- The plaquette with the values `a` from corner 0 to 1, `b` from 1 to 2, `c` from 3 to 2 and `d`
  from 0 to 3 is flat. -/
  flat : X → X → X → X → Prop
  /-- The link with the value `a` and the matter variables `x` at its beginning and `y` at its end
  is aligned. -/
  aligned : X → X → X → Prop
  /-- The value of a reversed link. -/
  rev : X → X
  /-- A value with which all conditions hold. -/
  one : X
  rev_rev : ∀ a, rev (rev a) = a
  flat_first : ∀ a b c d, flat (rev a) d (rev c) b ↔ flat a b c d
  flat_second : ∀ a b c d, flat c (rev b) a (rev d) ↔ flat a b c d
  aligned_rev : ∀ a x y, aligned (rev a) y x ↔ aligned a x y
  flat_one : flat one one one one
  aligned_one : aligned one one one

instance (priority := 50) SquareValues.nonempty (X : Type*) [SquareValues X] : Nonempty X :=
  ⟨SquareValues.one⟩

/-- **The values in a group**: the holonomy is one, or `a y = x`. -/
instance (priority := 100) Group.squareValues (G : Type*) [Group G] : SquareValues G where
  flat a b c d := a * b = d * c
  aligned a x y := a * y = x
  rev a := a⁻¹
  one := 1
  rev_rev := inv_inv
  flat_first a b c d := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq, eq_comm]
  flat_second a b c d := by
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq, eq_comm]
  aligned_rev a x y := by rw [inv_mul_eq_iff_eq_mul, eq_comm]
  flat_one := rfl
  aligned_one := one_mul 1

open scoped Classical in
/-- **Each condition allows at most `κ` values of each of its variables** for given values of the
others. -/
structure SquareValues.IsBounded (X : Type*) [SquareValues X] [Fintype X] (κ : ℕ) : Prop where
  one_le : 1 ≤ κ
  flat_zero : ∀ b c d : X, #(univ.filter fun a ↦ flat a b c d) ≤ κ
  flat_one : ∀ a c d : X, #(univ.filter fun b ↦ flat a b c d) ≤ κ
  flat_two : ∀ a b d : X, #(univ.filter fun c ↦ flat a b c d) ≤ κ
  flat_three : ∀ a b c : X, #(univ.filter fun d ↦ flat a b c d) ≤ κ
  aligned_link : ∀ x y : X, #(univ.filter fun a ↦ aligned a x y) ≤ κ
  aligned_src : ∀ a y : X, #(univ.filter fun x ↦ aligned a x y) ≤ κ
  aligned_dst : ∀ a x : X, #(univ.filter fun y ↦ aligned a x y) ≤ κ

/-- In a group each condition determines each of its variables. -/
theorem SquareValues.isBounded_group (G : Type*) [Group G] [Fintype G] : IsBounded G 1 := by
  classical
  refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
    refine card_le_one.2 fun z hz z' hz' ↦ ?_ <;> replace hz := (mem_filter.1 hz).2 <;>
      replace hz' := (mem_filter.1 hz').2
  exacts [mul_right_cancel (hz.trans hz'.symm), mul_left_cancel (hz.trans hz'.symm),
    mul_left_cancel (hz.symm.trans hz'), mul_right_cancel (hz.symm.trans hz'),
    mul_right_cancel (hz.trans hz'.symm), hz.symm.trans hz', mul_left_cancel (hz.trans hz'.symm)]

/-- **A graph with square plaquettes.** The links of `p` go from corner 0 to 1, 1 to 2, 3 to 2 and
0 to 3. -/
structure Squares (V E P : Type*) where
  /-- The beginning of a link. -/
  src : E → V
  /-- The end of a link. -/
  dst : E → V
  /-- The links of a plaquette. -/
  link : P → Fin 4 → E
  /-- The corners of a plaquette. -/
  vert : P → Fin 4 → V
  src_ne_dst : ∀ e, src e ≠ dst e
  link_injective : ∀ p, Injective (link p)
  vert_injective : ∀ p, Injective (vert p)
  ends_zero : ∀ p, src (link p 0) = vert p 0 ∧ dst (link p 0) = vert p 1
  ends_one : ∀ p, src (link p 1) = vert p 1 ∧ dst (link p 1) = vert p 2
  ends_two : ∀ p, src (link p 2) = vert p 3 ∧ dst (link p 2) = vert p 2
  ends_three : ∀ p, src (link p 3) = vert p 0 ∧ dst (link p 3) = vert p 3

namespace Squares

variable {V E P G : Type*} [DecidableEq V] [DecidableEq E] (Q : Squares V E P) [SquareValues G]

/-! ### Constraints -/

/-- **A plaquette is flat.** -/
def Flat (p : P) (U : E ⊕ V → G) : Prop :=
  SquareValues.flat (U (.inl (Q.link p 0))) (U (.inl (Q.link p 1))) (U (.inl (Q.link p 2)))
    (U (.inl (Q.link p 3)))

/-- **A link is aligned** with the matter variables at its ends. -/
def Aligned (e : E) (U : E ⊕ V → G) : Prop :=
  SquareValues.aligned (U (.inl e)) (U (.inr (Q.src e))) (U (.inr (Q.dst e)))

omit [DecidableEq V] [DecidableEq E] in
/-- A plaquette is flat for the values in a group. -/
theorem flat_iff_mul {G : Type*} [Group G] {p : P} {U : E ⊕ V → G} : Q.Flat p U ↔
    U (.inl (Q.link p 0)) * U (.inl (Q.link p 1)) = U (.inl (Q.link p 3)) * U (.inl (Q.link p 2)) :=
  Iff.rfl

omit [DecidableEq V] [DecidableEq E] in
/-- A link is aligned for the values in a group. -/
theorem aligned_iff_mul {G : Type*} [Group G] {e : E} {U : E ⊕ V → G} :
    Q.Aligned e U ↔ U (.inl e) * U (.inr (Q.dst e)) = U (.inr (Q.src e)) := Iff.rfl

/-- The variables of a constraint: the links of a plaquette, or a link and its ends. -/
def bd : P ⊕ E → Finset (E ⊕ V)
  | .inl p => univ.image fun i ↦ .inl (Q.link p i)
  | .inr e => {.inl e, .inr (Q.src e), .inr (Q.dst e)}

/-- A constraint is satisfied. -/
def Sat : P ⊕ E → (E ⊕ V → G) → Prop
  | .inl p, U => Q.Flat p U
  | .inr e, U => Q.Aligned e U

theorem sat_congr (c : P ⊕ E) (U U' : E ⊕ V → G) (h : ∀ x ∈ Q.bd c, U x = U' x) :
    Q.Sat c U → Q.Sat c U' := by
  rcases c with p | e
  · have h1 : ∀ i, U (.inl (Q.link p i)) = U' (.inl (Q.link p i)) := fun i ↦
      h _ (mem_image_of_mem _ (mem_univ i))
    simp only [Sat, Flat, h1, imp_self]
  · simp only [bd, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq] at h
    simp only [Sat, Aligned, h.1, h.2.1, h.2.2, imp_self]

open scoped Classical in
/-- **A constraint allows few values of each of its variables.** -/
theorem card_sat_le [Fintype G] {κ : ℕ} (hG : SquareValues.IsBounded G κ) (c : P ⊕ E) (x : E ⊕ V)
    (hx : x ∈ Q.bd c) (U : E ⊕ V → G) : #(univ.filter fun a ↦ Q.Sat c (update U x a)) ≤ κ := by
  rcases c with p | e
  · obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    have hij : ∀ (i j : Fin 4) (a : G), update U (.inl (Q.link p i)) a (.inl (Q.link p j)) =
        if j = i then a else U (.inl (Q.link p j)) := fun i j a ↦ by
      by_cases h : j = i
      · subst h; simp
      · rw [ite_eq_right h, update_of_ne fun h1 ↦ h (Q.link_injective p (Sum.inl_injective h1))]
    simp only [Sat, Flat, hij]
    fin_cases i
    exacts [hG.flat_zero _ _ _, hG.flat_one _ _ _, hG.flat_two _ _ _, hG.flat_three _ _ _]
  · have h0 : (.inr (Q.dst e) : E ⊕ V) ≠ .inr (Q.src e) := fun h ↦
      Q.src_ne_dst e (Sum.inr_injective h).symm
    simp only [bd, mem_insert, mem_singleton] at hx
    simp only [Sat, Aligned]
    rcases hx with rfl | rfl | rfl
    · simpa using hG.aligned_link _ _
    · simpa [update_of_ne h0] using hG.aligned_src _ _
    · simpa [update_of_ne h0.symm] using hG.aligned_dst _ _

/-! ### Cells -/

/-- The links and corners of a plaquette. -/
def square (p : P) : Finset (E ⊕ V) :=
  univ.image (fun i ↦ .inl (Q.link p i)) ∪ univ.image fun i ↦ .inr (Q.vert p i)

theorem inl_mem_square {p : P} {e : E} : (.inl e : E ⊕ V) ∈ Q.square p ↔ ∃ i, Q.link p i = e := by
  simp [square]

theorem inr_mem_square {p : P} {v : V} : (.inr v : E ⊕ V) ∈ Q.square p ↔ ∃ i, Q.vert p i = v := by
  simp [square]

/-- The constraints of a plaquette: that it is flat, and that its links are aligned. -/
def squareCon [DecidableEq P] (p : P) : Finset (P ⊕ E) :=
  insert (.inl p) (univ.image fun i ↦ .inr (Q.link p i))

theorem exists_ends (p : P) (i : Fin 4) :
    (∃ j, Q.vert p j = Q.src (Q.link p i)) ∧ ∃ j, Q.vert p j = Q.dst (Q.link p i) := by
  have h0 := Q.ends_zero p
  have h1 := Q.ends_one p
  have h2 := Q.ends_two p
  have h3 := Q.ends_three p
  fin_cases i
  exacts [⟨⟨0, h0.1.symm⟩, 1, h0.2.symm⟩, ⟨⟨1, h1.1.symm⟩, 2, h1.2.symm⟩,
    ⟨⟨3, h2.1.symm⟩, 2, h2.2.symm⟩, ⟨⟨0, h3.1.symm⟩, 3, h3.2.symm⟩]

theorem bd_subset_square [DecidableEq P] (p : P) : ∀ c ∈ Q.squareCon p, Q.bd c ⊆ Q.square p :=
  fun c hc x hx ↦ by
    simp only [squareCon, mem_insert, mem_image, mem_univ, true_and] at hc
    rcases hc with rfl | ⟨i, rfl⟩
    · exact mem_union_left _ hx
    · obtain ⟨h1, h2⟩ := Q.exists_ends p i
      simp only [bd, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      exacts [Q.inl_mem_square.2 ⟨i, rfl⟩, Q.inr_mem_square.2 h1, Q.inr_mem_square.2 h2]

/-- **Cells made of squares that hang together.** -/
structure Cells (Y : Type*) where
  /-- The plaquettes of a cell. -/
  squares : Y → Finset P
  /-- The links and vertices of a cell. -/
  var : Y → Finset (E ⊕ V)
  square_subset : ∀ y, ∀ p ∈ squares y, Q.square p ⊆ var y
  exists_square : ∀ y, ∀ x ∈ var y, ∃ p ∈ squares y, x ∈ Q.square p
  link_const : ∀ y (s : E → Prop), (∀ p ∈ squares y, ∀ i j, s (Q.link p i) → s (Q.link p j)) →
    ∀ e e', .inl e ∈ var y → .inl e' ∈ var y → s e → s e'
  vert_const : ∀ y (s : V → Prop), (∀ p ∈ squares y, ∀ i j, s (Q.vert p i) → s (Q.vert p j)) →
    ∀ v v', .inr v ∈ var y → .inr v' ∈ var y → s v → s v'

/-- **The three kinds of good cells**, by the variables that are constant. -/
def Kind (O T : Finset (E ⊕ V)) : Prop := O = ∅ ∨ O = T.filter (fun x ↦ x.isLeft) ∨ O = T

/-- Each plaquette is a cell. -/
def single : Q.Cells P where
  squares p := {p}
  var := Q.square
  square_subset _ p hp := by rw [mem_singleton.1 hp]
  exists_square p x hx := ⟨p, mem_singleton_self p, hx⟩
  link_const p s h e e' he he' hs := by
    obtain ⟨i, rfl⟩ := Q.inl_mem_square.1 he
    obtain ⟨j, rfl⟩ := Q.inl_mem_square.1 he'
    exact h p (mem_singleton_self p) i j hs
  vert_const p s h v v' hv hv' hs := by
    obtain ⟨i, rfl⟩ := Q.inr_mem_square.1 hv
    obtain ⟨j, rfl⟩ := Q.inr_mem_square.1 hv'
    exact h p (mem_singleton_self p) i j hs

variable {Q} {Y : Type*} [DecidableEq P]

namespace Cells

variable (C : Q.Cells Y)

/-- The constraints of a cell. -/
def con (y : Y) : Finset (P ⊕ E) := (C.squares y).biUnion Q.squareCon

/-- The kinds of a cell. -/
def kinds (y : Y) (O : Finset (E ⊕ V)) : Prop := Kind O (C.var y)

theorem bd_subset (y : Y) : ∀ c ∈ C.con y, Q.bd c ⊆ C.var y := fun c hc ↦ by
  obtain ⟨p, hp, h⟩ := mem_biUnion.1 hc
  exact (Q.bd_subset_square p c h).trans (C.square_subset y p hp)

/-- A cell costs energy for the set `S` of bound variables. -/
def Costly (y : Y) (S : Finset (E ⊕ V)) (U : E ⊕ V → G) : Prop :=
  LinkHistory.IsCostly Q.bd Q.Sat C.var C.con C.kinds y S U

/-- **A costly cell contains a costly plaquette.** -/
theorem exists_costly_square {y : Y} {S : Finset (E ⊕ V)} {U : E ⊕ V → G} (h : C.Costly y S U) :
    ∃ p ∈ C.squares y, Q.single.Costly p S U := by
  by_contra! hno
  have hk : ∀ p ∈ C.squares y, Kind (Q.square p ∩ S) (Q.square p) := fun p hp ↦
    not_not.1 (not_or.1 (hno p hp)).1
  have hl : ∀ p ∈ C.squares y, ∀ i j, (.inl (Q.link p i) : E ⊕ V) ∈ S →
      (.inl (Q.link p j) : E ⊕ V) ∈ S := fun p hp i j hi ↦ by
    have h1 : (.inl (Q.link p i) : E ⊕ V) ∈ Q.square p ∩ S :=
      mem_inter.2 ⟨Q.inl_mem_square.2 ⟨i, rfl⟩, hi⟩
    have h2 : (.inl (Q.link p j) : E ⊕ V) ∈ Q.square p := Q.inl_mem_square.2 ⟨j, rfl⟩
    rcases hk p hp with h3 | h3 | h3
    · rw [h3] at h1
      exact absurd h1 (notMem_empty _)
    · exact (mem_inter.1 (h3.symm ▸ mem_filter.2 ⟨h2, rfl⟩ :
        (.inl (Q.link p j) : E ⊕ V) ∈ Q.square p ∩ S)).2
    · exact (mem_inter.1 (h3.symm ▸ h2)).2
  have hv : ∀ p ∈ C.squares y, ∀ i, (.inr (Q.vert p i) : E ⊕ V) ∈ S → Q.square p ⊆ S :=
    fun p hp i hi ↦ by
      have h1 : (.inr (Q.vert p i) : E ⊕ V) ∈ Q.square p ∩ S :=
        mem_inter.2 ⟨Q.inr_mem_square.2 ⟨i, rfl⟩, hi⟩
      rcases hk p hp with h3 | h3 | h3
      · rw [h3] at h1
        exact absurd h1 (notMem_empty _)
      · rw [h3] at h1
        exact absurd (mem_filter.1 h1).2 (by simp)
      · exact inter_eq_left.1 h3
  have hL := C.link_const y (fun e ↦ (.inl e : E ⊕ V) ∈ S) hl
  have hV := C.vert_const y (fun v ↦ (.inr v : E ⊕ V) ∈ S) fun p hp i j hi ↦
    hv p hp i hi (Q.inr_mem_square.2 ⟨j, rfl⟩)
  rcases h with h | ⟨c, hc, h1, h2⟩
  · refine h ?_
    by_cases hV0 : ∃ v, (.inr v : E ⊕ V) ∈ C.var y ∩ S
    · -- a vertex is bound: all are, and all links
      obtain ⟨v, hv0⟩ := hV0
      obtain ⟨hv1, hv2⟩ := mem_inter.1 hv0
      refine .inr (.inr (inter_eq_left.2 fun x hx ↦ ?_))
      obtain ⟨p, hp, hxp⟩ := C.exists_square y x hx
      exact hv p hp 0 (hV v _ hv1 (C.square_subset y p hp (Q.inr_mem_square.2 ⟨0, rfl⟩)) hv2) hxp
    · have hV1 : ∀ v, (.inr v : E ⊕ V) ∉ C.var y ∩ S := fun v hv ↦ hV0 ⟨v, hv⟩
      by_cases hL0 : ∃ e, (.inl e : E ⊕ V) ∈ C.var y ∩ S
      · obtain ⟨e, he⟩ := hL0
        refine .inr (.inl (ext fun x ↦ ?_))
        rcases x with e' | v
        · simp only [mem_inter, mem_filter, Sum.isLeft_inl, and_true, and_iff_left_iff_imp]
          exact fun he' ↦ hL e e' (mem_inter.1 he).1 he' (mem_inter.1 he).2
        · simp [hV1 v]
      · refine .inl (eq_empty_of_forall_notMem fun x hx ↦ ?_)
        rcases x with e | v
        exacts [hL0 ⟨e, hx⟩, hV1 v hx]
  · obtain ⟨p, hp, h3⟩ := mem_biUnion.1 hc
    exact hno p hp (.inr ⟨c, mem_biUnion.2 ⟨p, mem_singleton_self p, h3⟩, h1, h2⟩)

end Cells

/-! ### The energy inequality -/

section Energy

open MatterCells

theorem sum_four_toNat (Q : Fin 4 → Prop) [DecidablePred Q] :
    (decide (Q 0)).toNat + (decide (Q 1)).toNat + (decide (Q 2)).toNat + (decide (Q 3)).toNat =
      #(univ.filter Q) := by
  have h : ∀ i, (decide (Q i)).toNat = if Q i then 1 else 0 := fun i ↦ by
    by_cases hi : Q i <;> simp [hi]
  rw [card_filter, Fin.sum_univ_four, h, h, h, h]

theorem prod_four_ite (c : ℝ) (Q : Fin 4 → Prop) [DecidablePred Q] :
    ∏ i, (if Q i then c else 1) =
      c ^ ((decide (Q 0)).toNat + (decide (Q 1)).toNat + (decide (Q 2)).toNat +
        (decide (Q 3)).toNat) := by
  rw [Fin.prod_univ_four, ← prod_ite_pow]
  simp only [decide_eq_true_eq]

theorem prod_four_ite' (c : ℝ) (Q : Fin 4 → Prop) [DecidablePred Q] :
    ∏ i, (if Q i then 1 else c) =
      c ^ (4 - ((decide (Q 0)).toNat + (decide (Q 1)).toNat + (decide (Q 2)).toNat +
        (decide (Q 3)).toNat)) := by
  rw [Fin.prod_univ_four, ← prod_ite_pow']
  simp only [decide_eq_true_eq]

open scoped Classical in
/-- The share of a plaquette in the weight. -/
def share (Q : Squares V E P) (β η A B : ℝ) (S : Finset (E ⊕ V)) (U : E ⊕ V → G) (p : P) : ℝ :=
  (if Q.Flat p U then β else 1) * (∏ i, if Q.Aligned (Q.link p i) U then η else 1) *
    (∏ i, if (.inl (Q.link p i) : E ⊕ V) ∈ S then 1 else A) *
      ∏ i, if (.inr (Q.vert p i) : E ⊕ V) ∈ S then 1 else B

variable {β η A B Λ w : ℝ} {S : Finset (E ⊕ V)} {U : E ⊕ V → G}

/-- **A plaquette with equal types is not costly**: with no bound vertex, if all links are bound and
it is flat or no link is bound; or with bound vertices and aligned links, if it is flat. -/
theorem not_costly_single {p : P}
    (h : ((∀ i, (.inr (Q.vert p i) : E ⊕ V) ∉ S) ∧
        ((Q.Flat p U ∧ ∀ i, (.inl (Q.link p i) : E ⊕ V) ∈ S) ∨
          ∀ i, (.inl (Q.link p i) : E ⊕ V) ∉ S)) ∨
      (∀ i, (.inr (Q.vert p i) : E ⊕ V) ∈ S) ∧ (∀ i, (.inl (Q.link p i) : E ⊕ V) ∈ S) ∧
        (∀ i, Q.Aligned (Q.link p i) U) ∧ Q.Flat p U) : ¬ Q.single.Costly p S U := by
  have hcon : ∀ c ∈ Q.single.con p, c = .inl p ∨ ∃ i, c = .inr (Q.link p i) := fun c hc ↦ by
    obtain ⟨p', hp', h1⟩ := mem_biUnion.1 hc
    rw [mem_singleton.1 hp'] at h1
    simpa [squareCon, eq_comm] using h1
  have hsrc : ∀ i, (.inr (Q.src (Q.link p i)) : E ⊕ V) ∈ Q.bd (.inr (Q.link p i)) := fun i ↦ by
    simp [bd]
  have hzero : (.inl (Q.link p 0) : E ⊕ V) ∈ Q.bd (.inl p) := mem_image_of_mem _ (mem_univ 0)
  rintro (hk | ⟨c, hc, h1, h2⟩)
  · refine hk ?_
    rcases h with ⟨hv, ⟨-, hl⟩ | hl⟩ | ⟨hv, hl, -⟩
    · refine .inr (.inl (ext fun x ↦ ?_))
      rcases x with e | v
      · simp only [single, mem_inter, mem_filter, Sum.isLeft_inl, and_true, and_iff_left_iff_imp]
        intro he
        obtain ⟨i, rfl⟩ := Q.inl_mem_square.1 he
        exact hl i
      · simp only [single, mem_inter, mem_filter, Sum.isLeft_inr, Bool.false_eq_true, and_false,
          iff_false, not_and]
        intro he
        obtain ⟨i, rfl⟩ := Q.inr_mem_square.1 he
        exact hv i
    · refine .inl (eq_empty_of_forall_notMem fun x hx ↦ ?_)
      obtain ⟨h3, h4⟩ := mem_inter.1 hx
      rcases x with e | v
      · obtain ⟨i, rfl⟩ := Q.inl_mem_square.1 h3
        exact hl i h4
      · obtain ⟨i, rfl⟩ := Q.inr_mem_square.1 h3
        exact hv i h4
    · refine .inr (.inr (inter_eq_left.2 fun x hx ↦ ?_))
      rcases x with e | v
      · obtain ⟨i, rfl⟩ := Q.inl_mem_square.1 hx
        exact hl i
      · obtain ⟨i, rfl⟩ := Q.inr_mem_square.1 hx
        exact hv i
  · rcases hcon c hc with rfl | ⟨i, rfl⟩
    · rcases h with ⟨-, ⟨h3, -⟩ | hl⟩ | ⟨-, -, -, h3⟩
      exacts [h2 h3, hl 0 (h1 hzero), h2 h3]
    · rcases h with ⟨hv, -⟩ | ⟨-, -, ha, -⟩
      · obtain ⟨j, hj⟩ := (Q.exists_ends p i).1
        exact hv j (hj ▸ h1 (hsrc i))
      · exact h2 (ha i)

open scoped Classical in
/-- **The energy inequality of one plaquette.** -/
theorem share_mul_le (hβ : 1 ≤ β) (hη : 1 ≤ η) (hA : 1 ≤ A) (hB : 1 ≤ B) (h1 : β * B ^ 4 ≤ Λ)
    (h2 : A ^ 4 * B ^ 4 ≤ Λ) (h3 : β * η ^ 4 ≤ Λ) (hw : 1 ≤ w) (hwβ : w ^ 4 ≤ β) (hwB : w ≤ B)
    (hS : ∀ c, Q.Sat c U → Q.bd c ⊆ S) (p : P) :
    share Q β η A B S U p * (if Q.single.Costly p S U then w else 1) ≤ Λ := by
  have hβ0 : 0 < β := by linarith
  have hB0 : 0 < B := by linarith
  -- the ends of aligned links and the links of flat plaquettes
  have ha : ∀ i, Q.Aligned (Q.link p i) U → (.inl (Q.link p i) : E ⊕ V) ∈ S ∧
      (.inr (Q.src (Q.link p i)) : E ⊕ V) ∈ S ∧ (.inr (Q.dst (Q.link p i)) : E ⊕ V) ∈ S :=
    fun i hi ↦ by
      have h := hS (.inr (Q.link p i)) hi
      exact ⟨h (by simp [bd]), h (by simp [bd]), h (by simp [bd])⟩
  have hfl : Q.Flat p U → ∀ i, (.inl (Q.link p i) : E ⊕ V) ∈ S := fun h i ↦
    hS (.inl p) h (mem_image_of_mem _ (mem_univ i))
  have ha0 := ha 0
  have ha1 := ha 1
  have ha2 := ha 2
  have ha3 := ha 3
  simp only [Q.ends_zero p, Q.ends_one p, Q.ends_two p, Q.ends_three p] at ha0 ha1 ha2 ha3
  have hc := circle_cases (decide (Q.Aligned (Q.link p 0) U)) (decide (Q.Aligned (Q.link p 1) U))
    (decide (Q.Aligned (Q.link p 2) U)) (decide (Q.Aligned (Q.link p 3) U))
    (decide ((.inr (Q.vert p 0) : E ⊕ V) ∈ S)) (decide ((.inr (Q.vert p 1) : E ⊕ V) ∈ S))
    (decide ((.inr (Q.vert p 2) : E ⊕ V) ∈ S)) (decide ((.inr (Q.vert p 3) : E ⊕ V) ∈ S))
    (by simpa using fun h ↦ (ha0 h).2) (by simpa using fun h ↦ (ha1 h).2)
    (by simpa using fun h ↦ (ha2 h).2) (by simpa using fun h ↦ (ha3 h).2)
  rw [sum_four_toNat fun i ↦ Q.Aligned (Q.link p i) U,
    sum_four_toNat fun i ↦ (.inr (Q.vert p i) : E ⊕ V) ∈ S] at hc
  simp only [decide_eq_true_eq, decide_eq_false_iff_not] at hc
  rw [share, prod_ite, prod_const_one, mul_one, prod_const, prod_ite, prod_const_one, one_mul,
    prod_const, prod_ite, prod_const_one, one_mul, prod_const]
  have hcompl : ∀ (R : Fin 4 → Prop) [DecidablePred R],
      #(univ.filter fun i ↦ ¬ R i) = 4 - #(univ.filter R) := fun R _ ↦ by
    have := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4))) R
    rw [card_univ, Fintype.card_fin] at this
    omega
  rw [hcompl, hcompl]
  set t := #(univ.filter fun i ↦ Q.Aligned (Q.link p i) U) with ht
  set i := #(univ.filter fun i ↦ (.inl (Q.link p i) : E ⊕ V) ∈ S) with hi
  set j := #(univ.filter fun i ↦ (.inr (Q.vert p i) : E ⊕ V) ∈ S) with hj
  have h4 : ∀ (R : Fin 4 → Prop) [DecidablePred R], #(univ.filter R) ≤ 4 := fun R _ ↦
    card_le_univ _
  have hti : t ≤ i := card_le_card (monotone_filter_right _ fun i _ h ↦ (ha i h).1)
  have hi4 : (∀ k, (.inl (Q.link p k) : E ⊕ V) ∈ S) → i = 4 := fun h ↦ by
    rw [hi, filter_true_of_mem fun k _ ↦ h k, card_univ, Fintype.card_fin]
  have hi0 : i = 0 → ∀ k, (.inl (Q.link p k) : E ⊕ V) ∉ S := fun h k hk ↦
    notMem_empty k (card_eq_zero.1 h ▸ mem_filter.2 ⟨mem_univ k, hk⟩)
  have hall : ∀ {R : Fin 4 → Prop}, R 0 → R 1 → R 2 → R 3 → ∀ k, R k := fun r0 r1 r2 r3 k ↦ by
    fin_cases k <;> assumption
  set f := if Q.Flat p U then 1 else 0 with hf
  set c := if Q.single.Costly p S U then 1 else 0 with hcd
  have e4 : (if Q.Flat p U then β else 1) = β ^ f := by
    rw [hf]
    split_ifs <;> simp
  have e5 : (if Q.single.Costly p S U then w else 1) = w ^ c := by
    rw [hcd]
    split_ifs <;> simp
  rw [e4, e5]
  have hΛ : 0 ≤ Λ := le_trans (by positivity) h1
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hΛ (le_trans (le_of_eq ?_)
    (share_pow_le (β := β) (η := η ^ 2) (A := A ^ 2) (B := B ^ 4) (Λ := Λ) (w := w) (i := i)
      (j := j) (t := t) (f := f) (c := c) hβ (one_le_pow₀ hη) (one_le_pow₀ hA) (one_le_pow₀ hB)
      h1 (by rw [← pow_mul]; exact h2) (by rw [← pow_mul]; exact h3) hw hwβ
      (pow_le_pow_left₀ (by linarith) hwB 4) (h4 _) (h4 _) hti hc.1 ?_ ?_))
  · simp only [mul_pow, ← pow_mul]
    ring_nf
  · by_cases h : Q.Flat p U
    · exact .inr ⟨if_pos h, hi4 (hfl h)⟩
    · exact .inl (if_neg h)
  by_cases hcost : Q.single.Costly p S U
  swap
  · exact .inl (if_neg hcost)
  refine .inr ⟨if_pos hcost, ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨hno1, hno2⟩ := hno
  refine absurd hcost (not_costly_single ?_)
  rcases hc.2 (not_le.2 hno2) with ⟨v1, v2, v3, v4⟩ | ⟨v1, v2, v3, v4, l1, l2, l3, l4⟩
  · refine .inl ⟨hall v1 v2 v3 v4, ?_⟩
    by_cases h : Q.Flat p U
    · exact .inl ⟨h, hfl h⟩
    · refine .inr (hi0 ?_)
      have := hno1 (if_neg h)
      omega
  · have hal : ∀ k, Q.Aligned (Q.link p k) U := hall l1 l2 l3 l4
    have hl : ∀ k, (.inl (Q.link p k) : E ⊕ V) ∈ S := fun k ↦ (ha k (hal k)).1
    refine .inr ⟨hall v1 v2 v3 v4, hl, hal, ?_⟩
    by_contra h
    have h5 := hno1 (ite_eq_right h)
    have h6 := hi4 hl
    omega

/-! ### The weight of a configuration -/

variable [Fintype V] [Fintype E] [Fintype P]

open scoped Classical in
/-- **The weight of a configuration.** -/
def weight (Q : Squares V E P) (β η : ℝ) (U : E ⊕ V → G) : ℝ :=
  (∏ p, if Q.Flat p U then β else 1) * ∏ e, if Q.Aligned e U then η else 1

/-- The weight of a variable that is not bound. -/
def rate (A B : ℝ) : E ⊕ V → ℝ := Sum.elim (fun _ ↦ A) fun _ ↦ B

/-- Each link is in `k` plaquettes, and each vertex in `n`. -/
structure IsUniform (Q : Squares V E P) (k n : ℕ) : Prop where
  link : ∀ e, #(univ.filter fun x : P × Fin 4 ↦ Q.link x.1 x.2 = e) = k
  vert : ∀ v, #(univ.filter fun x : P × Fin 4 ↦ Q.vert x.1 x.2 = v) = n

theorem sum_card_fibres {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {φ : ι → κ} {k : ℕ}
    (h : ∀ y, #(univ.filter fun x ↦ φ x = y) = k) : Fintype.card ι = k * Fintype.card κ := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := φ) (t := univ) fun _ _ ↦ mem_univ _,
    sum_congr rfl fun y _ ↦ h y, sum_const, smul_eq_mul, mul_comm, card_univ]

theorem IsUniform.card_link {k n : ℕ} (h : Q.IsUniform k n) :
    4 * Fintype.card P = k * Fintype.card E := by
  rw [← sum_card_fibres h.link, Fintype.card_prod, Fintype.card_fin, mul_comm]

theorem IsUniform.card_vert {k n : ℕ} (h : Q.IsUniform k n) :
    4 * Fintype.card P = n * Fintype.card V := by
  rw [← sum_card_fibres h.vert, Fintype.card_prod, Fintype.card_fin, mul_comm]

theorem prod_fibres {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] {φ : ι → κ} {k : ℕ}
    (h : ∀ y, #(univ.filter fun x ↦ φ x = y) = k) (f : κ → ℝ) : ∏ x, f (φ x) = ∏ y, f y ^ k := by
  rw [← prod_fiberwise univ φ]
  refine prod_congr rfl fun y _ ↦ ?_
  rw [prod_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2], prod_const, h]

open scoped Classical in
/-- **The energy inequality.** See the module docstring. -/
theorem weight_mul_le [Fintype Y] (C : Q.Cells Y) {k n N : ℕ} (hQ : Q.IsUniform k n)
    (hN : ∀ p, #(univ.filter fun y ↦ p ∈ C.squares y) ≤ N) (hβ : 1 ≤ β) (hη : 1 ≤ η) (hA : 1 ≤ A)
    (hB : 1 ≤ B) (h1 : β * B ^ 4 ≤ Λ) (h2 : A ^ 4 * B ^ 4 ≤ Λ) (h3 : β * η ^ 4 ≤ Λ) (hw : 1 ≤ w)
    (hwβ : (w ^ N) ^ 4 ≤ β) (hwB : w ^ N ≤ B) (S : Finset (E ⊕ V)) (U : E ⊕ V → G)
    (hS : ∀ c, Q.Sat c U → Q.bd c ⊆ S) :
    weight Q β (η ^ k) U * ∏ x, (if x ∈ S then 1 else rate (A ^ k) (B ^ n) x) ≤
      Λ ^ Fintype.card P *
        w⁻¹ ^ #(LinkHistory.costlyCells Q.bd Q.Sat C.var C.con C.kinds S U) := by
  have hw0 : 0 < w := by linarith
  set T := univ.filter fun p ↦ Q.single.Costly p S U with hT
  -- the costly cells contain costly plaquettes
  have h4 : #(LinkHistory.costlyCells Q.bd Q.Sat C.var C.con C.kinds S U) ≤ N * #T := by
    have h5 : LinkHistory.costlyCells Q.bd Q.Sat C.var C.con C.kinds S U ⊆
        T.biUnion fun p ↦ univ.filter fun y ↦ p ∈ C.squares y := fun y hy ↦ by
      obtain ⟨p, hp, h6⟩ := C.exists_costly_square (mem_filter.1 hy).2
      exact mem_biUnion.2 ⟨p, mem_filter.2 ⟨mem_univ _, h6⟩, mem_filter.2 ⟨mem_univ _, hp⟩⟩
    refine (card_le_card h5).trans ((card_biUnion_le_card_mul _ _ N fun p _ ↦ hN p).trans_eq ?_)
    exact mul_comm _ _
  -- the product of the shares
  have h6 : ∏ p, share Q β η A B S U p =
      weight Q β (η ^ k) U * ∏ x, (if x ∈ S then 1 else rate (A ^ k) (B ^ n) x) := by
    have e1 : ∏ p : P, ∏ i, (if Q.Aligned (Q.link p i) U then η else 1) =
        ∏ e, if Q.Aligned e U then η ^ k else 1 := by
      rw [← Fintype.prod_prod_type' fun p i ↦ if Q.Aligned (Q.link p i) U then η else 1,
        prod_fibres hQ.link fun e ↦ if Q.Aligned e U then η else 1]
      exact prod_congr rfl fun e _ ↦ by split_ifs <;> simp
    have e2 : ∏ p : P, ∏ i, (if (.inl (Q.link p i) : E ⊕ V) ∈ S then 1 else A) =
        ∏ e : E, if (.inl e : E ⊕ V) ∈ S then 1 else A ^ k := by
      rw [← Fintype.prod_prod_type' fun p i ↦ if (.inl (Q.link p i) : E ⊕ V) ∈ S then 1 else A,
        prod_fibres hQ.link fun e ↦ if (.inl e : E ⊕ V) ∈ S then 1 else A]
      exact prod_congr rfl fun e _ ↦ by split_ifs <;> simp
    have e3 : ∏ p : P, ∏ i, (if (.inr (Q.vert p i) : E ⊕ V) ∈ S then 1 else B) =
        ∏ v : V, if (.inr v : E ⊕ V) ∈ S then 1 else B ^ n := by
      rw [← Fintype.prod_prod_type' fun p i ↦ if (.inr (Q.vert p i) : E ⊕ V) ∈ S then 1 else B,
        prod_fibres hQ.vert fun v ↦ if (.inr v : E ⊕ V) ∈ S then 1 else B]
      exact prod_congr rfl fun e _ ↦ by split_ifs <;> simp
    simp only [share, prod_mul_distrib]
    rw [e1, e2, e3, weight, Fintype.prod_sum_type]
    simp only [rate, Sum.elim_inl, Sum.elim_inr]
    ring
  have h7 : ∏ p, (if Q.single.Costly p S U then w ^ N else 1) = (w ^ N) ^ #T := by
    rw [prod_ite, prod_const_one, mul_one, prod_const]
  have h8 := prod_le_prod₀ (s := (univ : Finset P)) (fun p _ ↦ ?_) fun p _ ↦
    share_mul_le (Q := Q) hβ hη hA hB h1 h2 h3 (one_le_pow₀ hw) hwβ hwB hS p
  · rw [prod_mul_distrib, h6, h7, prod_const, card_univ] at h8
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ ?_) h8
    · rw [← pow_mul]
      exact pow_le_pow_right₀ hw h4
    · rw [← h6]
      exact prod_nonneg fun p _ ↦ by unfold share; positivity
  · unfold share
    positivity

end Energy

end Squares

end LGT

end
