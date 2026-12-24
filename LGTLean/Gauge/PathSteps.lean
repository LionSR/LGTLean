/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.WilsonLine
import Mathlib.Data.List.GetD

/-!
# The steps of a path

A path of a lattice is a sequence of steps, each a link followed forwards or backwards. This
file reads off the sequences that describe a path: its steps in order, the links it follows
counted with repetition, the number of steps taken backwards, its vertices indexed by `ℕ`
(`v 0` the start, `v N` the end for a path of `N` steps) and its corners, the triples of an
incoming link, an inner vertex and an outgoing link. The Wilson line of a path is the ordered
product, over its steps, of the link variable or of the inverse link variable.

These sequences carry the paths into statements that index the links of a path by `ℕ`, such as
the transformation of strings and Wilson loops in the elimination of fermionic matter
(`LGTLean.Reduction.FermionElimination.PathTerms`).

## Main definitions

* `LGT.Lattice.Path.steps` — the steps of a path, each a link with `true` when it is followed
  backwards.
* `LGT.Lattice.Path.linkList` — the links of a path, in order and with repetition.
* `LGT.Lattice.Path.backwardCount` — the number of steps taken backwards.
* `LGT.Lattice.Path.vertexAt` — the vertices of a path, indexed by `ℕ`.
* `LGT.Lattice.Path.corners` — the inner vertices of a path with their incoming and outgoing
  links.

## Main results

* `LGT.Lattice.Path.src_dst_getD_steps` — the `j`-th step joins the vertices `j` and `j + 1`,
  in the direction of the step.
* `LGT.Lattice.Path.corners_eq_map_range` — the corners as a sequence indexed by `ℕ`.
* `LGT.GaugeSystem.wilsonLine_eq_prod_steps` — the Wilson line is the ordered product over the
  steps of `U` or `U⁻¹`.
-/

namespace List

variable {α β : Type*}

/-- A list is the sequence of its entries over the range of its length. -/
theorem map_range_getD (l : List α) (d : α) :
    (List.range l.length).map (fun j ↦ l.getD j d) = l := by
  refine List.ext_getElem (by simp) fun j _ h₂ ↦ ?_
  simp [List.getElem?_eq_getElem h₂]

/-- The image of a list as a sequence over the range of its length. -/
theorem map_eq_map_range_getD (l : List α) (d : α) (f : α → β) :
    l.map f = (List.range l.length).map fun j ↦ f (l.getD j d) := by
  conv_lhs => rw [← map_range_getD l d]
  rw [List.map_map]
  rfl

/-- The concatenation of the images of a list, as a sequence over the range of its length. -/
theorem flatMap_eq_flatMap_range_getD (l : List α) (d : α) (g : α → List β) :
    l.flatMap g = (List.range l.length).flatMap fun j ↦ g (l.getD j d) := by
  conv_lhs => rw [← map_range_getD l d]
  rw [List.flatMap_map]

/-- The number of entries of a list with a property, counted over the range of its length. -/
theorem countP_eq_countP_range_getD (l : List α) (d : α) (q : α → Bool) :
    l.countP q = (List.range l.length).countP fun j ↦ q (l.getD j d) := by
  conv_lhs => rw [← map_range_getD l d]
  rw [List.countP_map]
  rfl

end List

namespace LGT

namespace Lattice

namespace Path

variable {V E : Type*} {Λ : Lattice V E}

/-- The steps of a path, in order: each link of the path with `true` when it is followed
backwards, from its target to its source. -/
def steps : ∀ {x y : V}, Λ.Path x y → List (E × Bool)
  | _, _, nil _ => []
  | _, _, forward e p => (e, false) :: p.steps
  | _, _, backward e p => (e, true) :: p.steps

@[simp]
theorem steps_nil (v : V) : (nil v : Λ.Path v v).steps = [] :=
  rfl

@[simp]
theorem steps_forward (e : E) {w : V} (p : Λ.Path (Λ.dst e) w) :
    (forward e p).steps = (e, false) :: p.steps :=
  rfl

@[simp]
theorem steps_backward (e : E) {w : V} (p : Λ.Path (Λ.src e) w) :
    (backward e p).steps = (e, true) :: p.steps :=
  rfl

/-- Replacing the end points of a path by equal vertices does not change its steps. -/
@[simp]
theorem steps_cast {x y x' y' : V} (p : Λ.Path x y) (hx : x = x') (hy : y = y') :
    (p.cast hx hy).steps = p.steps := by
  subst hx hy
  rfl

@[simp]
theorem length_steps : ∀ {x y : V} (p : Λ.Path x y), p.steps.length = p.length
  | _, _, nil _ => rfl
  | _, _, forward _ p => by simp [length_steps p, length]
  | _, _, backward _ p => by simp [length_steps p, length]

/-- The links of a path, in order and with repetition. -/
def linkList {x y : V} (p : Λ.Path x y) : List E :=
  p.steps.map Prod.fst

@[simp]
theorem linkList_nil (v : V) : (nil v : Λ.Path v v).linkList = [] :=
  rfl

@[simp]
theorem linkList_forward (e : E) {w : V} (p : Λ.Path (Λ.dst e) w) :
    (forward e p).linkList = e :: p.linkList :=
  rfl

@[simp]
theorem linkList_backward (e : E) {w : V} (p : Λ.Path (Λ.src e) w) :
    (backward e p).linkList = e :: p.linkList :=
  rfl

@[simp]
theorem length_linkList {x y : V} (p : Λ.Path x y) : p.linkList.length = p.length := by
  simp [linkList]

/-- The links of a concatenation. -/
theorem linkList_append : ∀ {x y z : V} (p : Λ.Path x y) (r : Λ.Path y z),
    (p.append r).linkList = p.linkList ++ r.linkList
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .forward e p, r => by
    simp only [Lattice.Path.append, linkList_forward, linkList_append p r, List.cons_append]
  | _, _, _, .backward e p, r => by
    simp only [Lattice.Path.append, linkList_backward, linkList_append p r, List.cons_append]

/-- The links of a reversed path are those of the path in the opposite order. -/
theorem linkList_reverse : ∀ {x y : V} (p : Λ.Path x y),
    p.reverse.linkList = p.linkList.reverse
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by
    rw [Lattice.Path.reverse, linkList_append, linkList_reverse p, linkList_backward,
      linkList_nil, linkList_forward, List.reverse_cons]
  | _, _, .backward e p => by
    rw [Lattice.Path.reverse, linkList_append, linkList_reverse p, linkList_forward,
      linkList_nil, linkList_backward, List.reverse_cons]

theorem steps_append : ∀ {x y z : V} (p : Λ.Path x y) (r : Λ.Path y z),
    (p.append r).steps = p.steps ++ r.steps
  | _, _, _, .nil _, _ => rfl
  | _, _, _, .forward e p, r => by
    simp only [Lattice.Path.append, steps_forward, steps_append p r, List.cons_append]
  | _, _, _, .backward e p, r => by
    simp only [Lattice.Path.append, steps_backward, steps_append p r, List.cons_append]

/-- The steps of a reversed path are the opposite steps in the opposite order. -/
theorem steps_reverse : ∀ {x y : V} (p : Λ.Path x y),
    p.reverse.steps = (p.steps.map (Prod.map id not)).reverse
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by
    rw [Lattice.Path.reverse, steps_append, steps_reverse p, steps_backward, steps_nil,
      steps_forward, List.map_cons, List.reverse_cons]
    rfl
  | _, _, .backward e p => by
    rw [Lattice.Path.reverse, steps_append, steps_reverse p, steps_forward, steps_nil,
      steps_backward, List.map_cons, List.reverse_cons]
    rfl

/-- The number of steps of a path taken backwards. -/
def backwardCount {x y : V} (p : Λ.Path x y) : ℕ :=
  p.steps.countP Prod.snd

/-- The `j`-th link of a path is the link of its `j`-th step. -/
theorem linkList_getD {x y : V} (p : Λ.Path x y) (j : ℕ) (d : E) (b : Bool) :
    p.linkList.getD j d = (p.steps.getD j (d, b)).1 := by
  rw [linkList, ← List.getD_map (l := p.steps) (d := (d, b)) Prod.fst]

/-- A product over the steps of a path, as a product over the range of its length. -/
theorem prod_map_steps {M : Type*} [Monoid M] {x y : V} (p : Λ.Path x y) (d : E × Bool)
    (f : E × Bool → M) :
    (p.steps.map f).prod = ((List.range p.length).map fun j ↦ f (p.steps.getD j d)).prod := by
  rw [List.map_eq_map_range_getD _ d, length_steps]

/-- The concatenation of lists indexed by the links of a path, over the range of its length. -/
theorem flatMap_linkList {β : Type*} {x y : V} (p : Λ.Path x y) (d : E) (g : E → List β) :
    p.linkList.flatMap g =
      (List.range p.length).flatMap fun j ↦ g (p.steps.getD j (d, false)).1 := by
  rw [linkList, List.flatMap_map, List.flatMap_eq_flatMap_range_getD _ (d, false), length_steps]

/-- The number of steps taken backwards, counted over the range of the length. -/
theorem backwardCount_eq {x y : V} (p : Λ.Path x y) (d : E × Bool) :
    p.backwardCount = (List.range p.length).countP fun j ↦ (p.steps.getD j d).2 := by
  rw [backwardCount, List.countP_eq_countP_range_getD _ d, length_steps]

/-- The vertices of a path indexed by `ℕ`: `p.vertexAt 0` is its start, `p.vertexAt j` the
vertex reached after `j` steps, and `p.vertexAt j` is its end for `j` at least its length. -/
def vertexAt : ∀ {x y : V}, Λ.Path x y → ℕ → V
  | _, _, nil v, _ => v
  | _, _, forward e _, 0 => Λ.src e
  | _, _, forward _ p, j + 1 => p.vertexAt j
  | _, _, backward e _, 0 => Λ.dst e
  | _, _, backward _ p, j + 1 => p.vertexAt j

@[simp]
theorem vertexAt_zero {x y : V} (p : Λ.Path x y) : p.vertexAt 0 = x := by
  cases p <;> rfl

@[simp]
theorem vertexAt_forward_succ (e : E) {w : V} (p : Λ.Path (Λ.dst e) w) (j : ℕ) :
    (forward e p).vertexAt (j + 1) = p.vertexAt j :=
  rfl

@[simp]
theorem vertexAt_backward_succ (e : E) {w : V} (p : Λ.Path (Λ.src e) w) (j : ℕ) :
    (backward e p).vertexAt (j + 1) = p.vertexAt j :=
  rfl

/-- The vertex after the last step is the end of the path. -/
theorem vertexAt_of_length_le : ∀ {x y : V} (p : Λ.Path x y) {j : ℕ}, p.length ≤ j →
    p.vertexAt j = y
  | _, _, nil _, _, _ => rfl
  | _, _, forward _ p, j, h => by
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by simp only [length] at h; omega⟩
    exact vertexAt_of_length_le p (by simp only [length] at h; omega)
  | _, _, backward _ p, j, h => by
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by simp only [length] at h; omega⟩
    exact vertexAt_of_length_le p (by simp only [length] at h; omega)

@[simp]
theorem vertexAt_length {x y : V} (p : Λ.Path x y) : p.vertexAt p.length = y :=
  p.vertexAt_of_length_le le_rfl

/-- **The `j`-th step of a path joins its vertices `j` and `j + 1`**: its link runs from the
vertex `j` to the vertex `j + 1` when it is followed forwards, and from the vertex `j + 1` to
the vertex `j` when it is followed backwards. -/
theorem src_dst_getD_steps (d : E × Bool) : ∀ {x y : V} (p : Λ.Path x y), ∀ j < p.length,
    Λ.src (p.steps.getD j d).1 =
        p.vertexAt (if (p.steps.getD j d).2 then j + 1 else j) ∧
      Λ.dst (p.steps.getD j d).1 = p.vertexAt (if (p.steps.getD j d).2 then j else j + 1)
  | _, _, nil _, j, h => absurd h (Nat.not_lt_zero j)
  | _, _, forward e p, 0, _ => by simp
  | _, _, forward e p, j + 1, h => by
    have := src_dst_getD_steps d p j (by simp only [length] at h; omega)
    simpa [apply_ite (vertexAt (forward e p)), apply_ite (vertexAt p)] using this
  | _, _, backward e p, 0, _ => by simp
  | _, _, backward e p, j + 1, h => by
    have := src_dst_getD_steps d p j (by simp only [length] at h; omega)
    simpa [apply_ite (vertexAt (backward e p)), apply_ite (vertexAt p)] using this

/-- The corners of a path: for every inner vertex, the link by which the path enters it, the
vertex, and the link by which the path leaves it. -/
def corners : ∀ {x y : V}, Λ.Path x y → List (E × V × E)
  | _, _, nil _ => []
  | _, _, forward e p => (p.linkList.head?.map fun e' ↦ (e, Λ.dst e, e')).toList ++ p.corners
  | _, _, backward e p => (p.linkList.head?.map fun e' ↦ (e, Λ.src e, e')).toList ++ p.corners

/-- The induction step of `LGT.Lattice.Path.corners_eq_map_range`: the corners of a path that
first follows `e` and then `p`. -/
theorem corners_cons (d e : E) {x z w : V} (p : Λ.Path z w) (P : Λ.Path x w)
    (hl : P.length = p.length + 1) (hL : P.linkList = e :: p.linkList)
    (hv : ∀ j, P.vertexAt (j + 1) = p.vertexAt j) :
    (p.linkList.head?.map fun e' ↦ (e, z, e')).toList ++
        (List.range (p.length - 1)).map (fun j ↦
          (p.linkList.getD j d, p.vertexAt (j + 1), p.linkList.getD (j + 1) d)) =
      (List.range (P.length - 1)).map fun j ↦
        (P.linkList.getD j d, P.vertexAt (j + 1), P.linkList.getD (j + 1) d) := by
  rw [hl, hL, Nat.add_sub_cancel]
  simp only [hv]
  have hlen := p.length_linkList
  rcases hp : p.length with _ | m
  · rw [hp, List.length_eq_zero_iff] at hlen
    simp [hlen]
  · obtain ⟨a, t, ht⟩ := List.exists_cons_of_length_eq_add_one (hlen.trans hp)
    rw [ht, List.range_succ_eq_map]
    simp [Function.comp_def]

/-- **The corners of a path as a sequence**: the `j`-th corner is the vertex `j + 1` with the
links of the steps `j` and `j + 1`. -/
theorem corners_eq_map_range (d : E) : ∀ {x y : V} (p : Λ.Path x y),
    p.corners = (List.range (p.length - 1)).map fun j ↦
      (p.linkList.getD j d, p.vertexAt (j + 1), p.linkList.getD (j + 1) d)
  | _, _, nil _ => rfl
  | _, _, forward e p => by
    rw [corners, corners_eq_map_range d p]
    exact corners_cons d e p (forward e p) rfl rfl fun _ ↦ rfl
  | _, _, backward e p => by
    rw [corners, corners_eq_map_range d p]
    exact corners_cons d e p (backward e p) rfl rfl fun _ ↦ rfl

/-- A path whose links are of an empty type has no steps. -/
theorem steps_eq_nil_of_isEmpty [IsEmpty E] {x y : V} (p : Λ.Path x y) : p.steps = [] := by
  cases p.steps with
  | nil => rfl
  | cons s _ => exact isEmptyElim s.1

/-- A path whose links are of an empty type has length zero. -/
theorem length_eq_zero_of_isEmpty [IsEmpty E] {x y : V} (p : Λ.Path x y) : p.length = 0 := by
  rw [← length_steps, steps_eq_nil_of_isEmpty]
  rfl

end Path

end Lattice

namespace GaugeSystem

variable {𝕜 : Type*} [CommRing 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {V E : Type*} {Λ : Lattice V E} {D : G →* Matrix n n 𝕜} {AL : E → Type*} {AM : V → Type*}
  {𝒜 : Type*} [∀ e, Ring (AL e)] [∀ e, Algebra 𝕜 (AL e)] [∀ v, Ring (AM v)]
  [∀ v, Algebra 𝕜 (AM v)] [Ring 𝒜] [Algebra 𝕜 𝒜] (S : GaugeSystem Λ D AL AM 𝒜)

/-- **The Wilson line as a product over the steps**: the ordered product of the link variable
`U e` over the steps along `e` followed forwards and of the inverse link variable over the steps
followed backwards. -/
theorem wilsonLine_eq_prod_steps : ∀ {x y : V} (p : Λ.Path x y),
    S.wilsonLine p = (p.steps.map fun s ↦ if s.2 then S.Urev s.1 else S.U s.1).prod
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by simp [wilsonLine_eq_prod_steps p]
  | _, _, .backward e p => by simp [wilsonLine_eq_prod_steps p]

end GaugeSystem

end LGT
