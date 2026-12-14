/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FundamentalGroup
import Mathlib.Tactic.Group

/-!
# Spanning trees of a connected lattice

Every lattice whose vertices are all reachable from a root by a path has a rooted spanning tree
(`LGT.Lattice.SpanningTree.ofReachable`): the breadth-first tree, built from the distance of
every vertex to the root, the least length of a path to it. Every vertex other than the root
has a link to a vertex strictly closer to the root, its parent link; the tree path of a vertex
is the tree path of the closer end of its parent link followed by that link, and the tree links
are the parent links. A lattice has a spanning tree exactly when it is connected in this sense
(`LGT.Lattice.nonempty_spanningTree_iff`).

The fundamental group does not depend on the spanning tree
(`LGT.Lattice.FundamentalGroup.treeEquiv`). The homomorphism from the group of `T` to that of
`T'` sends a link `e` from `x` to `y` to `c_x e c_y⁻¹`, where `c_v` is the class of the word of
the path of `T` to `v` in the group of `T'`; the two homomorphisms in opposite directions compose
to conjugations, the change of base point from one root to the other, so both are bijective.

This file mentions only groups and graphs with faces; it belongs in QICLean or Mathlib, with
`LGT.Lattice.FundamentalGroup`, once the interface of lattices with plaquettes is settled there.

## Main definitions

* `LGT.Lattice.SpanningTree.depth` — the distance of a vertex to the root.
* `LGT.Lattice.SpanningTree.parentLink` — a link from a vertex to a vertex closer to the root.
* `LGT.Lattice.SpanningTree.ofReachable` — the breadth-first spanning tree of a connected
  lattice.
* `LGT.Lattice.FundamentalGroup.changeTree` — the homomorphism between the fundamental groups
  presented from two spanning trees.
* `LGT.Lattice.FundamentalGroup.treeEquiv` — the fundamental group does not depend on the
  spanning tree.

## Main results

* `LGT.Lattice.nonempty_spanningTree_iff` — a lattice has a spanning tree if and only if every
  vertex is reachable from some root.
* `LGT.Lattice.Path.holonomy_conj` — conjugating a configuration by a function on the vertices
  conjugates the holonomy of a path by its values at the ends.
-/

namespace LGT

namespace Lattice

variable {V E : Type*} {Λ : Lattice V E}

/-- **Holonomies under a function on the vertices**: in the configuration
`e ↦ k(src e) g(e) k(dst e)⁻¹`, the holonomy of a path from `x` to `y` is `k(x) hol(p) k(y)⁻¹`. -/
theorem Path.holonomy_conj {G : Type*} [Group G] (k : V → G) (g : E → G) :
    ∀ {x y : V} (p : Λ.Path x y),
      p.holonomy (fun e ↦ k (Λ.src e) * g e * (k (Λ.dst e))⁻¹) = k x * p.holonomy g * (k y)⁻¹
  | _, _, .nil _ => by simp
  | _, _, .forward e p => by
    simp only [holonomy_forward, holonomy_conj k g p]
    group
  | _, _, .backward e p => by
    simp only [holonomy_backward, holonomy_conj k g p]
    group

/-! ### The breadth-first spanning tree -/

namespace SpanningTree

variable {r : V} (h : ∀ v, Nonempty (Λ.Path r v))
include h

theorem exists_length (v : V) : ∃ n, ∃ p : Λ.Path v r, p.length = n :=
  ⟨_, (h v).some.reverse, rfl⟩

open Classical in
/-- The distance of a vertex to the root: the least length of a path from it to the root. -/
noncomputable def depth (v : V) : ℕ :=
  Nat.find (exists_length h v)

theorem exists_length_eq_depth (v : V) : ∃ p : Λ.Path v r, p.length = depth h v := by
  classical
  exact Nat.find_spec (exists_length h v)

theorem depth_le_length {v : V} (p : Λ.Path v r) : depth h v ≤ p.length := by
  classical
  exact Nat.find_min' (exists_length h v) ⟨p, rfl⟩

/-- Only the root has distance zero. -/
theorem eq_root_of_depth_eq_zero {v : V} (hv : depth h v = 0) : v = r := by
  obtain ⟨p, hp⟩ := exists_length_eq_depth h v
  rw [hv] at hp
  cases p with
  | nil => rfl
  | forward e q => simp [Path.length] at hp
  | backward e q => simp [Path.length] at hp

/-- Every vertex other than the root has a link to a vertex closer to the root: the first link
of a shortest path to the root. -/
theorem exists_parentLink (v : V) (hv : depth h v ≠ 0) :
    ∃ e : E, (Λ.src e = v ∧ depth h (Λ.dst e) < depth h v) ∨
      (Λ.dst e = v ∧ depth h (Λ.src e) < depth h v) := by
  obtain ⟨p, hp⟩ := exists_length_eq_depth h v
  cases p with
  | nil => exact absurd hp.symm hv
  | forward e q =>
    have := depth_le_length h q
    simp only [Path.length] at hp
    exact ⟨e, Or.inl ⟨rfl, by omega⟩⟩
  | backward e q =>
    have := depth_le_length h q
    simp only [Path.length] at hp
    exact ⟨e, Or.inr ⟨rfl, by omega⟩⟩

/-- The parent link of a vertex other than the root: a link from it to a vertex closer to the
root. -/
noncomputable def parentLink (v : V) (hv : depth h v ≠ 0) : E :=
  (exists_parentLink h v hv).choose

theorem parentLink_spec (v : V) (hv : depth h v ≠ 0) :
    (Λ.src (parentLink h v hv) = v ∧ depth h (Λ.dst (parentLink h v hv)) < depth h v) ∨
      (Λ.dst (parentLink h v hv) = v ∧ depth h (Λ.src (parentLink h v hv)) < depth h v) :=
  (exists_parentLink h v hv).choose_spec

open Classical in
/-- The path of the breadth-first tree from the root to a vertex: the tree path to the closer
end of its parent link, followed by the parent link. -/
noncomputable def treePath (v : V) : Λ.Path r v :=
  if hv : depth h v = 0 then (Path.nil r).castTarget (eq_root_of_depth_eq_zero h hv).symm
  else
    if hs : Λ.src (parentLink h v hv) = v ∧
        depth h (Λ.dst (parentLink h v hv)) < depth h v then
      ((treePath (Λ.dst (parentLink h v hv))).append (.backward _ (.nil _))).castTarget hs.1
    else
      ((treePath (Λ.src (parentLink h v hv))).append (.forward _ (.nil _))).castTarget
        ((parentLink_spec h v hv).resolve_left hs).1
termination_by depth h v
decreasing_by
  · exact hs.2
  · exact ((parentLink_spec h v hv).resolve_left hs).2

theorem word_treePath_of_depth_eq_zero {v : V} (hv : depth h v = 0) :
    (treePath h v).word = 1 := by
  rw [treePath, dite_eq_left hv, Path.word_castTarget, Path.word_nil]

/-- The word of a tree path is the word of the tree path to the closer end of the parent link,
times the parent link or its inverse. -/
theorem word_treePath_of_depth_ne_zero {v : V} (hv : depth h v ≠ 0) :
    (Λ.src (parentLink h v hv) = v ∧ depth h (Λ.dst (parentLink h v hv)) < depth h v ∧
        (treePath h v).word =
          (treePath h (Λ.dst (parentLink h v hv))).word * (FreeGroup.of (parentLink h v hv))⁻¹) ∨
      (Λ.dst (parentLink h v hv) = v ∧ depth h (Λ.src (parentLink h v hv)) < depth h v ∧
        (treePath h v).word =
          (treePath h (Λ.src (parentLink h v hv))).word * FreeGroup.of (parentLink h v hv)) := by
  rw [treePath, dite_eq_right hv]
  split_ifs with hs
  · exact Or.inl ⟨hs.1, hs.2, by simp⟩
  · obtain ⟨h₁, h₂⟩ := (parentLink_spec h v hv).resolve_left hs
    exact Or.inr ⟨h₁, h₂, by simp⟩

/-- The parent link satisfies the compatibility of a tree link. -/
theorem word_treePath_parentLink (v : V) (hv : depth h v ≠ 0) :
    (treePath h (Λ.src (parentLink h v hv))).word * FreeGroup.of (parentLink h v hv) =
      (treePath h (Λ.dst (parentLink h v hv))).word := by
  rcases word_treePath_of_depth_ne_zero h hv with ⟨hs, -, hw⟩ | ⟨hd, -, hw⟩
  · rw [hs, hw, inv_mul_cancel_right]
  · rw [hd, hw]

/-- The parent links, the links of the breadth-first tree. -/
def parentLinks : Set E :=
  {e | ∃ v hv, parentLink h v hv = e}

theorem word_treePath_mem (v : V) :
    (treePath h v).word ∈ Subgroup.closure (FreeGroup.of '' parentLinks h) := by
  induction hn : depth h v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
    by_cases hv : depth h v = 0
    · rw [word_treePath_of_depth_eq_zero h hv]
      exact one_mem _
    have he : FreeGroup.of (parentLink h v hv) ∈
        Subgroup.closure (FreeGroup.of '' parentLinks h) :=
      Subgroup.subset_closure ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    rcases word_treePath_of_depth_ne_zero h hv with ⟨-, hlt, hw⟩ | ⟨-, hlt, hw⟩
    · rw [hw]
      exact mul_mem (ih _ (hn ▸ hlt) _ rfl) (inv_mem he)
    · rw [hw]
      exact mul_mem (ih _ (hn ▸ hlt) _ rfl) he

/-- **The breadth-first spanning tree** of a lattice in which every vertex is reachable from the
root `r`: the tree links are the parent links, from every vertex other than the root to a vertex
closer to the root, and the tree path of a vertex is the tree path of the closer end of its
parent link followed by the link. -/
noncomputable def ofReachable : Λ.SpanningTree where
  root := r
  links := parentLinks h
  path := treePath h
  word_path_mem := word_treePath_mem h
  word_path_mul := by
    rintro _ ⟨v, hv, rfl⟩
    exact word_treePath_parentLink h v hv

@[simp]
theorem root_ofReachable : (ofReachable h).root = r :=
  rfl

end SpanningTree

/-- **A lattice has a spanning tree exactly when it is connected**: when every vertex is
reachable by a path from some root. -/
theorem nonempty_spanningTree_iff :
    Nonempty Λ.SpanningTree ↔ ∃ r : V, ∀ v, Nonempty (Λ.Path r v) :=
  ⟨fun ⟨T⟩ ↦ ⟨T.root, fun v ↦ ⟨T.path v⟩⟩, fun ⟨_, h⟩ ↦ ⟨SpanningTree.ofReachable h⟩⟩

/-! ### Independence of the spanning tree -/

namespace FundamentalGroup

variable {P : Type*} (T T' : Λ.SpanningTree) (plaq : P → Σ x : V, Λ.Path x x)

/-- The class in the fundamental group presented from `T'` of the word of the path of `T` to a
vertex. -/
abbrev treeClass (v : V) : FundamentalGroup T' plaq :=
  mk T' plaq (T.path v).word

/-- **The homomorphism between the fundamental groups from two spanning trees**: a link `e` from
`x` to `y` goes to `c_x e c_y⁻¹`, for `c_v` the class of the path of `T` to `v`. It is trivial on
the links of `T`, by the compatibility of the paths of `T`, and on the plaquettes, whose words
are trivial in the group of `T'`. -/
def changeTree : FundamentalGroup T plaq →* FundamentalGroup T' plaq :=
  (homEquiv T plaq).symm
    ⟨fun e ↦ treeClass T T' plaq (Λ.src e) * PresentedGroup.of e *
        (treeClass T T' plaq (Λ.dst e))⁻¹, by
      intro e he
      have h := congrArg (mk T' plaq) (T.word_path_mul e he)
      rw [map_mul] at h
      rw [mul_inv_eq_one]
      exact h, by
      intro i
      rw [Path.holonomy_conj, holonomy_of, mk_word_plaquette, mul_one, mul_inv_cancel]⟩

theorem changeTree_of (e : E) :
    changeTree T T' plaq (PresentedGroup.of e) =
      treeClass T T' plaq (Λ.src e) * PresentedGroup.of e *
        (treeClass T T' plaq (Λ.dst e))⁻¹ :=
  homEquiv_symm_apply_of _ _ _ _

/-- The image of the class of the word of a path from `x` to `y`. -/
theorem changeTree_mk_word {x y : V} (p : Λ.Path x y) :
    changeTree T T' plaq (mk T plaq p.word) =
      treeClass T T' plaq x * mk T' plaq p.word * (treeClass T T' plaq y)⁻¹ := by
  rw [← holonomy_comp_of]
  simp only [changeTree_of]
  rw [Path.holonomy_conj, holonomy_of]

/-- **The two homomorphisms between the groups of two spanning trees compose to the conjugation
by the class of the path of `T'` to the root of `T`**, the change of base point. -/
theorem changeTree_comp_changeTree :
    (changeTree T' T plaq).comp (changeTree T T' plaq) =
      (MulAut.conj (treeClass T' T plaq T.root)).toMonoidHom := by
  refine PresentedGroup.ext fun e ↦ ?_
  simp only [MonoidHom.comp_apply, changeTree_of, map_mul, map_inv, treeClass,
    changeTree_mk_word, mk_word_path, mul_one, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  group

theorem bijective_changeTree : Function.Bijective (changeTree T T' plaq) :=
  ⟨Function.Injective.of_comp (f := changeTree T' T plaq) <| by
      rw [← MonoidHom.coe_comp, changeTree_comp_changeTree]
      exact (MulAut.conj _).injective,
    Function.Surjective.of_comp (g := changeTree T' T plaq) <| by
      rw [← MonoidHom.coe_comp, changeTree_comp_changeTree]
      exact (MulAut.conj _).surjective⟩

/-- **The fundamental group does not depend on the spanning tree**: the groups presented from
two spanning trees `T` and `T'` are isomorphic, by `e ↦ c_x e c_y⁻¹` for a link `e` from `x` to
`y` and `c_v` the class of the path of `T` to `v`. -/
noncomputable def treeEquiv : FundamentalGroup T plaq ≃* FundamentalGroup T' plaq :=
  MulEquiv.ofBijective (changeTree T T' plaq) (bijective_changeTree T T' plaq)

@[simp]
theorem treeEquiv_apply (x : FundamentalGroup T plaq) :
    treeEquiv T T' plaq x = changeTree T T' plaq x :=
  rfl

end FundamentalGroup

end Lattice

end LGT
