/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FundamentalGroup
import Mathlib.Tactic.Group

/-!
# Subdividing a link

Inserting a new vertex `m` in the middle of a link `e₀` from `x` to `y`, which becomes the two
links `e₁` from `x` to `m` and `e₂` from `m` to `y`, and replacing `e₀` by `e₁ e₂` in the paths
of the plaquettes, does not change the fundamental group of the lattice with plaquettes
(`LGT.Lattice.FundamentalGroup.subdivideEquiv`). Together with the subdivision of a face by a
diagonal (`LGT.Lattice.FundamentalGroup.diagonalEquiv`) it is one of the elementary moves
between cellulations of a surface.

The subdivided lattice `LGT.Lattice.subdivideLink` has the vertices `Option V`, with `none` the
new vertex, and the links `{e // e ≠ e₀} ⊕ Bool`: the links of `Λ` other than `e₀`, and `e₁`
(`false`) and `e₂` (`true`). A path of `Λ` goes to the subdivided lattice by the substitution of
a path for every link (`LGT.Lattice.Path.subst`), of `e₁ e₂` for `e₀` and of the link itself for
every other link. The spanning tree of the subdivided lattice adds `e₂` to the tree, and `e₁` as
well when `e₀` is a tree link; the new vertex is reached from `y` backwards along `e₂`. The
isomorphism sends `e₁` to `e₀` and `e₂` to the identity, and conversely `e₀` to `e₁ e₂`.

This file mentions only groups and graphs with faces; it belongs in QICLean or Mathlib, with
`LGT.Lattice.FundamentalGroup`, once the interface of lattices with plaquettes is settled there.

## Main definitions

* `LGT.Lattice.Path.subst` — the image of a path under a substitution of a path for every link.
* `LGT.Lattice.subdivideLink` — the lattice with the link `e₀` subdivided.
* `LGT.Lattice.subdivideStep` — the path replacing a link in the subdivided lattice.
* `LGT.Lattice.subdividePlaquettes` — the plaquettes with `e₀` replaced by `e₁ e₂`.
* `LGT.Lattice.SpanningTree.subdivideLink` — the spanning tree of the subdivided lattice.
* `LGT.Lattice.FundamentalGroup.subdivideEquiv` — the fundamental group does not change under
  the subdivision of a link.

## Main results

* `LGT.Lattice.Path.holonomy_subst`, `LGT.Lattice.Path.word_subst` — the holonomy and the word
  of a substituted path.
-/

namespace LGT

namespace Lattice

variable {V E : Type*} {Λ : Lattice V E}

/-! ### Substituting a path for every link -/

namespace Path

variable {V' E' : Type*} {Λ' : Lattice V' E'} (f : V → V')
  (σ : ∀ e, Λ'.Path (f (Λ.src e)) (f (Λ.dst e)))

/-- The image of a path under a map `f` of the vertices and a path `σ e` from `f (src e)` to
`f (dst e)` for every link `e`: every link followed forwards is replaced by `σ e`, and every
link followed backwards by the reverse of `σ e`. -/
def subst : ∀ {x y : V}, Λ.Path x y → Λ'.Path (f x) (f y)
  | _, _, .nil v => .nil (f v)
  | _, _, .forward e p => (σ e).append (p.subst)
  | _, _, .backward e p => (σ e).reverse.append (p.subst)

/-- **The holonomy of a substituted path** is the holonomy of the path in the configuration of
the holonomies of the substituted paths. -/
theorem holonomy_subst {G : Type*} [Group G] (g : E' → G) :
    ∀ {x y : V} (p : Λ.Path x y),
      (p.subst f σ).holonomy g = p.holonomy fun e ↦ (σ e).holonomy g
  | _, _, .nil _ => rfl
  | _, _, .forward e p => by
    rw [subst, holonomy_append, holonomy_subst g p, holonomy_forward]
  | _, _, .backward e p => by
    rw [subst, holonomy_append, holonomy_subst g p, holonomy_backward, holonomy_reverse]

/-- The word of a substituted path is the image of the word of the path under the substitution
of the words of the substituted paths. -/
theorem word_subst {x y : V} (p : Λ.Path x y) :
    (p.subst f σ).word = FreeGroup.lift (fun e ↦ (σ e).word) p.word := by
  rw [word, holonomy_subst, holonomy_eq_lift_word]
  rfl

end Path

/-! ### The subdivided lattice -/

/-- **The lattice with the link `e₀` subdivided**: the vertices of `Λ` and a new vertex `none`
in the middle of `e₀`; the links of `Λ` other than `e₀` (`inl`), the link `e₁` (`inr false`)
from the source of `e₀` to the new vertex, and the link `e₂` (`inr true`) from the new vertex to
the target of `e₀`. -/
abbrev subdivideLink (Λ : Lattice V E) (e₀ : E) : Lattice (Option V) ({e // e ≠ e₀} ⊕ Bool) where
  src
    | .inl e => some (Λ.src e)
    | .inr false => some (Λ.src e₀)
    | .inr true => none
  dst
    | .inl e => some (Λ.dst e)
    | .inr false => none
    | .inr true => some (Λ.dst e₀)

variable (e₀ : E)

/-- The path `e₁ e₂` of the subdivided lattice replacing `e₀`. -/
def subdivideLinkPath : (Λ.subdivideLink e₀).Path (some (Λ.src e₀)) (some (Λ.dst e₀)) :=
  Path.forward (Λ := Λ.subdivideLink e₀) (Sum.inr false) (.forward (Sum.inr true) (.nil _))

variable [DecidableEq E]

/-- The path of the subdivided lattice replacing a link of `Λ`: `e₁ e₂` for `e₀`, and the link
itself for every other link. -/
def subdivideStep (e : E) : (Λ.subdivideLink e₀).Path (some (Λ.src e)) (some (Λ.dst e)) :=
  if h : e = e₀ then
    (((Path.nil _).castTarget (by rw [h])).append (subdivideLinkPath e₀)).castTarget (by rw [h])
  else Path.forward (Λ := Λ.subdivideLink e₀) (Sum.inl ⟨e, h⟩) (.nil _)

theorem holonomy_subdivideStep {G : Type*} [Group G] (g : {e // e ≠ e₀} ⊕ Bool → G) (e : E) :
    (subdivideStep (Λ := Λ) e₀ e).holonomy g =
      if h : e = e₀ then g (.inr false) * g (.inr true) else g (.inl ⟨e, h⟩) := by
  unfold subdivideStep
  split_ifs <;> simp [subdivideLinkPath, Path.holonomy_append]

/-- The image of a link of `Λ` in the free group on the links of the subdivided lattice. -/
def subdivideWord (e : E) : FreeGroup ({e // e ≠ e₀} ⊕ Bool) :=
  if h : e = e₀ then .of (.inr false) * .of (.inr true) else .of (.inl ⟨e, h⟩)

theorem word_subdivideStep (e : E) :
    (subdivideStep (Λ := Λ) e₀ e).word = subdivideWord e₀ e :=
  holonomy_subdivideStep e₀ _ e

/-- A path of `Λ` in the subdivided lattice, with `e₀` replaced by `e₁ e₂`. -/
abbrev Path.subdivide {x y : V} (p : Λ.Path x y) :
    (Λ.subdivideLink e₀).Path (some x) (some y) :=
  p.subst some (subdivideStep e₀)

theorem Path.word_subdivide {x y : V} (p : Λ.Path x y) :
    (p.subdivide e₀).word = FreeGroup.lift (subdivideWord e₀) p.word := by
  rw [word_subst]
  simp only [word_subdivideStep]

variable {P : Type*} (plaq : P → Σ v : V, Λ.Path v v)

/-- **The plaquettes of the subdivided lattice**: those of `Λ`, with `e₀` replaced by
`e₁ e₂`. -/
def subdividePlaquettes : P → Σ v : Option V, (Λ.subdivideLink e₀).Path v v :=
  fun i ↦ ⟨some (plaq i).1, (plaq i).2.subdivide e₀⟩

namespace SpanningTree

variable (T : Λ.SpanningTree)

/-- The tree links of the subdivided lattice: the tree links of `Λ` other than `e₀`, the link
`e₂`, and the link `e₁` when `e₀` is a tree link. -/
def subdivideLinks : Set ({e // e ≠ e₀} ⊕ Bool) :=
  {l | Sum.elim (fun e : {e // e ≠ e₀} ↦ e.1 ∈ T.links) (fun b ↦ b = true ∨ e₀ ∈ T.links) l}

omit [DecidableEq E] in
@[simp]
theorem inl_mem_subdivideLinks (e : {e // e ≠ e₀}) :
    Sum.inl e ∈ subdivideLinks e₀ T ↔ e.1 ∈ T.links :=
  Iff.rfl

omit [DecidableEq E] in
@[simp]
theorem inr_mem_subdivideLinks (b : Bool) :
    Sum.inr b ∈ subdivideLinks e₀ T ↔ b = true ∨ e₀ ∈ T.links :=
  Iff.rfl

omit [DecidableEq E] in
theorem inr_true_mem_subdivideLinks : Sum.inr true ∈ subdivideLinks e₀ T :=
  (inr_mem_subdivideLinks e₀ T true).2 (Or.inl rfl)

/-- The tree paths of the subdivided lattice: the tree paths of `Λ`, and to the new vertex the
tree path to the target of `e₀` followed by `e₂` backwards. -/
def subdividePath : ∀ v, (Λ.subdivideLink e₀).Path (some T.root) v
  | some v => (T.path v).subdivide e₀
  | none => ((T.path (Λ.dst e₀)).subdivide e₀).append
      (Path.backward (Λ := Λ.subdivideLink e₀) (Sum.inr true) (.nil none))

theorem word_subdividePath_some (v : V) :
    (subdividePath e₀ T (some v)).word = FreeGroup.lift (subdivideWord e₀) (T.path v).word :=
  Path.word_subdivide e₀ _

theorem word_subdividePath_none :
    (subdividePath e₀ T none).word =
      FreeGroup.lift (subdivideWord e₀) (T.path (Λ.dst e₀)).word *
        (FreeGroup.of (Sum.inr true))⁻¹ := by
  rw [subdividePath, Path.word_append, Path.word_subdivide]
  simp

theorem lift_subdivideWord_mem {w : FreeGroup E}
    (hw : w ∈ Subgroup.closure (FreeGroup.of '' T.links)) :
    FreeGroup.lift (subdivideWord e₀) w ∈
      Subgroup.closure (FreeGroup.of '' subdivideLinks e₀ T) := by
  refine ((Subgroup.closure_le (K := (Subgroup.closure _).comap _)).2 ?_) hw
  rintro _ ⟨e, he, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap, FreeGroup.lift_apply_of, subdivideWord]
  split_ifs with h
  · rw [h] at he
    exact mul_mem
      (Subgroup.subset_closure ⟨_, (inr_mem_subdivideLinks e₀ T _).2 (Or.inr he), rfl⟩)
      (Subgroup.subset_closure ⟨_, inr_true_mem_subdivideLinks e₀ T, rfl⟩)
  · exact Subgroup.subset_closure ⟨.inl ⟨e, h⟩, he, rfl⟩

/-- **The spanning tree of the subdivided lattice**: the tree links of `Λ` other than `e₀`, the
link `e₂`, and `e₁` when `e₀` is a tree link; the new vertex is reached from the target of `e₀`
backwards along `e₂`. -/
def subdivideLink : (Λ.subdivideLink e₀).SpanningTree where
  root := some T.root
  links := subdivideLinks e₀ T
  path := subdividePath e₀ T
  word_path_mem
    | some v => by
      rw [word_subdividePath_some]
      exact lift_subdivideWord_mem e₀ T (T.word_path_mem v)
    | none => by
      rw [word_subdividePath_none]
      exact mul_mem (lift_subdivideWord_mem e₀ T (T.word_path_mem _))
        (inv_mem (Subgroup.subset_closure ⟨_, inr_true_mem_subdivideLinks e₀ T, rfl⟩))
  word_path_mul
    | .inl ⟨e, h⟩, he => by
      have := congrArg (FreeGroup.lift (subdivideWord e₀)) (T.word_path_mul e he)
      rw [map_mul, FreeGroup.lift_apply_of, subdivideWord, dite_eq_right h] at this
      change (subdividePath e₀ T (some _)).word * _ = (subdividePath e₀ T (some _)).word
      rw [word_subdividePath_some, word_subdividePath_some]
      exact this
    | .inr true, _ => by
      change (subdividePath e₀ T none).word * _ = (subdividePath e₀ T (some _)).word
      rw [word_subdividePath_none, word_subdividePath_some, inv_mul_cancel_right]
    | .inr false, he => by
      have he : e₀ ∈ T.links :=
        ((inr_mem_subdivideLinks e₀ T false).1 he).resolve_left Bool.false_ne_true
      have := congrArg (FreeGroup.lift (subdivideWord e₀)) (T.word_path_mul e₀ he)
      rw [map_mul, FreeGroup.lift_apply_of, subdivideWord, dite_eq_left rfl] at this
      change (subdividePath e₀ T (some _)).word * _ = (subdividePath e₀ T none).word
      rw [word_subdividePath_none, word_subdividePath_some, ← this]
      group

@[simp]
theorem root_subdivideLink : (T.subdivideLink e₀).root = some T.root :=
  rfl

end SpanningTree

/-! ### The fundamental group of the subdivided lattice -/

namespace FundamentalGroup

variable (T : Λ.SpanningTree)

omit [DecidableEq E] in
theorem mk_eq_one_of_mem_closure {w : FreeGroup E}
    (hw : w ∈ Subgroup.closure (FreeGroup.of '' T.links)) : mk T plaq w = 1 := by
  refine ((Subgroup.closure_le (K := (mk T plaq).ker)).2 ?_) hw
  rintro _ ⟨e, he, rfl⟩
  exact of_eq_one T plaq he

/-- The configuration on the subdivided lattice of the homomorphism forgetting the new vertex:
`e₁` goes to `e₀` and `e₂` to the identity. -/
def subdivideConfig : {e // e ≠ e₀} ⊕ Bool → FundamentalGroup T plaq :=
  Sum.elim (fun e ↦ PresentedGroup.of (e : E)) fun b ↦ bif b then 1 else PresentedGroup.of e₀

theorem holonomy_subdivideStep_subdivideConfig (e : E) :
    (subdivideStep (Λ := Λ) e₀ e).holonomy (subdivideConfig e₀ plaq T) = PresentedGroup.of e := by
  rw [holonomy_subdivideStep]
  split_ifs with h
  · subst h
    simp [subdivideConfig]
  · rfl

/-- The homomorphism forgetting the new vertex: `e₁` goes to `e₀`, `e₂` to the identity. -/
def ofSubdivide :
    FundamentalGroup (T.subdivideLink e₀) (subdividePlaquettes e₀ plaq) →*
      FundamentalGroup T plaq :=
  (homEquiv _ _).symm
    ⟨subdivideConfig e₀ plaq T, by
      rintro (⟨e, h⟩ | _ | _) he
      · exact of_eq_one T plaq he
      · exact of_eq_one T plaq
          (((SpanningTree.inr_mem_subdivideLinks e₀ T false).1 he).resolve_left
            Bool.false_ne_true)
      · rfl, by
      intro i
      simp only [subdividePlaquettes, Path.holonomy_subst,
        holonomy_subdivideStep_subdivideConfig, holonomy_of, mk_word_plaquette]⟩

/-- The homomorphism including `Λ`: `e₀` goes to `e₁ e₂`. -/
def toSubdivide :
    FundamentalGroup T plaq →*
      FundamentalGroup (T.subdivideLink e₀) (subdividePlaquettes e₀ plaq) :=
  (homEquiv _ _).symm
    ⟨fun e ↦ (subdivideStep e₀ e).holonomy PresentedGroup.of, by
      intro e he
      dsimp only
      rw [holonomy_of, word_subdivideStep]
      refine mk_eq_one_of_mem_closure _ _ ?_
      rw [← FreeGroup.lift_apply_of (f := subdivideWord e₀)]
      exact SpanningTree.lift_subdivideWord_mem e₀ T (Subgroup.subset_closure ⟨e, he, rfl⟩), by
      intro i
      rw [← Path.holonomy_subst some (subdivideStep e₀)]
      exact (holonomy_of _ _ _).trans (mk_word_plaquette _ (subdividePlaquettes e₀ plaq) i)⟩

@[simp]
theorem ofSubdivide_of (l : {e // e ≠ e₀} ⊕ Bool) :
    ofSubdivide e₀ plaq T (PresentedGroup.of l) = subdivideConfig e₀ plaq T l :=
  homEquiv_symm_apply_of _ _ _ _

@[simp]
theorem toSubdivide_of (e : E) :
    toSubdivide e₀ plaq T (PresentedGroup.of e) =
      (subdivideStep (Λ := Λ) e₀ e).holonomy PresentedGroup.of :=
  homEquiv_symm_apply_of _ _ _ _

/-- **Subdividing a link leaves the fundamental group unchanged**: inserting a vertex in the
middle of the link `e₀`, which becomes `e₁ e₂`, and replacing `e₀` by `e₁ e₂` in the plaquettes
gives an isomorphic fundamental group, with `e₁` going to `e₀` and `e₂` to the identity. -/
def subdivideEquiv :
    FundamentalGroup (T.subdivideLink e₀) (subdividePlaquettes e₀ plaq) ≃*
      FundamentalGroup T plaq :=
  (ofSubdivide e₀ plaq T).toMulEquiv (toSubdivide e₀ plaq T)
    (PresentedGroup.ext fun l ↦ by
      have h₂ : (PresentedGroup.of (.inr true) :
          FundamentalGroup (T.subdivideLink e₀) (subdividePlaquettes e₀ plaq)) = 1 :=
        of_eq_one _ _ (SpanningTree.inr_true_mem_subdivideLinks e₀ T)
      rcases l with ⟨e, h⟩ | _ | _
      · simp [subdivideConfig, holonomy_subdivideStep, h]
      · simp [subdivideConfig, holonomy_subdivideStep, h₂]
      · simp [h₂])
    (PresentedGroup.ext fun e ↦ by
      rw [MonoidHom.comp_apply, toSubdivide_of, holonomy_of, ← holonomy_comp_of,
        MonoidHom.id_apply]
      simp only [ofSubdivide_of]
      exact holonomy_subdivideStep_subdivideConfig e₀ plaq T e)

end FundamentalGroup

end Lattice

end LGT
