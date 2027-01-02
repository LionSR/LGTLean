/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairMarkers
import LGTLean.Net.OrbitCompression

/-!
# A small quotient of a matrix on coloured directed edges

Let `f : I → C` be a colouring of a finite linearly ordered set with `m` colours, and let `A` be a
matrix over a field on the directed edges between distinct points of `I` (`ManyBody.ArrowPair I`),
invariant under all permutations of `I` that preserve `f` (`ManyBody.IsColoredPairMatrix A f`). Mark
at most two vertices of every colour (`ManyBody.PairMarkers f`), and put two directed edges into the
same class if their initial points have the same colour and mark, and so have their end points.
There are at most `9 m²` classes, for any number of vertices.

The sums of the entries of `A` over a class of columns only depend on the class of the row. They
form the quotient matrix `ManyBody.PairMarkers.quotient`. Since every directed edge is related by a
symmetry of `A` to one that is alone in its class, the quotient has the same minimal polynomial and
the same spectrum as `A` (`ManyBody.IsOrbitCompression`, `LGTLean/Net/OrbitCompression.lean`).

## Main results

* `ManyBody.PairMarkers.card_le`: the number of classes.
* `ManyBody.PairMarkers.quotient_apply`: the entries of the quotient, from any row of the class.
* `ManyBody.PairMarkers.compression`: the quotient satisfies `ManyBody.IsOrbitCompression`.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I C K : Type*} [LinearOrder I] [Fintype I] [DecidableEq C] [Field K]

open ArrowPair

namespace PairMarkers

variable {f : I → C} (u : PairMarkers f)

/-- The refined colour of a vertex: its colour and its mark. -/
def label (i : I) := (f i, u.tag i)

/-- The classes of directed edges: the pairs of refined colours of the initial and the end point
that occur. -/
abbrev Cell := Set.range (colors u.label)

/-- The class of a directed edge. -/
def cell : ArrowPair I → u.Cell := Set.rangeFactorization _

omit [Fintype I] [DecidableEq C] in
/-- Every class contains a directed edge. -/
theorem onto : Function.Surjective u.cell := Set.rangeFactorization_surjective

/-- There are at most `9 m²` classes for `m` colours, and not more than there are directed edges. -/
theorem card_le [Fintype C] :
    Fintype.card u.Cell ≤ min (Fintype.card (ArrowPair I)) (9 * (Fintype.card C) ^ 2) := by
  refine le_min (Fintype.card_range_le _) ((Fintype.card_subtype_le _).trans ?_)
  simp only [Fintype.card_prod, Fintype.card_fin]
  exact le_of_eq (by ring)

/-- The matrix of the sums of the entries of `A` over the columns in a class, for a chosen row of
every class. No invariance of `A` is assumed in the definition. -/
def quotient (A : Matrix (ArrowPair I) (ArrowPair I) K) : Matrix u.Cell u.Cell K :=
  .of fun j k ↦ ∑ q ∈ univ.filter (fun q ↦ u.cell q = k), A (u.onto j).choose q

variable {A : Matrix (ArrowPair I) (ArrowPair I) K}

omit [Fintype I] [DecidableEq C] [Field K] in
/-- A matrix that is invariant for the colouring `f` is invariant for the refined colouring. -/
theorem colored (h : IsColoredPairMatrix A f) : IsColoredPairMatrix A u.label :=
  h.refine _ (fun _ _ he ↦ congrArg Prod.fst he)

/-- If `A` is invariant for the colouring `f`, the entry of the quotient can be computed with any
row `p` of the class: it is `∑ A p q` over the `q` in the class `k`. -/
theorem quotient_apply (h : IsColoredPairMatrix A f) (p : ArrowPair I) (k : u.Cell) :
    u.quotient A (u.cell p) k = ∑ q ∈ univ.filter (fun q ↦ u.cell q = k), A p q := by
  let p' := (u.onto (u.cell p)).choose
  have he : colors u.label p' = colors u.label p :=
    congrArg Subtype.val (u.onto (u.cell p)).choose_spec
  obtain ⟨σ, hσ, hp⟩ := exists_relabel he
  have hc (q) : u.cell (relabel σ q) = u.cell q := Subtype.ext (colors_relabel hσ q)
  refine sum_equiv (relabel σ) (fun q ↦ by simp [hc]) fun q _ ↦ ?_
  exact ((congrArg (fun t ↦ A t (relabel σ q)) hp.symm).trans (u.colored h σ hσ p' q)).symm

/-- For a matrix `A` that is invariant for the colouring `f`, the quotient and the representatives
satisfy `ManyBody.IsOrbitCompression`. So `A` and the quotient have the same minimal polynomial. -/
theorem compression (h : IsColoredPairMatrix A f) :
    IsOrbitCompression A (u.quotient A) u.cell u.rep where
  onto := u.onto
  sum p k := (u.quotient_apply h p k).symm
  singleton p q he := u.fixed p q (congrArg Subtype.val he)
  orbit p := by
    obtain ⟨σ, hσ, hp⟩ := exists_relabel (u.colors_rep p).symm
    exact ⟨relabel σ, hp, h σ hσ⟩

end PairMarkers

end ManyBody

end
