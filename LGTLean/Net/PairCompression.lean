/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairMarkers
import LGTLean.Net.OrbitCompression

/-!
# A bounded quotient for any coloured pair matrix

Use all *realized* ordered pairs of refined colours. With two markers
per colour the quotient has at most `9 m²` rows, independently of the
number of vertices. Each row sum can be taken at any representative.
This file belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I C K : Type*} [LinearOrder I] [Fintype I] [DecidableEq C] [Field K]

open ArrowPair

namespace PairMarkers

variable {f : I → C} (u : PairMarkers f)

/-- The original colour and the marker. -/
def label (i : I) := (f i, u.tag i)

/-- Empty cells are excluded. -/
abbrev Cell := Set.range (colors u.label)

def cell : ArrowPair I → u.Cell := Set.rangeFactorization _

omit [Fintype I] [DecidableEq C] in
theorem onto : Function.Surjective u.cell := Set.rangeFactorization_surjective

theorem card_le [Fintype C] :
    Fintype.card u.Cell ≤ min (Fintype.card (ArrowPair I)) (9 * (Fintype.card C) ^ 2) := by
  refine le_min (Fintype.card_range_le _) ((Fintype.card_subtype_le _).trans ?_)
  simp only [Fintype.card_prod, Fintype.card_fin]
  exact le_of_eq (by ring)

/-- The quotient is defined without any invariance hypothesis. -/
def quotient (A : Matrix (ArrowPair I) (ArrowPair I) K) : Matrix u.Cell u.Cell K :=
  .of fun j k ↦ ∑ q ∈ univ.filter (fun q ↦ u.cell q = k), A (u.onto j).choose q

variable {A : Matrix (ArrowPair I) (ArrowPair I) K}

omit [Fintype I] [DecidableEq C] [Field K] in
theorem colored (h : IsColoredPairMatrix A f) : IsColoredPairMatrix A u.label :=
  h.refine _ (fun _ _ he ↦ congrArg Prod.fst he)

/-- Row representative independence gives equitability. -/
theorem quotient_apply (h : IsColoredPairMatrix A f) (p : ArrowPair I) (k : u.Cell) :
    u.quotient A (u.cell p) k = ∑ q ∈ univ.filter (fun q ↦ u.cell q = k), A p q := by
  let p' := (u.onto (u.cell p)).choose
  have he : colors u.label p' = colors u.label p :=
    congrArg Subtype.val (u.onto (u.cell p)).choose_spec
  obtain ⟨σ, hσ, hp⟩ := exists_relabel he
  have hc (q) : u.cell (relabel σ q) = u.cell q := Subtype.ext (colors_relabel hσ q)
  refine sum_equiv (relabel σ) (fun q ↦ by simp [hc]) fun q _ ↦ ?_
  exact ((congrArg (fun t ↦ A t (relabel σ q)) hp.symm).trans (u.colored h σ hσ p' q)).symm

/-- The quotient preserves the minimal polynomial and all spectral values. -/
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
