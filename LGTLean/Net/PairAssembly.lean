/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairRoles

/-!
# Assembling a condensed matrix with seven samples per entry

For each row and target cell, collect the columns by the seven possible
endpoint overlaps. One sample suffices in each nonempty class. Its
coefficient is computed from the histogram of vertex labels. The choice
of sample depends on the labels alone. This file belongs in QICLean.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I C K : Type*} [LinearOrder I]

namespace ArrowPair

/-- Pair the two colours with the roles of the two endpoints. -/
def withRoles (k : C × C) (t : Option Bool × Option Bool) :=
  ((k.1, t.1), (k.2, t.2))

theorem withRoles_iff (f : I → C) (p q : ArrowPair I) (k : C × C)
    (t : Option Bool × Option Bool) :
    colors (fun i ↦ (f i, role p i)) q = withRoles k t ↔
      colors f q = k ∧ colors (role p) q = t := by
  obtain ⟨_, _⟩ := k
  obtain ⟨_, _⟩ := t
  simp [withRoles, colors]
  tauto

open scoped Classical in
/-- One entry, or zero when the pattern does not occur. -/
def readEntry [Zero K] (A : Matrix (ArrowPair I) (ArrowPair I) K)
    (f : I → C) (p : ArrowPair I) (k : C × C) (t : Option Bool × Option Bool) : K :=
  if h : ∃ q, colors (fun i ↦ (f i, role p i)) q = withRoles k t then
    A p h.choose else 0

variable {f : I → C} {A : Matrix (ArrowPair I) (ArrowPair I) K}

theorem readEntry_eq [Zero K] (h : IsColoredPairMatrix A f)
    (p q : ArrowPair I) (k : C × C) (t : Option Bool × Option Bool)
    (he : colors (fun i ↦ (f i, role p i)) q = withRoles k t) :
    readEntry A f p k t = A p q := by
  let g := fun i ↦ (f i, role p i)
  have hs : ∃ q, colors g q = withRoles k t := ⟨q, he⟩
  rw [readEntry, dite_eq_left hs]
  obtain ⟨σ, hσ, hq⟩ := exists_relabel (he.trans hs.choose_spec.symm)
  have hr (i) : role p (σ i) = role p i := congrArg Prod.snd (hσ i)
  have hp : relabel σ p = p := by
    apply ArrowPair.ext
    · rw [src_relabel, ← role_source, hr, role_source]
    · rw [dst_relabel, ← role_dest, hr, role_dest]
  simpa only [hp, hq] using h σ (fun i ↦ congrArg Prod.fst (hσ i)) p q

variable [DecidableEq C] [Fintype I] [Field K]

/-- The row sum over one cell has an exact seven-term formula. -/
theorem sum_seven (h : IsColoredPairMatrix A f) (p : ArrowPair I) (k : C × C) :
    ∑ q ∈ univ.filter (fun q ↦ colors f q = k), A p q =
      ∑ t ∈ patterns,
        (pairCount (roleCount (vertexCount f) (colors f p)) (withRoles k t) : K) *
          readEntry A f p k t := by
  rw [← sum_fiberwise_of_maps_to (g := colors (role p)) (t := patterns)
    (fun q _ ↦ mem_patterns p q)]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [filter_filter, ← vertexCount_role, ← card_colors, ← nsmul_eq_mul, ← sum_const]
  simp only [withRoles_iff]
  refine sum_congr rfl fun q hq ↦ ?_
  exact (readEntry_eq h p q k t ((withRoles_iff ..).mpr (mem_filter.mp hq).2)).symm

end ArrowPair

open ArrowPair

/-- **Dimension-independent entry access** for the quotient after forming the histogram. -/
theorem PairMarkers.assemble [Fintype I] [DecidableEq C] [Field K]
    {f : I → C} (u : PairMarkers f) {A : Matrix (ArrowPair I) (ArrowPair I) K}
    (h : IsColoredPairMatrix A f) (p : ArrowPair I) (k : u.Cell) :
    u.quotient A (u.cell p) k =
      ∑ t ∈ patterns,
        (pairCount (roleCount (vertexCount u.label) (u.cell p).val)
          (withRoles k.val t) : K) * readEntry A u.label p k.val t := by
  have he (q) : u.cell q = k ↔ colors u.label q = k.val := Subtype.ext_iff
  rw [u.quotient_apply h]
  simp only [he]
  exact sum_seven (u.colored h) p k.val

end ManyBody

end
