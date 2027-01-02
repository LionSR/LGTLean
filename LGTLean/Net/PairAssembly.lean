/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.PairRoles

/-!
# Computing the entries of the quotient from seven entries of the matrix

Let `A` be a matrix on the directed edges of a finite set `I` that is invariant under the
permutations of `I` that preserve a colouring `f` (`ManyBody.IsColoredPairMatrix A f`). Fix a row
`p`, a directed edge from `x` to `y`. For a directed edge `q` with the colours `k` at its ends, the
entry `A p q` only depends on which ends of `q` are `x`, `y`, or neither. The state of an end is
recorded by `ManyBody.ArrowPair.role p : I → Option Bool`, with the values `some false` at `x`,
`some true` at `y` and `none` elsewhere. Seven pairs of states occur
(`ManyBody.ArrowPair.patterns`), since the two ends of `q` are different. Hence

`∑_{q with the colours k} A p q = ∑_{seven patterns t} (number of q with the pattern t) · (one entry
of A)`.

The numbers are computed from the numbers of vertices of each colour
(`ManyBody.ArrowPair.roleCount`). So an entry of the quotient of `LGTLean/Net/PairCompression.lean`
needs at most seven entries of `A`, for any number of vertices.

## Main results

* `ManyBody.ArrowPair.sum_seven`: the formula above.
* `ManyBody.PairMarkers.assemble`: the formula for the entries of the quotient.
-/

open Matrix Finset

noncomputable section

namespace ManyBody

variable {I C K : Type*} [LinearOrder I]

namespace ArrowPair

/-- The pair of colours `k` and the pair of states `t` as a pair of refined colours. -/
def withRoles (k : C × C) (t : Option Bool × Option Bool) :=
  ((k.1, t.1), (k.2, t.2))

/-- The ends of `q` have the refined colours `withRoles k t` if and only if they have the colours
`k` and the states `t` relative to `p`. -/
theorem withRoles_iff (f : I → C) (p q : ArrowPair I) (k : C × C)
    (t : Option Bool × Option Bool) :
    colors (fun i ↦ (f i, role p i)) q = withRoles k t ↔
      colors f q = k ∧ colors (role p) q = t := by
  obtain ⟨_, _⟩ := k
  obtain ⟨_, _⟩ := t
  simp [withRoles, colors]
  tauto

open scoped Classical in
/-- An entry `A p q` for a directed edge `q` with the colours `k` whose ends have the states `t`
relative to `p`, or zero if there is no such `q`. -/
def readEntry [Zero K] (A : Matrix (ArrowPair I) (ArrowPair I) K)
    (f : I → C) (p : ArrowPair I) (k : C × C) (t : Option Bool × Option Bool) : K :=
  if h : ∃ q, colors (fun i ↦ (f i, role p i)) q = withRoles k t then
    A p h.choose else 0

variable {f : I → C} {A : Matrix (ArrowPair I) (ArrowPair I) K}

/-- For a matrix that is invariant for the colouring `f`, every `q` with the colours `k` and the
states `t` gives the same entry `A p q`. -/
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

/-- The sum of `A p q` over all `q` with the colours `k` is the sum over the seven pairs of states
of the number of such `q` times one entry. -/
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

/-- **The entries of the quotient matrix**: each of them is a sum of seven terms, an entry of `A`
times a number that is computed from the numbers of vertices with given refined colours. -/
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
