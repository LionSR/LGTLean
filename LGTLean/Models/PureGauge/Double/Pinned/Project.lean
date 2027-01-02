/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.Star

/-!
# The projection of a pinned state to a space that is invariant at some of the pins

Let `Λ` be a lattice with finitely many vertices and links in which any two vertices are joined by a
path, and `G` a finite group. For a set `S` of vertices, the pins, `Pinned.state G Λ S` is the
normalized uniform superposition of the configurations that arise from the constant `1` by a gauge
transformation equal to `1` on `S`, and `Pinned.density G Λ S` the projection onto it. Let
`wave G Λ S` be the sum of these basis vectors without normalization.

Let `T` and `R` be disjoint sets of vertices, and `W` a subspace whose vectors are fixed by the
averages over the gauge transformations at the vertices of `T`. If `W` contains `wave G Λ R`, then
the orthogonal projection onto `W` maps

    wave G Λ (T ∪ R)  to  |G| ^ (-n) * wave G Λ R,

where `n = |T|` if `R` is not empty and `n = |T| - 1`, or `0` for `T = ∅`, if `R` is empty
(`debit R T`). Further constraints on `W` do not matter.

The proof computes the inner product with a vector of `W` by removing the vertices of `T` one after
the other (`LGT.QuantumDouble.Pinned.release`). If `R` is empty, the last pin can be removed without
a factor.

## Main definitions

* `LGT.QuantumDouble.Pinned.debit`: the exponent `n`.

## Main results

* `LGT.QuantumDouble.Pinned.against`: the inner products.
* `LGT.QuantumDouble.Pinned.project`: the projection.
-/

open Matrix Finset LGT.GroupElement ManyBody ManyBody.Syndrome
open scoped InnerProductSpace

noncomputable section

namespace LGT.QuantumDouble.Pinned

variable {V E P : Type*} {G : Type*} [Group G] {Λ : Lattice V E}
  {plaq : P → Σ v : V, Λ.Path v v} {v w : V} {R S T : Finset V}
  {x : E → G} {k l : V → G}
variable [DecidableEq V] [DecidableEq E] [Fintype E]
  [Fintype G] {z : EuclideanSpace ℂ (E → G)}
  {W : Submodule ℂ (EuclideanSpace ℂ (E → G))}

local notation "ℋ" => EuclideanSpace ℂ (E → G)
local notation "q" => Fintype.card G

/-- The exponent `|T|` if `R` is not empty, and `|T| - 1`, or `0` if `T` is empty, otherwise. -/
def debit (R T : Finset V) := T.card - if R = ∅ then 1 else 0

omit [DecidableEq E] [Fintype E] [Fintype G] in
/-- If `T ∪ R` is not empty and `v ∉ T`, then adding `v` to `T` increases the exponent by one. -/
theorem debit_succ (hv : v ∉ T) (h : (T ∪ R).Nonempty) :
    debit R (insert v T) = debit R T + 1 := by
  rw [debit, debit, card_insert_of_notMem hv]
  by_cases hr : R = ∅
  · rw [hr, union_empty] at h
    rw [ite_eq_left hr]
    have := card_pos.2 h
    omega
  rw [ite_eq_right hr]
  omega

/-- Let any two vertices be joined by a path, and let `T` and `R` be disjoint. If `z` is fixed
by the averages at the vertices of `T`, then
`⟨z, wave (T ∪ R)⟩ = |G| ^ (-debit R T) * ⟨z, wave R⟩`. -/
theorem against [Finite V] (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (hd : Disjoint T R)
    (hz : ∀ v ∈ T, vertexAverage Λ v z = z) :
    ⟪z, wave G Λ (T ∪ R)⟫_ℂ =
      (q : ℂ)⁻¹ ^ debit R T * ⟪z, wave G Λ R⟫_ℂ := by
  classical
  let := Fintype.ofFinite V
  induction T using Finset.induction_on with
  | empty => simp [debit]
  | @insert v T hv ih =>
    have hv' := disjoint_left.1 hd (mem_insert_self ..)
    have he := ih (hd.mono_left (subset_insert ..)) fun _ h ↦ hz _ (mem_insert_of_mem h)
    rw [insert_union]
    rcases (T ∪ R).eq_empty_or_nonempty with hs | hs
    · obtain ⟨rfl, rfl⟩ := union_eq_empty.1 hs
      simp [wave_singleton, debit]
    have ha := (isSymmetric_vertexAverage Λ v) z (wave G Λ (insert v (T ∪ R)))
    rw [hz v (mem_insert_self ..), release hΛ hs (notMem_union.2 ⟨hv, hv'⟩),
      inner_smul_right, he] at ha
    rw [ha, debit_succ hv hs, pow_succ', mul_assoc]

/-- Let any two vertices be joined by a path, and let `T` and `R` be disjoint. If all vectors of
`W` are fixed by the averages at the vertices of `T` and `W` contains `wave G Λ R`, then the
projection of `wave G Λ (T ∪ R)` onto `W` is `|G| ^ (-debit R T) * wave G Λ R`. -/
theorem project [Finite V] (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (hd : Disjoint T R)
    (hW : ∀ v ∈ T, ∀ u ∈ W, vertexAverage Λ v u = u) (hw : wave G Λ R ∈ W) :
    W.starProjection (wave G Λ (T ∪ R)) =
      ((q : ℂ)⁻¹ ^ debit R T) • wave G Λ R := by
  refine W.eq_starProjection_of_mem_of_inner_eq_zero (W.smul_mem _ hw) fun u hu ↦ ?_
  rw [inner_eq_zero_symm, inner_sub_right, inner_smul_right,
    against hΛ hd (fun v hv ↦ hW v hv u hu), sub_self]

end LGT.QuantumDouble.Pinned

end
