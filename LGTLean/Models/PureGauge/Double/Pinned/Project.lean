/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.Double.Pinned.Star

/-!
# Projection by releasing a set of pins

A subspace may impose further tests beyond the released stars,
provided it contains the wave after the release.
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

/-- Number of independent pins released. An empty residual pin set
gives the global gauge redundancy back. -/
def debit (R T : Finset V) := T.card - if R = ∅ then 1 else 0

omit [DecidableEq E] [Fintype E] [Fintype G] in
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

/-- Exact projection as a vector, before normalization. -/
theorem project [Finite V] (hΛ : ∀ i j, Nonempty (Λ.Path i j)) (hd : Disjoint T R)
    (hW : ∀ v ∈ T, ∀ u ∈ W, vertexAverage Λ v u = u) (hw : wave G Λ R ∈ W) :
    W.starProjection (wave G Λ (T ∪ R)) =
      ((q : ℂ)⁻¹ ^ debit R T) • wave G Λ R := by
  refine W.eq_starProjection_of_mem_of_inner_eq_zero (W.smul_mem _ hw) fun u hu ↦ ?_
  rw [inner_eq_zero_symm, inner_sub_right, inner_smul_right,
    against hΛ hd (fun v hv ↦ hW v hv u hu), sub_self]

end LGT.QuantumDouble.Pinned

end
