/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SpecialLinearCasimir
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The cyclic space of a highest vector

In a unitary representation the lowering operators generate an invariant
subspace from a highest vector. The highest vectors in that subspace are
all proportional. This is the algebraic part of the uniqueness argument
for the representation of least Casimir at fixed central character.

The arguments use only the matrix unit relations and the adjoint operation.
-/

noncomputable section

namespace LGT.SpecialLinear

variable {n M : Type*} [LinearOrder n]

section Algebra
variable [AddCommGroup M] [Module ℂ M]

/-- Words in the strictly lower triangular generators acting on one vector. -/
inductive Lowered (e : n → n → Module.End ℂ M) (v : M) : M → Prop
  | start : Lowered e v v
  | next {i j : n} {w : M} (h : j < i) (hw : Lowered e v w) : Lowered e v (e i j w)

/-- The span of the lowering words, including the empty word. -/
def loweringSpace (e : n → n → Module.End ℂ M) (v : M) : Submodule ℂ M :=
  Submodule.span ℂ {w | Lowered e v w}

variable {e : n → n → Module.End ℂ M} {v : M}

theorem mem_loweringSpace (e : n → n → Module.End ℂ M) (v : M) : v ∈ loweringSpace e v :=
  Submodule.subset_span (Lowered.start (e := e) (v := v))

theorem loweringSpace_le {p : Submodule ℂ M} (hv : v ∈ p)
    (hp : ∀ i j, ∀ w ∈ p, e i j w ∈ p) : loweringSpace e v ≤ p := by
  refine Submodule.span_le.mpr fun w (hw : Lowered e v w) ↦ ?_
  induction hw with
  | start => exact hv
  | next _ _ ih => exact hp _ _ _ ih

theorem lower_mem_loweringSpace {i j : n} (h : j < i)
    {w : M} (hw : w ∈ loweringSpace e v) : e i j w ∈ loweringSpace e v := by
  suffices hh : loweringSpace e v ≤ (loweringSpace e v).comap (e i j) from hh hw
  refine Submodule.span_le.mpr fun u (hu : Lowered e v u) ↦ ?_
  exact Submodule.subset_span (Lowered.next h hu)

/-- A highest vector generates a module under lowering alone. -/
theorem IsUnits.invariant_loweringSpace (he : IsUnits e) {r : n → ℂ}
    (hd : ∀ i, e i i v = r i • v) (hu : ∀ i j, i < j → e i j v = 0)
    (i j : n) (w : M) (hw : w ∈ loweringSpace e v) : e i j w ∈ loweringSpace e v := by
  suffices hh : loweringSpace e v ≤ (loweringSpace e v).comap (e i j) from hh hw
  refine Submodule.span_le.mpr fun u (h : Lowered e v u) ↦ ?_
  change e i j u ∈ loweringSpace e v
  induction h generalizing i j with
  | start =>
    rcases lt_trichotomy i j with h | rfl | h
    · rw [hu i j h]
      exact zero_mem _
    · rw [hd]
      exact Submodule.smul_mem _ _ (mem_loweringSpace e v)
    · exact lower_mem_loweringSpace h (mem_loweringSpace e v)
  | next h _ ih =>
    rw [he.comm_apply]
    refine add_mem (lower_mem_loweringSpace h (ih i j)) (sub_mem ?_ ?_)
    · split_ifs
      · exact ih _ _
      · exact zero_mem _
    · split_ifs
      · exact ih _ _
      · exact zero_mem _

end Algebra

section Adjoint
variable [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {e : n → n → Module.End ℂ M} {v w : M}
  (hadj : ∀ i j x y, inner ℂ (e i j x) y = inner ℂ x (e j i y))

include hadj in
/-- In a cyclic highest module no second highest line is possible. -/
theorem mem_line_of_upper_zero (hv : ∀ i j, i < j → e i j v = 0)
    (hw : w ∈ loweringSpace e v) (hu : ∀ i j, i < j → e i j w = 0) :
    w ∈ Submodule.span ℂ {v} := by
  let L := Submodule.span ℂ {v}
  let u := w - L.starProjection w
  have hp : L.starProjection w ∈ L := (L.orthogonalProjectionOnto w).property
  have hu' : u ∈ loweringSpace e v :=
    sub_mem hw (((Submodule.span_singleton_le_iff_mem _ _).mpr (mem_loweringSpace e v)) hp)
  have he : ∀ i j, i < j → e i j u = 0 := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hp
    intro i j h
    simp [u, ← ha, hu i j h, hv i j h]
  have ho : loweringSpace e v ≤ (Submodule.span ℂ {u})ᗮ := by
    refine Submodule.span_le.mpr fun x (hx : Lowered e v x) ↦ ?_
    change x ∈ (Submodule.span ℂ {u})ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    cases hx with
    | start =>
      exact (L.mem_orthogonal' u).mp (Submodule.sub_starProjection_mem_orthogonal w)
        v (Submodule.mem_span_singleton_self v)
    | next h =>
      rw [← hadj, he _ _ h, inner_zero_left]
  have hz : u = 0 := inner_self_eq_zero.mp
    ((Submodule.mem_orthogonal _ _).mp (ho hu') u (Submodule.mem_span_singleton_self _))
  exact Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp hz).symm

omit [LinearOrder n] in
include hadj in
/-- The projection on an invariant finite-dimensional subspace intertwines
the generators. -/
theorem commute_starProjection_of_invariant (W : Submodule ℂ M) [FiniteDimensional ℂ W]
    (hW : ∀ i j, ∀ x ∈ W, e i j x ∈ W) (i j : n) :
    Commute W.starProjection.toLinearMap (e i j) := by
  refine LinearMap.ext fun x ↦ ?_
  change W.starProjection (e i j x) = e i j (W.starProjection x)
  have hp : W.starProjection x ∈ W := (W.orthogonalProjectionOnto x).property
  have hq : e i j (x - W.starProjection x) ∈ Wᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    rw [← hadj]
    exact (W.mem_orthogonal _).mp (Submodule.sub_starProjection_mem_orthogonal x)
      _ (hW _ _ _ hy)
  have hh := (W.starProjection_apply_eq_zero_iff).mpr hq
  rw [map_sub, map_sub, Submodule.starProjection_eq_self_iff.mpr (hW i j _ hp)] at hh
  exact sub_eq_zero.mp hh

omit [LinearOrder n] in
include hadj in
/-- An algebraic projection onto an invariant finite-dimensional subspace. -/
theorem exists_equivariant_projection (W : Submodule ℂ M) [FiniteDimensional ℂ W]
    (hW : ∀ i j, ∀ x ∈ W, e i j x ∈ W) :
    ∃ P : Module.End ℂ M, (∀ i j, Commute P (e i j)) ∧ ∀ x, P x = x ↔ x ∈ W :=
  ⟨W.starProjection.toLinearMap, commute_starProjection_of_invariant hadj W hW,
    fun _ ↦ Submodule.starProjection_eq_self_iff⟩

end Adjoint

end LGT.SpecialLinear

end
