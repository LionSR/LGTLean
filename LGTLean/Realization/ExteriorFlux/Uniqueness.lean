/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ExteriorFlux.Highest
import LGTLean.Realization.ExteriorFlux.Lowering
import LGTLean.Realization.ExteriorFlux.Translations
import LGTLean.Realization.WeightGap

/-!
# Uniqueness of the representation at fixed highest weight

Suppose two matrix element spaces contained nonzero highest vectors `f,g`
of the same weight. The cyclic space of their sum is invariant under left
translations. Consequently its projection preserves every isotypic space.
If the labels were distinct, the cyclic space would contain `f`, although
its highest line is spanned by `f + g`. This proves uniqueness without using
the classification of irreducible representations.

We use the convention for the electric fields of arXiv:1409.3085v2, line 112.
-/

open MeasureTheory
open Matrix Finset LGT.SpecialLinear LGT.CompactGroup
noncomputable section

namespace LGT.RepFunctions

variable {N : ℕ}
  [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]

local notation "D₀" => specialUnitaryHom (Fin N)
local notation "E₀" => fun i j : Fin N ↦ leftGen D₀ (tracelessUnit i j)


variable {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  {R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))}


private theorem lower_le_blocks {J K : ι} (hb : IsIrrepBasis R b) {f g : Space D₀}
    (hf : f ∈ isotypic b J) (hg : g ∈ isotypic b K) :
    loweringSpace E₀ (f + g) ≤ isotypic b J ⊔ isotypic b K := by
  refine loweringSpace_le (Submodule.mem_sup.mpr ⟨_, hf, _, hg, rfl⟩) ?_
  intro i j w hw
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hw
  exact Submodule.mem_sup.mpr
    ⟨_, leftGen_mem_isotypic hb _ hu, _, leftGen_mem_isotypic hb _ hv,
      (map_add _ _ _).symm⟩

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
  [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
  [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] in
private theorem eq_label_of_lowered {J K : ι} {f g : Space D₀}
    (hf : f ∈ isotypic b J) (hg : g ∈ isotypic b K) (hf' : f ≠ 0) (hg' : g ≠ 0)
    {P : Module.End ℂ (Space D₀)}
    (hP : ∀ {I : ι} {u : Space D₀}, u ∈ isotypic b I → P u ∈ isotypic b I)
    (hs : P (f + g) = f + g)
    (ht : P f = f → f ∈ Submodule.span ℂ {f + g}) : J = K := by
  by_contra h
  have hd := Submodule.disjoint_def.mp (disjoint_isotypic (b := b) h)
  have he : P f = f := by
    apply sub_eq_zero.mp
    refine hd _ (sub_mem (hP hf) hf) ?_
    have heq : P f - f = g - P g := by
      rw [map_add] at hs
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hs, add_comm f])
    rw [heq]
    exact sub_mem hg (hP hg)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (ht he)
  rw [smul_add] at hc
  have hcg : c • g = 0 := by
    refine hd _ ?_ (Submodule.smul_mem _ _ hg)
    rw [(eq_sub_iff_add_eq'.mpr hc)]
    exact sub_mem hf (Submodule.smul_mem _ _ hf)
  have hc0 := (smul_eq_zero.mp hcg).resolve_right hg'
  rw [hcg, hc0, zero_smul, zero_add] at hc
  exact hf' hc.symm

/-- Two highest vectors of the same weight belong to the same irreducible
representation label, if each is supported in a single block. -/
theorem eq_label_of_highest {J K : ι} (hb : IsIrrepBasis R b) {f g : Space D₀}
    (hf : f ∈ isotypic b J) (hg : g ∈ isotypic b K) (hf' : f ≠ 0) (hg' : g ≠ 0)
    {r : Fin N → ℝ} (h1 : IsHighest f r) (h2 : IsHighest g r) : J = K := by
  let μ : Measure (specialUnitaryGroup (Fin N) ℂ) := Measure.haarMeasure ⊤
  let core := haarCore μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup
  let _ : NormedAddCommGroup (Space D₀) := core.toNormedAddCommGroup
  let _ : InnerProductSpace ℂ (Space D₀) := InnerProductSpace.ofCore core.toCore
  let e := E₀
  let p := loweringSpace e (f + g)
  have hp : FiniteDimensional ℂ p := Submodule.finiteDimensional_of_le (lower_le_blocks hb hf hg)
  have hadj : ∀ i j x y, inner ℂ (e i j x) y = inner ℂ x (e j i y) := by
    intro i j x y
    have hu : (tracelessUnit j i).val = (tracelessUnit i j).valᴴ := by
      by_cases h : i = j <;> simp [tracelessUnit, h, eq_comm]
    exact haarInner_leftGen_of_conjTranspose μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup hu x y
  have hd : ∀ i, e i i (f + g) = (r i : ℂ) • (f + g) := fun i ↦ by
    simp only [e, map_add, h1.1, h2.1, smul_add]
  have hu : ∀ i j, i < j → e i j (f + g) = 0 := fun i j h ↦ by
    simp only [e, map_add, h1.2 i j h, h2.2 i j h, zero_add]
  have hpres : ∀ i j, ∀ w ∈ p, e i j w ∈ p :=
    isUnits_tracelessUnit.invariant_loweringSpace hd hu
  obtain ⟨P, hP, hfix⟩ := exists_equivariant_projection hadj p hpres
  refine eq_label_of_lowered hf hg hf' hg' (P := P)
    (fun hx ↦ hb.mem_of_commute_leftHom (commute_tracelessUnits hP) hx) ?_ ?_
  · exact (hfix _).mpr (mem_loweringSpace e _)
  · intro h
    exact mem_line_of_upper_zero hadj hu ((hfix _).mp h) h1.2

end LGT.RepFunctions

end
