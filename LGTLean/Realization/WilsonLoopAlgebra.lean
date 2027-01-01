/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.ElectricLoopAlgebra
import LGTLean.Realization.SpecialUnitaryGroup
import QICLean.Probability.Haar.UnitaryHaar

/-!
# The Wilson loops generate the gauge-invariant functions of the links

For a compact group `G` with a continuous representation `D` of dimension `N` whose image contains
`SU(N)`, in particular for `SU(N)` and `U(N)` in the fundamental representation, a polynomial
function of the links, a polynomial in the matrix elements of the `D(g_e)` and `D(g_e)⁻¹`, is
gauge invariant if and only if it is a polynomial in the Wilson loops `tr D(hol_p g)`
(`LGT.LinkFunction.mem_loopAlgebra_iff`). These functions act as the operators diagonal in the
group-element basis. The lattice may be infinite and disconnected, and the links are not
truncated.

This is the statement of Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 661–670 ("Gauge
invariance forces us to consider only group traces of products of group elements along close
paths", "with the group elements usually in the fundamental representation") for the functions of
the group elements. It fails for some finite groups (`LGTLean/Examples/D4WilsonLoops.lean`); the
hypothesis on the image of `D` is what the groups `SU(N)` and `U(N)` of the source satisfy.
Recorded in `docs/paper-gaps/zcr16_gauge_invariant_operators.tex`.

It is the case without electric fields of the theorem that the Wilson loops with insertions of
electric fields generate the gauge-invariant operators
(`LGT.ElectricFields.mem_insertionAlgebra_iff`).

## Main results

* `LGT.LinkFunction.mem_loopAlgebra_iff` — **the generation theorem**.
* `LGT.LinkFunction.mem_loopAlgebra_specialUnitaryGroup_iff`,
  `LGT.LinkFunction.mem_loopAlgebra_unitaryGroup_iff` — its cases `SU(N)` and `U(N)`.
-/

open Matrix

noncomputable section

namespace LGT

namespace LinkFunction

open GroupElement

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {V E : Type*} {Λ : Lattice V E}

variable (D Λ) in
/-- The functions of the links alone, without electric fields. -/
def pureFields : ElectricFields D Λ Empty (polynomialAlgebra D E) where
  link := AlgHom.id ℂ _
  loc := Empty.elim
  el := Empty.elim
  act := translate D Λ
  act_link _ _ _ h := (Subtype.ext (funext h)).symm
  act_el _ f := f.elim
  el_link f := f.elim
  el_el f := f.elim

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- **The Wilson loops in the fundamental representation generate the gauge-invariant functions of
the links** (arXiv:1503.02312, lines 661–670: "Gauge invariance forces us to consider only group
traces of products of group elements along close paths"). For a compact group with a continuous
representation `D` whose image contains `SU(N)`, a function of the links that is a polynomial in
the matrix elements of the `D(g_e)` and `D(g_e)⁻¹` is gauge invariant if and only if it is a
polynomial in the traces `tr D(hol_p g)` of the closed paths. The lattice may be infinite and
disconnected. -/
theorem mem_loopAlgebra_iff (hD : Continuous D)
    (hSU : ∀ U ∈ specialUnitaryGroup n ℂ, ∃ g, D g = U) (f : (E → G) → ℂ) :
    f ∈ loopAlgebra D Λ ↔
      f ∈ polynomialAlgebra D E ∧ ∀ (k : V → G) g, f (gaugeAct (Λ := Λ) k g) = f g := by
  refine ⟨fun hf ↦ ⟨loopAlgebra_le_polynomialAlgebra hf, apply_gaugeAct_of_mem_loopAlgebra hf⟩,
    fun ⟨hf, hinv⟩ ↦ ?_⟩
  have h := ((pureFields D Λ).mem_insertionAlgebra_iff hD hSU ⟨f, hf⟩).mpr
    ⟨Algebra.subset_adjoin (.inl ⟨_, rfl⟩), fun k ↦ Subtype.ext (funext fun g ↦ hinv k⁻¹ g)⟩
  have hle : (pureFields D Λ).insertionAlgebra ≤
      (loopAlgebra D Λ).comap (polynomialAlgebra D E).val := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, l, rfl⟩
    cases l with
    | path p =>
      refine Algebra.subset_adjoin ⟨x, p, funext fun g ↦ ?_⟩
      change (∑ a, (⟨fun g ↦ D (p.holonomy g) a a, _⟩ : polynomialAlgebra D E)).val g = _
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      rfl
    | insert f => exact f.elim
  exact hle h

/-- **`SU(N)`: the Wilson loops of the fundamental representation generate the gauge-invariant
polynomial functions of the links.** -/
theorem mem_loopAlgebra_specialUnitaryGroup_iff (f : (E → specialUnitaryGroup n ℂ) → ℂ) :
    f ∈ loopAlgebra (specialUnitaryGroup n ℂ).subtype Λ ↔
      f ∈ polynomialAlgebra (specialUnitaryGroup n ℂ).subtype E ∧
        ∀ (k : V → specialUnitaryGroup n ℂ) g, f (gaugeAct (Λ := Λ) k g) = f g :=
  mem_loopAlgebra_iff continuous_subtypeVal (fun U hU ↦ ⟨⟨U, hU⟩, rfl⟩) f

/-- **`U(N)`: the Wilson loops of the fundamental representation generate the gauge-invariant
polynomial functions of the links.** -/
theorem mem_loopAlgebra_unitaryGroup_iff (f : (E → unitaryGroup n ℂ) → ℂ) :
    f ∈ loopAlgebra (unitaryGroup n ℂ).subtype Λ ↔
      f ∈ polynomialAlgebra (unitaryGroup n ℂ).subtype E ∧
        ∀ (k : V → unitaryGroup n ℂ) g, f (gaugeAct (Λ := Λ) k g) = f g :=
  mem_loopAlgebra_iff continuous_subtypeVal (fun U hU ↦ ⟨⟨U, hU.1⟩, rfl⟩) f

end LinkFunction

end LGT
