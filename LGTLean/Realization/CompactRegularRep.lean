/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The regular representations of a compact group

For a compact group `G` the wave functions `⟨g | ψ⟩` of a link in the group element basis are the
square-integrable functions on `G`; the sums over `g` and the order `|G|` of a finite group become
the Haar measure (arXiv:1409.3085v2, lines 76–80: "`G` any finite or compact Lie group"). The left
and right group actions `Θ^L`, `Θ^R` on the link (arXiv:1409.3085v2, lines 103–110) are the left
and right translations.

Let `μ` be a left invariant probability measure on a compact Hausdorff group. This file proves the
following.

* **`μ` is the Haar measure** (`LGT.CompactGroup.eq_of_isMulLeftInvariant`); it is also right
  invariant, invariant under inversion, and gives positive mass to every nonempty open set. No
  countability assumption is made.
* **The left and right regular representations** `LGT.CompactGroup.leftRegular`,
  `LGT.CompactGroup.rightRegular` of `G` on `L²(G, μ)`, `(λ_h f)(g) = f(h⁻¹ g)` and
  `(ρ_h f)(g) = f(g h)`, are homomorphisms into the linear isometry equivalences, that is the
  unitary operators (`Unitary.linearIsometryEquiv`). They commute
  (`LGT.CompactGroup.leftRegular_rightRegular`).

This file mentions no gauge theory; it belongs in QICLean or Mathlib and moves to QICLean with the
Peter–Weyl theorem of `LGTLean/Realization/CompactPeterWeyl.lean`.

## Main definitions

* `LGT.CompactGroup.leftTranslate`, `LGT.CompactGroup.rightTranslate` — the translations of
  `L²(G)` as linear isometries.
* `LGT.CompactGroup.leftRegular`, `LGT.CompactGroup.rightRegular` — the regular representations.

## Main results

* `LGT.CompactGroup.eq_of_isMulLeftInvariant`,
  `LGT.CompactGroup.isMulRightInvariant`, `LGT.CompactGroup.isInvInvariant`.
* `LGT.CompactGroup.leftRegular_rightRegular` — the two actions commute.
* `LGT.CompactGroup.leftRegular_toLp`, `LGT.CompactGroup.rightRegular_toLp` — the actions on the
  classes of continuous functions.

## References

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 76–110.
* J. Kull, A. Molnár, E. Zohar, J. I. Cirac, arXiv:1708.00362v2, lines 905–919.
-/

open MeasureTheory

noncomputable section

namespace LGT

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-! ### Invariance of the Haar measure -/

section Haar

variable (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- A left invariant probability measure on a compact group is a Haar measure. -/
instance (priority := 100) isHaarMeasure : μ.IsHaarMeasure :=
  Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ (by simp)
    (by simp) (by simp)

/-- **The Haar measure of a compact group is its only left invariant probability measure.** -/
theorem eq_of_isMulLeftInvariant (ν : Measure G) [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] : ν = μ := by
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace ν μ
  have hu := congrArg (fun m : Measure G ↦ m Set.univ) h
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  rw [h, ENNReal.coe_eq_one.1 hu.symm, one_smul]

/-- **The Haar measure of a compact group is right invariant**: its image under `g ↦ g h` is a
left invariant probability measure, hence the Haar measure. This is the invariance behind the
right action `Θ^R` on the link (arXiv:1409.3085v2, lines 103–110). -/
instance (priority := 100) isMulRightInvariant : μ.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have : IsProbabilityMeasure (μ.map (· * g)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).2
        inferInstance
    exact eq_of_isMulLeftInvariant μ _

/-- **The Haar measure of a compact group is invariant under inversion**: its image under
`g ↦ g⁻¹` is left invariant by right invariance, hence the Haar measure. -/
instance (priority := 100) isInvInvariant : μ.IsInvInvariant where
  inv_eq_self := by
    have : IsProbabilityMeasure μ.inv :=
      (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2 inferInstance
    exact eq_of_isMulLeftInvariant μ _

end Haar

/-! ### Composition with measure-preserving maps -/

variable {μ : Measure G}

omit [Group G] [IsTopologicalGroup G] [TopologicalSpace G] [CompactSpace G] [BorelSpace G] in
/-- Composition with equal measure-preserving maps agrees on `L²`, whatever the proofs of measure
preservation. -/
theorem compMeasurePreserving_congr {φ ψ : G → G} (h : φ = ψ) (hφ : MeasurePreserving φ μ μ)
    (hψ : MeasurePreserving ψ μ μ) (F : Lp ℂ 2 μ) :
    Lp.compMeasurePreserving φ hφ F = Lp.compMeasurePreserving ψ hψ F := by
  subst h
  rfl

omit [Group G] [IsTopologicalGroup G] in
/-- The class in `L²` of a continuous function composed with a continuous measure-preserving map
`φ` is the composition of its class with `φ`. -/
theorem compMeasurePreserving_toLp [IsFiniteMeasure μ] {φ : G → G} (hc : Continuous φ)
    (hφ : MeasurePreserving φ μ μ) (F : C(G, ℂ)) :
    Lp.compMeasurePreserving φ hφ (ContinuousMap.toLp 2 μ ℂ F) =
      ContinuousMap.toLp 2 μ ℂ (F.comp ⟨φ, hc⟩) := by
  refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ hφ).trans ?_)
  refine (hφ.quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ F)).trans ?_
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) μ (F.comp ⟨φ, hc⟩)).symm

/-! ### The translations -/

section Left

omit [CompactSpace G]

variable (μ) [μ.IsMulLeftInvariant]

/-- **The left translation** `f ↦ f(h⁻¹ ·)` of `L²(G)`, a linear isometry since the Haar measure
is left invariant; the left action `Θ^L_h` of the link in the group element basis
(arXiv:1409.3085v2, lines 103–110; arXiv:1708.00362v2, lines 913–919). -/
def leftTranslate (h : G) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (h⁻¹ * ·) (measurePreserving_mul_left μ h⁻¹)

/-- The left translation, by definition. -/
theorem leftTranslate_apply (h : G) (F : Lp ℂ 2 μ) :
    leftTranslate μ h F =
      Lp.compMeasurePreserving (h⁻¹ * ·) (measurePreserving_mul_left μ h⁻¹) F :=
  rfl

/-- The left translation by the identity is the identity. -/
theorem leftTranslate_one (F : Lp ℂ 2 μ) : leftTranslate μ 1 F = F := by
  rw [leftTranslate_apply, compMeasurePreserving_congr (ψ := id) (by ext; simp) _
    (MeasurePreserving.id _), Lp.compMeasurePreserving_id_apply]

/-- The left translations compose as the group: `λ_{hk} = λ_h λ_k`. -/
theorem leftTranslate_mul (h k : G) (F : Lp ℂ 2 μ) :
    leftTranslate μ (h * k) F = leftTranslate μ h (leftTranslate μ k F) := by
  rw [leftTranslate_apply, leftTranslate_apply, leftTranslate_apply,
    ← Lp.compMeasurePreserving_comp_apply]
  exact compMeasurePreserving_congr (by ext; simp [mul_assoc]) _ _ F

/-- **The left regular representation of `G` on `L²(G)`**, `(λ_h f)(g) = f(h⁻¹ g)`, by unitary
operators (linear isometry equivalences): the left action `Θ^L` of the link in the group element
basis (arXiv:1409.3085v2, lines 103–110; arXiv:1708.00362v2, lines 913–919, "`L(g)` equivalent to
the left translation"). -/
def leftRegular : G →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun h :=
    { (leftTranslate μ h).toLinearMap with
      invFun := leftTranslate μ h⁻¹
      left_inv F := by
        change leftTranslate μ h⁻¹ (leftTranslate μ h F) = F
        rw [← leftTranslate_mul, inv_mul_cancel, leftTranslate_one]
      right_inv F := by
        change leftTranslate μ h (leftTranslate μ h⁻¹ F) = F
        rw [← leftTranslate_mul, mul_inv_cancel, leftTranslate_one]
      norm_map' := (leftTranslate μ h).norm_map }
  map_one' := LinearIsometryEquiv.ext (leftTranslate_one μ)
  map_mul' h k := LinearIsometryEquiv.ext (leftTranslate_mul μ h k)

/-- The left regular representation is the left translation. -/
theorem leftRegular_apply (h : G) (F : Lp ℂ 2 μ) : leftRegular μ h F = leftTranslate μ h F :=
  rfl

/-- `(λ_h f)(g) = f(h⁻¹ g)` for almost every `g`. -/
theorem coeFn_leftRegular (h : G) (F : Lp ℂ 2 μ) :
    leftRegular μ h F =ᵐ[μ] fun g ↦ F (h⁻¹ * g) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_mul_left μ h⁻¹)

/-- The left regular representation on the class of a continuous function:
`λ_h [f] = [f(h⁻¹ ·)]`. -/
theorem leftRegular_toLp [CompactSpace G] [IsFiniteMeasure μ] (h : G) (F : C(G, ℂ)) :
    leftRegular μ h (ContinuousMap.toLp 2 μ ℂ F) =
      ContinuousMap.toLp 2 μ ℂ (F.comp ⟨(h⁻¹ * ·), continuous_const.mul continuous_id⟩) :=
  compMeasurePreserving_toLp _ _ F

/-- **The left regular representation is strongly continuous.** -/
theorem continuous_leftRegular_apply [CompactSpace G] [IsProbabilityMeasure μ] (F : Lp ℂ 2 μ) :
    Continuous fun h ↦ leftRegular μ h F :=
  Continuous.compMeasurePreservingLp (p := 2)
    (g := fun h : G ↦ (⟨(h⁻¹ * ·), continuous_const.mul continuous_id⟩ : C(G, G)))
    (f := fun _ ↦ F) continuous_const
    (ContinuousMap.curry ⟨fun p : G × G ↦ p.1⁻¹ * p.2, by fun_prop⟩).continuous
    (fun h ↦ measurePreserving_mul_left μ h⁻¹) (by simp)

end Left

section Right

omit [CompactSpace G]

variable (μ) [μ.IsMulRightInvariant]

/-- **The right translation** `f ↦ f(· h)` of `L²(G)`, a linear isometry since the Haar measure is
right invariant; the right action `Θ^R_h` of the link in the group element basis
(arXiv:1409.3085v2, lines 103–110; arXiv:1708.00362v2, lines 913–919). -/
def rightTranslate (h : G) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (· * h) (measurePreserving_mul_right μ h)

/-- The right translation, by definition. -/
theorem rightTranslate_apply (h : G) (F : Lp ℂ 2 μ) :
    rightTranslate μ h F =
      Lp.compMeasurePreserving (· * h) (measurePreserving_mul_right μ h) F :=
  rfl

/-- The right translation by the identity is the identity. -/
theorem rightTranslate_one (F : Lp ℂ 2 μ) : rightTranslate μ 1 F = F := by
  rw [rightTranslate_apply, compMeasurePreserving_congr (ψ := id) (by ext; simp) _
    (MeasurePreserving.id _), Lp.compMeasurePreserving_id_apply]

/-- The right translations compose as the group: `ρ_{hk} = ρ_h ρ_k`. -/
theorem rightTranslate_mul (h k : G) (F : Lp ℂ 2 μ) :
    rightTranslate μ (h * k) F = rightTranslate μ h (rightTranslate μ k F) := by
  rw [rightTranslate_apply, rightTranslate_apply, rightTranslate_apply,
    ← Lp.compMeasurePreserving_comp_apply]
  exact compMeasurePreserving_congr (by ext; simp [mul_assoc]) _ _ F

/-- **The right regular representation of `G` on `L²(G)`**, `(ρ_h f)(g) = f(g h)`, by unitary
operators (linear isometry equivalences): the right action `Θ^R` of the link in the group element
basis (arXiv:1409.3085v2, lines 103–110; arXiv:1708.00362v2, lines 913–919, "`R(g)` equivalent to
the right translation"). -/
def rightRegular : G →* (Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ) where
  toFun h :=
    { (rightTranslate μ h).toLinearMap with
      invFun := rightTranslate μ h⁻¹
      left_inv F := by
        change rightTranslate μ h⁻¹ (rightTranslate μ h F) = F
        rw [← rightTranslate_mul, inv_mul_cancel, rightTranslate_one]
      right_inv F := by
        change rightTranslate μ h (rightTranslate μ h⁻¹ F) = F
        rw [← rightTranslate_mul, mul_inv_cancel, rightTranslate_one]
      norm_map' := (rightTranslate μ h).norm_map }
  map_one' := LinearIsometryEquiv.ext (rightTranslate_one μ)
  map_mul' h k := LinearIsometryEquiv.ext (rightTranslate_mul μ h k)

/-- The right regular representation is the right translation. -/
theorem rightRegular_apply (h : G) (F : Lp ℂ 2 μ) : rightRegular μ h F = rightTranslate μ h F :=
  rfl

/-- `(ρ_h f)(g) = f(g h)` for almost every `g`. -/
theorem coeFn_rightRegular (h : G) (F : Lp ℂ 2 μ) :
    rightRegular μ h F =ᵐ[μ] fun g ↦ F (g * h) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_mul_right μ h)

/-- The right regular representation on the class of a continuous function:
`ρ_h [f] = [f(· h)]`. -/
theorem rightRegular_toLp [CompactSpace G] [IsFiniteMeasure μ] (h : G) (F : C(G, ℂ)) :
    rightRegular μ h (ContinuousMap.toLp 2 μ ℂ F) =
      ContinuousMap.toLp 2 μ ℂ (F.comp ⟨(· * h), continuous_id.mul continuous_const⟩) :=
  compMeasurePreserving_toLp _ _ F

/-- **The right regular representation is strongly continuous.** -/
theorem continuous_rightRegular_apply [CompactSpace G] [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] (F : Lp ℂ 2 μ) : Continuous fun h ↦ rightRegular μ h F :=
  Continuous.compMeasurePreservingLp (p := 2)
    (g := fun h : G ↦ (⟨(· * h), continuous_id.mul continuous_const⟩ : C(G, G)))
    (f := fun _ ↦ F) continuous_const
    (ContinuousMap.curry ⟨fun p : G × G ↦ p.2 * p.1, by fun_prop⟩).continuous
    (fun h ↦ measurePreserving_mul_right μ h) (by simp)

/-- **The left and right regular representations commute**, as the left and right actions of the
link do (arXiv:1409.3085v2, lines 103–110). -/
theorem leftRegular_rightRegular [μ.IsMulLeftInvariant] (h k : G) (F : Lp ℂ 2 μ) :
    leftRegular μ h (rightRegular μ k F) = rightRegular μ k (leftRegular μ h F) := by
  rw [leftRegular_apply, rightRegular_apply, leftRegular_apply, rightRegular_apply,
    leftTranslate_apply, rightTranslate_apply, leftTranslate_apply, rightTranslate_apply,
    ← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  exact compMeasurePreserving_congr (by ext; simp [mul_assoc]) _ _ F

end Right

end CompactGroup

end LGT

end
