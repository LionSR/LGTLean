/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Link
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Measure

/-!
# The link of a compact group on `L²(G)`

The Hilbert space of a link of a compact group `G` is `L²(G)` for the normalized Haar measure. The
link variable `U_{mn}` is the multiplication by the continuous function `D_{mn}`, a bounded
operator, and the gauge transformations are the translations `(Θᴸ_g f)(h) = f(g⁻¹ h)` and
`(Θᴿ_g f)(h) = f(h g)`. This is the space of the group-element states `|g⟩` of the source, which
are not themselves vectors for an infinite group. The untruncated link space in the
representation basis (`LGTLean.Realization.RepresentationBasis`) consists of the finite
combinations of matrix coefficients, which are dense in it by the theorem of Peter and Weyl
(`LGTLean.Realization.CompactPeterWeyl`).

The measure is any finite measure invariant under the translations on both sides, and `D` any
continuous representation.

Source: Zohar and Burrello, arXiv:1409.3085v2, lines 105–160; Zohar, Farace, Reznik and Cirac,
arXiv:1607.08121, `Ujmndef`, lines 215–231.

## Main definitions

* `LGT.CompactGroup.mulOp` — the algebra homomorphism `C(G) → B(L²(G))`, `f ↦ (φ ↦ f φ)`.
* `LGT.CompactGroup.gaugeLink` — the gauge link on `L²(G)`.
* `LGT.CompactGroup.isInvertible_gaugeLink` — the link variable is invertible.
-/

open MeasureTheory Matrix
open scoped ENNReal

noncomputable section

namespace LGT

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ]

local notation "L²" => Lp ℂ 2 μ

omit [Group G] in
theorem coeFn_holderL_toLp (f : C(G, ℂ)) (φ : L²) :
    ((ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2 (ContinuousMap.toLp ∞ μ ℂ f) φ : L²)
      =ᵐ[μ] fun g ↦ f g * φ g := by
  refine ((ContinuousLinearMap.mul ℂ ℂ).coeFn_holder _ _).trans ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := ∞) (𝕜 := ℂ) μ f] with g hg
  rw [hg]
  rfl

/-- **The multiplication operators** on `L²(G)`: `f ↦ (φ ↦ f φ)` for continuous `f`. -/
def mulOp : C(G, ℂ) →ₐ[ℂ] (L² →L[ℂ] L²) :=
  AlgHom.ofLinearMap
    (((ContinuousLinearMap.mul ℂ ℂ).holderL μ ∞ 2 2).toLinearMap ∘ₗ
      (ContinuousMap.toLp ∞ μ ℂ).toLinearMap)
    (ContinuousLinearMap.ext fun φ ↦ Lp.ext <| (coeFn_holderL_toLp μ 1 φ).trans <| by simp)
    fun f f' ↦ ContinuousLinearMap.ext fun φ ↦ Lp.ext <| by
      refine (coeFn_holderL_toLp μ (f * f') φ).trans
        (.trans ?_ (coeFn_holderL_toLp μ f _).symm)
      filter_upwards [coeFn_holderL_toLp μ f' φ] with g hg
      exact (mul_assoc _ _ _).trans (congrArg (f g * ·) hg.symm)

omit [Group G] in
/-- `(f φ)(g) = f(g) φ(g)` almost everywhere. -/
theorem coeFn_mulOp (f : C(G, ℂ)) (φ : L²) : mulOp μ f φ =ᵐ[μ] fun g ↦ f g * φ g :=
  coeFn_holderL_toLp μ f φ

variable [IsTopologicalGroup G]

/-- **The left translations** `(Θᴸ_g φ)(h) = φ(g⁻¹ h)`, isometries of `L²(G)`. -/
def leftHom [μ.IsMulLeftInvariant] : G →* (L² →L[ℂ] L²) where
  toFun g := (Lp.compMeasurePreservingₗᵢ ℂ (g⁻¹ * ·)
    (measurePreserving_mul_left μ g⁻¹)).toContinuousLinearMap
  map_one' := ContinuousLinearMap.ext fun φ ↦ Lp.ext <|
    (Lp.coeFn_compMeasurePreserving φ _).trans <| by
      rw [inv_one]
      exact .of_eq (funext fun h ↦ congrArg φ (one_mul h))
  map_mul' g g' := ContinuousLinearMap.ext fun φ ↦ Lp.ext <| by
    refine (Lp.coeFn_compMeasurePreserving φ _).trans
      (.trans ?_ (Lp.coeFn_compMeasurePreserving _ _).symm)
    refine .trans ?_ ((measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving φ (measurePreserving_mul_left μ g'⁻¹))).symm
    exact .of_eq (funext fun h ↦ congrArg φ (by simp [mul_assoc]))

/-- **The right translations** `(Θᴿ_g φ)(h) = φ(h g)`, isometries of `L²(G)`. -/
def rightHom [μ.IsMulRightInvariant] : G →* (L² →L[ℂ] L²) where
  toFun g := (Lp.compMeasurePreservingₗᵢ ℂ (· * g)
    (measurePreserving_mul_right μ g)).toContinuousLinearMap
  map_one' := ContinuousLinearMap.ext fun φ ↦ Lp.ext <|
    (Lp.coeFn_compMeasurePreserving φ _).trans <|
      .of_eq (funext fun h ↦ congrArg φ (mul_one h))
  map_mul' g g' := ContinuousLinearMap.ext fun φ ↦ Lp.ext <| by
    refine (Lp.coeFn_compMeasurePreserving φ _).trans
      (.trans ?_ (Lp.coeFn_compMeasurePreserving _ _).symm)
    refine .trans ?_ ((measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving φ (measurePreserving_mul_right μ g'))).symm
    exact .of_eq (funext fun h ↦ congrArg φ (by simp [mul_assoc]))

/-- `Θᴸ_g f = f(g⁻¹ ·) Θᴸ_g` for a multiplication operator `f`. -/
theorem leftHom_mul_mulOp [μ.IsMulLeftInvariant] (g : G) {f f' : C(G, ℂ)}
    (h : ∀ x, f (g⁻¹ * x) = f' x) : leftHom μ g * mulOp μ f = mulOp μ f' * leftHom μ g :=
  ContinuousLinearMap.ext fun φ ↦ Lp.ext <| by
    refine (Lp.coeFn_compMeasurePreserving _ _).trans
      (.trans ?_ (coeFn_mulOp μ f' (leftHom μ g φ)).symm)
    refine ((measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_mulOp μ f φ)).trans ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving φ (measurePreserving_mul_left μ g⁻¹)] with x hx
    exact congrArg₂ (· * ·) (h x) hx.symm

/-- `Θᴿ_g f = f(· g) Θᴿ_g` for a multiplication operator `f`. -/
theorem rightHom_mul_mulOp [μ.IsMulRightInvariant] (g : G) {f f' : C(G, ℂ)}
    (h : ∀ x, f (x * g) = f' x) : rightHom μ g * mulOp μ f = mulOp μ f' * rightHom μ g :=
  ContinuousLinearMap.ext fun φ ↦ Lp.ext <| by
    refine (Lp.coeFn_compMeasurePreserving _ _).trans
      (.trans ?_ (coeFn_mulOp μ f' (rightHom μ g φ)).symm)
    refine ((measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp
      (coeFn_mulOp μ f φ)).trans ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving φ (measurePreserving_mul_right μ g)] with x hx
    exact congrArg₂ (· * ·) (h x) hx.symm

variable {n : Type*} [Fintype n] [DecidableEq n] (D : G →* Matrix n n ℂ) (hD : Continuous D)

/-- The matrix entry `g ↦ D(g)_{ab}` as a continuous function. -/
def entry (a b : n) : C(G, ℂ) :=
  ⟨fun g ↦ D g a b, hD.matrix_elem a b⟩

/-- The matrix entry `g ↦ D(g⁻¹)_{ab}` as a continuous function. -/
def entryInv (a b : n) : C(G, ℂ) :=
  ⟨fun g ↦ D g⁻¹ a b, (hD.comp continuous_inv).matrix_elem a b⟩

omit [Group G] [IsTopologicalGroup G] in
theorem sum_smul_mulOp {ι : Type*} [Fintype ι] (c : ι → ℂ) (f : ι → C(G, ℂ)) :
    ∑ i, c i • mulOp μ (f i) = mulOp μ (∑ i, c i • f i) := by
  simp [map_sum, map_smul]

/-- **The link of a compact group on `L²(G)`**: `U_{mn}` is the multiplication by `D_{mn}`,
`Urev_{mn}` the multiplication by `g ↦ D(g⁻¹)_{mn}`, and the gauge transformations are the left
and right translations. Source: arXiv:1607.08121, lines 215–231. -/
def gaugeLink [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] :
    GaugeLink D (L² →L[ℂ] L²) where
  left := (leftHom μ).toHomUnits
  right := (rightHom μ).toHomUnits
  left_right_commute g h := Units.ext <| ContinuousLinearMap.ext fun φ ↦ Lp.ext <| by
    refine (Lp.coeFn_compMeasurePreserving _ _).trans
      (.trans ?_ (Lp.coeFn_compMeasurePreserving _ _).symm)
    refine ((measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving φ (measurePreserving_mul_right μ h))).trans
      (.trans ?_ ((measurePreserving_mul_right μ h).quasiMeasurePreserving.ae_eq_comp
        (Lp.coeFn_compMeasurePreserving φ (measurePreserving_mul_left μ g⁻¹))).symm)
    exact .of_eq (funext fun x ↦ congrArg φ (by simp [mul_assoc]))
  U := Matrix.of fun a b ↦ mulOp μ (entry D hD a b)
  Urev := Matrix.of fun a b ↦ mulOp μ (entryInv D hD a b)
  left_U g := by
    ext a b : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
    simp only [Matrix.mul_apply, liftMatrix_apply, Matrix.of_apply, ← Algebra.smul_def]
    rw [sum_smul_mulOp]
    exact leftHom_mul_mulOp μ g fun x ↦ by simp [entry, Matrix.mul_apply]
  right_U g := by
    ext a b : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
    simp only [Matrix.mul_apply, liftMatrix_apply, Matrix.of_apply, ← Algebra.commutes,
      ← Algebra.smul_def]
    rw [sum_smul_mulOp]
    exact rightHom_mul_mulOp μ g fun x ↦ by simp [entry, Matrix.mul_apply, mul_comm]
  left_Urev g := by
    ext a b : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
    simp only [Matrix.mul_apply, liftMatrix_apply, Matrix.of_apply, ← Algebra.commutes,
      ← Algebra.smul_def]
    rw [sum_smul_mulOp]
    exact leftHom_mul_mulOp μ g fun x ↦ by simp [entryInv, Matrix.mul_apply, mul_comm]
  right_Urev g := by
    ext a b : 1
    rw [AlgEquiv.mapMatrix_apply, Matrix.map_apply]
    refine conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) ?_
    simp only [Matrix.mul_apply, liftMatrix_apply, Matrix.of_apply, ← Algebra.smul_def]
    rw [sum_smul_mulOp]
    exact rightHom_mul_mulOp μ g fun x ↦ by simp [entryInv, Matrix.mul_apply]

/-- The link variable on `L²(G)` is invertible: the link is not truncated. -/
theorem isInvertible_gaugeLink [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] :
    (gaugeLink μ D hD).IsInvertible := by
  constructor <;> ext a b : 1 <;>
    simp only [gaugeLink, Matrix.mul_apply, Matrix.of_apply, ← map_mul, ← map_sum]
  · have h : ∑ c, entry D hD a c * entryInv D hD c b =
        algebraMap ℂ C(G, ℂ) (if a = b then 1 else 0) := by
      ext g
      have := congrFun (congrFun (show D g * D g⁻¹ = 1 by simp [← map_mul]) a) b
      refine .trans ?_ (this.trans ?_)
      · simp [entry, entryInv, Matrix.mul_apply]
      · rw [Matrix.one_apply, Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply,
          ContinuousMap.one_apply, smul_eq_mul, mul_one]
    rw [h, AlgHom.commutes, Matrix.one_apply]
    split_ifs <;> simp
  · have h : ∑ c, entryInv D hD a c * entry D hD c b =
        algebraMap ℂ C(G, ℂ) (if a = b then 1 else 0) := by
      ext g
      have := congrFun (congrFun (show D g⁻¹ * D g = 1 by simp [← map_mul]) a) b
      refine .trans ?_ (this.trans ?_)
      · simp [entry, entryInv, Matrix.mul_apply]
      · rw [Matrix.one_apply, Algebra.algebraMap_eq_smul_one, ContinuousMap.smul_apply,
          ContinuousMap.one_apply, smul_eq_mul, mul_one]
    rw [h, AlgHom.commutes, Matrix.one_apply]
    split_ifs <;> simp

end CompactGroup

end LGT
