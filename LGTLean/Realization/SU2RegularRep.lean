/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.SU2PeterWeylDense
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# `L²(SU(2))` as the link space: the Peter–Weyl basis and the regular representations

The sources identify the link space of an `SU(2)` lattice gauge theory in the representation
basis with the square-integrable functions on the group, through the non-Abelian Fourier
transform `⟨g | j m n⟩ = √(2j + 1) D^j_{mn}(g)` (arXiv:1409.3085v2, equation `Fourier`, lines
92–98 and 694–697; arXiv:1511.08426, equation `FTrans`, lines 188–193, and line 232 for `SU(2)`
with Euler angles, with the Haar measure normalized to mass one in place of `8π²`), under which
the left and right group actions on the link (arXiv:1409.3085v2, lines 103–110) become the left
and right translations of functions.

`LGTLean/Realization/SU2PeterWeyl.lean` and `LGTLean/Realization/SU2PeterWeylDense.lean` prove
that the map `LGT.SU2Irreps.linkL2` of the finitely supported wave functions into `L²(SU(2))`
preserves inner products and has dense range. This file completes the identification.

* **The Haar measure is the unique left invariant probability measure**
  (`LGT.SU2Irreps.eq_haarSU2`); hence it is also right invariant and invariant under inversion.
* **The Peter–Weyl basis** (`LGT.SU2Irreps.peterWeylBasis`): the normalized matrix coefficients
  `g ↦ √(K + 1) D^{K/2}_{ab}(g)`, indexed by `Σ K, Fin (K + 1) × Fin (K + 1)`, form a Hilbert
  basis of `L²(SU(2))`: they are orthonormal by Schur orthogonality and their span is dense. The
  basis vector `⟨K, a, b⟩` is the image of the orthonormal state `|K/2, a, b⟩` of the link space
  (`LGT.SU2Irreps.linkL2_linkState`), so `HilbertBasis.repr` identifies `L²(SU(2))` with
  `ℓ²(Σ K, Fin (K + 1) × Fin (K + 1))`, the completion of the link space.
* **The left and right regular representations** `LGT.SU2Irreps.leftRegular`,
  `LGT.SU2Irreps.rightRegular` of `SU(2)` on `L²(SU(2))`, `(λ_h f)(g) = f(h⁻¹ g)` and
  `(ρ_h f)(g) = f(g h)`, as homomorphisms into the linear isometry equivalences, that is the
  unitary operators (`Unitary.linearIsometryEquiv`); they commute
  (`LGT.SU2Irreps.leftRegular_rightRegular`).
* **The map of the link space intertwines the translations** (`LGT.SU2Irreps.linkL2_leftHom`,
  `LGT.SU2Irreps.linkL2_rightHom`): `W(L_h Ψ) = λ_h (W Ψ)` and `W(R_h Ψ) = ρ_h (W Ψ)`, the
  statements of `LGT.SU2Irreps.linkFunction_leftHom` and `LGT.SU2Irreps.linkFunction_rightHom`
  in `L²`.

Everything except the intertwining statements and `LGT.SU2Irreps.linkState` mentions no gauge
theory: the invariance of the Haar measure, the regular representations and the Peter–Weyl basis
belong in Mathlib or QICLean and move to QICLean with `LGT.SU2Irreps`.

## Main definitions

* `LGT.SU2Irreps.L2SU2` — `L²(SU(2))` for the Haar measure `LGT.SU2Irreps.haarSU2`.
* `LGT.SU2Irreps.matrixCoeffL2` — the normalized matrix coefficient `√(K + 1) D^{K/2}_{ab}`.
* `LGT.SU2Irreps.peterWeylBasis` — the Hilbert basis of the normalized matrix coefficients.
* `LGT.SU2Irreps.leftRegular`, `LGT.SU2Irreps.rightRegular` — the regular representations.
* `LGT.SU2Irreps.linkState` — the orthonormal state `|K/2, a, b⟩` of the link space.

## Main results

* `LGT.SU2Irreps.eq_haarSU2` — uniqueness of the Haar probability measure.
* `LGT.SU2Irreps.orthonormal_matrixCoeffL2`, `LGT.SU2Irreps.coe_peterWeylBasis`.
* `LGT.SU2Irreps.linkL2_linkState` — the link state `|K/2, a, b⟩` goes to the basis vector.
* `LGT.SU2Irreps.linkL2_leftHom`, `LGT.SU2Irreps.linkL2_rightHom` — intertwining.

## References

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 92–110 and 680–697.
* E. Zohar, J. I. Cirac, arXiv:1511.08426, lines 188–193 and 232.
* J. Kull, A. Molnár, E. Zohar, J. I. Cirac, arXiv:1708.00362v2, lines 905–919.
-/

open MeasureTheory

noncomputable section

namespace LGT

namespace SU2Irreps

/-! ### Invariance of the Haar measure -/

/-- The normalized Haar measure of `SU(2)` is a Haar measure. -/
instance instIsHaarMeasureHaarSU2 : haarSU2.IsHaarMeasure := by
  unfold haarSU2
  infer_instance

/-- **The Haar measure of `SU(2)` is the only left invariant probability measure**, by the
uniqueness of Haar measure up to a scalar on a second countable locally compact group; the scalar
is fixed by the total mass. This is the measure `dg` normalized to mass one of
arXiv:1511.08426, lines 185 and 232. -/
theorem eq_haarSU2 (ν : Measure SU2) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] :
    ν = haarSU2 := by
  have h := Measure.isMulLeftInvariant_eq_smul ν haarSU2
  have hu := congrArg (fun m : Measure SU2 ↦ m Set.univ) h
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  rw [h, ENNReal.coe_eq_one.1 hu.symm, one_smul]

/-- **The Haar measure of `SU(2)` is right invariant**: its image under `g ↦ g h` is a left
invariant probability measure, hence the Haar measure (`LGT.SU2Irreps.eq_haarSU2`). This is the
invariance behind the right translations `R(g)` of the link (arXiv:1409.3085v2, lines
103–110). -/
instance instIsMulRightInvariantHaarSU2 : haarSU2.IsMulRightInvariant where
  map_mul_right_eq_self g := by
    have : IsProbabilityMeasure (haarSU2.map (· * g)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).2
        inferInstance
    exact eq_haarSU2 _

/-- **The Haar measure of `SU(2)` is invariant under inversion**: its image under `g ↦ g⁻¹` is
left invariant by right invariance, hence the Haar measure (`LGT.SU2Irreps.eq_haarSU2`). -/
instance instIsInvInvariantHaarSU2 : haarSU2.IsInvInvariant where
  inv_eq_self := by
    have : IsProbabilityMeasure haarSU2.inv :=
      (Measure.isProbabilityMeasure_map_iff measurable_inv.aemeasurable).2 inferInstance
    exact eq_haarSU2 _

/-! ### Composition with measure-preserving maps -/

/-- **`L²(SU(2))`** for the normalized Haar measure, the space of wave functions `⟨g | ψ⟩` of the
link in the group element basis (arXiv:1409.3085v2, lines 92–98; arXiv:1511.08426,
lines 188–193). -/
abbrev L2SU2 : Type :=
  Lp ℂ 2 haarSU2

/-- Composition with equal measure-preserving maps of `SU(2)` agrees on `L²(SU(2))`, whatever
the proofs of measure preservation. -/
theorem compMeasurePreserving_congr {φ ψ : SU2 → SU2} (h : φ = ψ)
    (hφ : MeasurePreserving φ haarSU2 haarSU2) (hψ : MeasurePreserving ψ haarSU2 haarSU2)
    (F : L2SU2) : Lp.compMeasurePreserving φ hφ F = Lp.compMeasurePreserving ψ hψ F := by
  subst h
  rfl

/-- The class in `L²(SU(2))` of a continuous function composed with a continuous
measure-preserving map `φ` is the composition of its class with `φ`. -/
theorem compMeasurePreserving_toLp {φ : SU2 → SU2} (hc : Continuous φ)
    (hφ : MeasurePreserving φ haarSU2 haarSU2) (F : C(SU2, ℂ)) :
    Lp.compMeasurePreserving φ hφ (ContinuousMap.toLp 2 haarSU2 ℂ F) =
      ContinuousMap.toLp 2 haarSU2 ℂ (F.comp ⟨φ, hc⟩) := by
  refine Lp.ext ((Lp.coeFn_compMeasurePreserving _ hφ).trans ?_)
  refine (hφ.quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) _ F)).trans ?_
  exact (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) haarSU2 (F.comp ⟨φ, hc⟩)).symm

/-! ### The translations -/

/-- **The left translation** `f ↦ f(h⁻¹ ·)` of `L²(SU(2))`, a linear isometry since the Haar
measure is left invariant; the left action `Θ^L_h` of the link in the group element basis
(arXiv:1409.3085v2, lines 103–110; arXiv:1708.00362v2, lines 913–919). -/
def leftTranslate (h : SU2) : L2SU2 →ₗᵢ[ℂ] L2SU2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (h⁻¹ * ·) (measurePreserving_mul_left haarSU2 h⁻¹)

/-- **The right translation** `f ↦ f(· h)` of `L²(SU(2))`, a linear isometry since the Haar
measure is right invariant; the right action `Θ^R_h` of the link in the group element basis
(arXiv:1409.3085v2, lines 103–110; arXiv:1708.00362v2, lines 913–919). -/
def rightTranslate (h : SU2) : L2SU2 →ₗᵢ[ℂ] L2SU2 :=
  Lp.compMeasurePreservingₗᵢ ℂ (· * h) (measurePreserving_mul_right haarSU2 h)

/-- The left translation, by definition. -/
theorem leftTranslate_apply (h : SU2) (F : L2SU2) :
    leftTranslate h F =
      Lp.compMeasurePreserving (h⁻¹ * ·) (measurePreserving_mul_left haarSU2 h⁻¹) F :=
  rfl

/-- The right translation, by definition. -/
theorem rightTranslate_apply (h : SU2) (F : L2SU2) :
    rightTranslate h F =
      Lp.compMeasurePreserving (· * h) (measurePreserving_mul_right haarSU2 h) F :=
  rfl

/-- The left translation by the identity is the identity. -/
theorem leftTranslate_one (F : L2SU2) : leftTranslate 1 F = F := by
  rw [leftTranslate_apply, compMeasurePreserving_congr (ψ := id) (by ext; simp) _
    (MeasurePreserving.id _), Lp.compMeasurePreserving_id_apply]

/-- The right translation by the identity is the identity. -/
theorem rightTranslate_one (F : L2SU2) : rightTranslate 1 F = F := by
  rw [rightTranslate_apply, compMeasurePreserving_congr (ψ := id) (by ext; simp) _
    (MeasurePreserving.id _), Lp.compMeasurePreserving_id_apply]

/-- The left translations compose as the group: `λ_{hk} = λ_h λ_k`. -/
theorem leftTranslate_mul (h k : SU2) (F : L2SU2) :
    leftTranslate (h * k) F = leftTranslate h (leftTranslate k F) := by
  rw [leftTranslate_apply, leftTranslate_apply, leftTranslate_apply,
    ← Lp.compMeasurePreserving_comp_apply]
  exact compMeasurePreserving_congr (by ext; simp [mul_assoc]) _ _ F

/-- The right translations compose as the group: `ρ_{hk} = ρ_h ρ_k`. -/
theorem rightTranslate_mul (h k : SU2) (F : L2SU2) :
    rightTranslate (h * k) F = rightTranslate h (rightTranslate k F) := by
  rw [rightTranslate_apply, rightTranslate_apply, rightTranslate_apply,
    ← Lp.compMeasurePreserving_comp_apply]
  exact compMeasurePreserving_congr (by ext; simp [mul_assoc]) _ _ F

/-- **The left regular representation of `SU(2)` on `L²(SU(2))`**, `(λ_h f)(g) = f(h⁻¹ g)`, by
unitary operators (linear isometry equivalences): the left action `Θ^L` of the link in the group
element basis (arXiv:1409.3085v2, lines 103–110; arXiv:1708.00362v2, lines 913–919, "`L(g)`
equivalent to the left translation"). -/
def leftRegular : SU2 →* (L2SU2 ≃ₗᵢ[ℂ] L2SU2) where
  toFun h :=
    { (leftTranslate h).toLinearMap with
      invFun := leftTranslate h⁻¹
      left_inv F := by
        change leftTranslate h⁻¹ (leftTranslate h F) = F
        rw [← leftTranslate_mul, inv_mul_cancel, leftTranslate_one]
      right_inv F := by
        change leftTranslate h (leftTranslate h⁻¹ F) = F
        rw [← leftTranslate_mul, mul_inv_cancel, leftTranslate_one]
      norm_map' := (leftTranslate h).norm_map }
  map_one' := LinearIsometryEquiv.ext leftTranslate_one
  map_mul' h k := LinearIsometryEquiv.ext (leftTranslate_mul h k)

/-- **The right regular representation of `SU(2)` on `L²(SU(2))`**, `(ρ_h f)(g) = f(g h)`, by
unitary operators (linear isometry equivalences): the right action `Θ^R` of the link in the
group element basis (arXiv:1409.3085v2, lines 103–110; arXiv:1708.00362v2, lines 913–919,
"`R(g)` equivalent to the right translation"). -/
def rightRegular : SU2 →* (L2SU2 ≃ₗᵢ[ℂ] L2SU2) where
  toFun h :=
    { (rightTranslate h).toLinearMap with
      invFun := rightTranslate h⁻¹
      left_inv F := by
        change rightTranslate h⁻¹ (rightTranslate h F) = F
        rw [← rightTranslate_mul, inv_mul_cancel, rightTranslate_one]
      right_inv F := by
        change rightTranslate h (rightTranslate h⁻¹ F) = F
        rw [← rightTranslate_mul, mul_inv_cancel, rightTranslate_one]
      norm_map' := (rightTranslate h).norm_map }
  map_one' := LinearIsometryEquiv.ext rightTranslate_one
  map_mul' h k := LinearIsometryEquiv.ext (rightTranslate_mul h k)

/-- The left regular representation is the left translation. -/
theorem leftRegular_apply (h : SU2) (F : L2SU2) : leftRegular h F = leftTranslate h F :=
  rfl

/-- The right regular representation is the right translation. -/
theorem rightRegular_apply (h : SU2) (F : L2SU2) : rightRegular h F = rightTranslate h F :=
  rfl

/-- **The left and right regular representations commute**, as the left and right actions of
the link do (arXiv:1409.3085v2, lines 103–110). -/
theorem leftRegular_rightRegular (h k : SU2) (F : L2SU2) :
    leftRegular h (rightRegular k F) = rightRegular k (leftRegular h F) := by
  rw [leftRegular_apply, rightRegular_apply, leftRegular_apply, rightRegular_apply,
    leftTranslate_apply, rightTranslate_apply, leftTranslate_apply, rightTranslate_apply,
    ← Lp.compMeasurePreserving_comp_apply, ← Lp.compMeasurePreserving_comp_apply]
  exact compMeasurePreserving_congr (by ext; simp [mul_assoc]) _ _ F

/-- The left regular representation on the class of a continuous function:
`λ_h [f] = [f(h⁻¹ ·)]`. -/
theorem leftRegular_toLp (h : SU2) (F : C(SU2, ℂ)) :
    leftRegular h (ContinuousMap.toLp 2 haarSU2 ℂ F) =
      ContinuousMap.toLp 2 haarSU2 ℂ (F.comp ⟨(h⁻¹ * ·), continuous_const.mul continuous_id⟩) :=
  compMeasurePreserving_toLp _ _ F

/-- The right regular representation on the class of a continuous function:
`ρ_h [f] = [f(· h)]`. -/
theorem rightRegular_toLp (h : SU2) (F : C(SU2, ℂ)) :
    rightRegular h (ContinuousMap.toLp 2 haarSU2 ℂ F) =
      ContinuousMap.toLp 2 haarSU2 ℂ (F.comp ⟨(· * h), continuous_id.mul continuous_const⟩) :=
  compMeasurePreserving_toLp _ _ F

/-- **The map of the link space into `L²(SU(2))` intertwines the left translations**:
`W(L_h Ψ) = λ_h (W Ψ)`, where `L_h` acts on the blocks by `Ψ_J ↦ D_J(h⁻¹)ᵀ Ψ_J`
(`LGT.RepBasis.leftHom`). Source: arXiv:1409.3085v2, lines 103–110 and equation `Fourier`
(lines 92–98); arXiv:1708.00362v2, lines 913–919. -/
theorem linkL2_leftHom (h : SU2) (Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    linkL2 haarSU2 (RepBasis.leftHom (irrep su2Hom) h Ψ) = leftRegular h (linkL2 haarSU2 Ψ) := by
  rw [linkL2_apply, linkL2_apply, leftRegular_toLp]
  congr 1
  ext g
  exact linkFunction_leftHom h Ψ g

/-- **The map of the link space into `L²(SU(2))` intertwines the right translations**:
`W(R_h Ψ) = ρ_h (W Ψ)`, where `R_h` acts on the blocks by `Ψ_J ↦ Ψ_J D_J(h)ᵀ`
(`LGT.RepBasis.rightHom`). Source: arXiv:1409.3085v2, lines 103–110 and equation `Fourier`
(lines 92–98); arXiv:1708.00362v2, lines 913–919. -/
theorem linkL2_rightHom (h : SU2) (Ψ : RepBasis.Space fun k : ℕ ↦ Fin (k + 1)) :
    linkL2 haarSU2 (RepBasis.rightHom (irrep su2Hom) h Ψ) =
      rightRegular h (linkL2 haarSU2 Ψ) := by
  rw [linkL2_apply, linkL2_apply, rightRegular_toLp]
  congr 1
  ext g
  exact linkFunction_rightHom h Ψ g

/-! ### The Peter–Weyl basis -/

/-- **The normalized matrix coefficient** `g ↦ √(K + 1) D^{K/2}_{ab}(g)` in `L²(SU(2))`, the
wave function `⟨g | j a b⟩` of the representation state with `j = K / 2` (arXiv:1409.3085v2,
equation `Fourier`, lines 92–98 and 694–697; arXiv:1511.08426, equation `FTrans`, lines 188–193
and 232). -/
def matrixCoeffL2 (x : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) : L2SU2 :=
  ContinuousMap.toLp 2 haarSU2 ℂ (sqrtDim x.1 • coeffFun x.1 x.2.1 x.2.2)

/-- The inner products of the normalized matrix coefficients: `δ_{xy}`, by Schur orthogonality
(`LGT.SU2Irreps.integral_wigner_mul_star_wigner`), "the normalization follows from the great
orthogonality theorem" (arXiv:1409.3085v2, lines 92–98). -/
theorem inner_matrixCoeffL2 (x y : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) :
    inner ℂ (matrixCoeffL2 x) (matrixCoeffL2 y) = if x = y then 1 else 0 := by
  obtain ⟨K, a, b⟩ := x
  obtain ⟨L, c, d⟩ := y
  rw [matrixCoeffL2, matrixCoeffL2, ContinuousMap.inner_toLp]
  simp only [ContinuousMap.smul_apply, coeffFun_apply, smul_eq_mul, map_mul]
  have hfun : ∀ g : SU2, sqrtDim L * wigner L g c d *
      ((starRingEnd ℂ) (sqrtDim K) * (starRingEnd ℂ) (wigner K g a b)) =
      (star (sqrtDim K) * sqrtDim L) * (wigner L g c d * star (wigner K g a b)) :=
    fun g ↦ by simp only [Complex.star_def]; ring
  simp_rw [hfun]
  rw [integral_const_mul]
  rcases eq_or_ne K L with rfl | hKL
  · rw [integral_wigner_mul_star_wigner, star_sqrtDim_mul_sqrtDim]
    have hk : (K : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero K
    by_cases h : a = c ∧ b = d
    · obtain ⟨rfl, rfl⟩ := h
      simp [hk]
    · have h' : ¬ (c = a ∧ d = b) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2.symm⟩
      have h'' : (⟨K, a, b⟩ : Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ≠ ⟨K, c, d⟩ := by
        intro e
        simp only [Sigma.mk.injEq, heq_eq_eq, Prod.mk.injEq, true_and] at e
        exact h e
      simp [h', h'']
  · rw [integral_wigner_mul_star_wigner_of_ne hKL.symm, mul_zero]
    exact (ite_eq_right_iff.2 fun e ↦ absurd (congrArg Sigma.fst e) hKL).symm

/-- **The normalized matrix coefficients are orthonormal in `L²(SU(2))`.** -/
theorem orthonormal_matrixCoeffL2 : Orthonormal ℂ matrixCoeffL2 :=
  orthonormal_iff_ite.2 inner_matrixCoeffL2

/-- The class of a matrix coefficient lies in the span of the normalized ones. -/
theorem toLp_coeffFun_mem_span (K : ℕ) (a b : Fin (K + 1)) :
    ContinuousMap.toLp 2 haarSU2 ℂ (coeffFun K a b) ∈
      Submodule.span ℂ (Set.range matrixCoeffL2) := by
  have h : ContinuousMap.toLp 2 haarSU2 ℂ (coeffFun K a b) =
      (sqrtDim K)⁻¹ • matrixCoeffL2 ⟨K, a, b⟩ := by
    rw [matrixCoeffL2, map_smul, inv_smul_smul₀ (sqrtDim_ne_zero K)]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- The range of the link space in `L²(SU(2))` lies in the span of the normalized matrix
coefficients. -/
theorem range_linkL2_le_span :
    LinearMap.range (linkL2 haarSU2) ≤ Submodule.span ℂ (Set.range matrixCoeffL2) := by
  have hle : coeffSpan ≤ (Submodule.span ℂ (Set.range matrixCoeffL2)).comap
      (ContinuousMap.toLp 2 haarSU2 ℂ : C(SU2, ℂ) →L[ℂ] L2SU2).toLinearMap := by
    rw [coeffSpan, Submodule.span_le]
    rintro _ ⟨⟨K, a, b⟩, rfl⟩
    exact toLp_coeffFun_mem_span K a b
  rintro _ ⟨Ψ, rfl⟩
  rw [linkL2_apply]
  exact hle (range_linkFunction ▸ LinearMap.mem_range_self linkFunction Ψ)

/-- **A function in `L²(SU(2))` orthogonal to every normalized matrix coefficient vanishes**,
by the density of the matrix coefficients (`LGT.SU2Irreps.orthogonal_range_linkL2`). -/
theorem orthogonal_span_matrixCoeffL2 :
    (Submodule.span ℂ (Set.range matrixCoeffL2))ᗮ = ⊥ :=
  eq_bot_iff.2 ((Submodule.orthogonal_le range_linkL2_le_span).trans
    (orthogonal_range_linkL2 haarSU2).le)

/-- **The Peter–Weyl basis of `L²(SU(2))`**: the normalized matrix coefficients
`√(2j + 1) D^j_{ab}`, `j = K / 2`, form a Hilbert basis, orthonormal with dense span. This is the
statement of the sources that the representation states `|j a b⟩` and the group element states
`|g⟩` are two bases of the same link Hilbert space, related by the non-Abelian Fourier transform
(arXiv:1409.3085v2, equation `Fourier`, lines 92–98 and 694–697; arXiv:1511.08426, equation
`FTrans`, lines 188–193 and 232). Its `HilbertBasis.repr` identifies `L²(SU(2))` with
`ℓ²(Σ K, Fin (K + 1) × Fin (K + 1))`. -/
def peterWeylBasis : HilbertBasis (Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ℂ L2SU2 :=
  HilbertBasis.mkOfOrthogonalEqBot orthonormal_matrixCoeffL2 orthogonal_span_matrixCoeffL2

/-- The vectors of the Peter–Weyl basis are the normalized matrix coefficients. -/
theorem coe_peterWeylBasis : ⇑peterWeylBasis = matrixCoeffL2 :=
  HilbertBasis.coe_mkOfOrthogonalEqBot _ _

/-- **The representation state** `|K/2, a, b⟩` of the link space: the block of spin `K / 2`
with the single coefficient `⟨K/2, a, b | Ψ⟩ = 1` in the orthonormal coordinates
`LGT.SU2Irreps.toOrthonormal` (the monomial basis rescaled by `monoNorm`), the state `|j m n⟩`
of arXiv:1409.3085v2, lines 92–98. -/
def linkState (K : ℕ) (a b : Fin (K + 1)) : RepBasis.Space fun k : ℕ ↦ Fin (k + 1) :=
  DFinsupp.single K (Matrix.single a b ((monoNorm K a / monoNorm K b : ℝ) : ℂ))

/-- **The representation state `|j a b⟩` goes to the Peter–Weyl basis vector**
`√(2j + 1) D^j_{ab}`: the non-Abelian Fourier transform `⟨g | j a b⟩ = √(2j + 1) D^j_{ab}(g)`
of arXiv:1409.3085v2, equation `Fourier` (lines 92–98), and arXiv:1511.08426, equation `FTrans`
(lines 188–193). -/
theorem linkL2_linkState (K : ℕ) (a b : Fin (K + 1)) :
    linkL2 haarSU2 (linkState K a b) = peterWeylBasis ⟨K, a, b⟩ := by
  rw [coe_peterWeylBasis, linkL2_apply, matrixCoeffL2, linkState, linkFunction_single]
  congr 1
  ext g
  have ha : ((monoNorm K a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos K a).ne'
  have hb : ((monoNorm K b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monoNorm_pos K b).ne'
  rw [blockFunction_apply_eq_sum, Finset.sum_eq_single (a, b)]
  · simp only [toOrthonormal_apply, Matrix.single_apply_same, ContinuousMap.smul_apply,
      coeffFun_apply, smul_eq_mul, Complex.ofReal_div]
    field_simp
  · rintro ⟨c, d⟩ _ hcd
    rw [toOrthonormal_apply, Matrix.single_apply_of_ne, mul_zero, mul_zero, zero_mul]
    rintro ⟨rfl, rfl⟩
    exact hcd rfl
  · simp

end SU2Irreps

end LGT

end
