/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Module.Connected
import LGTLean.Realization.UnitaryLinkHaar
import LGTLean.Realization.WeightGap

/-!
# The gap of the electric energy of an `SO(N)` link

The link space of `SO(N)` consists of the representative functions of the defining representation by
real `N × N` matrices, without truncation. In the normalization `tr(T_a T_b) = δ_{ab}/2` of the
trace of the defining representation, that is with the generators `i (E_{xy} - E_{yx})/2`, `x < y`,
the electric energy `E² = Σ_a E_a²` has the eigenvalue zero on the constants and **every other
eigenvalue is at least `(N - 1)/4`**, for every `N ≥ 2`
(`LGT.RepFunctions.hasLinkGap_specialOrthogonal`). The bound is sharp
(`LGT.RepFunctions.isLeast_casimir_eigenvalue_specialOrthogonal`): it is the value `Σ_a T_a T_a` of
the defining representation, the eigenvalue of the matrix entries `R_{xy}`. In particular no other
representation of `SO(3)` or `SO(4)` has a smaller value. The spinor representations do not enter,
since they are not functions on `SO(N)`. For `N = 2` the electric energy is a quarter of the square
of the integral flux.

**Normalization.** The generators `L_{xy} = i (E_{xy} - E_{yx})` with integral eigenvalues have
`tr(L²) = 2`, so `E² = ¼ Σ_{x<y} L_{xy}²`; for `SO(3)` it is `¼ l (l + 1)`, with the gap `1/2`.

**The proof** is the criterion of `LGTLean/Realization/WeightGap.lean`. For indices `a ≠ b`, the
squares of the fields with an index in `{a, b}` give `E² ≥ ¼ L_{ab}² + ((N - 2)/4) L_{ab}`, because
`L_{ay}² + L_{by}² ≥ ± L_{ab}`.

**The eigenvalues for a group with the same Lie algebra.** The lower bound for the nonzero
eigenvalues holds for every representation whose Lie algebra is that of the skew-symmetric matrices
(`LGT.RepFunctions.casimir_eigenvalue_of_mem_iff_skew`), such as that of `O(N)`, where however the
functions constant on the two components have no electric energy and there is no link gap.

The connectedness of `SO(N)` is proved from Mathlib's theorem of Cartan and Dieudonné: a rotation is
a product of an even number of reflections, and a product of two reflections is connected to the
identity by moving one of the two vectors on the sphere. The topological statements mention no gauge
theory and belong in Mathlib.

## Main definitions

* `LGT.RepFunctions.specialOrthogonalHom` — the defining representation of `SO(N)` by complex
  matrices.

## Main results

* `LGT.RepFunctions.connectedSpace_specialOrthogonal`,
  `LGT.RepFunctions.mem_lieAlgebra_specialOrthogonal`
* `LGT.RepFunctions.hasLinkGap_specialOrthogonal`,
  `LGT.RepFunctions.isLeast_casimir_eigenvalue_specialOrthogonal`
-/

open Matrix ManyBody MeasureTheory NormedSpace

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LGT

namespace RepFunctions

variable {n : Type*} [Fintype n] [DecidableEq n]

/-! ### The least eigenvalue for the Lie algebra of skew-symmetric matrices -/

section Skew

variable {G : Type*} [Group G] {D : G →* Matrix n n ℂ} (hL : ∀ X, X ∈ lieAlgebra D ↔ Xᵀ = -X)

/-- The projection `(E_{xy} - E_{yx})/2` of a matrix unit to the skew-symmetric matrices. -/
private def skewUnit (x y : n) : lieAlgebra D :=
  ⟨(1 / 2 : ℂ) • (Matrix.single x y 1 - Matrix.single y x 1), (hL _).2 (by
    rw [transpose_smul, transpose_sub, transpose_single, transpose_single, ← smul_neg, neg_sub])⟩

/-- The generator `L_{xy} = i (E_{xy} - E_{yx})` of the rotations of a coordinate plane. -/
private def planeGen (x y : n) : lieAlgebra D :=
  (2 * Complex.I) • skewUnit hL x y

private theorem conjTranspose_skewUnit (x y : n) :
    (skewUnit hL x y).val = (skewUnit hL y x).valᴴ := by
  simp [skewUnit, conjTranspose_smul, conjTranspose_sub, conjTranspose_single]

private theorem skewUnit_swap (x y : n) : skewUnit hL y x = -skewUnit hL x y :=
  Subtype.ext (by
    change _ = -(skewUnit hL x y).val
    simp only [skewUnit, ← smul_neg, neg_sub])

private theorem planeGen_swap (x y : n) : planeGen hL y x = -planeGen hL x y := by
  rw [planeGen, skewUnit_swap, smul_neg, planeGen]

private theorem trace_skewUnit_mul {ι : Type*} {T : ι → lieAlgebra D} (x y : n) (a : ι) :
    ((skewUnit hL x y).val * (T a).val).trace = (T a).val y x := by
  have h1 := congrFun (congrFun ((hL _).1 (T a).property) x) y
  rw [Matrix.transpose_apply, Matrix.neg_apply] at h1
  change ((1 / 2 : ℂ) • (Matrix.single x y 1 - Matrix.single y x 1) * (T a).val).trace = _
  rw [smul_mul_assoc, sub_mul, trace_smul, trace_sub, Matrix.trace_single_mul,
    Matrix.trace_single_mul, smul_eq_mul]
  simp only [smul_eq_mul, one_mul]
  linear_combination (-1 / 2 : ℂ) * h1

private theorem planeGen_cube {x y : n} (h : x ≠ y) :
    (planeGen hL x y).val * (planeGen hL x y).val * (planeGen hL x y).val =
      (planeGen hL x y).val := by
  have h0 : (planeGen hL x y).val =
      Complex.I • (Matrix.single x y (1 : ℂ) - Matrix.single y x 1) := by
    change (2 * Complex.I) • (1 / 2 : ℂ) • _ = _
    rw [smul_smul]
    congr 1
    ring
  rw [h0]
  have h1 : (Matrix.single x y (1 : ℂ) - Matrix.single y x 1) *
      (Matrix.single x y (1 : ℂ) - Matrix.single y x 1) *
      (Matrix.single x y (1 : ℂ) - Matrix.single y x 1) =
        -(Matrix.single x y (1 : ℂ) - Matrix.single y x 1) := by
    simp only [sub_mul, mul_sub, Matrix.single_mul_single_same, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ h, Matrix.single_mul_single_of_ne _ _ _ _ h.symm,
      zero_mul]
    abel
  rw [smul_mul_smul_comm, smul_mul_smul_comm, h1, Complex.I_mul_I, smul_neg, neg_one_mul, neg_smul,
    neg_neg]

private theorem lie_skewUnit {a b y : n} (hab : a ≠ b) (hya : y ≠ a) (hyb : y ≠ b) :
    ⁅skewUnit hL y a - Complex.I • skewUnit hL y b, skewUnit hL a y + Complex.I • skewUnit hL b y⁆ =
      (1 / 2 : ℂ) • planeGen hL a b := by
  refine Subtype.ext ?_
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  change ((skewUnit hL y a).val - Complex.I • (skewUnit hL y b).val) *
    ((skewUnit hL a y).val + Complex.I • (skewUnit hL b y).val) -
    ((skewUnit hL a y).val + Complex.I • (skewUnit hL b y).val) *
    ((skewUnit hL y a).val - Complex.I • (skewUnit hL y b).val) =
      (1 / 2 : ℂ) • (2 * Complex.I) • (skewUnit hL a b).val
  simp only [skewUnit, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, add_mul, mul_add,
    Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ hab,
    Matrix.single_mul_single_of_ne _ _ _ _ hab.symm, Matrix.single_mul_single_of_ne _ _ _ _ hya,
    Matrix.single_mul_single_of_ne _ _ _ _ hya.symm, Matrix.single_mul_single_of_ne _ _ _ _ hyb,
    Matrix.single_mul_single_of_ne _ _ _ _ hyb.symm, mul_one]
  ext i j
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
  ring

private theorem lieSpan_planeGen :
    LieSubmodule.lieSpan ℂ (lieAlgebra D) (Set.range fun s : {s : n × n // s.1 ≠ s.2} ↦
      planeGen hL s.val.1 s.val.2) = ⊤ := by
  refine eq_top_iff.2 fun X _ ↦ ?_
  have h : X = ∑ x, ∑ y, X.val x y • skewUnit hL x y := by
    refine Subtype.ext ?_
    have h1 : (∑ x, ∑ y, X.val x y • skewUnit hL x y : lieAlgebra D).val =
        ∑ x, ∑ y, X.val x y • (skewUnit hL x y).val := by
      change (lieAlgebra D).toSubmodule.subtype _ = _
      simp only [map_sum, map_smul]
      rfl
    have h2 : ∑ x, ∑ y, Matrix.single y x (X.val x y) = X.valᵀ := by
      conv_rhs => rw [Matrix.matrix_eq_sum_single X.val]
      simp only [transpose_sum, transpose_single]
    have h3 : ∀ x y, X.val x y • (skewUnit hL x y).val =
        (1 / 2 : ℂ) • (Matrix.single x y (X.val x y) - Matrix.single y x (X.val x y)) :=
      fun x y ↦ by
        change X.val x y • (1 / 2 : ℂ) • (Matrix.single x y 1 - Matrix.single y x 1) = _
        rw [smul_comm, smul_sub, Matrix.smul_single, Matrix.smul_single, smul_eq_mul, mul_one]
    rw [h1]
    simp only [h3, ← Finset.smul_sum, Finset.sum_sub_distrib]
    rw [h2, ← Matrix.matrix_eq_sum_single, (hL _).1 X.property]
    module
  rw [h]
  refine sum_mem fun x _ ↦ sum_mem fun y _ ↦ SMulMemClass.smul_mem _ ?_
  by_cases hxy : x = y
  · have : skewUnit hL x y = 0 := Subtype.ext (by simp [skewUnit, hxy])
    rw [this]
    exact zero_mem _
  · have h1 : skewUnit hL x y = (2 * Complex.I)⁻¹ • planeGen hL x y := by
      rw [planeGen, smul_smul, inv_mul_cancel₀ (by simp), one_smul]
    rw [h1]
    exact SMulMemClass.smul_mem _ (LieSubmodule.subset_lieSpan ⟨⟨(x, y), hxy⟩, rfl⟩)

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
  {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

/-- `E² ≥ ¼ L_{ab}² + ((N - 2)/4) L_{ab}`. -/
private theorem planeGen_le_casimir (hT : IsColourBasis T) {a b : n} (hab : a ≠ b) (f : Space D) :
    1 / 4 * (haarInner μ hD hU (leftGen D (planeGen hL a b) f)
        (leftGen D (planeGen hL a b) f)).re +
      ((Fintype.card n : ℝ) - 2) / 4 * (haarInner μ hD hU f (leftGen D (planeGen hL a b) f)).re ≤
        (haarInner μ hD hU f (casimir T f)).re := by
  set q : n → n → ℝ := fun x y ↦
    (haarInner μ hD hU (leftGen D (skewUnit hL x y) f) (leftGen D (skewUnit hL x y) f)).re with hq
  have hq0 : ∀ x y, 0 ≤ q x y := fun x y ↦ haarInner_self_nonneg μ hD hU _
  have hqs : ∀ x y, q y x = q x y := fun x y ↦ by
    simp only [hq]
    rw [skewUnit_swap hL x y, ← leftGenₗ_apply, map_neg, LinearMap.neg_apply, leftGenₗ_apply,
      ← neg_one_smul ℂ (leftGen D _ f), haarInner_smul_left, haarInner_smul_right]
    simp
  have hE : (haarInner μ hD hU f (casimir T f)).re = (∑ x, ∑ y, q x y) / 2 := by
    exact re_haarInner_casimir_eq_units μ hD hU hT (trace_skewUnit_mul hL)
      (conjTranspose_skewUnit hL) f
  have hH : (haarInner μ hD hU (leftGen D (planeGen hL a b) f)
      (leftGen D (planeGen hL a b) f)).re = 4 * q a b := by
    rw [planeGen, leftGen_smul, LinearMap.smul_apply, haarInner_smul_left, haarInner_smul_right,
      ← mul_assoc]
    rw [show star (2 * Complex.I) * (2 * Complex.I) = ((4 : ℝ) : ℂ) by
      simp only [star_mul', Complex.star_def, Complex.conj_I, map_ofNat]
      push_cast
      linear_combination (-4 : ℂ) * Complex.I_mul_I, Complex.re_ofReal_mul]
  have hy : ∀ y ∈ (Finset.univ.erase a).erase b,
      1 / 2 * (haarInner μ hD hU f (leftGen D (planeGen hL a b) f)).re ≤
        q a y + q b y + q y a + q y b := fun y hy ↦ by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hy
    have h1 := re_haarInner_lie_le μ hD hU (X := skewUnit hL a y + Complex.I • skewUnit hL b y)
      (Y := skewUnit hL y a - Complex.I • skewUnit hL y b) (by
        change (skewUnit hL y a).val - Complex.I • (skewUnit hL y b).val =
          ((skewUnit hL a y).val + Complex.I • (skewUnit hL b y).val)ᴴ
        rw [conjTranspose_add, conjTranspose_smul, ← conjTranspose_skewUnit,
          ← conjTranspose_skewUnit, Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]) f
    have h2 := haarInner_self_nonneg μ hD hU
      (leftGen D (skewUnit hL a y + (-Complex.I) • skewUnit hL b y) f)
    rw [lie_skewUnit hL hab hy.2 hy.1, leftGen_smul, LinearMap.smul_apply, haarInner_smul_right,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] at h1
    refine h1.trans ?_
    rw [hqs a y, hqs b y]
    simp only [leftGen_add, leftGen_smul, LinearMap.add_apply, LinearMap.smul_apply,
      haarInner_add_left, haarInner_add_right, haarInner_smul_left, haarInner_smul_right] at h2 ⊢
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_I, Complex.neg_re,
      Complex.neg_im, Complex.I_re, Complex.I_im, map_neg, Complex.mul_im, Complex.add_im] at h2 ⊢
    simp only [hq]
    linarith
  have hsum := sum_cross_le_sum hq0 hab
  have h1 := Finset.sum_le_sum hy
  have hcard : (((Finset.univ.erase a).erase b).card : ℝ) = Fintype.card n - 2 := by
    rw [Finset.card_erase_of_mem (by simp [hab.symm]), Finset.card_erase_of_mem (by simp),
      Finset.card_univ, Nat.sub_sub, Nat.cast_sub]
    · norm_num
    · exact Fintype.one_lt_card_iff.2 ⟨a, b, hab⟩
  rw [Finset.sum_const, nsmul_eq_mul, hcard] at h1
  rw [hE, hH]
  have := hq0 a a
  have := hq0 b b
  have := hqs a b
  linarith

end Skew

section Gap

variable {G : Type*} [Group G] {D : G →* Matrix n n ℂ} [TopologicalSpace G] [CompactSpace G]
  [IsTopologicalGroup G] (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)
  (hL : ∀ X, X ∈ lieAlgebra D ↔ Xᵀ = -X) {ι : Type*} [Fintype ι] [DecidableEq ι]
  {T : ι → lieAlgebra D} [Nontrivial n]

omit [DecidableEq n] in
private theorem zero_le_card_sub_two : (0 : ℝ) ≤ ((Fintype.card n : ℝ) - 2) / 4 := by
  have h : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.one_lt_card (α := n)
  linarith

include hD hU hL in
/-- **The least nonzero electric energy for the Lie algebra of the skew-symmetric matrices**: for a
continuous unitary representation of a compact group by `N × N` matrices, `N ≥ 2`, whose
complexified Lie algebra is `so_N(ℂ)`, an eigenvalue of `E²` is zero or at least `(N - 1)/4`. The
group need not be connected. -/
theorem casimir_eigenvalue_of_mem_iff_skew (hT : IsColourBasis T) {f : Space D} (hf : f ≠ 0) {t : ℝ}
    (ht : casimir T f = (t : ℂ) • f) : t = 0 ∨ ((Fintype.card n : ℝ) - 1) / 4 ≤ t := by
  let _ : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  have h := add_le_casimir_eigenvalue (Measure.haarMeasure ⊤) hD hU hT
    (H := fun s : {s : n × n // s.1 ≠ s.2} ↦ planeGen hL s.val.1 s.val.2)
    (fun s ↦ planeGen_cube hL s.property)
    (fun s ↦ ⟨⟨s.val.swap, s.property.symm⟩, planeGen_swap hL _ _⟩) (lieSpan_planeGen hL)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (zero_le_card_sub_two (n := n))
    (fun s f ↦ planeGen_le_casimir hL (Measure.haarMeasure ⊤) hD hU hT s.property f) hf ht
  rwa [show 1 / 4 + ((Fintype.card n : ℝ) - 2) / 4 = ((Fintype.card n : ℝ) - 1) / 4 by ring] at h

include hD hU hL in
/-- **The link gap for the Lie algebra of the skew-symmetric matrices**, for a compact connected
group. -/
theorem hasLinkGap_of_mem_iff_skew [ConnectedSpace G] (hT : IsColourBasis T) :
    HasLinkGap T (((Fintype.card n : ℝ) - 1) / 4) := by
  have h : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.one_lt_card (α := n)
  exact .of_connected hD hU hT (by linarith) fun f hf t ht ↦
    casimir_eigenvalue_of_mem_iff_skew hD hU hL hT hf ht

end Gap

/-- **The Casimir number of the defining representation of `so_N`**: `Σ_a T_a T_a = (N - 1)/4`. -/
theorem IsColourBasis.sum_mul_self_of_mem_iff_skew {G : Type*} [Group G] {D : G →* Matrix n n ℂ}
    (hL : ∀ X, X ∈ lieAlgebra D ↔ Xᵀ = -X) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra D} (hT : IsColourBasis T) :
    ∑ a, (T a).val * (T a).val = ((((Fintype.card n : ℝ) - 1) / 4 : ℝ) : ℂ) • 1 := by
  have h := hT.sum_mul_self_eq_units (u := skewUnit hL) (trace_skewUnit_mul hL)
  rw [h]
  ext i j
  have h1 : ∀ x y : n, (skewUnit hL x y).val * (skewUnit hL y x).val =
      (1 / 4 : ℂ) • (Matrix.single x x 1 + Matrix.single y y 1) -
        (if x = y then (1 / 2 : ℂ) • Matrix.single x x (1 : ℂ) else 0) := fun x y ↦ by
    by_cases hxy : x = y
    · subst hxy
      simp only [skewUnit, sub_self, smul_zero, zero_mul, ite_true]
      module
    · simp only [skewUnit, smul_mul_smul_comm, sub_mul, mul_sub, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ hxy, Matrix.single_mul_single_of_ne _ _ _ _
          (Ne.symm hxy), ite_eq_right hxy, mul_one]
      module
  have h2 : ∑ x : n, Matrix.single x x (1 : ℂ) = 1 := by
    rw [Matrix.sum_single_eq_diagonal, Matrix.diagonal_one]
  simp only [h1, Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.sum_ite_eq, Finset.mem_univ, ite_true, h2, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
  push_cast
  ring

/-! ### The group `SO(N)` -/

variable (n) in
/-- **The defining representation of `SO(N)`** by complex `N × N` matrices with real entries. -/
def specialOrthogonalHom : specialOrthogonalGroup n ℝ →* Matrix n n ℂ :=
  (Complex.ofRealHom.mapMatrix : Matrix n n ℝ →+* Matrix n n ℂ).toMonoidHom.comp
    (specialOrthogonalGroup n ℝ).subtype

@[simp]
theorem specialOrthogonalHom_apply (g : specialOrthogonalGroup n ℝ) :
    specialOrthogonalHom n g = g.val.map Complex.ofReal :=
  rfl

/-- A real matrix is in `SO(N)` if and only if `A Aᵀ = 1` and `det A = 1`. -/
theorem mem_specialOrthogonal_iff_transpose {A : Matrix n n ℝ} :
    A ∈ specialOrthogonalGroup n ℝ ↔ A * Aᵀ = 1 ∧ A.det = 1 :=
  mem_specialOrthogonalGroup_iff.trans (and_congr_left fun _ ↦ mem_orthogonalGroup_iff _ _)

omit [Fintype n] [DecidableEq n] in
theorem map_ofReal_injective : Function.Injective fun A : Matrix n n ℝ ↦ A.map Complex.ofReal :=
  Matrix.map_injective Complex.ofReal_injective

theorem specialOrthogonalHom_injective : Function.Injective (specialOrthogonalHom n) :=
  map_ofReal_injective.comp Subtype.val_injective

theorem continuous_specialOrthogonalHom : Continuous (specialOrthogonalHom n) :=
  continuous_subtypeVal.matrix_map Complex.continuous_ofReal

theorem specialOrthogonalHom_mul_transpose (g : specialOrthogonalGroup n ℝ) :
    specialOrthogonalHom n g * (specialOrthogonalHom n g)ᵀ = 1 := by
  have h := congrArg (Complex.ofRealHom.mapMatrix)
    (mem_specialOrthogonal_iff_transpose.1 g.property).1
  rwa [map_mul, map_one] at h

theorem specialOrthogonalHom_mem_unitaryGroup (g : specialOrthogonalGroup n ℝ) :
    specialOrthogonalHom n g ∈ unitaryGroup n ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  refine Eq.trans (congrArg _ ?_) (specialOrthogonalHom_mul_transpose g)
  ext i j
  simp

instance instIsTopologicalGroupSpecialOrthogonal :
    IsTopologicalGroup (specialOrthogonalGroup n ℝ) where
  continuous_inv := (continuous_subtypeVal.matrix_transpose).subtype_mk _

/-- **`SO(N)` is compact.** -/
instance instCompactSpaceSpecialOrthogonal : CompactSpace (specialOrthogonalGroup n ℝ) := by
  refine isCompact_iff_compactSpace.1 ?_
  have h1 : IsClosed (specialOrthogonalGroup n ℝ : Set (Matrix n n ℝ)) := by
    have : (specialOrthogonalGroup n ℝ : Set (Matrix n n ℝ)) =
        {A | A * Aᵀ = 1} ∩ {A | A.det = 1} :=
      Set.ext fun A ↦ mem_specialOrthogonal_iff_transpose
    rw [this]
    exact (isClosed_eq (continuous_id.matrix_mul continuous_id.matrix_transpose)
      continuous_const).inter (isClosed_eq continuous_id.matrix_det continuous_const)
  have h2 : Continuous fun A : Matrix n n ℂ ↦ A.map Complex.re :=
    continuous_id.matrix_map Complex.continuous_re
  refine (Matrix.isCompact_unitary.image h2).of_isClosed_subset h1 fun A hA ↦
    ⟨A.map Complex.ofReal, specialOrthogonalHom_mem_unitaryGroup ⟨A, hA⟩, ?_⟩
  ext i j
  simp

/-- **The complexified Lie algebra of `SO(N)`** consists of the skew-symmetric matrices. -/
theorem mem_lieAlgebra_specialOrthogonal (X : Matrix n n ℂ) :
    X ∈ lieAlgebra (specialOrthogonalHom n) ↔ Xᵀ = -X := by
  constructor
  · intro hX
    have h := mul_add_mul_transpose_eq_zero (B := 1) (fun g ↦ by
      rw [Matrix.mul_one, specialOrthogonalHom_mul_transpose]) ⟨X, hX⟩
    rw [Matrix.mul_one, Matrix.one_mul] at h
    exact eq_neg_of_add_eq_zero_right h
  intro hX
  -- a Hermitian skew-symmetric matrix generates a one-parameter group of real matrices
  have key : ∀ T : Matrix n n ℂ, T.IsHermitian → Tᵀ = -T →
      T ∈ (lieAlgebra (specialOrthogonalHom n)).toSubmodule := fun T hT hT' ↦ by
    have hE : ∀ t : ℝ, exp ((t * Complex.I : ℂ) • T) * (exp ((t * Complex.I : ℂ) • T))ᵀ = 1 ∧
        (exp ((t * Complex.I : ℂ) • T)).det = 1 ∧
        ((exp ((t * Complex.I : ℂ) • T)).map Complex.re).map Complex.ofReal =
          exp ((t * Complex.I : ℂ) • T) := fun t ↦ by
      have h1 := mem_unitaryGroup_iff.1 (exp_mem_unitaryGroup hT t)
      have h2 : (exp ((t * Complex.I : ℂ) • T))ᵀ = (exp ((t * Complex.I : ℂ) • T))ᴴ := by
        rw [← Matrix.exp_transpose, ← Matrix.exp_conjTranspose, transpose_smul, hT',
          conjTranspose_smul, hT.eq]
        simp
      refine ⟨by rw [h2]; exact h1, ?_, ?_⟩
      · obtain ⟨V, θ, hV, hV', rfl⟩ := hT.exists_eq_ofEigen
        have h0 : (ofEigen V θ).trace = 0 := by
          have h3 := congrArg Matrix.trace hT'
          rw [trace_transpose, trace_neg] at h3
          linear_combination h3 / 2
        rw [trace_ofEigen hV] at h0
        rw [det_exp_ofEigen hV', h0]
        simp
      · ext i j
        have h3 := congrFun (congrFun h2 j) i
        rw [transpose_apply, conjTranspose_apply] at h3
        rw [map_apply, map_apply]
        exact Complex.conj_eq_iff_re.1 h3.symm
    refine IsOneParameter.mem_lieAlgebra (γ := fun t ↦
      ⟨(exp ((t * Complex.I : ℂ) • T)).map Complex.re, mem_specialOrthogonal_iff_transpose.2
        ⟨map_ofReal_injective ?_, ?_⟩⟩) ⟨Subtype.ext ?_, fun t ↦ (hE t).2.2⟩
    · change Complex.ofRealHom.mapMatrix _ = Complex.ofRealHom.mapMatrix _
      rw [map_mul, map_one]
      refine Eq.trans ?_ (hE t).1
      exact congrArg₂ _ (hE t).2.2 (congrArg Matrix.transpose (hE t).2.2)
    · have h3 := Complex.ofRealHom.map_det ((exp ((t * Complex.I : ℂ) • T)).map Complex.re)
      rw [show Complex.ofRealHom.mapMatrix _ = _ from (hE t).2.2, (hE t).2.1] at h3
      exact Complex.ofReal_injective (h3.trans Complex.ofReal_one.symm)
    · ext i j
      simp [Matrix.one_apply, apply_ite]
  have h1 : Xᴴᵀ = -Xᴴ := by
    rw [← conjTranspose_neg, ← hX]
    rfl
  refine mem_of_hermitian_parts (key _ (isHermitian_add_conjTranspose X) ?_)
    (key _ (isHermitian_I_smul_sub_conjTranspose X) ?_)
  · rw [transpose_add, hX, h1, neg_add]
  · rw [transpose_smul, transpose_sub, hX, h1, ← smul_neg]
    congr 1
    abel

/-! ### `SO(N)` is connected -/

/-- The matrix of the reflection in the hyperplane orthogonal to a unit vector. -/
private def reflectionMatrix (u : EuclideanSpace ℝ n) : Matrix n n ℝ :=
  1 - (2 : ℝ) • vecMulVec u.ofLp u.ofLp

omit [DecidableEq n] in
private theorem dotProduct_self_of_norm {u : EuclideanSpace ℝ n} (hu : ‖u‖ = 1) :
    u.ofLp ⬝ᵥ u.ofLp = 1 := by
  have h := EuclideanSpace.real_norm_sq_eq u
  rw [hu, one_pow] at h
  rw [h, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm

private theorem reflectionMatrix_mul_self {u : EuclideanSpace ℝ n} (hu : ‖u‖ = 1) :
    reflectionMatrix u * reflectionMatrix u = 1 := by
  rw [reflectionMatrix, sub_mul, mul_sub, mul_sub, smul_mul_smul_comm, vecMulVec_mul_vecMulVec,
    dotProduct_self_of_norm hu, one_smul]
  simp only [Matrix.one_mul, Matrix.mul_one]
  module

omit [Fintype n] in
private theorem transpose_reflectionMatrix (u : EuclideanSpace ℝ n) :
    (reflectionMatrix u)ᵀ = reflectionMatrix u := by
  rw [reflectionMatrix, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

private theorem det_reflectionMatrix {u : EuclideanSpace ℝ n} (hu : ‖u‖ = 1) :
    (reflectionMatrix u).det = -1 := by
  have h := det_one_add_replicateCol_mul_replicateRow (ι := Unit) ((-2 : ℝ) • u.ofLp) u.ofLp
  rw [dotProduct_smul, dotProduct_self_of_norm hu, ← vecMulVec_eq] at h
  rw [reflectionMatrix, sub_eq_add_neg, ← neg_smul, ← smul_vecMulVec, h]
  norm_num

private theorem reflection_mem {u v : EuclideanSpace ℝ n} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    reflectionMatrix u * reflectionMatrix v ∈ specialOrthogonalGroup n ℝ := by
  refine mem_specialOrthogonal_iff_transpose.2 ⟨?_, ?_⟩
  · rw [transpose_mul, transpose_reflectionMatrix, transpose_reflectionMatrix, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ _ (reflectionMatrix u), reflectionMatrix_mul_self hv, Matrix.one_mul,
      reflectionMatrix_mul_self hu]
  · rw [det_mul, det_reflectionMatrix hu, det_reflectionMatrix hv]
    norm_num

/-- A matrix belongs to the connected component of the identity of `SO(N)`. -/
private def IsInComponent (A : Matrix n n ℝ) : Prop :=
  ∃ h : A ∈ specialOrthogonalGroup n ℝ,
    (⟨A, h⟩ : specialOrthogonalGroup n ℝ) ∈ Subgroup.connectedComponentOfOne _

private theorem IsInComponent.mul {A B : Matrix n n ℝ} (hA : IsInComponent A)
    (hB : IsInComponent B) : IsInComponent (A * B) :=
  ⟨mul_mem hA.choose hB.choose, mul_mem hA.choose_spec hB.choose_spec⟩

private theorem isInComponent_reflection [Nontrivial n] {u v : EuclideanSpace ℝ n} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) : IsInComponent (reflectionMatrix u * reflectionMatrix v) := by
  refine ⟨reflection_mem hu hv, ?_⟩
  have hs : IsConnected (Metric.sphere (0 : EuclideanSpace ℝ n) 1) := by
    refine isConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace]
    exact_mod_cast Fintype.one_lt_card (α := n)
  have := isConnected_iff_connectedSpace.1 hs
  let φ : Metric.sphere (0 : EuclideanSpace ℝ n) 1 → specialOrthogonalGroup n ℝ :=
    fun w ↦ ⟨_, reflection_mem (mem_sphere_zero_iff_norm.1 w.property) hv⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    unfold reflectionMatrix
    have : Continuous fun w : Metric.sphere (0 : EuclideanSpace ℝ n) 1 ↦ w.val.ofLp :=
      (PiLp.continuous_ofLp 2 _).comp continuous_subtypeVal
    exact (continuous_const.sub ((this.matrix_vecMulVec this).const_smul (2 : ℝ))).matrix_mul
      continuous_const
  have h1 : (1 : specialOrthogonalGroup n ℝ) ∈ Set.range φ :=
    ⟨⟨v, mem_sphere_zero_iff_norm.2 hv⟩, Subtype.ext (reflectionMatrix_mul_self hv)⟩
  exact (isPreconnected_range hφ).subset_connectedComponent h1
    ⟨⟨u, mem_sphere_zero_iff_norm.2 hu⟩, rfl⟩

private theorem exists_reflectionMatrix (v : EuclideanSpace ℝ n) :
    ∃ A : Matrix n n ℝ, (A = 1 ∨ ∃ u : EuclideanSpace ℝ n, ‖u‖ = 1 ∧ A = reflectionMatrix u) ∧
      ∀ x : EuclideanSpace ℝ n, ((ℝ ∙ v)ᗮ.reflection x).ofLp = A *ᵥ x.ofLp := by
  rcases eq_or_ne v 0 with rfl | hv
  · refine ⟨1, Or.inl rfl, fun x ↦ ?_⟩
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp
  · refine ⟨_, Or.inr ⟨(‖v‖⁻¹ : ℝ) • v, by simp [norm_smul, hv], rfl⟩, fun x ↦ ?_⟩
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply,
      reflectionMatrix, sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec]
    have h1 : inner ℝ v x = v.ofLp ⬝ᵥ x.ofLp := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      simp
    rw [h1]
    ext i
    have h2 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    simp
    field_simp

/-- **`SO(N)` is connected**, for every `N`. -/
instance connectedSpace_specialOrthogonal : ConnectedSpace (specialOrthogonalGroup n ℝ) := by
  rcases subsingleton_or_nontrivial n with hn | hn
  · have : Subsingleton (specialOrthogonalGroup n ℝ) := by
      refine ⟨fun g h ↦ Subtype.ext ?_⟩
      ext i j
      have : Unique n := ⟨⟨i⟩, fun _ ↦ Subsingleton.elim _ _⟩
      have h1 := (mem_specialOrthogonal_iff_transpose.1 g.property).2
      have h2 := (mem_specialOrthogonal_iff_transpose.1 h.property).2
      rw [det_unique] at h1 h2
      rw [Subsingleton.elim i default, Subsingleton.elim j default, h1, h2]
    infer_instance
  -- a product of reflections is a matrix in the component, or becomes one after a reflection
  have key : ∀ (l : List (EuclideanSpace ℝ n)) (A : Matrix n n ℝ),
      (IsInComponent A ∨ ∀ u : EuclideanSpace ℝ n, ‖u‖ = 1 →
        IsInComponent (A * reflectionMatrix u)) →
      ∃ B : Matrix n n ℝ, (IsInComponent B ∨ ∀ u : EuclideanSpace ℝ n, ‖u‖ = 1 →
        IsInComponent (B * reflectionMatrix u)) ∧
        ∀ x : EuclideanSpace ℝ n, B *ᵥ x.ofLp =
          A *ᵥ ((l.map fun v ↦ (ℝ ∙ v)ᗮ.reflection).prod x).ofLp := by
    intro l
    induction l with
    | nil => exact fun A hA ↦ ⟨A, hA, fun x ↦ rfl⟩
    | cons v l ih =>
      intro A hA
      obtain ⟨R, hR, hRx⟩ := exists_reflectionMatrix v
      obtain ⟨B, hB, hBx⟩ := ih (A * R) (by
        rcases hR with rfl | ⟨w, hw, rfl⟩
        · rwa [Matrix.mul_one]
        · rcases hA with hA | hA
          · refine Or.inr fun u hu ↦ ?_
            rw [Matrix.mul_assoc]
            exact hA.mul (isInComponent_reflection hw hu)
          · exact Or.inl (hA w hw))
      refine ⟨B, hB, fun x ↦ ?_⟩
      rw [hBx, ← mulVec_mulVec, ← hRx]
      rfl
  have hall : ∀ g : specialOrthogonalGroup n ℝ, g ∈ Subgroup.connectedComponentOfOne
      (specialOrthogonalGroup n ℝ) := fun g ↦ by
    have hg := mem_specialOrthogonal_iff_transpose.1 g.property
    have hg' : g.valᵀ * g.val = 1 := mul_eq_one_comm.1 hg.1
    let φ : EuclideanSpace ℝ n →ₗᵢ[ℝ] EuclideanSpace ℝ n :=
      { toLinearMap := Matrix.toEuclideanLin g.val
        norm_map' := fun x ↦ by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
            EuclideanSpace.real_norm_sq_eq]
          have h1 : (g.val *ᵥ x.ofLp) ⬝ᵥ (g.val *ᵥ x.ofLp) = x.ofLp ⬝ᵥ x.ofLp := by
            rw [dotProduct_mulVec, vecMul_mulVec, hg', vecMul_one]
          simp only [dotProduct, ← sq] at h1
          exact h1 }
    obtain ⟨l, -, hl⟩ := (φ.toLinearIsometryEquiv rfl).reflections_generate_dim
    obtain ⟨B, hB, hBx⟩ := key l 1 (Or.inl ⟨one_mem _, one_mem _⟩)
    have hgB : B = g.val := by
      refine Matrix.ext_of_mulVec_single fun i ↦ ?_
      have h1 := hBx (EuclideanSpace.single i 1)
      rw [← hl, one_mulVec] at h1
      exact h1
    rcases hB with ⟨h1, h2⟩ | hB
    · subst hgB
      exact h2
    · obtain ⟨i⟩ := (inferInstance : Nonempty n)
      have hu : ‖(EuclideanSpace.single i 1 : EuclideanSpace ℝ n)‖ = 1 := by simp
      have h1 := (mem_specialOrthogonal_iff_transpose.1 (hB _ hu).choose).2
      rw [det_mul, hgB, hg.2, det_reflectionMatrix hu] at h1
      norm_num at h1
  refine connectedSpace_iff_connectedComponent.2 ⟨1, Set.eq_univ_of_forall hall⟩

/-! ### The gap for `SO(N)` -/

/-- **`SO(N)` has normalized Hermitian generators**, `tr(T_a T_b) = δ_{ab}/2`. -/
theorem exists_isColourBasis_specialOrthogonal :
    ∃ (m : ℕ) (T : Fin m → lieAlgebra (specialOrthogonalHom n)),
      (∀ a, (T a).val.IsHermitian) ∧ IsColourBasis T :=
  exists_isColourBasis_of_conjTranspose_mem fun X hX ↦ by
    rw [mem_lieAlgebra_specialOrthogonal] at hX ⊢
    rw [← conjTranspose_transpose_eq_transpose_conjTranspose, hX, conjTranspose_neg]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra (specialOrthogonalHom n)}

/-- **The Casimir number of the defining representation of `SO(N)`** is `(N - 1)/4`. -/
theorem IsColourBasis.sum_mul_self_specialOrthogonal (hT : IsColourBasis T) :
    ∑ a, (T a).val * (T a).val = ((((Fintype.card n : ℝ) - 1) / 4 : ℝ) : ℂ) • 1 :=
  hT.sum_mul_self_of_mem_iff_skew mem_lieAlgebra_specialOrthogonal

variable [Nontrivial n]

/-- **The gap of the electric energy of an `SO(N)` link**, `N ≥ 2`, is `(N - 1)/4` in the
normalization `tr(T_a T_b) = δ_{ab}/2` of the trace of the defining representation. -/
theorem hasLinkGap_specialOrthogonal (hT : IsColourBasis T) :
    HasLinkGap T (((Fintype.card n : ℝ) - 1) / 4) :=
  hasLinkGap_of_mem_iff_skew continuous_specialOrthogonalHom specialOrthogonalHom_mem_unitaryGroup
    mem_lieAlgebra_specialOrthogonal hT

/-- **The least nonzero eigenvalue of the electric energy of an `SO(N)` link**, `N ≥ 2`, is
`(N - 1)/4`, attained by the matrix entries `R_{xy}`. -/
theorem isLeast_casimir_eigenvalue_specialOrthogonal (hT : IsColourBasis T) :
    IsLeast {t : ℝ | t ≠ 0 ∧ ∃ f : Space (specialOrthogonalHom n), f ≠ 0 ∧
      casimir T f = (t : ℂ) • f} (((Fintype.card n : ℝ) - 1) / 4) := by
  obtain ⟨i⟩ := (inferInstance : Nonempty n)
  refine (hasLinkGap_specialOrthogonal hT).isLeast (f := coeff _ i i) (fun h ↦ ?_)
    (casimir_coeff_of_eq_smul hT.sum_mul_self_specialOrthogonal i i)
  have := congrArg (fun f : Space (specialOrthogonalHom n) ↦ f.val 1) h
  simp at this

end RepFunctions

end LGT

end
