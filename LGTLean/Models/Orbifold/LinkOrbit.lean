/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.LinkCertificate
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Families of orbifold links: integrability and concentration on the group

One orbifold link is a complex `N × N` matrix `Z` with the potential
`V(Z) = ‖Z Zᴴ - 1‖² + κ |det Z - 1|²` (`linkPotential κ`, Frobenius norm, `LinkPotential.lean`). For
finitely many links `x = (x_l)` the potential is the sum `W(x) = ∑_l V(x_l)`
(`Laplace.sumPotential`).

* *Integrability.* For `κ ≥ 0`, `2 ‖Z‖² ≤ 3 N + V(Z)`. Hence `exp (-W)` is integrable, and a
  continuous function bounded by `C exp (b ∑ ‖x_l‖²)` is integrable with the weight `exp (-t W)` for
  large `t`; the predicate for this is `Laplace.IsTame`.
* *Symmetry.* For a homomorphism `ι` of a group `G` to the unitary matrices, `x_l ↦ ι(u_l) x_l` is a
  linear isometry that preserves the flat measure, and `V` if `κ = 0` or `det ι = 1`.
* *Concentration.* Let `G` be compact, let `V` be invariant under `ι(G)` and grow quadratically away
  from `ι(G)` in the sense of `Laplace.Certificate`, with an equivariant displacement field. Then,
  for `κ ≥ 0`, a tame `C²` function `f` and a right-invariant probability measure `η` on the
  families of elements of `G`, the mean of `f` with the weight `exp (-t W)` is
  `∫ f(ι ∘ u) dη(u) + O(1 / t)`.

The general Laplace estimate is in `Net/LaplaceZeroSet.lean` and `Net/LaplaceProduct.lean`.

## Main definitions

* `LGT.Orbifold.IsUnitaryHom`, `LGT.Orbifold.linkAction`: the representation and the action on
  links.

## Main results

* `LGT.Orbifold.isTame_of_gaussian_growth`: integrability of functions of Gaussian growth.
* `LGT.Orbifold.measurePreserving_linearIsometryEquiv`: isometries preserve the flat measure.
* `LGT.Orbifold.isBigOInv_sub_haar_aux`: concentration on the group with the rate `1 / t`.
-/

open Matrix MeasureTheory Set
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L]

/-! ### Integrability -/

/-- A Gaussian is integrable on every finite-dimensional real normed space. -/
theorem integrable_exp_neg_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
    [μ.IsAddHaarMeasure] : Integrable (fun x : E ↦ Real.exp (-‖x‖ ^ 2)) μ := by
  set k := Module.finrank ℝ E + 1 with hk
  have hr : (Module.finrank ℝ E : ℝ) < 2 * k := by rw [hk]; push_cast; linarith [
    (Nat.cast_nonneg (Module.finrank ℝ E) : (0 : ℝ) ≤ _)]
  have h := (integrable_rpow_neg_one_add_norm_sq (μ := μ) hr).const_mul (Real.exp 1 * k.factorial)
  refine h.mono' (by fun_prop : Continuous fun x : E ↦
    Real.exp (-‖x‖ ^ 2)).aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
  have h1 : (0 : ℝ) < 1 + ‖x‖ ^ 2 := by positivity
  have h2 := Real.pow_div_factorial_le_exp _ h1.le k
  have h3 : (1 + ‖x‖ ^ 2) ^ (-(2 * (k : ℝ)) / 2) = ((1 + ‖x‖ ^ 2) ^ k)⁻¹ := by
    rw [show -(2 * (k : ℝ)) / 2 = -(k : ℝ) by ring, Real.rpow_neg h1.le, Real.rpow_natCast]
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), h3, Real.exp_neg, ← div_eq_mul_inv,
    le_div_iff₀ (by positivity), inv_mul_le_iff₀ (Real.exp_pos _)]
  rw [div_le_iff₀ (by positivity), Real.exp_add] at h2
  linarith

/-- The potential of a link dominates the norm: `2 ‖Z‖² ≤ 3 ‖1‖² + V(Z)` for `κ ≥ 0`, where
`‖1‖² = N`. -/
theorem two_mul_norm_sq_le {κ : ℝ} (hκ : 0 ≤ κ) (Z : Matrix n n ℂ) :
    2 * ‖Z‖ ^ 2 ≤ 3 * ‖(1 : Matrix n n ℂ)‖ ^ 2 + linkPotential κ Z := by
  have h1 := norm_sq_le Z
  have h2 := defect_sq_le hκ Z
  nlinarith [sq_nonneg (‖(1 : Matrix n n ℂ)‖ - ‖defect Z‖)]

theorem two_mul_sum_norm_sq_le {κ : ℝ} (hκ : 0 ≤ κ) (x : L → Matrix n n ℂ) :
    2 * ∑ l, ‖x l‖ ^ 2 ≤ Fintype.card L * (3 * ‖(1 : Matrix n n ℂ)‖ ^ 2) +
      Laplace.sumPotential L (linkPotential κ) x := by
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun l _ ↦ two_mul_norm_sq_le hκ (x l)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

theorem norm_sq_le_sum (x : L → Matrix n n ℂ) : ‖x‖ ^ 2 ≤ ∑ l, ‖x l‖ ^ 2 := by
  have h0 : 0 ≤ ∑ l, ‖x l‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← Real.le_sqrt (norm_nonneg _) h0, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
  exact fun l ↦ Real.le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun l ↦ ‖x l‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ l))

variable (μ : Measure (L → Matrix n n ℂ)) [μ.IsAddHaarMeasure]

theorem continuous_sumPotential (κ : ℝ) :
    Continuous (Laplace.sumPotential L (linkPotential (n := n) κ)) :=
  (Laplace.contDiff_sumPotential (contDiff_linkPotential (m := 1) κ)).continuous

/-- For `κ ≥ 0` the function `exp (-∑_l V(x_l))` is integrable with respect to a Haar measure on the
families of matrices. -/
theorem integrable_exp_neg_sumPotential {κ : ℝ} (hκ : 0 ≤ κ) :
    Integrable (fun x ↦ Real.exp (-Laplace.sumPotential L (linkPotential κ) x)) μ := by
  refine ((integrable_exp_neg_norm_sq μ).const_mul
    (Real.exp (Fintype.card L * (3 * ‖(1 : Matrix n n ℂ)‖ ^ 2)))).mono'
    (Real.continuous_exp.comp (continuous_sumPotential κ).neg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h1 := two_mul_sum_norm_sq_le hκ x
  have h2 := norm_sq_le_sum x
  have h3 := sq_nonneg ‖x‖
  linarith

/-- A continuous function with `|f(x)| ≤ C exp (b ∑_l ‖x_l‖²)`, `b ≥ 0`, is integrable with the
weight `exp (-t ∑_l V(x_l))` for some `t`. -/
theorem isTame_of_gaussian_growth {κ : ℝ} (hκ : 0 ≤ κ) {f : (L → Matrix n n ℂ) → ℝ}
    (hf : Continuous f) {C b : ℝ} (hb : 0 ≤ b)
    (hfb : ∀ x, |f x| ≤ C * Real.exp (b * ∑ l, ‖x l‖ ^ 2)) :
    Laplace.IsTame μ (Laplace.sumPotential L (linkPotential κ)) f := by
  have hC : 0 ≤ C := by
    have := (abs_nonneg _).trans (hfb 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  set A := Fintype.card L * (3 * ‖(1 : Matrix n n ℂ)‖ ^ 2) with hA
  refine ⟨b + 1, ((integrable_exp_neg_sumPotential μ hκ).const_mul (C * Real.exp (b * A))).mono'
    (hf.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_sumPotential κ)).neg)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)⟩
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  set S := Laplace.sumPotential L (linkPotential κ) x
  have hS0 : 0 ≤ ∑ l, ‖x l‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : ∑ l, ‖x l‖ ^ 2 ≤ A + S := by linarith [two_mul_sum_norm_sq_le hκ x]
  calc |f x| * Real.exp (-((b + 1) * S))
      ≤ C * Real.exp (b * (A + S)) * Real.exp (-((b + 1) * S)) := by
        gcongr
        exact (hfb x).trans (by gcongr)
    _ = C * Real.exp (b * A) * Real.exp (-S) := by
        rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf

/-! ### The action of the group -/

/-- A homomorphism `ι` of a group to the `N × N` matrices with unitary values: a unitary
representation on `ℂ^N`. -/
structure IsUnitaryHom {G : Type*} [Group G] (ι : G →* Matrix n n ℂ) : Prop where
  /-- The matrices `ι g` are unitary. -/
  conjTranspose_mul_self : ∀ g, (ι g)ᴴ * ι g = 1

variable {G : Type*} [Group G] {ι : G →* Matrix n n ℂ}

theorem IsUnitaryHom.mul_conjTranspose_self (hι : IsUnitaryHom ι) (g : G) :
    ι g * (ι g)ᴴ = 1 := mul_eq_one_comm.1 (hι.conjTranspose_mul_self g)

/-- Left multiplication `Z ↦ ι(g) Z` by a unitary matrix, as a linear isometry of the matrices with
the Frobenius norm. -/
def mulLeftIsometry (hι : IsUnitaryHom ι) (g : G) :
    Matrix n n ℂ ≃ₗᵢ[ℝ] Matrix n n ℂ where
  toFun Z := ι g * Z
  invFun Z := ι g⁻¹ * Z
  map_add' := Matrix.mul_add _
  map_smul' r Z := Matrix.mul_smul _ _ _
  left_inv Z := by
    change ι g⁻¹ * (ι g * Z) = Z
    rw [← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  right_inv Z := by
    change ι g * (ι g⁻¹ * Z) = Z
    rw [← Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul]
  norm_map' Z := norm_unitary_mul (hι.conjTranspose_mul_self g) Z

/-- Linear isometries `e_l` of `E` act on the families `(x_l)` with values in `E`, with the supremum
norm, by the linear isometry `(x_l) ↦ (e_l x_l)`. -/
def familyIsometry {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : L → E ≃ₗᵢ[ℝ] E) : (L → E) ≃ₗᵢ[ℝ] (L → E) where
  toLinearEquiv := LinearEquiv.piCongrRight fun l ↦ (e l).toLinearEquiv
  norm_map' x := by
    simp only [Pi.norm_def]
    congr 1
    exact Finset.sup_congr rfl fun l _ ↦ (e l).nnNorm_map (x l)

variable (L) in
/-- The action of the families `u` of group elements on the links, `(u · x)_l = ι(u_l) x_l`, as a
homomorphism to the linear isometries. -/
def linkAction (hι : IsUnitaryHom ι) :
    (L → G) →* ((L → Matrix n n ℂ) ≃ₗᵢ[ℝ] (L → Matrix n n ℂ)) where
  toFun u := familyIsometry fun l ↦ mulLeftIsometry hι (u l)
  map_one' := by
    refine LinearIsometryEquiv.ext fun x ↦ funext fun l ↦ ?_
    change ι 1 * x l = x l
    rw [map_one, Matrix.one_mul]
  map_mul' u v := by
    refine LinearIsometryEquiv.ext fun x ↦ funext fun l ↦ ?_
    change ι (u l * v l) * x l = ι (u l) * (ι (v l) * x l)
    rw [map_mul, Matrix.mul_assoc]

theorem linkAction_apply (hι : IsUnitaryHom ι) (u : L → G) (x : L → Matrix n n ℂ) (l : L) :
    linkAction L hι u x l = ι (u l) * x l := rfl

theorem continuous_linkAction [TopologicalSpace G] (hι : IsUnitaryHom ι) (hc : Continuous ι) :
    Continuous fun p : (L → G) × (L → Matrix n n ℂ) ↦ linkAction L hι p.1 p.2 :=
  continuous_pi fun l ↦ ((hc.comp ((continuous_apply l).comp continuous_fst))).mul
    ((continuous_apply l).comp continuous_snd)

/-- A linear isometry of a finite-dimensional real normed space preserves every additive Haar
measure. -/
theorem measurePreserving_linearIsometryEquiv {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (e : E ≃ₗᵢ[ℝ] E) : MeasurePreserving e μ μ := by
  refine ⟨e.continuous.measurable, ?_⟩
  have : (μ.map e).IsAddHaarMeasure := e.toContinuousLinearEquiv.isAddHaarMeasure_map μ
  rw [Measure.isAddLeftInvariant_eq_smul (μ.map e) μ]
  set c := Measure.addHaarScalarFactor (μ.map e) μ
  have h1 : (μ.map e) (Metric.ball 0 1) = μ (Metric.ball 0 1) := by
    rw [Measure.map_apply e.continuous.measurable measurableSet_ball]
    congr 1
    ext x
    simp
  rw [Measure.isAddLeftInvariant_eq_smul (μ.map e) μ, smul_apply] at h1
  have h2 : μ (Metric.ball (0 : E) 1) ≠ 0 := (Metric.measure_ball_pos μ _ one_pos).ne'
  have h3 : μ (Metric.ball (0 : E) 1) ≠ ⊤ := measure_ball_lt_top.ne
  have h4 : (c : ENNReal) = 1 := by
    refine (ENNReal.mul_left_inj h2 h3).1 ?_
    rw [one_mul]
    exact h1
  have h5 : c = 1 := by exact_mod_cast h4
  rw [h5, one_smul]

/-- Left multiplication by a unitary matrix conjugates the defect `Z Zᴴ - 1`:
`(U Z) (U Z)ᴴ - 1 = U (Z Zᴴ - 1) Uᴴ`. -/
theorem defect_unitary_mul {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (Z : Matrix n n ℂ) :
    defect (U * Z) = U * defect Z * Uᴴ := by
  rw [defect, defect, conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU]
  simp only [Matrix.mul_assoc]

theorem norm_defect_unitary_mul {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (Z : Matrix n n ℂ) :
    ‖defect (U * Z)‖ = ‖defect Z‖ := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  rw [defect_unitary_mul hU, norm_mul_unitary (by rwa [conjTranspose_conjTranspose]),
    norm_unitary_mul hU']

theorem defect_unitary_mul_mul {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (Z : Matrix n n ℂ) :
    defect (U * Z) * (U * Z) = U * (defect Z * Z) := by
  have hU' : Uᴴ * U = 1 := mul_eq_one_comm.1 hU
  rw [defect_unitary_mul hU, Matrix.mul_assoc (U * defect Z), ← Matrix.mul_assoc Uᴴ, hU',
    Matrix.one_mul, Matrix.mul_assoc]

theorem displacement_unitary_mul {U : Matrix n n ℂ} (hU : U * Uᴴ = 1) (hd : U.det = 1)
    (Z : Matrix n n ℂ) : displacement (U * Z) = U * displacement Z := by
  rw [displacement, displacement, defect_unitary_mul_mul hU, det_mul, hd, one_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]

/-- The potential of a link is invariant under left multiplication by a unitary matrix `U` if
`κ = 0` or `det U = 1`. -/
theorem linkPotential_unitary_mul {κ : ℝ} {U : Matrix n n ℂ} (hU : U * Uᴴ = 1)
    (hd : κ = 0 ∨ U.det = 1) (Z : Matrix n n ℂ) :
    linkPotential κ (U * Z) = linkPotential κ Z := by
  rw [linkPotential, linkPotential, norm_defect_unitary_mul hU, det_mul]
  rcases hd with rfl | hd
  · simp
  · rw [hd, one_mul]

/-! ### The mean over links as the mass tends to infinity -/

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace (L → G)] [BorelSpace (L → G)] (η : Measure (L → G)) [IsProbabilityMeasure η]
  [η.IsMulRightInvariant]

/-- For `κ ≥ 0` the sublevel sets of the potential of a link are compact. -/
theorem isCompact_linkPotential_le {κ : ℝ} (hκ : 0 ≤ κ) (δ : ℝ) :
    IsCompact {Z : Matrix n n ℂ | linkPotential κ Z ≤ δ} := by
  refine (isCompact_closedBall (0 : Matrix n n ℂ)
    (3 * ‖(1 : Matrix n n ℂ)‖ ^ 2 + δ + 1)).of_isClosed_subset
    (isClosed_le (contDiff_linkPotential (m := 1) κ).continuous continuous_const) fun Z hZ ↦ ?_
  have hZ' : linkPotential κ Z ≤ δ := hZ
  have h2 := two_mul_norm_sq_le hκ Z
  rw [mem_closedBall_zero_iff]
  nlinarith [norm_nonneg Z, sq_nonneg (‖Z‖ - 1)]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace (L → G)] [BorelSpace (L → G)] in
theorem linkAction_one (hι : IsUnitaryHom ι) (u : L → G) :
    linkAction L hι u (fun _ ↦ 1) = fun l ↦ ι (u l) :=
  funext fun l ↦ by rw [linkAction_apply, Matrix.mul_one]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace (L → G)] [BorelSpace (L → G)] in
/-- The families of elements of `ι(G)` are the orbit of the family of identity matrices. -/
theorem pi_range_eq_range (hι : IsUnitaryHom ι) :
    (univ.pi fun _ : L ↦ range ι) = range fun u ↦ linkAction L hι u (fun _ ↦ 1) := by
  simp only [linkAction_one]
  ext x
  constructor
  · intro hx
    choose u hu using fun l ↦ hx l (mem_univ l)
    exact ⟨u, funext hu⟩
  · rintro ⟨u, rfl⟩ l -
    exact ⟨u l, rfl⟩

/-- **Concentration on the group with a rate.** Let the potential of a link be invariant under
`ι(G)`, vanish at `1` and have a certificate of quadratic growth with the zero set `ι(G)` whose
displacement field `c.Q` is equivariant. Then for a tame `C²` function `f` of the links the mean of
`f - ∫ f(ι ∘ u) dη(u)` with the weight `exp (-t ∑_l V(x_l))` is `O(1 / t)`. -/
theorem isBigOInv_sub_haar_aux {κ : ℝ} (hκ : 0 ≤ κ) (hι : IsUnitaryHom ι) (hc : Continuous ι)
    (c : Laplace.Certificate (linkPotential (n := n) κ) (range ι))
    (hV : ∀ g Z, linkPotential κ (ι g * Z) = linkPotential κ Z)
    (hQ : ∀ g Z, c.Q (ι g * Z) = ι g * c.Q Z) (h1 : linkPotential κ (1 : Matrix n n ℂ) = 0)
    {f : (L → Matrix n n ℂ) → ℝ} (hf : ContDiff ℝ 2 f)
    (tf : Laplace.IsTame μ (Laplace.sumPotential L (linkPotential κ)) f) :
    Laplace.IsBigOInv μ (Laplace.sumPotential L (linkPotential κ))
      fun x ↦ f x - ∫ u, f (fun l ↦ ι (u l)) ∂η := by
  classical
  have h0 : ∀ Z : Matrix n n ℂ, 0 ≤ linkPotential κ Z := linkPotential_nonneg hκ
  have hVc := contDiff_linkPotential (n := n) (m := 2) κ
  have hV1 := contDiff_linkPotential (n := n) (m := 1) κ
  have hcpt : IsCompact {x : L → Matrix n n ℂ |
      Laplace.sumPotential L (linkPotential κ) x ≤ (c.pi hV1 h0 L).δ} :=
    Laplace.isCompact_sumPotential_le hV1.continuous h0 (isCompact_linkPotential_le hκ c.δ)
  have hVL : ∀ (u : L → G) (x : L → Matrix n n ℂ),
      Laplace.sumPotential L (linkPotential κ) (linkAction L hι u x) =
        Laplace.sumPotential L (linkPotential κ) x :=
    fun u x ↦ Finset.sum_congr rfl fun l _ ↦ hV (u l) (x l)
  have hQL : ∀ (u : L → G) (x : L → Matrix n n ℂ),
      (c.pi hV1 h0 L).Q (linkAction L hι u x) = linkAction L hι u ((c.pi hV1 h0 L).Q x) :=
    fun u x ↦ funext fun l ↦ hQ (u l) (x l)
  have hz : Laplace.sumPotential L (linkPotential κ) (fun _ ↦ (1 : Matrix n n ℂ)) = 0 :=
    Finset.sum_eq_zero fun l _ ↦ h1
  have key := (c.pi hV1 h0 L).isBigOInv_sub_orbit (μ := μ)
    (Laplace.contDiff_sumPotential hVc) (Laplace.sumPotential_nonneg h0)
    (integrable_exp_neg_sumPotential μ hκ) hcpt η (linkAction L hι)
    (continuous_linkAction hι hc) (fun u ↦ measurePreserving_linearIsometryEquiv μ _)
    hVL hQL hz (pi_range_eq_range hι) hf tf
  simpa only [linkAction_one] using key

end LGT.Orbifold
