/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CasimirProper
import LGTLean.Realization.CompactUnitaryLink
import QICLean.Analysis.TraceNorm.RectangularTraceNorm
import QICLean.Probability.Haar.UnitaryHaar

/-!
# The number of the states of a link below an energy, and its partition function

Let `G` be a compact group with a continuous unitary representation `D` by `N × N` matrices, and let
`b` be an orthonormal eigenbasis of the electric energy of a link, `E² b_k = ev_k b_k`. The number
of the basis vectors grows at most polynomially with the energy,

`#{k | ev_k ≤ r} ≤ K (max r 1)^(2 N²)`

(`LGT.RepFunctions.exists_card_casimir_le`), and so the partition function of a link is finite at
every `β > 0`: `Σ_k e^{-β ev_k} ≤ Z` (`LGT.RepFunctions.exists_sum_exp_casimir_le`). `K` and `Z` do
not depend on the basis. The group may have several components, and `D` need not be faithful. The
exponent is not optimal: Weyl's law has half of the dimension of `G`.

*Proof.* The argument of `LGTLean/Realization/CasimirProper.lean` with constants.

* The Haar measure of the ball `‖D(g) - 1‖ ≤ ρ` is at least `c ρ^(2 N²)`: divide the real and the
  imaginary parts of the matrix entries into intervals. One of the at most `(C/ρ)^(2 N²)` cells has
  at least the average measure, and a translate of it lies in the ball
  (`LGT.RepFunctions.exists_le_measureReal_ball`). The dimension of `G` and coordinates near the
  identity are not used.
* An element of this ball moves a normalized function with `E² ≤ r` by at most `C ρ √r`
  (`LGT.RepFunctions.exists_haarInner_le_mul`), so by a small number for `ρ` of the order of
  `1/√r`.
* By Bessel's inequality the number of orthonormal functions that all elements of a set move little
  is bounded by the measure of the set (`LGT.RepFunctions.card_mul_sq_integral_le`).

For `SU(2)` the exact numbers are in `LGTLean/Realization/SU2PartitionFunction.lean`.
-/

open Matrix MeasureTheory ManyBody

noncomputable section

namespace LGT

namespace RepFunctions

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}

/-! ### The volume of small balls -/

section Volume

open scoped Matrix.Norms.L2Operator

/-- The norm of a matrix is bounded by its largest entry. -/
theorem exists_norm_le_of_entries : ∃ A : ℝ, 1 ≤ A ∧ ∀ (M : Matrix n n ℂ) (η : ℝ), 0 ≤ η →
    (∀ i j, ‖M i j‖ ≤ η) → ‖M‖ ≤ A * η := by
  let F : (n → n → ℂ) →L[ℂ] Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℂ).toLinearMap
  refine ⟨max ‖F‖ 1, le_max_right _ _, fun M η hη h ↦ ?_⟩
  have h1 : ‖(fun i j ↦ M i j : n → n → ℂ)‖ ≤ η :=
    (pi_norm_le_iff_of_nonneg hη).2 fun i ↦ (pi_norm_le_iff_of_nonneg hη).2 fun j ↦ h i j
  exact (F.le_opNorm fun i j ↦ M i j).trans
    (mul_le_mul (le_max_left _ _) h1 (norm_nonneg _) (by positivity))

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

/-- **The volume of small balls**: the elements with `‖D(g) - 1‖ ≤ ρ` have the measure at least
`c ρ^(2 N²)` for every left invariant probability measure, `0 < ρ ≤ 1`. -/
theorem exists_le_measureReal_ball (hU : ∀ g, D g ∈ unitaryGroup n ℂ) : ∃ c > 0,
    ∀ (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (ρ : ℝ), 0 < ρ → ρ ≤ 1 →
      c * ρ ^ (2 * Fintype.card n ^ 2) ≤ μ.real {g | ‖D g - 1‖ ≤ ρ} := by
  classical
  obtain ⟨A, hA1, hA⟩ := exists_norm_le_of_entries (n := n)
  set C : ℝ := 4 * A + 3 with hC
  have hC0 : 0 < C := by positivity
  refine ⟨(C ^ (2 * Fintype.card n ^ 2))⁻¹, by positivity, fun μ _ _ ρ hρ hρ1 ↦ ?_⟩
  set m : ℕ := ⌈2 * A / ρ⌉₊ with hm
  have hm1 : 2 * A / ρ ≤ m := Nat.le_ceil _
  have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by positivity) hm1
  have hmC : (2 * m + 1 : ℝ) ≤ C / ρ := by
    have h1 : (m : ℝ) < 2 * A / ρ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : 1 ≤ 1 / ρ := (one_le_div hρ).2 hρ1
    have h3 : C / ρ = 2 * (2 * A / ρ) + 3 * (1 / ρ) := by rw [hC]; ring
    rw [h3]
    linarith
  -- the cells
  let I : Finset ℤ := Finset.Icc (-(m : ℤ)) m
  have hfloor (x : ℝ) (hx : |x| ≤ 1) : ⌊m * x⌋ ∈ I := by
    have h1 := abs_le.1 hx
    refine Finset.mem_Icc.2 ⟨Int.le_floor.2 ?_, ?_⟩
    · push_cast
      nlinarith
    · have h2 : (⌊m * x⌋ : ℝ) ≤ m := (Int.floor_le _).trans (by nlinarith)
      exact_mod_cast h2
  let cell : G → n × n → I × I := fun g p ↦
    (⟨⌊m * (D g p.1 p.2).re⌋, hfloor _ ((Complex.abs_re_le_norm _).trans
      (Matrix.norm_apply_le_one_of_mem_unitaryGroup (hU g) _ _))⟩,
     ⟨⌊m * (D g p.1 p.2).im⌋, hfloor _ ((Complex.abs_im_le_norm _).trans
      (Matrix.norm_apply_le_one_of_mem_unitaryGroup (hU g) _ _))⟩)
  have hcard : (Fintype.card (n × n → I × I) : ℝ) ≤ (C / ρ) ^ (2 * Fintype.card n ^ 2) := by
    have h1 : Fintype.card I = 2 * m + 1 := by
      rw [Fintype.card_coe, Int.card_Icc]
      omega
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_prod, h1, ← sq, ← sq, ← pow_mul]
    push_cast
    exact pow_le_pow_left₀ (by positivity) hmC _
  -- two elements of a cell are close
  have hclose (g h : G) (hgh : cell g = cell h) : ‖D g - D h‖ ≤ ρ := by
    have hfl (x y : ℝ) (hxy : ⌊m * x⌋ = ⌊m * y⌋) : |x - y| ≤ 1 / m := by
      have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hxy
      rw [← mul_sub, abs_mul, abs_of_pos hm0] at h1
      rw [le_div_iff₀ hm0, mul_comm]
      exact h1.le
    refine (hA _ (2 / m) (by positivity) fun i j ↦ ?_).trans ?_
    · have h1 := congrFun hgh (i, j)
      have h2 := hfl _ _ (congrArg (fun p : I × I ↦ (p.1 : ℤ)) h1)
      have h3 := hfl _ _ (congrArg (fun p : I × I ↦ (p.2 : ℤ)) h1)
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Matrix.sub_apply, Complex.sub_re, Complex.sub_im]
      calc _ ≤ 1 / (m : ℝ) + 1 / m := add_le_add h2 h3
        _ = 2 / m := by ring
    · rw [mul_div_assoc', div_le_iff₀ hm0, mul_comm ρ]
      have := (div_le_iff₀ hρ).1 hm1
      linarith
  -- a cell lies in a translate of the ball
  have hball (z : n × n → I × I) : μ {g | cell g = z} ≤ μ {g | ‖D g - 1‖ ≤ ρ} := by
    by_cases hz : ∃ h, cell h = z
    · obtain ⟨h, rfl⟩ := hz
      rw [← measure_preimage_mul μ h⁻¹ {g | ‖D g - 1‖ ≤ ρ}]
      refine measure_mono fun g hg ↦ ?_
      change ‖D (h⁻¹ * g) - 1‖ ≤ ρ
      have h1 : D (h⁻¹ * g) - 1 = D h⁻¹ * (D g - D h) := by
        rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one]
      rw [h1]
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (Matrix.l2_opNorm_unitary_le_one (hU _))).trans (hclose g h hg))
    · push Not at hz
      rw [show {g | cell g = z} = ∅ from Set.eq_empty_of_forall_notMem hz, measure_empty]
      exact zero_le
  have h1 : (1 : ENNReal) ≤ Fintype.card (n × n → I × I) * μ {g | ‖D g - 1‖ ≤ ρ} := by
    calc (1 : ENNReal) = μ (⋃ z, {g | cell g = z}) := by
          rw [show (⋃ z, {g | cell g = z}) = Set.univ from
            Set.eq_univ_of_forall fun g ↦ Set.mem_iUnion.2 ⟨cell g, rfl⟩, measure_univ]
      _ ≤ ∑ z, μ {g | cell g = z} := measure_iUnion_fintype_le μ _
      _ ≤ ∑ _z : n × n → I × I, μ {g | ‖D g - 1‖ ≤ ρ} := Finset.sum_le_sum fun z _ ↦ hball z
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h2 : (1 : ℝ) ≤ Fintype.card (n × n → I × I) * μ.real {g | ‖D g - 1‖ ≤ ρ} := by
    have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (measure_ne_top μ _)) h1
    rwa [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h3
  have h3 : (1 : ℝ) ≤ (C / ρ) ^ (2 * Fintype.card n ^ 2) * μ.real {g | ‖D g - 1‖ ≤ ρ} :=
    h2.trans (mul_le_mul_of_nonneg_right hcard measureReal_nonneg)
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul] at h3
  rwa [inv_mul_le_iff₀ (by positivity)]

end Volume

/-! ### The number of the eigenvalues -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D} [TopologicalSpace G]
  [CompactSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  (hD : Continuous D) (hU : ∀ g, D g ∈ unitaryGroup n ℂ)

open scoped Matrix.Norms.L2Operator in
/-- **The number of the states of a link below an energy grows at most polynomially**, for every
compact gauge group: there is `K` such that in every orthonormal eigenbasis of the electric energy
at most `K (max r 1)^(2 N²)` basis vectors have an energy at most `r`. -/
theorem exists_card_casimir_le (hT : IsColourBasis T) :
    ∃ K > 0, ∀ {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ},
      (∀ f f', haarInner μ hD hU f f' = basisInner b f f') →
      (∀ k, casimir T (b k) = (ev k : ℂ) • b k) → ∀ (r : ℝ) (s : Finset κ), (∀ k ∈ s, ev k ≤ r) →
        (s.card : ℝ) ≤ K * max r 1 ^ (2 * Fintype.card n ^ 2) := by
  classical
  have hright : μ.IsMulRightInvariant := isMulRightInvariant_of_compactSpace μ
  obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
  obtain ⟨C, hC, δ, hδ, hmove⟩ := exists_haarInner_le_mul μ hD hU hT' hTh
  obtain ⟨c, hc, hvol⟩ := exists_le_measureReal_ball (D := D) hU
  set d := 2 * Fintype.card n ^ 2 with hd
  set ρ₀ := min (min δ C⁻¹) 1 with hρ₀
  have hρ0 : 0 < ρ₀ := by positivity
  refine ⟨16 / (c * (ρ₀ / 2) ^ d) ^ 2, by positivity, fun {κ b ev} hb hev r s hs ↦ ?_⟩
  rw [casimir_eq_casimir hT' hT] at hev
  set q := max r 1 with hq
  have hq1 : 1 ≤ q := le_max_right _ _
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hsq : 1 ≤ √q := Real.one_le_sqrt.2 hq1
  have hsq0 : 0 < √q := zero_lt_one.trans_le hsq
  set ρ := ρ₀ / √q with hρ
  have hρpos : 0 < ρ := by positivity
  have hρle : ρ ≤ ρ₀ := div_le_self hρ0.le hsq
  -- the bump function
  let φ : G → ℝ := fun g ↦ max 0 (1 - ‖D g⁻¹ - 1‖ / ρ)
  have hφc : Continuous φ := by
    have := hD
    exact continuous_const.max (continuous_const.sub
      (((hD.comp continuous_inv).sub continuous_const).norm.div_const _))
  have hφ0 (g) : 0 ≤ φ g := le_max_left _ _
  have hφ1 (g) : φ g ≤ 1 := max_le zero_le_one (sub_le_self _ (by positivity))
  have hinv (g : G) : ‖D g⁻¹ - 1‖ ≤ ‖D g - 1‖ := by
    have h1 : D g⁻¹ - 1 = D g⁻¹ * (1 - D g) := by
      rw [mul_sub, mul_one, ← map_mul, inv_mul_cancel, map_one]
    rw [h1, norm_sub_rev (D g)]
    exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      (Matrix.l2_opNorm_unitary_le_one (hU _)))
  have hint : c * (ρ / 2) ^ d / 2 ≤ ∫ g, φ g ∂μ := by
    have hmeas : MeasurableSet {g | ‖D g - 1‖ ≤ ρ / 2} :=
      (isClosed_le (hD.sub continuous_const).norm continuous_const).measurableSet
    have h1 : ∫ g, {g | ‖D g - 1‖ ≤ ρ / 2}.indicator (fun _ ↦ (1 / 2 : ℝ)) g ∂μ ≤ ∫ g, φ g ∂μ := by
      refine integral_mono ((integrable_const _).indicator hmeas)
        (hφc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun g ↦ ?_
      by_cases hg : ‖D g - 1‖ ≤ ρ / 2
      · rw [Set.indicator_of_mem (show g ∈ {g | ‖D g - 1‖ ≤ ρ / 2} from hg)]
        refine le_trans ?_ (le_max_right _ _)
        have h2 : ‖D g⁻¹ - 1‖ / ρ ≤ 1 / 2 := by
          rw [div_le_iff₀ hρpos]
          linarith [hinv g]
        linarith
      · rw [Set.indicator_of_notMem (show g ∉ {g | ‖D g - 1‖ ≤ ρ / 2} from hg)]
        exact hφ0 g
    rw [integral_indicator_const _ hmeas, smul_eq_mul] at h1
    have h2 := hvol μ (ρ / 2) (by positivity)
      (by have := hρle.trans (min_le_right (min δ C⁻¹) 1); linarith)
    linarith
  -- Bessel's inequality
  have hb1 : ∀ k, haarInner μ hD hU (b k) (b k) = 1 := fun k ↦ by
    rw [hb, basisInner_basis, ite_eq_left rfl]
  have hbessel : (s.card : ℝ) * (∫ g, φ g ∂μ) ^ 2 ≤ 4 := by
    rw [← Fintype.card_coe]
    refine card_mul_sq_integral_le μ (f := fun k : s ↦ (b k).val)
      (fun k ↦ RepFunctions.continuous hD _) (fun i j ↦ ?_) hφc hφ0 hφ1 fun k g hg ↦ ?_
    · rw [← haarInner_eq μ hD hU, hb, basisInner_basis]
      simp only [Subtype.ext_iff]
    · have hgρ : ‖D g⁻¹ - 1‖ < ρ := by
        by_contra! h
        refine hg (max_eq_left ?_)
        have := (one_le_div hρpos).2 h
        linarith
      have h1 := hmove g⁻¹ (hgρ.trans_le (hρle.trans ((min_le_left _ _).trans (min_le_left _ _))))
        (b k)
      have h2 : (haarInner μ hD hU (b k) (casimir T' (b k))).re = ev k := by
        rw [hev, haarInner, mul_smul_comm, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
        change ev k * (haarInner μ hD hU (b k) (b k)).re = _
        rw [hb1, Complex.one_re, mul_one]
      rw [re_haarInner_leftHom_sub, h2, hb1, Complex.one_re] at h1
      have h3 : (C * ‖D g⁻¹ - 1‖) ^ 2 * ev k ≤ 1 := by
        have h4 : C * ‖D g⁻¹ - 1‖ ≤ 1 / √q := by
          calc C * ‖D g⁻¹ - 1‖ ≤ C * (C⁻¹ / √q) := by
                refine mul_le_mul_of_nonneg_left (hgρ.le.trans ?_) hC.le
                exact div_le_div_of_nonneg_right
                  ((min_le_left _ _).trans (min_le_right _ _)) hsq0.le
            _ = 1 / √q := by field_simp
        calc (C * ‖D g⁻¹ - 1‖) ^ 2 * ev k ≤ (C * ‖D g⁻¹ - 1‖) ^ 2 * q :=
              mul_le_mul_of_nonneg_left ((hs k k.property).trans (le_max_left _ _)) (sq_nonneg _)
          _ ≤ (1 / √q) ^ 2 * q :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h4 2) hq0.le
          _ = 1 := by rw [div_pow, Real.sq_sqrt hq0.le]; field_simp
      have h4 : 1 / 2 ≤ (haarInner μ hD hU (b k) (leftHom D g⁻¹ (b k))).re := by linarith
      rw [← star_haarInner, Complex.star_def, Complex.conj_re, haarInner_eq] at h4
      have h5 : ∀ y, (leftHom D g⁻¹ (b k)).val y = (b k).val (g * y) := fun y ↦ by
        rw [leftHom_apply, leftTranslate_apply, inv_inv]
      simpa only [h5] using h4
  -- the numbers
  have h1 : (s.card : ℝ) * (c * (ρ / 2) ^ d / 2) ^ 2 ≤ 4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hint 2) (by positivity)).trans
      hbessel
  have h2 : (ρ / 2) ^ d = (ρ₀ / 2) ^ d / √q ^ d := by
    rw [← div_pow, hρ]
    congr 1
    ring
  have h3 : (√q ^ d) ^ 2 = q ^ d := by rw [← pow_mul, mul_comm d, pow_mul, Real.sq_sqrt hq0.le]
  have h4 : (c * (ρ / 2) ^ d / 2) ^ 2 = (c * (ρ₀ / 2) ^ d) ^ 2 / (4 * q ^ d) := by
    rw [h2, ← h3]
    field_simp
    ring
  rw [h4, mul_div_assoc', div_le_iff₀ (by positivity)] at h1
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

/-- **The partition function of a link is finite at every `β > 0`**, for every compact gauge group:
there is `Z` with `Σ_k e^{-β ev_k} ≤ Z` over every finite set of vectors of an orthonormal
eigenbasis of the electric energy. -/
theorem exists_sum_exp_casimir_le (hT : IsColourBasis T) {β : ℝ} (hβ : 0 < β) :
    ∃ Z : ℝ, ∀ {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ},
      (∀ f f', haarInner μ hD hU f f' = basisInner b f f') →
      (∀ k, casimir T (b k) = (ev k : ℂ) • b k) → ∀ s : Finset κ,
        ∑ k ∈ s, Real.exp (-(β * ev k)) ≤ Z := by
  classical
  obtain ⟨K, hK, hcard⟩ := exists_card_casimir_le μ hD hU hT
  set d := 2 * Fintype.card n ^ 2 with hd
  have hsum : Summable fun m : ℕ ↦ K * ((m : ℝ) + 1) ^ d * Real.exp (-(β * m)) := by
    have h1 := ((summable_nat_add_iff 1).2
      (Real.summable_pow_mul_exp_neg_nat_mul d hβ)).mul_left (K * Real.exp β)
    refine h1.congr fun m ↦ ?_
    rw [show K * Real.exp β * (((m + 1 : ℕ) : ℝ) ^ d * Real.exp (-β * ((m + 1 : ℕ) : ℝ))) =
      K * ((m + 1 : ℕ) : ℝ) ^ d * (Real.exp β * Real.exp (-β * ((m + 1 : ℕ) : ℝ))) by ring,
      ← Real.exp_add]
    push_cast
    congr 2
    ring
  refine ⟨∑' m : ℕ, K * ((m : ℝ) + 1) ^ d * Real.exp (-(β * m)), fun {κ b ev} hb hev s ↦ ?_⟩
  have hev0 (k) : 0 ≤ ev k := by
    obtain ⟨m, T', hTh, hT'⟩ := exists_isColourBasis hU
    exact casimir_eigenvalue_nonneg hD hU μ hTh hb (by rwa [casimir_eq_casimir hT hT']) k
  rw [← Finset.sum_fiberwise_of_maps_to (t := s.image fun k ↦ ⌊ev k⌋₊) fun k hk ↦
    Finset.mem_image_of_mem _ hk]
  refine (Finset.sum_le_sum fun m _ ↦ ?_).trans
    (hsum.sum_le_tsum (s.image fun k ↦ ⌊ev k⌋₊) fun _ _ ↦ by positivity)
  have h1 : ∀ k ∈ s.filter (fun k ↦ ⌊ev k⌋₊ = m), (m : ℝ) ≤ ev k ∧ ev k ≤ m + 1 := fun k hk ↦ by
    rw [← (Finset.mem_filter.1 hk).2]
    exact ⟨Nat.floor_le (hev0 k), (Nat.lt_floor_add_one _).le⟩
  have h2 := hcard hb hev (m + 1) (s.filter fun k ↦ ⌊ev k⌋₊ = m) fun k hk ↦ (h1 k hk).2
  rw [max_eq_left (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])] at h2
  calc ∑ k ∈ s with ⌊ev k⌋₊ = m, Real.exp (-(β * ev k))
      ≤ ∑ k ∈ s with ⌊ev k⌋₊ = m, Real.exp (-(β * m)) := Finset.sum_le_sum fun k hk ↦
        Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (h1 k hk).1 hβ.le))
    _ = _ * Real.exp (-(β * m)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

end RepFunctions

end LGT

end
