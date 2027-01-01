/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.GaugeInvariantLattice
import LGTLean.Models.Orbifold.Levels

/-!
# The levels of the orbifold Hamiltonian with the Gauss law

The Gauss law restricts the energy forms to gauge-invariant functions. The two maps between
functions of the complex links and functions on the group that give the bounds of the levels are
equivariant under the gauge group (`LGT.Orbifold.localize_biAct`,
`LGT.Orbifold.exists_extension`), so every min-max value over gauge-invariant functions, minus the
ground energy of the scalars, converges to the min-max value of the Kogut–Susskind form over
functions that obey the Gauss law (`LGT.Orbifold.tendsto_gaugeOrbifoldLevel_sub`). For the
potentials of the source on a spatial lattice this is `LGT.Orbifold.tendsto_orbifold_gaugeLevel`;
the powers of a Wilson loop give trial spaces of every dimension.

**Scope restriction (levels):** as in `LGTLean.Models.Orbifold.Levels`, the statements are on
min-max values of quadratic forms on real functions, without a rate. See
`docs/paper-gaps/bhm25_ground_energy.tex`.
-/

open Matrix MeasureTheory Set Filter Topology
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Orbifold

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [Fintype L] [DecidableEq L]
  {V : Type*} [Fintype V] (Γ : Lattice V L)
  [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
  (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]
  {μ : Measure (L → Matrix n n ℂ)} [μ.IsAddHaarMeasure] {κ : ℝ}
  {S : (L → Matrix n n ℂ) → ℝ}

/-! ### The localization map is equivariant -/

theorem biAct_apply (a b : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) (l : L) :
    biAct a b Y l = (a l : Matrix n n ℂ) * Y l * (b l : Matrix n n ℂ)ᴴ := rfl

theorem act_biAct (u a b : L → specialUnitaryGroup n ℂ) (Y : L → Matrix n n ℂ) :
    act u (biAct a b Y) = biAct a b (act (a⁻¹ * u * a) Y) := by
  funext l
  have h : (a l : Matrix n n ℂ) * ((a⁻¹ * u * a) l : Matrix n n ℂ) =
      (u l : Matrix n n ℂ) * (a l : Matrix n n ℂ) := by
    have h1 : a l * (a⁻¹ * u * a) l = u l * a l := by
      simp only [Pi.mul_apply, Pi.inv_apply]; group
    exact congrArg Subtype.val h1
  rw [biAct_apply]
  simp only [act, biAct_apply]
  rw [← Matrix.mul_assoc (a l : Matrix n n ℂ), h]
  simp only [Matrix.mul_assoc]

theorem biAct_self_coeLinks (b k : L → specialUnitaryGroup n ℂ) :
    biAct b b (coeLinks k) = coeLinks (b * k * b⁻¹) := rfl

theorem biAct_self_oneLinks (b : L → specialUnitaryGroup n ℂ) :
    biAct b b (oneLinks (n := n)) = oneLinks := by
  have h := biAct_self_coeLinks b (1 : L → specialUnitaryGroup n ℂ)
  rw [mul_one, mul_inv_cancel] at h
  exact h

theorem biAct_mem_closedBall (b : L → specialUnitaryGroup n ℂ) (r : ℝ) (Y : L → Matrix n n ℂ) :
    biAct b b Y ∈ Metric.closedBall (oneLinks (n := n)) r ↔
      Y ∈ Metric.closedBall (oneLinks (n := n)) r := by
  rw [mem_closedBall_iff_norm, mem_closedBall_iff_norm]
  nth_rw 1 [← biAct_self_oneLinks b]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

theorem biAct_mem_tube (b : L → specialUnitaryGroup n ℂ) (r : ℝ) (Y : L → Matrix n n ℂ) :
    biAct b b Y ∈ tube r ↔ Y ∈ tube r := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨b⁻¹ * k * b, ?_⟩
    have h : coeLinks k = biAct b b (coeLinks (b⁻¹ * k * b)) := by
      rw [biAct_self_coeLinks]; congr 1; group
    rwa [h, ← map_sub, LinearIsometryEquiv.norm_map] at hk
  · rintro ⟨k, hk⟩
    refine ⟨b * k * b⁻¹, ?_⟩
    rwa [← biAct_self_coeLinks, ← map_sub, LinearIsometryEquiv.norm_map]

/-- The weight of the ball is invariant under conjugation. -/
theorem ballWeight_biAct [ν.IsHaarMeasure] (b : L → specialUnitaryGroup n ℂ) (r : ℝ)
    (Y : L → Matrix n n ℂ) : ballWeight ν r (biAct b b Y) = ballWeight ν r Y := by
  have hright : (haarLinks ν L).IsMulRightInvariant :=
    RepFunctions.isMulRightInvariant_of_compactSpace _
  have h1 : hits ν r (biAct b b Y) = hits ν r Y := by
    have h : {u : L → specialUnitaryGroup n ℂ |
        act u (biAct b b Y) ∈ Metric.closedBall (oneLinks (n := n)) r} =
        (fun u ↦ b⁻¹ * u) ⁻¹' ((fun u ↦ u * b) ⁻¹'
          {u | act u Y ∈ Metric.closedBall (oneLinks (n := n)) r}) := by
      ext u
      simp only [mem_ofPred_eq, mem_preimage, act_biAct, biAct_mem_closedBall]
    rw [hits, hits, h, Measure.real, measure_preimage_mul, measure_preimage_mul_right, Measure.real]
  have h2 : biAct b b Y ∈ Metric.closedBall (oneLinks (n := n)) r ∩ tube r ↔
      Y ∈ Metric.closedBall (oneLinks (n := n)) r ∩ tube r := by
    rw [mem_inter_iff, mem_inter_iff, biAct_mem_closedBall, biAct_mem_tube]
  by_cases h : Y ∈ Metric.closedBall (oneLinks (n := n)) r ∩ tube r
  · rw [ballWeight, indicator_of_mem h, indicator_of_mem (h2.2 h), h1]
  · rw [ballWeight, indicator_of_notMem h, indicator_of_notMem fun h' ↦ h (h2.1 h')]

/-- **The localization map is equivariant.** -/
theorem localize_biAct [ν.IsHaarMeasure] {r t : ℝ} {Φ ψ : (L → Matrix n n ℂ) → ℝ}
    (hΦ : ∀ (a b : L → specialUnitaryGroup n ℂ) Y, Φ (biAct a b Y) = Φ Y)
    (a b : L → specialUnitaryGroup n ℂ) (hψ : ∀ Y, ψ (biAct a b Y) = ψ Y)
    (U : L → Matrix n n ℂ) :
    localize ν μ r t Φ ψ (biAct a b U) = localize ν μ r t Φ ψ U := by
  have hmul : ∀ Y, linkMul (biAct a b U) (biAct b b Y) = biAct a b (linkMul U Y) := fun Y ↦ by
    funext l
    simp only [linkMul, biAct_apply, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (b l : Matrix n n ℂ)ᴴ, unitary_left, Matrix.one_mul]
  rw [localize, localize]
  congr 1
  rw [← (measurePreserving_linearIsometryEquiv μ (biAct b b)).integral_comp
    (biAct b b).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
  simp only [hmul, hψ, hΦ, ballWeight_biAct]

/-! ### Functions that agree on the group -/

/-- The gradient along the group depends only on the values on the group. -/
theorem groupGrad_eq_of_eq [Nonempty n] {φ φ' : (L → Matrix n n ℂ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ' : ContDiff ℝ 1 φ') (h : ∀ u : L → specialUnitaryGroup n ℂ,
      φ (coeLinks u) = φ' (coeLinks u)) (u : L → specialUnitaryGroup n ℂ) :
    groupGrad φ (coeLinks u) = groupGrad φ' (coeLinks u) := by
  set T : L → Matrix n n ℂ := groupGrad φ (coeLinks u) + (-1 : ℝ) • groupGrad φ' (coeLinks u)
    with hT
  have hlie : ∀ l, (T l)ᴴ = -T l ∧ trace (T l) = 0 := fun l ↦ by
    have e : T l = lieProj (grad φ (coeLinks u) l * (coeLinks u l)ᴴ) +
        (-1 : ℝ) • lieProj (grad φ' (coeLinks u) l * (coeLinks u l)ᴴ) := rfl
    rw [e]
    constructor
    · rw [conjTranspose_add, conjTranspose_smul, conjTranspose_lieProj, conjTranspose_lieProj,
        star_trivial]
      module
    · rw [trace_add, trace_smul, trace_lieProj, trace_lieProj]; simp
  -- the derivative along the group
  let c : ℝ → (L → Matrix n n ℂ) := fun s l ↦ NormedSpace.exp (s • T l) * coeLinks u l
  have hc : HasDerivAt c (fun l ↦ T l * coeLinks u l) 0 := by
    refine hasDerivAt_pi.2 fun l ↦ ?_
    have h1 := (hasDerivAt_exp_smul_const (T l) (0 : ℝ)).mul_const (coeLinks u l)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h1
    exact h1
  have hc0 : c 0 = coeLinks u := funext fun l ↦ by simp [c, NormedSpace.exp_zero]
  have hcg : ∀ s, c s = coeLinks fun l ↦ (⟨NormedSpace.exp (s • T l),
      exp_mem_specialUnitaryGroup (hlie l).1 (hlie l).2 s⟩ : specialUnitaryGroup n ℂ) * u l :=
    fun s ↦ rfl
  have hd : fderiv ℝ φ (coeLinks u) (fun l ↦ T l * coeLinks u l) =
      fderiv ℝ φ' (coeLinks u) fun l ↦ T l * coeLinks u l := by
    have h1 := (hφ.differentiable one_ne_zero (c 0)).hasFDerivAt.comp_hasDerivAt 0 hc
    have h2 := (hφ'.differentiable one_ne_zero (c 0)).hasFDerivAt.comp_hasDerivAt 0 hc
    have h3 : φ ∘ c = φ' ∘ c := funext fun s ↦ by
      simp only [Function.comp, hcg]; exact h _
    rw [h3] at h1
    have h4 := h1.unique h2
    rwa [hc0] at h4
  have hin : ∀ {χ : (L → Matrix n n ℂ) → ℝ}, fderiv ℝ χ (coeLinks u)
      (fun l ↦ T l * coeLinks u l) = innF (groupGrad χ (coeLinks u)) T := fun {χ} ↦ by
    rw [← innF_grad]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [groupGrad, ← inn_lie _ _ (hlie l).1 (hlie l).2, inn, inn, conjTranspose_mul,
      conjTranspose_conjTranspose, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
  have h0 : sqF T = 0 := by
    rw [← innF_self]
    nth_rw 2 [hT]
    rw [innF_add_right, innF_smul_right, innF_comm T, innF_comm T, ← hin, ← hin, hd]
    ring
  have hT0 := sqF_eq_zero h0
  have : groupGrad φ (coeLinks u) = T + groupGrad φ' (coeLinks u) := by rw [hT]; module
  rw [this, hT0, zero_add]

theorem ksForm_congr [Nonempty n] {φ φ' : (L → Matrix n n ℂ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφ' : ContDiff ℝ 1 φ') (h : ∀ u : L → specialUnitaryGroup n ℂ,
      φ (coeLinks u) = φ' (coeLinks u)) : ksForm ν S φ = ksForm ν S φ' :=
  integral_congr_ae (Eventually.of_forall fun u ↦ by
    simp only [h, groupGrad_eq_of_eq hφ hφ' h])

theorem ksNorm_congr {φ φ' : (L → Matrix n n ℂ) → ℝ} (h : ∀ u : L → specialUnitaryGroup n ℂ,
    φ (coeLinks u) = φ' (coeLinks u)) : ksNorm ν φ = ksNorm ν φ' :=
  integral_congr_ae (Eventually.of_forall fun u ↦ by simp only [h])

/-! ### Nearly optimal functions of the scalars -/

/-- The average over left multiplication keeps invariance under matrices from both sides. -/
theorem radialPart_biAct [ν.IsHaarMeasure] {ψ : (L → Matrix n n ℂ) → ℝ}
    (a b : L → specialUnitaryGroup n ℂ) (hψ : ∀ Y, ψ (biAct a b Y) = ψ Y) (η : ℝ)
    (Y : L → Matrix n n ℂ) : radialPart ν η ψ (biAct a b Y) = radialPart ν η ψ Y := by
  have hright : (haarLinks ν L).IsMulRightInvariant :=
    RepFunctions.isMulRightInvariant_of_compactSpace _
  have h : average ν (fun Y ↦ ψ Y ^ 2) (biAct a b Y) = average ν (fun Y ↦ ψ Y ^ 2) Y := by
    simp only [average, act_biAct, hψ]
    rw [integral_mul_left_eq_self (μ := haarLinks ν L) (fun u ↦ ψ (act (u * a) Y) ^ 2) a⁻¹,
      integral_mul_right_eq_self (μ := haarLinks ν L) (fun u ↦ ψ (act u Y) ^ 2) a]
  rw [radialPart, radialPart, h]

/-- There are nearly optimal functions of the scalars that are invariant under left multiplication
and under the gauge group. -/
theorem exists_gauge_radial_test_le [Nonempty n] [ν.IsHaarMeasure] {W : (L → Matrix n n ℂ) → ℝ}
    (hne : ∃ ψ : (L → Matrix n n ℂ) → ℝ, IsTest ψ ∧ 0 < normSqF μ ψ) (hW : ∀ Y, 0 ≤ W Y)
    (hWc : Continuous W) (hinv : ∀ (a b : L → specialUnitaryGroup n ℂ) Y, W (biAct a b Y) = W Y)
    (hact : ∀ (u : L → specialUnitaryGroup n ℂ) Y, W (act u Y) = W Y) {e : ℝ} (he : 0 < e) :
    ∃ f : (L → Matrix n n ℂ) → ℝ, IsTest f ∧ 0 < normSqF μ f ∧
      (∀ (u : L → specialUnitaryGroup n ℂ) Y, f (act u Y) = f Y) ∧
      (∀ (k : V → specialUnitaryGroup n ℂ) Y, f (gaugeLinks Γ k Y) = f Y) ∧
      formOf μ W f ≤ (groundEnergy μ W + e) * normSqF μ f := by
  have hE0 : 0 ≤ groundEnergy μ W := groundEnergy_nonneg hW
  obtain ⟨g, hg, hg0, hgE⟩ := exists_test_le hne W (half_pos (half_pos he))
  -- the average over the gauge group
  obtain ⟨I, hI0, hI⟩ := exists_normSqF_symmetrize (Measure.pi fun _ : V ↦ ν) _
    (continuous_gaugeLinks Γ) (μ := μ) hg
  obtain ⟨η, hη, h1, h2⟩ := exists_small_loss hg0 hI0 hE0 (half_pos he)
  set g' := gaugeAverage Γ ν η g with hg'
  have h3 : normSqF μ g - 2 * η * I ≤ normSqF μ g' := hI η hη
  have hgT : IsTest g' := isTest_symmetrize _ _ (continuous_gaugeLinks Γ) hη hg
  have hg0' : 0 < normSqF μ g' := h1.trans_le h3
  have hgE' : formOf μ W g' ≤ (groundEnergy μ W + e / 2) * normSqF μ g' :=
    (formOf_gaugeAverage_le Γ ν hW hWc (fun k Y ↦ hinv _ _ Y) hg hη).trans
      (hgE.trans (h2.trans (by gcongr)))
  -- the average over left multiplication
  obtain ⟨J, hJ0, hJ⟩ := exists_normSqF_radialPart ν (μ := μ) hgT
  obtain ⟨ζ, hζ, h4, h5⟩ := exists_small_loss hg0' hJ0 hE0 he
  have h6 := hJ ζ hζ
  refine ⟨radialPart ν ζ g', isTest_radialPart ν hζ hgT, h4.trans_le h6, fun u Y ↦ ?_,
    fun k Y ↦ ?_, ?_⟩
  · rw [radialPart, radialPart, average_act]
  · rw [gaugeLinks_eq_biAct]
    exact radialPart_biAct ν _ _ (fun Y ↦ gaugeAverage_gaugeLinks Γ ν η g k Y) ζ Y
  · exact (formOf_radialPart_le ν hW hWc hact hgT hζ).trans
      (hgE'.trans (h5.trans (by gcongr)))

/-! ### The levels with the Gauss law -/

/-- Test functions that are invariant under the gauge group. -/
def gaugeTests : Set ((L → Matrix n n ℂ) → ℝ) :=
  {ψ | IsTest ψ ∧ ∀ (k : V → specialUnitaryGroup n ℂ) Y, ψ (gaugeLinks Γ k Y) = ψ Y}

/-- `C¹` functions that obey the Gauss law on the group. -/
def gaugeFunctions : Set ((L → Matrix n n ℂ) → ℝ) :=
  {φ | ContDiff ℝ 1 φ ∧ ∀ (k : V → specialUnitaryGroup n ℂ) (u : L → specialUnitaryGroup n ℂ),
    φ (coeLinks (GroupElement.gaugeAct (Λ := Γ) k u)) = φ (coeLinks u)}

/-- **The levels of `-½ Δ + W` with the Gauss law**: the min-max values over gauge-invariant test
functions. -/
def gaugeOrbifoldLevel (μ : Measure (L → Matrix n n ℂ)) (W : (L → Matrix n n ℂ) → ℝ) (k : ℕ) : ℝ :=
  minMax (gaugeTests Γ) (formOf μ W) (normSqF μ) k

/-- **The levels of the Kogut–Susskind Hamiltonian with the Gauss law.** -/
def gaugeKsLevel (S : (L → Matrix n n ℂ) → ℝ) (k : ℕ) : ℝ :=
  minMax (gaugeFunctions Γ) (ksForm ν S) (ksNorm ν) k

/-- The lowest level with the Gauss law is the ground energy on gauge-invariant functions. -/
theorem gaugeOrbifoldLevel_zero {W : (L → Matrix n n ℂ) → ℝ} (hW : ∀ Y, 0 ≤ W Y) :
    gaugeOrbifoldLevel Γ μ W 0 = gaugeGroundEnergy Γ μ W := by
  rw [gaugeOrbifoldLevel, minMax_zero (normSqF_const_mul μ) (formOf_const_mul μ W)
    (formOf_nonneg hW), gaugeGroundEnergy]
  simp only [gaugeTests, mem_ofPred_eq, and_assoc]

/-- The lowest level with the Gauss law is the ground energy on gauge-invariant functions. -/
theorem gaugeKsLevel_zero (hS : ∀ Y, 0 ≤ S Y) :
    gaugeKsLevel Γ ν S 0 = gaugeKogutSusskindEnergy Γ ν S := by
  rw [gaugeKsLevel, minMax_zero (ksNorm_const_mul ν) (ksForm_const_mul ν S)
    (ksForm_nonneg ν hS), gaugeKogutSusskindEnergy]
  simp only [gaugeFunctions, mem_ofPred_eq, and_assoc]

/-- A trial space that obeys the Gauss law on the group extends to gauge-invariant functions of the
complex links. -/
theorem exists_isTrial_invariant [Nonempty n] [ν.IsHaarMeasure] {k : ℕ} {e : ℝ}
    {φ : Fin (k + 1) → (L → Matrix n n ℂ) → ℝ}
    (hφ : IsTrial (gaugeFunctions Γ) (ksForm ν S) (ksNorm ν) k e φ) :
    ∃ φ' : Fin (k + 1) → (L → Matrix n n ℂ) → ℝ,
      (∀ i (g : V → specialUnitaryGroup n ℂ) Y, φ' i (gaugeLinks Γ g Y) = φ' i Y) ∧
        IsTrial {φ | ContDiff ℝ 1 φ} (ksForm ν S) (ksNorm ν) k e φ' := by
  obtain ⟨h1, h2, h3⟩ := hφ
  let φ' : Fin (k + 1) → (L → Matrix n n ℂ) → ℝ := fun i ↦
    groupMean (Measure.pi fun _ : V ↦ ν) (gaugeLinks Γ) (φ i)
  refine ⟨φ', fun i g Y ↦ groupMean_apply _ _ (φ i) g Y, ?_⟩
  have hc : ∀ i, ContDiff ℝ 1 (φ' i) := fun i ↦
    contDiff_groupMean _ _ (continuous_gaugeLinks Γ) (h1 i).1
  have heq : ∀ i (u : L → specialUnitaryGroup n ℂ), φ' i (coeLinks u) = φ i (coeLinks u) :=
    fun i u ↦ by
      simp only [φ', groupMean, gaugeLinks_coeLinks, (h1 i).2]
      simp
  have hcc : ∀ (c : Fin (k + 1) → ℝ) (u : L → specialUnitaryGroup n ℂ),
      combo c φ' (coeLinks u) = combo c φ (coeLinks u) := fun c u ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [heq]
  have hC : ∀ {χ : Fin (k + 1) → (L → Matrix n n ℂ) → ℝ}, (∀ i, ContDiff ℝ 1 (χ i)) →
      ∀ c : Fin (k + 1) → ℝ, ContDiff ℝ 1 (combo c χ) := fun h c ↦
    ContDiff.sum fun i _ ↦ contDiff_const.mul (h i)
  refine ⟨hc, fun c hc' ↦ ?_, fun c ↦ ?_⟩
  · rw [ksNorm_congr ν (hcc c)]; exact h2 c hc'
  · rw [ksNorm_congr ν (hcc c), ksForm_congr ν (hC hc c) (hC (fun i ↦ (h1 i).1) c) (hcc c)]
    exact h3 c

/-- **The infinite-mass limit of every level with the Gauss law.** For a finite oriented graph and a
continuous potential `S ≥ 0`, the `k`-th min-max value of the orbifold form over gauge-invariant
functions minus the ground energy of the scalars converges to the `k`-th min-max value of the
Kogut–Susskind form over functions that obey the Gauss law, provided that the latter has a trial
space of dimension `k + 1`. -/
theorem tendsto_gaugeOrbifoldLevel_sub [Nonempty n] [ν.IsHaarMeasure] (hκ : 0 < κ)
    (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) {k : ℕ}
    (hne : ∃ e φ, IsTrial (gaugeFunctions Γ) (ksForm (L := L) ν S) (ksNorm ν) k e φ) :
    Tendsto (fun t : ℝ ↦ gaugeOrbifoldLevel Γ μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) k -
      groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y)) atTop (𝓝 (gaugeKsLevel Γ ν S k)) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨e, φ, hφ, he⟩ := exists_isTrial_lt hne (show 0 < ε / 4 by positivity)
  obtain ⟨φ', hinv, hφ'⟩ := exists_isTrial_invariant Γ ν hφ
  have hV0 := massPotential_nonneg (n := n) (L := L) hκ.le
  obtain ⟨χ, hχ, hχφ, hχi⟩ := exists_extension (n := n) hφ'.1
  obtain ⟨hne', -⟩ := exists_groundEnergy_le (n := n) (L := L) (μ := μ) hκ.le
  have hup := eventually_exists_isTrial_mem (μ := μ) ν hκ hS hSc hφ'
    (show 0 < ε / 4 by positivity) hχ hχφ
    (I := fun f ↦ ∀ (k : V → specialUnitaryGroup n ℂ) Y, f (gaugeLinks Γ k Y) = f Y)
    (𝒜 := gaugeTests Γ)
    (fun i f hf hfi ↦ ⟨hf.mul_left (hχ i).contDiff, fun g Y ↦ by
      have h1 : χ i (gaugeLinks Γ g Y) = χ i Y := hχi i _ _ (hinv i g) Y
      simp only [h1, hfi]⟩)
    fun t δ hδ ↦ by
      obtain ⟨f, h1, h2, h3, h4, h5⟩ := exists_gauge_radial_test_le (μ := μ) Γ ν hne'
        (W := fun Y ↦ t ^ 2 * massPotential κ Y)
        (fun Y ↦ mul_nonneg (sq_nonneg t) (hV0 Y))
        (continuous_const.mul (continuous_massPotential κ))
        (fun a b Y ↦ by simp only [massPotential_biAct])
        (fun u Y ↦ by simp only [massPotential_act]) hδ
      exact ⟨f, h1, h2, h3, h4, h5⟩
  have hlow := eventually_minMax_le_of_isTrial (μ := μ) ν hκ hS hSc k
    (show 0 < ε / 2 by positivity) (𝒜 := gaugeTests Γ) (ℬ := gaugeFunctions Γ)
    (fun ψ h ↦ h.1) fun r t Φ hr hΦ hΦi ψ hψ ↦
      ⟨contDiff_localize ν hr hΦ hψ.1.contDiff, fun g u ↦ by
        rw [← gaugeLinks_coeLinks]
        exact localize_biAct ν hΦi _ _ (hψ.2 g) (coeLinks u)⟩
  filter_upwards [hup, hlow] with t ⟨ψ, hψ⟩ hlow
  have hW : ∀ Y : L → Matrix n n ℂ, 0 ≤ t ^ 2 * massPotential κ Y + S Y := fun Y ↦
    add_nonneg (mul_nonneg (sq_nonneg t) (hV0 Y)) (hS Y)
  have h1 : gaugeOrbifoldLevel Γ μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) k ≤ _ :=
    minMax_le (formOf_nonneg hW) hψ
  have h2 : gaugeKsLevel Γ ν S k - ε / 2 + groundEnergy μ (fun Y ↦ t ^ 2 * massPotential κ Y) ≤
      gaugeOrbifoldLevel Γ μ (fun Y ↦ t ^ 2 * massPotential κ Y + S Y) k :=
    le_minMax ⟨_, ψ, hψ⟩ fun e' ψ' h ↦ by
      have : gaugeKsLevel Γ ν S k - ε / 2 ≤ _ := hlow e' ψ' h
      linarith
  have h3 : e < gaugeKsLevel Γ ν S k + ε / 4 := he
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### Wilson loops around a spatial lattice -/

variable {Λ D : Type*} [Fintype Λ] [DecidableEq Λ] [Fintype D] [LinearOrder D]
  (e : D → Equiv.Perm Λ)

/-- The product of the first `m` links from `x` in the direction `j`. -/
def lineProd (x : Λ) (j : D) : ℕ → (Λ × D → Matrix n n ℂ) → Matrix n n ℂ
  | 0, _ => 1
  | m + 1, Y => lineProd x j m Y * Y ((e j)^[m] x, j)

theorem contDiff_lineProd (x : Λ) (j : D) (m : ℕ) :
    ContDiff ℝ 1 (lineProd (n := n) e x j m) := by
  induction m with
  | zero => exact contDiff_const
  | succ m ih => exact ih.mul (contDiff_pi.1 contDiff_id ((e j)^[m] x, j))

theorem lineProd_gaugeLinks (x : Λ) (j : D) (m : ℕ) (k : Λ → specialUnitaryGroup n ℂ)
    (Y : Λ × D → Matrix n n ℂ) : lineProd e x j m (gaugeLinks (shiftLattice e) k Y) =
      (k x : Matrix n n ℂ) * lineProd e x j m Y * (k ((e j)^[m] x) : Matrix n n ℂ)ᴴ := by
  induction m with
  | zero => simp only [lineProd, Function.iterate_zero, id, Matrix.mul_one, unitary_right]
  | succ m ih =>
    have h : gaugeLinks (shiftLattice e) k Y ((e j)^[m] x, j) = (k ((e j)^[m] x) : Matrix n n ℂ) *
        Y ((e j)^[m] x, j) * (k ((e j)^[m + 1] x) : Matrix n n ℂ)ᴴ := by
      rw [Function.iterate_succ_apply']; rfl
    rw [lineProd, lineProd, ih, h]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (k ((e j)^[m] x) : Matrix n n ℂ)ᴴ, unitary_left, Matrix.one_mul]

/-- The real part of the trace of the Wilson loop from `x` around the lattice in the direction
`j`. -/
def wilsonLoop (x : Λ) (j : D) (Y : Λ × D → Matrix n n ℂ) : ℝ :=
  (trace (lineProd e x j (Function.minimalPeriod (e j) x) Y)).re

theorem contDiff_wilsonLoop (x : Λ) (j : D) : ContDiff ℝ 1 (wilsonLoop (n := n) e x j) :=
  contDiff_reTrace (contDiff_lineProd e x j _)

theorem wilsonLoop_gaugeLinks (x : Λ) (j : D) (k : Λ → specialUnitaryGroup n ℂ)
    (Y : Λ × D → Matrix n n ℂ) :
    wilsonLoop e x j (gaugeLinks (shiftLattice e) k Y) = wilsonLoop e x j Y := by
  rw [wilsonLoop, lineProd_gaugeLinks, Function.iterate_minimalPeriod, trace_mul_comm,
    ← Matrix.mul_assoc, unitary_left, Matrix.one_mul, wilsonLoop]

/-- With one link of the loop equal to `g` and all others equal to one, the loop is `Re Tr g`. -/
theorem wilsonLoop_single (x : Λ) (j : D) (g : specialUnitaryGroup n ℂ) :
    wilsonLoop e x j (coeLinks fun l ↦ if l = (x, j) then g else 1) =
      (trace (g : Matrix n n ℂ)).re := by
  set u : Λ × D → specialUnitaryGroup n ℂ := fun l ↦ if l = (x, j) then g else 1 with hu
  have hper : 0 < Function.minimalPeriod (e j) x :=
    Function.minimalPeriod_pos_of_mem_periodicPts
      ((e j).injective.mem_periodicPts x)
  have h : ∀ m, m < Function.minimalPeriod (e j) x →
      lineProd e x j (m + 1) (coeLinks u) = (g : Matrix n n ℂ) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp [lineProd, coeLinks, hu]
    | succ m ih =>
      intro hm
      have h1 : (e j)^[m + 1] x ≠ x := fun h' ↦
        Function.not_isPeriodicPt_of_pos_of_lt_minimalPeriod (Nat.succ_ne_zero m) hm h'
      have h2 : coeLinks u ((e j)^[m + 1] x, j) = (1 : Matrix n n ℂ) := by
        have h3 : ((e j)^[m + 1] x, j) ≠ (x, j) := fun h' ↦ h1 (congrArg Prod.fst h')
        simp only [coeLinks, hu, ite_eq_right h3]
        rfl
      rw [lineProd, ih (by omega), h2, Matrix.mul_one]
  have h1 := h (Function.minimalPeriod (e j) x - 1) (by omega)
  rw [Nat.sub_add_cancel hper] at h1
  rw [wilsonLoop, h1]

/-- For `N ≥ 2` the powers of a Wilson loop give trial spaces that obey the Gauss law, of every
dimension. -/
theorem exists_isTrial_gauge [Nontrivial n] [Nonempty Λ] [Nonempty D] [ν.IsHaarMeasure]
    {S : (Λ × D → Matrix n n ℂ) → ℝ} (hS : ∀ Y, 0 ≤ S Y) (hSc : Continuous S) (k : ℕ) :
    ∃ E φ, IsTrial (gaugeFunctions (shiftLattice e)) (ksForm ν S) (ksNorm ν) k E φ := by
  obtain ⟨i₀, i₁, h⟩ := exists_pair_ne n
  obtain ⟨x⟩ := ‹Nonempty Λ›
  obtain ⟨j⟩ := ‹Nonempty D›
  have hinf : (range fun u : Λ × D → specialUnitaryGroup n ℂ ↦
      wilsonLoop e x j (coeLinks u)).Infinite := by
    have h1 : ((fun y : ℝ ↦ 2 * y + (Fintype.card n - 2)) '' Icc (-1 : ℝ) 1).Infinite :=
      (Icc_infinite (by norm_num)).image fun a _ b _ h ↦ by
        have h' : 2 * a + ((Fintype.card n : ℝ) - 2) = 2 * b + (Fintype.card n - 2) := h
        linarith
    refine h1.mono ?_
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨g, -, hg⟩ := exists_re_entry_eq h hy
    exact ⟨_, (wilsonLoop_single e x j g).trans hg⟩
  obtain ⟨E, h1, h2, h3⟩ := exists_isTrial_pow ν hS hSc k (contDiff_wilsonLoop (n := n) e x j) hinf
  refine ⟨E, _, fun i ↦ ⟨h1 i, fun g u ↦ ?_⟩, h2, h3⟩
  rw [← gaugeLinks_coeLinks, wilsonLoop_gaugeLinks]

variable (P : Couplings)

/-- **The infinite-mass limit of every level of the orbifold Hamiltonian with the Gauss law**
(arXiv:2506.00755v4, Section 3), in units of `1 / (2 c)`. On a finite spatial lattice with at least
one link, for every `N ≥ 2` and every fixed ratio `m²_U(1) / m² = κ / 4 > 0`, the `k`-th min-max
value over gauge-invariant functions minus the ground energy of the scalars without the magnetic
terms converges, as `m² → ∞`, to the `k`-th min-max value of the Kogut–Susskind Hamiltonian of
`SU(N)` over functions that obey the Gauss law. The proof does not use that the shifts commute; that
is needed for the magnetic terms to be gauge invariant
(`LGT.Orbifold.magneticPotential_gaugeLinks`). -/
theorem tendsto_orbifold_gaugeLevel [Nontrivial n] [Nonempty Λ] [Nonempty D] [ν.IsHaarMeasure]
    (μ : Measure (Λ × D → Matrix n n ℂ)) [μ.IsAddHaarMeasure] (hκ : 0 < κ) (k : ℕ) :
    Tendsto (fun m2 : ℝ ↦
      gaugeOrbifoldLevel (shiftLattice e) μ (fun Y ↦ 2 * P.scale D *
        (massHamiltonian P m2 (κ / 4 * m2) (√(P.scale D) • Y) +
          magneticPotential e P (√(P.scale D) • Y))) k -
      groundEnergy μ (fun Y ↦ 2 * P.scale D * massHamiltonian P m2 (κ / 4 * m2)
        (√(P.scale D) • Y))) atTop
      (𝓝 (gaugeKsLevel (shiftLattice e) ν
        (fun Y ↦ 2 * P.scale D * magneticPotential e P (√(P.scale D) • Y)) k)) := by
  have hc : 0 < P.scale D := P.scale_pos
  set c := P.scale D with hcdef
  have hS0 : ∀ Y : Λ × D → Matrix n n ℂ, 0 ≤ 2 * c * magneticPotential e P (√c • Y) := fun Y ↦
    mul_nonneg (by positivity) (magneticPotential_nonneg e P _)
  have hSc : Continuous fun Y : Λ × D → Matrix n n ℂ ↦ 2 * c * magneticPotential e P (√c • Y) :=
    continuous_const.mul ((continuous_magneticPotential e P).comp (continuous_const_smul _))
  have h := tendsto_gaugeOrbifoldLevel_sub (shiftLattice e) ν (μ := μ) hκ hS0 hSc
    (exists_isTrial_gauge ν e hS0 hSc k)
  have ht : Tendsto (fun m2 : ℝ ↦ √(m2 * (c ^ 2 / 2))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_const (by positivity))
  refine (h.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with m2 hm
  have hsq : √(m2 * (c ^ 2 / 2)) ^ 2 = m2 * (c ^ 2 / 2) := Real.sq_sqrt (by positivity)
  have e1 : ∀ Y : Λ × D → Matrix n n ℂ, 2 * c * massHamiltonian P m2 (κ / 4 * m2) (√c • Y) =
      √(m2 * (c ^ 2 / 2)) ^ 2 * massPotential κ Y := fun Y ↦ by
    rw [hsq, hcdef, massHamiltonian_smul]; ring
  simp only [Function.comp, mul_add, e1]

end LGT.Orbifold
