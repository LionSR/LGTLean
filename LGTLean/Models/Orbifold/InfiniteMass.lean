/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Orbifold.Action
import LGTLean.Realization.UnitaryLinkHaar
import LGTLean.Realization.RepresentativeFunctionsCutoff
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# The infinite-mass limit of the orbifold lattice, with a rate

On a finite spacetime lattice of any dimension and for every `N ≥ 1`, the expectation of a smooth
observable in the orbifold lattice theory of arXiv:2506.00755v4 differs by `O(1 / m²)` from its
expectation in

* the `SU(N)` theory with the Wilson action, when `m²_U(1) = r m²` with a fixed `r > 0`
  (`LGT.Orbifold.exists_abs_orbifoldMean_sub_wilsonMean_le`); the source takes `r = 1`;
* the theory with the same Wilson action whose spatial links are in `U(N)` and whose temporal links
  are in `SU(N)`, when `m²_U(1) = 0`
  (`LGT.Orbifold.exists_abs_orbifoldMean_sub_wilsonMeanUnitary_le`).

The source derives the first limit formally (Section 3.3, "Relationship between the two theories")
and assumes the power `1 / m²` in its extrapolations (Section 4.1). An observable is a `C²` function
of the complex spatial links and of the temporal links that grows at most like `exp (b ∑ ‖Z_l‖²)`;
this includes all polynomials in the entries, such as plaquettes and Polyakov loops.
-/

open Matrix MeasureTheory Filter
open scoped Matrix.Norms.Frobenius

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedDecidableInType false

set_option linter.unusedFintypeInType false

noncomputable section

namespace LGT.Orbifold

variable {n Λ D : Type*} [Fintype n] [DecidableEq n] [Fintype Λ] [Fintype D] [LinearOrder D]

/-- An observable: a function of the spatial and of the temporal links. -/
abbrev Observable (n Λ D : Type*) := (Λ × D → Matrix n n ℂ) × (Λ → Matrix n n ℂ) → ℝ

/-- Growth at most like a Gaussian in the spatial links, uniformly in unitary temporal links. -/
def HasGaussianGrowth (F : Observable n Λ D) : Prop :=
  ∃ C b : ℝ, 0 ≤ b ∧ ∀ (Z : Λ × D → Matrix n n ℂ) (U : Λ → specialUnitaryGroup n ℂ),
    |F (Z, fun x ↦ U x)| ≤ C * Real.exp (b * ∑ l, ‖Z l‖ ^ 2)

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]

/-- The integral of an observable with the weight `exp (-S)` of the orbifold lattice, the flat
measure `μ` for the spatial links and the Haar measure `ν` for the temporal links. -/
def orbifoldIntegral (μ : Measure (Λ × D → Matrix n n ℂ)) (ν : Measure (specialUnitaryGroup n ℂ))
    (Γ : SpacetimeLattice Λ D) (P : Couplings) (m2 mU2 : ℝ) (F : Observable n Λ D) : ℝ :=
  ∫ Z, ∫ U : Λ → specialUnitaryGroup n ℂ,
    F (Z, fun x ↦ U x) * Real.exp (-orbifoldAction Γ P m2 mU2 Z fun x ↦ U x)
      ∂(Measure.pi fun _ ↦ ν) ∂μ

/-- The expectation of an observable in the orbifold lattice theory. It does not depend on the
normalization of the flat measure `μ`. -/
def orbifoldMean (μ : Measure (Λ × D → Matrix n n ℂ)) (ν : Measure (specialUnitaryGroup n ℂ))
    (Γ : SpacetimeLattice Λ D) (P : Couplings) (m2 mU2 : ℝ) (F : Observable n Λ D) : ℝ :=
  orbifoldIntegral μ ν Γ P m2 mU2 F / orbifoldIntegral μ ν Γ P m2 mU2 fun _ ↦ 1

/-- The integral of an observable with the weight `exp (-S_Wilson)`, the Haar measure `σ` of a
group `G` of unitary matrices for the spatial links and the Haar measure `ν` of `SU(N)` for the
temporal links. The spatial links enter the observable as `Z = √c V`. -/
def wilsonIntegral {G : Type*} [Group G] [MeasurableSpace G] (ι : G →* Matrix n n ℂ)
    (σ : Measure G) (ν : Measure (specialUnitaryGroup n ℂ)) (Γ : SpacetimeLattice Λ D)
    (P : Couplings) (F : Observable n Λ D) : ℝ :=
  ∫ V : Λ × D → G, ∫ U : Λ → specialUnitaryGroup n ℂ,
    F (√(P.scale D) • fun l ↦ ι (V l), fun x ↦ U x) *
      Real.exp (-wilsonAction Γ P (fun l ↦ ι (V l)) fun x ↦ U x)
      ∂(Measure.pi fun _ ↦ ν) ∂(Measure.pi fun _ ↦ σ)

/-- The expectation of an observable with the Wilson action, with spatial links in `G`. -/
def wilsonMean {G : Type*} [Group G] [MeasurableSpace G] (ι : G →* Matrix n n ℂ)
    (σ : Measure G) (ν : Measure (specialUnitaryGroup n ℂ)) (Γ : SpacetimeLattice Λ D)
    (P : Couplings) (F : Observable n Λ D) : ℝ :=
  wilsonIntegral ι σ ν Γ P F / wilsonIntegral ι σ ν Γ P fun _ ↦ 1

/-! ### Integration over the temporal links -/

/-- The integral over the temporal links of the observable and the action without masses, as a
function of the spatial links in units of the scale. -/
def reduced (ν : Measure (specialUnitaryGroup n ℂ)) (Γ : SpacetimeLattice Λ D) (P : Couplings)
    (F : Observable n Λ D) (Y : Λ × D → Matrix n n ℂ) : ℝ :=
  ∫ U : Λ → specialUnitaryGroup n ℂ, F (√(P.scale D) • Y, fun x ↦ U x) *
    Real.exp (-restAction Γ P (√(P.scale D) • Y) fun x ↦ U x) ∂(Measure.pi fun _ ↦ ν)

variable (ν : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure ν]
  (Γ : SpacetimeLattice Λ D) (P : Couplings)

instance : SecondCountableTopology (Matrix n n ℂ) :=
  inferInstanceAs (SecondCountableTopology (n → n → ℂ))

instance : SecondCountableTopology (specialUnitaryGroup n ℂ) :=
  TopologicalSpace.Subtype.secondCountableTopology _

theorem contDiff_reduced {F : Observable n Λ D} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 2 (reduced ν Γ P F) := by
  let j : (Λ → specialUnitaryGroup n ℂ) → (Λ → Matrix n n ℂ) := fun U x ↦ U x
  have hj : Continuous j := continuous_pi fun x ↦ continuous_subtypeVal.comp (continuous_apply x)
  have hjm : Topology.IsClosedEmbedding j :=
    hj.isClosedEmbedding fun U V h ↦ funext fun x ↦ Subtype.ext (congrFun h x)
  let g : (Λ × D → Matrix n n ℂ) → (Λ → Matrix n n ℂ) → ℝ := fun Y U ↦
    F (√(P.scale D) • Y, U) * Real.exp (-restAction Γ P (√(P.scale D) • Y) U)
  have hs : ContDiff ℝ 2 fun p : (Λ × D → Matrix n n ℂ) × (Λ → Matrix n n ℂ) ↦
      √(P.scale D) • p.1 := contDiff_fst.const_smul _
  have hg : ContDiff ℝ (2 : ℕ∞) (Function.uncurry g) :=
    (hF.comp (hs.prodMk contDiff_snd)).mul (contDiff_restAction Γ P hs contDiff_snd).neg.exp
  have h := hg.parametric_integral (μ := (Measure.pi fun _ : Λ ↦ ν).map j)
    (isCompact_range hj) (Set.Subset.refl _) (measure_ne_top _ _)
  have hr : ((Measure.pi fun _ : Λ ↦ ν).map j).restrict (Set.range j) =
      (Measure.pi fun _ : Λ ↦ ν).map j := by
    rw [Measure.restrict_map hj.measurable (isCompact_range hj).measurableSet]
    simp
  have he : reduced ν Γ P F = fun Y ↦
      ∫ U in Set.range j, g Y U ∂((Measure.pi fun _ : Λ ↦ ν).map j) := by
    funext Y
    rw [hr, hjm.measurableEmbedding.integral_map]
    rfl
  rw [he]
  exact h

omit [BorelSpace (specialUnitaryGroup n ℂ)] in
theorem reduced_growth {F : Observable n Λ D} (hF : HasGaussianGrowth F) :
    ∃ C b : ℝ, 0 ≤ b ∧ ∀ Y, |reduced ν Γ P F Y| ≤ C * Real.exp (b * ∑ l, ‖Y l‖ ^ 2) := by
  obtain ⟨C, b, hb, hC⟩ := hF
  have hc : 0 < P.scale D := P.scale_pos
  refine ⟨C, (b + P.aₜ * |P.γ|) * P.scale D, by have := P.aₜ_pos; positivity, fun Y ↦ ?_⟩
  have hn : ∑ l, ‖(√(P.scale D) • Y) l‖ ^ 2 = P.scale D * ∑ l, ‖Y l‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Pi.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hc.le]
  have hbound : ∀ U : Λ → specialUnitaryGroup n ℂ,
      ‖F (√(P.scale D) • Y, fun x ↦ U x) *
        Real.exp (-restAction Γ P (√(P.scale D) • Y) fun x ↦ U x)‖ ≤
      C * Real.exp ((b + P.aₜ * |P.γ|) * P.scale D * ∑ l, ‖Y l‖ ^ 2) := by
    intro U
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have h1 := hC (√(P.scale D) • Y) U
    have h2 := Real.exp_le_exp.2 (neg_restAction_le Γ P (√(P.scale D) • Y) fun x ↦ U x)
    rw [hn] at h1 h2
    calc _ ≤ _ := mul_le_mul h1 h2 (Real.exp_pos _).le ((abs_nonneg _).trans h1)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; ring_nf
  have h := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Λ ↦ ν)
    (Eventually.of_forall hbound)
  simpa [reduced] using h

omit [BorelSpace (specialUnitaryGroup n ℂ)] [IsProbabilityMeasure ν] in
/-- The orbifold integral in units of the scale. -/
theorem orbifoldIntegral_eq (μ : Measure (Λ × D → Matrix n n ℂ)) [μ.IsAddHaarMeasure]
    (κ m2 : ℝ) :
    ∃ J : ℝ, 0 < J ∧ ∀ F : Observable n Λ D, orbifoldIntegral μ ν Γ P m2 (κ / 4 * m2) F =
      J * ∫ Y, reduced ν Γ P F Y *
        Real.exp (-(m2 * P.massCoeff D *
          Laplace.sumPotential (Λ × D) (linkPotential κ) Y)) ∂μ := by
  have hc : 0 < √(P.scale D) := Real.sqrt_pos.2 P.scale_pos
  set R := √(P.scale D) with hR
  set k := Module.finrank ℝ (Λ × D → Matrix n n ℂ)
  refine ⟨R ^ k, by positivity, fun F ↦ ?_⟩
  have h := Measure.integral_comp_smul_of_nonneg μ (fun Z ↦
    ∫ U : Λ → specialUnitaryGroup n ℂ, F (Z, fun x ↦ U x) *
      Real.exp (-orbifoldAction Γ P m2 (κ / 4 * m2) Z fun x ↦ U x) ∂(Measure.pi fun _ ↦ ν))
      R (hR := hc.le)
  rw [smul_eq_mul, ← div_eq_inv_mul, eq_div_iff (by positivity), mul_comm] at h
  rw [orbifoldIntegral, ← h]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun Y ↦ ?_)
  simp only [reduced]
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  simp only
  rw [hR, orbifoldAction_smul, neg_add, Real.exp_add]
  ring

/-! ### Ratios -/

/-- If two functions have means `f₀` and `g₀ > 0` up to `O(1 / t)`, then the ratio of their
integrals is `f₀ / g₀` up to `O(1 / t)`. -/
theorem _root_.Laplace.IsBigOInv.ratio {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {V f g : E → ℝ} {f₀ g₀ : ℝ}
    (hV : Continuous V) (h0 : ∀ x, 0 ≤ V x) (h1 : Integrable (fun x ↦ Real.exp (-V x)) μ)
    (hμ : μ ≠ 0) (hg0 : 0 < g₀)
    (hf : Laplace.IsBigOInv μ V fun x ↦ f x - f₀) (hg : Laplace.IsBigOInv μ V fun x ↦ g x - g₀)
    (tf : Laplace.IsTame μ V f) (tg : Laplace.IsTame μ V g) :
    ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
      |(∫ x, f x * Real.exp (-(t * V x)) ∂μ) / (∫ x, g x * Real.exp (-(t * V x)) ∂μ) - f₀ / g₀| ≤
        C / t := by
  obtain ⟨A, hA⟩ := hf
  obtain ⟨B, hB⟩ := hg
  refine ⟨2 / g₀ * (|A| + |f₀ / g₀| * |B|), ?_⟩
  filter_upwards [hA, hB, tf.eventually hV h0, tg.eventually hV h0, eventually_ge_atTop 1,
    eventually_ge_atTop (2 * |B| / g₀)] with t h2 h3 h4 h5 ht ht2
  have htp : 0 < t := by linarith
  have hI : Integrable (fun x ↦ Real.exp (-(t * V x))) μ := by
    simpa using Laplace.integrable_mul_exp_of_le (g := fun _ ↦ 1) (t₀ := 1) hV h0
      (by simpa using h1) ht
  have hZ : 0 < ∫ x, Real.exp (-(t * V x)) ∂μ := by
    have : NeZero μ := ⟨hμ⟩
    exact integral_exp_pos hI
  simp only [sub_mul] at h2 h3
  rw [integral_sub h4 (hI.const_mul _), integral_const_mul] at h2
  rw [integral_sub h5 (hI.const_mul _), integral_const_mul] at h3
  set z := ∫ x, Real.exp (-(t * V x)) ∂μ
  set If := ∫ x, f x * Real.exp (-(t * V x)) ∂μ
  set Ig := ∫ x, g x * Real.exp (-(t * V x)) ∂μ
  have h2' : |If - f₀ * z| ≤ |A| / t * z := h2.trans (by gcongr; exact le_abs_self _)
  have h3' : |Ig - g₀ * z| ≤ |B| / t * z := h3.trans (by gcongr; exact le_abs_self _)
  have hBt : |B| / t ≤ g₀ / 2 := by
    rw [div_le_iff₀ htp]
    rw [div_le_iff₀ hg0] at ht2
    linarith
  have hIg : g₀ / 2 * z ≤ Ig := by
    have h6 := (abs_le.1 h3').1
    have : |B| / t * z ≤ g₀ / 2 * z := by gcongr
    linarith
  have hIgp : 0 < Ig := lt_of_lt_of_le (by positivity) hIg
  have h7 : If / Ig - f₀ / g₀ = ((If - f₀ * z) - f₀ / g₀ * (Ig - g₀ * z)) / Ig := by
    field_simp
    ring
  rw [h7, abs_div, abs_of_pos hIgp, div_le_iff₀ hIgp]
  calc |(If - f₀ * z) - f₀ / g₀ * (Ig - g₀ * z)|
      ≤ |A| / t * z + |f₀ / g₀| * (|B| / t * z) := by
        refine (abs_sub _ _).trans (add_le_add h2' ?_)
        rw [abs_mul]; gcongr
    _ = 2 / g₀ * (|A| + |f₀ / g₀| * |B|) / t * (g₀ / 2 * z) := by field_simp
    _ ≤ _ := by gcongr

/-! ### The limit -/

section Limit

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {ι : G →* Matrix n n ℂ}
  (σ : Measure G) [σ.IsHaarMeasure] [IsProbabilityMeasure σ]

omit [BorelSpace (specialUnitaryGroup n ℂ)] [IsProbabilityMeasure ν] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [σ.IsHaarMeasure] [IsProbabilityMeasure σ] in
/-- The mean over the group of the reduced observable is the Wilson integral up to a constant. -/
theorem integral_reduced (hι : IsUnitaryHom ι) (F : Observable n Λ D) :
    ∫ V : Λ × D → G, reduced ν Γ P F (fun l ↦ ι (V l)) ∂(Measure.pi fun _ ↦ σ) =
      Real.exp (-actionConstant n Λ D P) * wilsonIntegral ι σ ν Γ P F := by
  rw [wilsonIntegral, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun V ↦ ?_)
  simp only [reduced]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun U ↦ ?_)
  simp only
  rw [restAction_unitary Γ P (fun l ↦ hι.mul_conjTranspose_self (V l))
    (fun x ↦ mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (U x).property).1), neg_add,
    Real.exp_add]
  ring

theorem reduced_one_pos (Y : Λ × D → Matrix n n ℂ) : 0 < reduced ν Γ P (fun _ ↦ 1) Y := by
  simp only [reduced, one_mul]
  refine integral_exp_pos ?_
  have hj : Continuous fun (U : Λ → specialUnitaryGroup n ℂ) x ↦ (U x : Matrix n n ℂ) :=
    continuous_pi fun x ↦ continuous_subtypeVal.comp (continuous_apply x)
  have hc : Continuous fun U : Λ → Matrix n n ℂ ↦ restAction Γ P (√(P.scale D) • Y) U :=
    (contDiff_restAction (m := 0) Γ P contDiff_const contDiff_id).continuous
  exact (Real.continuous_exp.comp (hc.comp hj).neg).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [IsTopologicalGroup G] in
theorem integral_reduced_one_pos (hc : Continuous ι) :
    0 < ∫ V : Λ × D → G, reduced ν Γ P (fun _ ↦ 1) (fun l ↦ ι (V l))
      ∂(Measure.pi fun _ ↦ σ) := by
  have hcont : Continuous fun V : Λ × D → G ↦
      reduced ν Γ P (fun _ ↦ 1) (fun l ↦ ι (V l)) :=
    (contDiff_reduced ν Γ P contDiff_const).continuous.comp
      (continuous_pi fun l ↦ hc.comp (continuous_apply l))
  rw [integral_pos_iff_support_of_nonneg (fun V ↦ (reduced_one_pos ν Γ P _).le)
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have : Function.support (fun V : Λ × D → G ↦
      reduced ν Γ P (fun _ ↦ 1) (fun l ↦ ι (V l))) = Set.univ :=
    Set.eq_univ_of_forall fun V ↦ (reduced_one_pos ν Γ P _).ne'
  rw [this, measure_univ]
  exact one_pos

/-- The common part of the two limits: a potential with a certificate for the group `G`. -/
theorem exists_abs_orbifoldMean_sub_le (μ : Measure (Λ × D → Matrix n n ℂ))
    [μ.IsAddHaarMeasure] {κ : ℝ} (hκ : 0 ≤ κ) (hι : IsUnitaryHom ι) (hc : Continuous ι)
    (c : Laplace.Certificate (linkPotential (n := n) κ) (Set.range ι))
    (hV : ∀ g Z, linkPotential κ (ι g * Z) = linkPotential κ Z)
    (hQ : ∀ g Z, c.Q (ι g * Z) = ι g * c.Q Z) (h1 : linkPotential κ (1 : Matrix n n ℂ) = 0)
    {F : Observable n Λ D} (hF : ContDiff ℝ 2 F) (hFg : HasGaussianGrowth F) :
    ∃ C : ℝ, ∀ᶠ m2 : ℝ in atTop,
      |orbifoldMean μ ν Γ P m2 (κ / 4 * m2) F - wilsonMean ι σ ν Γ P F| ≤ C / m2 := by
  have hright : (Measure.pi fun _ : Λ × D ↦ σ).IsMulRightInvariant :=
    RepFunctions.isMulRightInvariant_of_compactSpace _
  have hone : HasGaussianGrowth (fun _ : (Λ × D → Matrix n n ℂ) × (Λ → Matrix n n ℂ) ↦ (1 : ℝ)) :=
    ⟨1, 0, le_rfl, fun Z U ↦ by simp⟩
  have tame : ∀ {F : Observable n Λ D}, ContDiff ℝ 2 F → HasGaussianGrowth F →
      Laplace.IsTame μ (Laplace.sumPotential (Λ × D) (linkPotential κ)) (reduced ν Γ P F) := by
    intro F hF hFg
    obtain ⟨C, b, hb, h⟩ := reduced_growth ν Γ P hFg
    exact isTame_of_gaussian_growth μ hκ (contDiff_reduced ν Γ P hF).continuous hb h
  have lim : ∀ {F : Observable n Λ D}, ContDiff ℝ 2 F → HasGaussianGrowth F →
      Laplace.IsBigOInv μ (Laplace.sumPotential (Λ × D) (linkPotential κ)) fun Y ↦
        reduced ν Γ P F Y - ∫ V : Λ × D → G, reduced ν Γ P F (fun l ↦ ι (V l))
          ∂(Measure.pi fun _ ↦ σ) := fun hF hFg ↦
    isBigOInv_sub_haar_aux μ (Measure.pi fun _ ↦ σ) hκ hι hc c hV hQ h1
      (contDiff_reduced ν Γ P hF) (tame hF hFg)
  obtain ⟨C, hC⟩ := Laplace.IsBigOInv.ratio (continuous_sumPotential κ)
    (Laplace.sumPotential_nonneg (linkPotential_nonneg hκ))
    (integrable_exp_neg_sumPotential μ hκ) (NeZero.ne μ)
    (integral_reduced_one_pos ν Γ P σ hc) (lim hF hFg) (lim contDiff_const hone)
    (tame hF hFg) (tame contDiff_const hone)
  have hA : 0 < P.massCoeff D := P.massCoeff_pos
  refine ⟨C / P.massCoeff D, ?_⟩
  filter_upwards [(tendsto_id.atTop_mul_const hA).eventually hC] with m2 h
  obtain ⟨J, hJ, hJe⟩ := orbifoldIntegral_eq ν Γ P μ κ m2
  rw [orbifoldMean, wilsonMean, hJe, hJe, mul_div_mul_left _ _ hJ.ne', div_div, mul_comm (_ : ℝ) m2]
  rw [integral_reduced ν Γ P σ hι, integral_reduced ν Γ P σ hι,
    mul_div_mul_left _ _ (Real.exp_pos _).ne'] at h
  exact h

end Limit

/-- **The infinite-mass limit of the orbifold lattice is the `SU(N)` Wilson theory, with error
`O(1 / m²)`** (arXiv:2506.00755v4, Section 3.3 and Section 4.1). On a finite lattice of any
dimension, for every `N ≥ 1` and every ratio `r > 0` of the two squared masses, the expectation of
a `C²` observable of at most Gaussian growth in the theory `eq:4d_lattice-action`,
`eq:deltaS_orbifold` with the flat measure differs by at most `C / m²` from its expectation with
the Wilson action and the Haar measure of `SU(N)`. -/
theorem exists_abs_orbifoldMean_sub_wilsonMean_le [Nonempty n]
    [ν.IsHaarMeasure] (μ : Measure (Λ × D → Matrix n n ℂ)) [μ.IsAddHaarMeasure]
    {r : ℝ} (hr : 0 < r) {F : Observable n Λ D} (hF : ContDiff ℝ 2 F)
    (hFg : HasGaussianGrowth F) :
    ∃ C : ℝ, ∀ᶠ m2 : ℝ in atTop,
      |orbifoldMean μ ν Γ P m2 (r * m2) F -
        wilsonMean (specialUnitaryGroup n ℂ).subtype ν ν Γ P F| ≤ C / m2 := by
  have hκ : 0 < 4 * r := by positivity
  have hu : ∀ g : specialUnitaryGroup n ℂ, (g : Matrix n n ℂ) * (g : Matrix n n ℂ)ᴴ = 1 :=
    fun g ↦ mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 g.property).1
  have hd : ∀ g : specialUnitaryGroup n ℂ, (g : Matrix n n ℂ).det = 1 :=
    fun g ↦ (mem_specialUnitaryGroup_iff.1 g.property).2
  have hcert := exists_certificate_specialUnitary (n := n) hκ
  have hrange : Set.range (specialUnitaryGroup n ℂ).subtype =
      (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) := Subtype.range_coe
  rw [← hrange] at hcert
  obtain ⟨c, hc⟩ := hcert
  obtain ⟨C, hC⟩ := exists_abs_orbifoldMean_sub_le ν Γ P ν μ hκ.le
    (ι := (specialUnitaryGroup n ℂ).subtype) ⟨fun g ↦ mul_eq_one_comm.1 (hu g)⟩
    continuous_subtypeVal c (fun g Z ↦ linkPotential_unitary_mul (hu g) (Or.inr (hd g)) Z)
    (fun g Z ↦ by rw [hc]; exact displacement_unitary_mul (hu g) (hd g) Z)
    (linkPotential_eq_zero (one_mem _)) hF hFg
  refine ⟨C, hC.mono fun m2 h ↦ ?_⟩
  rwa [mul_div_cancel_left₀ _ (four_ne_zero' ℝ)] at h

/-- **Without the determinant term the limit is a theory with spatial links in `U(N)`.** If
`m²_U(1) = 0` in `eq:deltaS_orbifold` of arXiv:2506.00755v4, then as `m² → ∞` the expectation of an
observable converges, with error `O(1 / m²)`, to its expectation with the same Wilson action, the
Haar measure of `U(N)` for the spatial links and that of `SU(N)` for the temporal links. -/
theorem exists_abs_orbifoldMean_sub_wilsonMeanUnitary_le
    (μ : Measure (Λ × D → Matrix n n ℂ)) [μ.IsAddHaarMeasure]
    [MeasurableSpace (unitaryGroup n ℂ)] [BorelSpace (unitaryGroup n ℂ)]
    (σ : Measure (unitaryGroup n ℂ)) [σ.IsHaarMeasure] [IsProbabilityMeasure σ]
    {F : Observable n Λ D} (hF : ContDiff ℝ 2 F) (hFg : HasGaussianGrowth F) :
    ∃ C : ℝ, ∀ᶠ m2 : ℝ in atTop,
      |orbifoldMean μ ν Γ P m2 0 F -
        wilsonMean (unitaryGroup n ℂ).subtype σ ν Γ P F| ≤ C / m2 := by
  have hu : ∀ g : unitaryGroup n ℂ, (g : Matrix n n ℂ) * (g : Matrix n n ℂ)ᴴ = 1 :=
    fun g ↦ mem_unitaryGroup_iff.1 g.property
  have : SecondCountableTopology (unitaryGroup n ℂ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hcert := exists_certificate_unitary (n := n)
  have hrange : Set.range (unitaryGroup n ℂ).subtype =
      (unitaryGroup n ℂ : Set (Matrix n n ℂ)) := Subtype.range_coe
  rw [← hrange] at hcert
  obtain ⟨c, hc⟩ := hcert
  obtain ⟨C, hC⟩ := exists_abs_orbifoldMean_sub_le ν Γ P σ μ le_rfl
    (ι := (unitaryGroup n ℂ).subtype) ⟨fun g ↦ mul_eq_one_comm.1 (hu g)⟩
    continuous_subtypeVal c (fun g Z ↦ linkPotential_unitary_mul (hu g) (Or.inl rfl) Z)
    (fun g Z ↦ by
      rw [hc]
      change (1 / 2 : ℝ) • (defect ((g : Matrix n n ℂ) * Z) * ((g : Matrix n n ℂ) * Z)) = _
      rw [defect_unitary_mul_mul (hu g)]
      exact (Matrix.mul_smul _ _ _).symm)
    (linkPotential_zero_eq_zero (one_mem _)) hF hFg
  refine ⟨C, hC.mono fun m2 h ↦ ?_⟩
  rwa [zero_div, zero_mul] at h

end LGT.Orbifold
