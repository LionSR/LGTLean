/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.LabelEnergy
import LGTLean.Models.PureGauge.DensityGain
import LGTLean.Models.PureGauge.DensityLabels
import LGTLean.Net.KernelRates

/-!
# The electric energy `1 - ν*` for a compact group and for finitely many labels

Let `G` be a compact group with a countable base, `ν` a bounded probability density that is
invariant under conjugation and inversion, for instance the heat kernel, and `B ⊆ G` an open set
with `1` that is invariant under conjugation and inversion. Let `E₀` be the infimum of the energy in
two fields on the torus `(ℤ/L)^d` with the electric energy `a (1 - ν*)` of each link
(`LGT.CompactGroup.lowestDensityEnergy`). For finitely many labels take the operator

`O = a Σ_e K_e + J Σ_v P_v + (b and h times the numbers of the satisfied conditions)`

(`LGT.CompactGroup.labelOp`), `K` the stochastic matrix of the means of `ν`
(`LGT.CompactGroup.Labels.kernel`) and `P_v` the mean over the values at a vertex. Let `W` be the
sum of all couplings.

* `LGT.CompactGroup.lowestDensityEnergy_le_labels`: **`E₀ ≤ W - ⟨φ, O φ⟩ / ‖φ‖²`** for all labels
  and all functions `φ ≥ 0`, `φ ≠ 0`.
* `LGT.CompactGroup.eventually_density_labels_le`: **`W - l ≤ E₀ + ε` for labels that are fine
  enough**, if `⟨f, O f⟩ ≤ l ‖f‖²` for all `f ≥ 0`.

So `E₀` is the limit of the lowest energies of systems with finitely many values, whose matrix `K`
is symmetric and stochastic, with entries at most `C / |X|` if `ν ≤ C`. The same with an eigenvalue
that has a positive eigenvector: `LGT.CompactGroup.lowestDensityEnergy_le_labels_of_isTop`,
`LGT.CompactGroup.eventually_density_labels_le_of_isTop`.

**What is not proved.** A lower bound for the energies of the systems with finitely many values.
The rate of the convergence depends on the torus.
-/

open MeasureTheory Finset Function Filter
open scoped ENNReal Topology

noncomputable section

namespace LGT.CompactGroup

open Hypercubic

section Finite

variable {X : Type} [SquareValues X] [Fintype X] {L d : ℕ} [Fact (1 < L)] [NeZero L] {a b J h : ℝ}

/-- The matrices of the variables: `K` for a link and the mean for a vertex. -/
def squareKernels (L d : ℕ) (K : X → X → ℝ) : Link L d ⊕ (Fin d → ZMod L) → X → X → ℝ :=
  Sum.elim (fun _ ↦ K) fun _ _ _ ↦ (Fintype.card X : ℝ)⁻¹

/-- **The operator for finitely many values** with a matrix for the new value of a link. -/
def labelOp (K : X → X → ℝ) (a b J h : ℝ) :
    ((Link L d ⊕ (Fin d → ZMod L) → X) → ℝ) → (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ :=
  KernelRates.op (Squares.rate a J) (squareKernels L d K) (labelPot L d b h)

/-- The links and the other terms. -/
theorem labelOp_eq (K : X → X → ℝ) (f : (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ)
    (x : Link L d ⊕ (Fin d → ZMod L) → X) : labelOp K a b J h f x =
      a * ∑ e : Link L d, KernelRates.mean K (.inl e) f x +
        VariableRates.op (Squares.rate 0 J) (labelPot L d b h) f x := by
  simp only [labelOp, KernelRates.op, VariableRates.op, Fintype.sum_sum_type, Squares.rate,
    Sum.elim_inl, Sum.elim_inr, squareKernels, KernelRates.mean_const, zero_mul, sum_const_zero,
    zero_add, ← mul_sum]
  ring

variable [MeasurableSpace X] [DiscreteMeasurableSpace X]

/-- The gain of a function of the labels, with a density for the links. -/
def labelsDensityGain (w : X → X → ℝ≥0∞) (a b J h : ℝ)
    (f : (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ≥0∞) : ℝ :=
  a * ∑ e : Link L d, (densityGain (uniform X) w (.inl e) f).toReal + labelsGain 0 b J h f

/-- **The gain is the quadratic form of the operator.** -/
theorem labelsDensityGain_eq {w : X → X → ℝ≥0∞} (hw : ∀ x y, w x y ≠ ∞)
    {f : (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    labelsDensityGain w a b J h (fun x ↦ ENNReal.ofReal (f x)) =
      configWeight (Link L d ⊕ (Fin d → ZMod L)) X * ∑ x, f x *
        labelOp (fun x y ↦ (Fintype.card X : ℝ)⁻¹ * (w x y).toReal) a b J h f x := by
  have : Nonempty X := ⟨SquareValues.one⟩
  simp only [labelsDensityGain, labelsGain_eq hf, toReal_densityGain hf hw, labelOp_eq,
    KernelRates.mean, mul_add, sum_add_distrib, ← mul_sum]
  congr 1
  rw [mul_left_comm]
  congr 1
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun e _ ↦ sum_congr rfl fun t _ ↦ by ring

end Finite

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} {B : Set G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {d L : ℕ} [Fact (1 < L)] [NeZero L]
  {a b J h : ℝ} {ν : G → ℝ≥0∞}

/-! ### The terms of the other three kinds -/

/-- **From the labels to the links.** -/
theorem labelsGain_le_linksGain (hB : IsBall B) (Y : Labels μ) (hY : Y.IsNear B) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {f : (Link L d ⊕ (Fin d → ZMod L) → Y.X) → ℝ≥0∞}
    (hNt : ∫⁻ x, f x ^ 2 ∂(Measure.pi fun _ ↦ uniform Y.X) ≠ ∞) :
    @labelsGain _ (Y.values hB hY) _ _ L d _ _ a b J h f ≤
      linksGain μ (hypercubicTorus L d) (hypercubicSquares L d) B a b J h
        (undress (Λ := hypercubicTorus L d) μ (condRoot Y.toLabels f)) := by
  let := Y.values hB hY
  have hBm := hB.isOpen.measurableSet
  have hfm : Measurable f := .of_discrete
  have hFm : Measurable (condRoot Y.toLabels f) := measurable_condRoot Y.measurable_toLabels hfm
  have hum := measurable_undress (Λ := hypercubicTorus L d) μ hFm
  have hNu := (lintegral_sq_undress (Λ := hypercubicTorus L d) μ hFm).trans
    (lintegral_sq_condRoot Y.measurable_toLabels Y.bind_toLabels hfm)
  refine totalGain_mono ha hb hJ hh (fun e ↦ ?_) (fun p ↦ ?_) (fun v ↦ ?_) (fun e ↦ ?_) hNt
    (fun e ↦ ((isAveraging_link μ e).averageGain_le hum).trans_eq hNu)
    (fun p ↦ (setLIntegral_le_lintegral _ _).trans_eq hNu)
    (fun v ↦ ((isAveraging_vertex μ _ v).averageGain_le hum).trans_eq hNu)
    (fun e ↦ (setLIntegral_le_lintegral _ _).trans_eq hNu)
  · exact (updateGain_le Y.measurable_toLabels Y.bind_toLabels hfm _).trans
      (updateGain_link_le μ hFm e)
  · refine (setLIntegral_sq_le Y.measurable_toLabels Y.bind_toLabels hfm
      (measurableSet_flatConfigs hBm p) MeasurableSet.of_discrete fun U hU ↦ ?_).trans
        (setLIntegral_sq_undress μ hFm (measurable_holonomy _ hBm)
          (measurableSet_flatConfigs hBm p) fun φ W ↦ (dress_mem_flatConfigs hB p φ W).1)
    have h1 : ∀ᵐ x ∂piKernel Y.toLabels U, ∀ i, U i ∈ Y.s (x i) := ae_all_iff.2 fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun i ↦ Y.toLabels (U i)) i).ae (Y.ae_toLabels (U i))
    filter_upwards [h1] with x hx hx'
    refine hU ?_
    change (hypercubicSquares L d p).2.holonomy (fun e ↦ U (.inl e)) ∈ B
    rw [holonomy_eq]
    exact hx' _ (hx _) _ (hx _) _ (hx _) _ (hx _)
  · exact (updateGain_le Y.measurable_toLabels Y.bind_toLabels hfm _).trans
      (updateGain_vertex_le μ hFm v)
  · refine (setLIntegral_sq_le Y.measurable_toLabels Y.bind_toLabels hfm
      (measurableSet_alignedConfigs hBm e) MeasurableSet.of_discrete fun U hU ↦ ?_).trans
        (setLIntegral_sq_undress μ hFm (measurable_pi_apply e hBm)
          (measurableSet_alignedConfigs hBm e) fun φ W ↦ (dress_mem_alignedConfigs hB e φ W).1)
    have h1 : ∀ᵐ x ∂piKernel Y.toLabels U, ∀ i, U i ∈ Y.s (x i) := ae_all_iff.2 fun i ↦
      (Measure.quasiMeasurePreserving_eval (fun i ↦ Y.toLabels (U i)) i).ae (Y.ae_toLabels (U i))
    filter_upwards [h1] with x hx hx'
    exact hU (hx' _ (hx _) _ (hx _) _ (hx _))

/-- **From the links to fine labels**, up to `ε`. -/
theorem eventually_linksGain_le (hB : IsBall B) {Y : ℕ → Labels μ} (hY : ∀ k, (Y k).IsNear B)
    (hfine : IsFine Y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h)
    {f : (Link L d → G) → ℝ≥0∞} (hf : Measurable f)
    (hNt : ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≠ ∞) {δ : ℝ} (hδ0 : 0 < δ) :
    ∀ᶠ k in atTop, linksGain μ (hypercubicTorus L d) (hypercubicSquares L d) B a b J h f ≤
      @labelsGain _ ((Y k).values hB (hY k)) _ _ L d _ _ a b J h
        (condRoot (Y k).toGroup (withMatter (hypercubicTorus L d) f)) +
          (b * Fintype.card (Square L d) + h * Fintype.card (Link L d)) * δ := by
  have hBm := hB.isOpen.measurableSet
  set N := ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) with hN
  set F := withMatter (hypercubicTorus L d) f
  have hFm : Measurable F := measurable_withMatter hf
  have hNF : ∫⁻ U, F U ^ 2 ∂(Measure.pi fun _ ↦ μ) = N := lintegral_sq_withMatter μ hf
  have hδ1 : ENNReal.ofReal δ ≠ 0 := (ENNReal.ofReal_pos.2 hδ0).ne'
  have hv : ∀ {r : ℕ} (i : Fin r), Continuous fun v : Fin r → G ↦ v i := fun i ↦ continuous_apply i
  have h1 : ∀ᶠ k in atTop, ∀ p : Square L d, _ := eventually_all.2 fun p ↦
    hfine hFm (hNF ▸ hNt) (fun i : Fin 4 ↦ (.inl ((squares L d).link p i) :
      Link L d ⊕ (Fin d → ZMod L))) (A := {v | v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹ ∈ B})
      (hB.isOpen.preimage ((((hv 0).mul (hv 1)).mul (hv 2).inv).mul (hv 3).inv)) hδ1
  have h2 : ∀ᶠ k in atTop, ∀ e : Link L d, _ := eventually_all.2 fun e ↦
    hfine hFm (hNF ▸ hNt) (![.inl e, .inr ((squares L d).src e), .inr ((squares L d).dst e)] :
      Fin 3 → Link L d ⊕ (Fin d → ZMod L)) (A := {v | v 0 * v 2 * (v 1)⁻¹ ∈ B})
      (hB.isOpen.preimage (((hv 0).mul (hv 2)).mul (hv 1).inv)) hδ1
  filter_upwards [h1, h2] with k h1 h2
  let := (Y k).values hB (hY k)
  set g := condRoot (Y k).toGroup F with hg
  have hκ : Measurable (Y k).toGroup := .of_discrete
  have hNg : ∫⁻ x, g x ^ 2 ∂(Measure.pi fun _ ↦ uniform (Y k).X) = N :=
    (lintegral_sq_condRoot hκ (Y k).bind_toGroup hFm).trans hNF
  have hgd : Measurable g := .of_discrete
  refine le_trans (b := totalGain a b J h (fun e ↦ updateGain (uniform (Y k).X) (.inl e) g)
    (fun p ↦ ∫⁻ x in {x | (squares L d).Flat p x}, g x ^ 2
      ∂(Measure.pi fun _ ↦ uniform (Y k).X) + ENNReal.ofReal δ)
    (fun v ↦ updateGain (uniform (Y k).X) (.inr v) g)
    fun e ↦ ∫⁻ x in {x | (squares L d).Aligned e x}, g x ^ 2
      ∂(Measure.pi fun _ ↦ uniform (Y k).X) + ENNReal.ofReal δ) ?_
    (totalGain_add_le hb hh _ _ _ _ hδ0.le)
  refine totalGain_mono ha hb hJ hh (fun e ↦ ?_) (fun p ↦ ?_) (fun v ↦ ?_) (fun e ↦ ?_)
    (N := N + ENNReal.ofReal δ) (ENNReal.add_ne_top.2 ⟨hNt, ENNReal.ofReal_ne_top⟩)
    (fun e ↦ ?_) (fun p ↦ ?_) (fun v ↦ ?_) (fun e ↦ ?_)
  · rw [← updateGain_link_withMatter (Λ := hypercubicTorus L d) μ hf e]
    exact updateGain_le hκ (Y k).bind_toGroup hFm _
  · refine (setLIntegral_sq_withMatter (Λ := hypercubicTorus L d) μ hf (measurable_holonomy _ hBm)
      (measurableSet_flatConfigs hBm p) fun φ W ↦ (dress_mem_flatConfigs hB p φ W).2).trans ?_
    have h8 : flatConfigs B p = {U : Link L d ⊕ (Fin d → ZMod L) → G |
        (U ∘ fun i : Fin 4 ↦ .inl ((squares L d).link p i)) ∈
          {v : Fin 4 → G | v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹ ∈ B}} := by
      ext U
      rw [flatConfigs, Set.mem_ofPred_eq, holonomy_eq]
      rfl
    have h9 : {x | (squares L d).Flat p x} = {x : Link L d ⊕ (Fin d → ZMod L) → (Y k).X |
        ∀ v : Fin 4 → G, (∀ i, v i ∈ (Y k).s (x (.inl ((squares L d).link p i)))) →
          v ∈ {v : Fin 4 → G | v 0 * v 1 * (v 2)⁻¹ * (v 3)⁻¹ ∈ B}} := by
      ext x
      refine ⟨fun hx v hv ↦ hx _ (hv 0) _ (hv 1) _ (hv 2) _ (hv 3),
        fun hx g₁ h₁ g₂ h₂ g₃ h₃ g₄ h₄ ↦ hx ![g₁, g₂, g₃, g₄] fun i ↦ ?_⟩
      fin_cases i
      exacts [h₁, h₂, h₃, h₄]
    rw [h8, h9]
    exact h1 p
  · rw [← updateGain_vertex_withMatter μ hf v]
    exact updateGain_le hκ (Y k).bind_toGroup hFm _
  · refine (setLIntegral_sq_withMatter (Λ := hypercubicTorus L d) μ hf (measurable_pi_apply e hBm)
      (measurableSet_alignedConfigs hBm e) fun φ W ↦
        (dress_mem_alignedConfigs hB e φ W).2).trans ?_
    have h9 : {x | (squares L d).Aligned e x} = {x : Link L d ⊕ (Fin d → ZMod L) → (Y k).X |
        ∀ v : Fin 3 → G, (∀ i, v i ∈ (Y k).s (x ((![.inl e, .inr ((squares L d).src e),
          .inr ((squares L d).dst e)] : Fin 3 → Link L d ⊕ (Fin d → ZMod L)) i))) →
            v ∈ {v : Fin 3 → G | v 0 * v 2 * (v 1)⁻¹ ∈ B}} := by
      ext x
      refine ⟨fun hx v hv ↦ hx _ (hv 0) _ (hv 1) _ (hv 2),
        fun hx g h₁ m h₂ n h₃ ↦ hx ![g, m, n] fun i ↦ ?_⟩
      fin_cases i
      exacts [h₁, h₂, h₃]
    rw [h9]
    exact h2 e
  · exact ((updateGain_le_lintegral_sq hgd _).trans_eq hNg).trans le_self_add
  · exact add_le_add_left ((setLIntegral_le_lintegral _ _).trans_eq hNg) _
  · exact ((updateGain_le_lintegral_sq hgd _).trans_eq hNg).trans le_self_add
  · exact add_le_add_left ((setLIntegral_le_lintegral _ _).trans_eq hNg) _

/-! ### The two inequalities -/

/-- **The labels bound the energy of the compact group from above.** -/
theorem lowestDensityEnergy_le_labels (hν : IsClassDensity μ ν) (hB : IsBall B) (Y : Labels μ)
    (hY : Y.IsNear B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {l : ℝ}
    {φ : (Link L d ⊕ (Fin d → ZMod L) → Y.X) → ℝ} (hpos : ∀ x, 0 ≤ φ x) (hne : ∃ x, φ x ≠ 0)
    (hl : l * ∑ x, φ x ^ 2 ≤
      ∑ x, φ x * @labelOp _ (Y.values hB hY) _ L d _ _ (Y.kernel ν) a b J h φ x) :
    lowestDensityEnergy μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b J h ≤
      torusWeight L d a b J h - l := by
  let := Y.values hB hY
  have hBm := hB.isOpen.measurableSet
  set f : (Link L d ⊕ (Fin d → ZMod L) → Y.X) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x) with hf
  have hfm : Measurable f := .of_discrete
  set F := condRoot Y.toLabels f with hF
  have hFm : Measurable F := measurable_condRoot Y.measurable_toLabels hfm
  set u := undress (Λ := hypercubicTorus L d) μ F with hu
  have hum : Measurable u := measurable_undress μ hFm
  set N := ∫⁻ x, f x ^ 2 ∂Measure.pi fun _ ↦ uniform Y.X with hN
  have hNt : N ≠ ∞ := lintegral_finite_ne_top φ
  have hNu : ∫⁻ W, u W ^ 2 ∂(Measure.pi fun _ ↦ μ) = N :=
    (lintegral_sq_undress μ hFm).trans
      (lintegral_sq_condRoot Y.measurable_toLabels Y.bind_toLabels hfm)
  have hNr : N.toReal = configWeight (Link L d ⊕ (Fin d → ZMod L)) Y.X * ∑ x, φ x ^ 2 :=
    toReal_lintegral_sq hpos
  have hN0 : 0 < N.toReal := by
    obtain ⟨x, hx⟩ := hne
    rw [hNr]
    exact mul_pos configWeight_pos (sum_pos' (fun x _ ↦ sq_nonneg _) ⟨x, mem_univ _, by positivity⟩)
  have hgain : l * N.toReal ≤ labelsDensityGain (Y.density ν) a b J h f := by
    rw [hf, labelsDensityGain_eq (fun x y ↦ Y.density_ne_top hν x y) hpos, hNr, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl configWeight_pos.le
  have hlink : ∀ e : Link L d, (densityGain (uniform Y.X) (Y.density ν) (.inl e) f).toReal ≤
      (linkDensityGain μ ν e u).toReal := fun e ↦ by
    refine ENNReal.toReal_mono (ne_top_of_le_ne_top (hNu ▸ hNt) (linkDensityGain_le μ hν e hum)) ?_
    exact (densityGain_lift_le Y.isCoupled hν.isDensity.measurable _ hfm).trans
      (densityGain_link_le μ hν hFm e)
  have hcomp : labelsDensityGain (Y.density ν) a b J h f ≤
      densityLinksGain μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b J h u := by
    rw [densityLinksGain_eq, labelsDensityGain]
    exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun e _ ↦ hlink e) ha)
      (labelsGain_le_linksGain hB Y hY le_rfl hb hJ hh hNt)
  have h1 := lowestDensityEnergy_mul_le (Λ := hypercubicTorus L d)
    (plaq := hypercubicSquares L d) hν hBm ha hb hJ hh hum (by rw [hNu]; exact hNt)
  rw [hNu] at h1
  refine le_of_mul_le_mul_right ?_ hN0
  rw [sub_mul]
  exact h1.trans (sub_le_sub_left (hgain.trans hcomp) _)

/-- The same for a positive eigenvector. -/
theorem lowestDensityEnergy_le_labels_of_isTop (hν : IsClassDensity μ ν) (hB : IsBall B)
    (Y : Labels μ) (hY : Y.IsNear B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {l : ℝ}
    {φ : (Link L d ⊕ (Fin d → ZMod L) → Y.X) → ℝ}
    (hφ : KernelRates.IsTop (Squares.rate a J) (squareKernels L d (Y.kernel ν))
      (@labelPot _ (Y.values hB hY) L d _ _ b h) l φ) :
    lowestDensityEnergy μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b J h ≤
      torusWeight L d a b J h - l := by
  let := Y.values hB hY
  refine lowestDensityEnergy_le_labels hν hB Y hY ha hb hJ hh (fun x ↦ (hφ.pos x).le)
    ⟨fun _ ↦ Y.one, (hφ.pos _).ne'⟩ (le_of_eq ?_)
  rw [mul_sum]
  exact sum_congr rfl fun x _ ↦ by rw [labelOp, hφ.op_eq]; ring

/-- **The energy for fine labels** is at most that of the compact group, up to `ε`. -/
theorem eventually_density_labels_le (hν : IsClassDensity μ ν) (hB : IsBall B) {Y : ℕ → Labels μ}
    (hY : ∀ k, (Y k).IsNear B) (hfine : IsFine Y) (hdfine : IsDensityFine Y ν) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ l : ℝ, (∀ φ : (Link L d ⊕ (Fin d → ZMod L) → (Y k).X) → ℝ, (∀ x, 0 ≤ φ x) →
      ∑ x, φ x * @labelOp _ ((Y k).values hB (hY k)) _ L d _ _ ((Y k).kernel ν) a b J h φ x ≤
        l * ∑ x, φ x ^ 2) → torusWeight L d a b J h -
          lowestDensityEnergy μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b J h - ε ≤
            l := by
  have hBm := hB.isOpen.measurableSet
  obtain ⟨f, hf, hN0, hNt, hge⟩ := exists_densityLinksGain_ge (Λ := hypercubicTorus L d)
    (plaq := hypercubicSquares L d) hν hBm ha hb hJ hh (half_pos hε)
  set N := ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) with hN
  set F := withMatter (hypercubicTorus L d) f with hF
  have hFm : Measurable F := measurable_withMatter hf
  have hNF : ∫⁻ U, F U ^ 2 ∂(Measure.pi fun _ ↦ μ) = N := lintegral_sq_withMatter μ hf
  have hNr : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
  set C : ℝ := a * Fintype.card (Link L d) +
    (b * Fintype.card (Square L d) + h * Fintype.card (Link L d)) + 1 with hC
  have hC0 : 0 < C := by positivity
  set δ : ℝ := ε / 2 * N.toReal / C with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [eventually_linksGain_le hB hY hfine le_rfl hb hJ hh hf hNt hδ0,
    hdfine hFm (hNF ▸ hNt) (ENNReal.ofReal_pos.2 hδ0).ne'] with k h1 h2 l hl
  let := (Y k).values hB (hY k)
  set g := condRoot (Y k).toGroup F with hg
  have hNg : ∫⁻ x, g x ^ 2 ∂(Measure.pi fun _ ↦ uniform (Y k).X) = N :=
    (lintegral_sq_condRoot .of_discrete (Y k).bind_toGroup hFm).trans hNF
  have hgt : ∀ x, g x ≠ ∞ := ne_top_of_lintegral_sq (hNg ▸ hNt)
  have h3 : labelsDensityGain ((Y k).density ν) a b J h g ≤ l * N.toReal := by
    have h4 : g = fun x ↦ ENNReal.ofReal (g x).toReal :=
      funext fun x ↦ (ENNReal.ofReal_toReal (hgt x)).symm
    have h5 : ∀ x, 0 ≤ (g x).toReal := fun x ↦ ENNReal.toReal_nonneg
    rw [← hNg, h4, labelsDensityGain_eq (fun x y ↦ (Y k).density_ne_top hν x y) h5,
      toReal_lintegral_sq h5, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hl _ h5) configWeight_pos.le
  have hw : ∀ e : Link L d, (linkDensityGain μ ν e f).toReal ≤
      (densityGain (uniform (Y k).X) ((Y k).density ν) (.inl e) g).toReal + δ := fun e ↦ by
    have h4 := h2 (.inl e)
    rw [densityGain_link_withMatter μ hν hf e] at h4
    have h5 : densityGain (uniform (Y k).X) ((Y k).density ν) (.inl e) g ≠ ∞ := by
      refine ne_top_of_le_ne_top (hNg ▸ hNt)
        ((densityGain_lift_le (Y k).isCoupled hν.isDensity.measurable _ .of_discrete).trans
          ((densityGain_link_le (Λ := hypercubicTorus L d) μ hν
            (measurable_condRoot (Y k).measurable_toLabels .of_discrete) e).trans
              ((linkDensityGain_le μ hν e (measurable_undress μ (measurable_condRoot
                (Y k).measurable_toLabels .of_discrete))).trans (le_of_eq ?_))))
      exact (lintegral_sq_undress μ (measurable_condRoot (Y k).measurable_toLabels
        .of_discrete)).trans (lintegral_sq_condRoot (Y k).measurable_toLabels (Y k).bind_toLabels
          .of_discrete)
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h5, ENNReal.ofReal_ne_top⟩) h4).trans ?_
    exact ENNReal.toReal_add_le.trans_eq (by rw [ENNReal.toReal_ofReal hδ0.le])
  have h4 := mul_le_mul_of_nonneg_left (sum_le_sum fun e (_ : e ∈ univ) ↦ hw e) ha
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at h4
  have h5 : (a * Fintype.card (Link L d) +
      (b * Fintype.card (Square L d) + h * Fintype.card (Link L d))) * δ ≤ ε / 2 * N.toReal := by
    rw [hδ, mul_div_assoc', div_le_iff₀ hC0, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine le_of_mul_le_mul_right ?_ hNr
  rw [densityLinksGain_eq] at hge
  rw [labelsDensityGain] at h3
  rw [torusWeight]
  nlinarith

/-- The same for a positive eigenvector. -/
theorem eventually_density_labels_le_of_isTop (hν : IsClassDensity μ ν) (hB : IsBall B)
    {Y : ℕ → Labels μ} (hY : ∀ k, (Y k).IsNear B) (hfine : IsFine Y) (hdfine : IsDensityFine Y ν)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (l : ℝ) (φ : (Link L d ⊕ (Fin d → ZMod L) → (Y k).X) → ℝ),
      KernelRates.IsTop (Squares.rate a J) (squareKernels L d ((Y k).kernel ν))
        (@labelPot _ ((Y k).values hB (hY k)) L d _ _ b h) l φ → torusWeight L d a b J h -
          lowestDensityEnergy μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b J h - ε ≤
            l := by
  filter_upwards [eventually_density_labels_le (L := L) (d := d) hν hB hY hfine hdfine ha hb hJ hh
    hε] with k hk l φ hφ
  refine hk l fun f _ ↦ hφ.sum_mul_op_le ?_ ?_ ?_ f
  · rintro (e | v)
    exacts [ha, hJ]
  · rintro (e | v) x y
    exacts [(Y k).kernel_symm hν x y, rfl]
  · rintro (e | v) x y
    exacts [(Y k).kernel_nonneg x y, by simp [squareKernels]]

end LGT.CompactGroup

end
