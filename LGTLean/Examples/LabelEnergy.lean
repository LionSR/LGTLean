/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CircleJump
import LGTLean.Gauge.Lattices.HypercubicCells
import LGTLean.Models.PureGauge.CompactGain
import LGTLean.Models.PureGauge.LabelKernels

/-!
# The lowest energy of a compact group and of finitely many labels

Let `G` be a compact group with a countable base, `B ⊆ G` an open set that contains `1` and is
invariant under conjugation and inversion, and `E₀` the infimum of the energy in two fields on the
torus `(ℤ/L)^d` (`LGT.CompactGroup.lowestEnergy`). Replace the elements of `G` on the links and
vertices by finitely many labels (`LGT.CompactGroup.Labels`), and let `l` be the largest eigenvalue
of the operator with the rates `a` and `J` and the weights `b` and `h` of the satisfied conditions
(`LGT.CompactGroup.labelPot`). Let `W` be the sum of all couplings.

* `LGT.CompactGroup.lowestEnergy_le_labels`: **`E₀ ≤ W - l`** for all labels.
* `LGT.CompactGroup.eventually_labels_le`: **`W - l ≤ E₀ + ε` for labels that are fine enough.**

So the energy of the compact group on a fixed torus is the limit of the energies of systems with
finitely many values. The labels do not form a group. The rate of the convergence depends on the
torus.
-/

open MeasureTheory Finset Function Filter
open scoped ENNReal Topology

noncomputable section

namespace LGT.CompactGroup

open Hypercubic

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} {B : Set G}

/-- The values of the links and vertices for a system of labels. -/
@[reducible]
def Labels.values (Y : Labels μ) (hB : IsBall B) (hY : Y.IsNear B) : SquareValues Y.X :=
  Y.squareValues B hB.conj hB.inv hY.flat hY.aligned

/-- The weights of the satisfied conditions. -/
def labelPot {X : Type*} [SquareValues X] (L d : ℕ) [Fact (1 < L)] [NeZero L] (b h : ℝ)
    (U : Link L d ⊕ (Fin d → ZMod L) → X) : ℝ :=
  b * CircleLaw.count (squares L d).Flat U + h * CircleLaw.count (squares L d).Aligned U

section Finite

variable {X : Type} [SquareValues X] [Fintype X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
  {L d : ℕ} [Fact (1 < L)] [NeZero L] {a b J h : ℝ}

/-- The gain of a function of the labels. -/
def labelsGain (a b J h : ℝ) (f : (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ≥0∞) : ℝ :=
  totalGain a b J h (fun e ↦ updateGain (uniform X) (.inl e) f)
    (fun p ↦ ∫⁻ x in {x | (squares L d).Flat p x}, f x ^ 2 ∂Measure.pi fun _ ↦ uniform X)
    (fun v ↦ updateGain (uniform X) (.inr v) f)
    fun e ↦ ∫⁻ x in {x | (squares L d).Aligned e x}, f x ^ 2 ∂Measure.pi fun _ ↦ uniform X

/-- **The gain is the quadratic form of the operator.** -/
theorem labelsGain_eq {f : (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ} (hf : ∀ x, 0 ≤ f x) :
    labelsGain a b J h (fun x ↦ ENNReal.ofReal (f x)) =
      configWeight (Link L d ⊕ (Fin d → ZMod L)) X *
        ∑ x, f x * VariableRates.op (Squares.rate a J) (labelPot L d b h) f x := by
  classical
  have h1 : ∀ {ι : Type} [Fintype ι] (Q : ι → (Link L d ⊕ (Fin d → ZMod L) → X) → Prop)
      [∀ i, DecidablePred (Q i)], ∑ i, ∑ x, (if Q i x then f x ^ 2 else 0) =
        ∑ x, CircleLaw.count Q x * f x ^ 2 := fun Q _ ↦ by
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [CircleLaw.count, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases h : Q i x <;> simp [h]
  rw [labelsGain, totalGain]
  simp only [toReal_updateGain hf, toReal_setLIntegral_sq hf, ← mul_sum]
  have h2 := h1 (squares L d).Flat
  have h3 := h1 (squares L d).Aligned
  simp only [Set.mem_ofPred_eq]
  rw [h2, h3]
  simp only [VariableRates.op, Fintype.sum_sum_type, Squares.rate, Sum.elim_inl, Sum.elim_inr,
    labelPot, mul_add, sum_add_distrib]
  have h4 : ∀ {ι : Type} [Fintype ι] (c : ℝ) (g : ι → (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ),
      ∑ x, f x * ∑ i, c * g i x = c * ∑ i, ∑ x, f x * g i x := fun c g ↦ by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [h4, h4]
  have h5 : ∀ (c : ℝ) (g : (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ),
      ∑ x, f x * ((c * g x) * f x) = c * ∑ x, g x * f x ^ 2 := fun c g ↦ by
    rw [mul_sum]
    exact sum_congr rfl fun x _ ↦ by ring
  simp only [add_mul, mul_add, sum_add_distrib, h5]
  ring

end Finite

/-! ### The conditions -/

section Conditions

variable {L d : ℕ} [Fact (1 < L)] [NeZero L]

/-- The holonomy of a plaquette is in `B`. -/
def flatConfigs (B : Set G) (p : Square L d) : Set (Link L d ⊕ (Fin d → ZMod L) → G) :=
  {U | (hypercubicSquares L d p).2.holonomy (fun e ↦ U (.inl e)) ∈ B}

/-- A link is nearly aligned with the matter variables at its ends. -/
def alignedConfigs (B : Set G) (e : Link L d) : Set (Link L d ⊕ (Fin d → ZMod L) → G) :=
  {U | U (.inl e) * U (.inr ((hypercubicTorus L d).dst e)) *
    (U (.inr ((hypercubicTorus L d).src e)))⁻¹ ∈ B}

theorem holonomy_eq (p : Square L d) (U : Link L d → G) :
    (hypercubicSquares L d p).2.holonomy U = U ((squares L d).link p 0) *
      U ((squares L d).link p 1) * (U ((squares L d).link p 2))⁻¹ *
        (U ((squares L d).link p 3))⁻¹ := by
  change (hypercubicPlaquette p.1 p.2.val.1 p.2.val.2).holonomy _ = _
  rw [holonomy_hypercubicPlaquette]
  rfl

theorem measurableSet_flatConfigs (hB : MeasurableSet B) (p : Square L d) :
    MeasurableSet (flatConfigs B p) := by
  have h1 : Measurable fun (U : Link L d ⊕ (Fin d → ZMod L) → G) (e : Link L d) ↦ U (.inl e) :=
    measurable_pi_iff.2 fun e ↦ measurable_pi_apply (Sum.inl e)
  exact ((measurable_holonomy (hypercubicSquares L d p).2).comp h1) hB

theorem measurableSet_alignedConfigs (hB : MeasurableSet B) (e : Link L d) :
    MeasurableSet (alignedConfigs B e) := by
  have h1 : ∀ i, Measurable fun U : Link L d ⊕ (Fin d → ZMod L) → G ↦ U i := measurable_pi_apply
  exact (((h1 _).mul (h1 _)).mul (h1 _).inv) hB

theorem dress_mem_flatConfigs (hB : IsBall B) (p : Square L d) (φ : (Fin d → ZMod L) → G)
    (W : Link L d → G) : dress (hypercubicTorus L d) φ W ∈ flatConfigs B p ↔
      (hypercubicSquares L d p).2.holonomy W ∈ B := by
  have h1 : dress (hypercubicTorus L d) φ W ∈ flatConfigs B p ↔
      φ (hypercubicSquares L d p).1 * (hypercubicSquares L d p).2.holonomy W *
        (φ (hypercubicSquares L d p).1)⁻¹ ∈ B := by
    rw [← GroupElement.holonomy_gaugeAct]
    rfl
  rw [h1]
  refine ⟨fun h ↦ ?_, hB.conj _ _⟩
  have h2 := hB.conj (φ (hypercubicSquares L d p).1)⁻¹ _ h
  convert h2 using 1
  group

theorem dress_mem_alignedConfigs (hB : IsBall B) (e : Link L d) (φ : (Fin d → ZMod L) → G)
    (W : Link L d → G) :
    dress (hypercubicTorus L d) φ W ∈ alignedConfigs B e ↔ W e ∈ B := by
  have h1 : dress (hypercubicTorus L d) φ W ∈ alignedConfigs B e ↔
      φ ((hypercubicTorus L d).src e) * W e * (φ ((hypercubicTorus L d).src e))⁻¹ ∈ B := by
    change φ ((hypercubicTorus L d).src e) * W e * (φ ((hypercubicTorus L d).dst e))⁻¹ *
      φ ((hypercubicTorus L d).dst e) * (φ ((hypercubicTorus L d).src e))⁻¹ ∈ B ↔ _
    rw [inv_mul_cancel_right]
  rw [h1]
  refine ⟨fun h ↦ ?_, hB.conj _ _⟩
  have h2 := hB.conj (φ ((hypercubicTorus L d).src e))⁻¹ _ h
  convert h2 using 1
  group

end Conditions

/-! ### The two inequalities -/

section Compare

variable [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {d L : ℕ} [Fact (1 < L)] [NeZero L]
  {a b J h : ℝ}

/-- The sum of the couplings of all terms. -/
def torusWeight (L d : ℕ) [NeZero L] (a b J h : ℝ) : ℝ :=
  totalWeight (Fin d → ZMod L) (Link L d) (Square L d) a b J h

theorem lintegral_finite_ne_top {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] (f : (I → X) → ℝ) :
    ∫⁻ x, ENNReal.ofReal (f x) ^ 2 ∂(Measure.pi fun _ ↦ uniform X) ≠ ∞ := by
  rw [lintegral_fintype]
  exact ENNReal.sum_ne_top.2 fun x _ ↦ ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (measure_ne_top _ _)

/-- **The labels bound the energy of the compact group from above.** -/
theorem lowestEnergy_le_labels (hB : IsBall B) (Y : Labels μ) (hY : Y.IsNear B) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {l : ℝ}
    {φ : (Link L d ⊕ (Fin d → ZMod L) → Y.X) → ℝ}
    (hφ : VariableRates.IsTop (Squares.rate a J) (@labelPot _ (Y.values hB hY) L d _ _ b h) l φ) :
    lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B ⊤ a b J h ≤
      torusWeight L d a b J h - l := by
  let := Y.values hB hY
  have hBm := hB.isOpen.measurableSet
  set f : (Link L d ⊕ (Fin d → ZMod L) → Y.X) → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x) with hf
  have hfm : Measurable f := .of_discrete
  set F := condRoot Y.toLabels f
  have hFm : Measurable F := measurable_condRoot Y.measurable_toLabels hfm
  set u := undress (Λ := hypercubicTorus L d) μ F
  have hum : Measurable u := measurable_undress μ hFm
  set N := ∫⁻ x, f x ^ 2 ∂Measure.pi fun _ ↦ uniform Y.X with hN
  have hNt : N ≠ ∞ := lintegral_finite_ne_top φ
  have hNu : ∫⁻ W, u W ^ 2 ∂(Measure.pi fun _ ↦ μ) = N :=
    (lintegral_sq_undress μ hFm).trans
      (lintegral_sq_condRoot Y.measurable_toLabels Y.bind_toLabels hfm)
  have hpos : ∀ x, 0 ≤ φ x := fun x ↦ (hφ.pos x).le
  have hNr : N.toReal = configWeight (Link L d ⊕ (Fin d → ZMod L)) Y.X * ∑ x, φ x ^ 2 :=
    toReal_lintegral_sq hpos
  have hN0 : 0 < N.toReal := by
    rw [hNr]
    exact mul_pos configWeight_pos (sum_pos (fun x _ ↦ pow_pos (hφ.pos x) 2) univ_nonempty)
  have hgain : labelsGain a b J h f = l * N.toReal := by
    have h1 : ∑ x, φ x * VariableRates.op (Squares.rate a J) (labelPot L d b h) φ x =
        l * ∑ x, φ x ^ 2 := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ ↦ by rw [hφ.op_eq]; ring
    rw [hf, labelsGain_eq hpos, hNr, h1, mul_left_comm]
  have hcomp : labelsGain a b J h f ≤
      linksGain μ (hypercubicTorus L d) (hypercubicSquares L d) B a b J h u := by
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
  have h1 := lowestEnergy_mul_le (Λ := hypercubicTorus L d) (plaq := hypercubicSquares L d)
    hBm ha hb hJ hh hum (by rw [hNu]; exact hNt)
  rw [hNu] at h1
  rw [hgain] at hcomp
  refine le_of_mul_le_mul_right ?_ hN0
  rw [sub_mul]
  exact h1.trans (sub_le_sub_left hcomp _)

theorem totalGain_add_le {P V E : Type*} [Fintype P] [Fintype V] [Fintype E] (hb : 0 ≤ b)
    (hh : 0 ≤ h) (l : E → ℝ≥0∞) (p : P → ℝ≥0∞) (v : V → ℝ≥0∞) (m : E → ℝ≥0∞) {δ : ℝ} (hδ : 0 ≤ δ) :
    totalGain a b J h l (fun q ↦ p q + ENNReal.ofReal δ) v (fun e ↦ m e + ENNReal.ofReal δ) ≤
      totalGain a b J h l p v m + (b * Fintype.card P + h * Fintype.card E) * δ := by
  have H : ∀ x : ℝ≥0∞, (x + ENNReal.ofReal δ).toReal ≤ x.toReal + δ := fun x ↦
    ENNReal.toReal_add_le.trans_eq (by rw [ENNReal.toReal_ofReal hδ])
  have h1 : ∑ q, (p q + ENNReal.ofReal δ).toReal ≤ ∑ q, (p q).toReal + Fintype.card P * δ :=
    (sum_le_sum fun q _ ↦ H _).trans_eq (by simp [sum_add_distrib])
  have h2 : ∑ e, (m e + ENNReal.ofReal δ).toReal ≤ ∑ e, (m e).toReal + Fintype.card E * δ :=
    (sum_le_sum fun q _ ↦ H _).trans_eq (by simp [sum_add_distrib])
  unfold totalGain
  nlinarith [mul_le_mul_of_nonneg_left h1 hb, mul_le_mul_of_nonneg_left h2 hh]

/-- The values of a square-integrable function on a finite set. -/
theorem ne_top_of_lintegral_sq {I X : Type*} [Fintype I] [DecidableEq I] [Fintype X] [Nonempty X]
    [MeasurableSpace X] [DiscreteMeasurableSpace X] {f : (I → X) → ℝ≥0∞}
    (hf : ∫⁻ x, f x ^ 2 ∂(Measure.pi fun _ ↦ uniform X) ≠ ∞) (x : I → X) : f x ≠ ∞ := fun h ↦ by
  have h0 : ((Fintype.card X : ℝ≥0∞)⁻¹) ^ Fintype.card I ≠ 0 :=
    pow_ne_zero _ (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  rw [lintegral_pi_uniform] at hf
  refine hf (ENNReal.mul_eq_top.2 (.inl ⟨h0, ENNReal.sum_eq_top.2 ⟨x, mem_univ _, ?_⟩⟩))
  rw [h]
  rfl

/-- The gain of a function of the labels is at most that of the eigenvector. -/
theorem labelsGain_le {X : Type} [SquareValues X] [Fintype X] [MeasurableSpace X]
    [DiscreteMeasurableSpace X] (ha : 0 ≤ a) (hJ : 0 ≤ J) {l : ℝ}
    {φ : (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ}
    (hφ : VariableRates.IsTop (Squares.rate a J) (labelPot L d b h) l φ)
    {f : (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ≥0∞}
    (hf : ∫⁻ x, f x ^ 2 ∂(Measure.pi fun _ ↦ uniform X) ≠ ∞) :
    labelsGain a b J h f ≤ l * (∫⁻ x, f x ^ 2 ∂Measure.pi fun _ ↦ uniform X).toReal := by
  have h1 : f = fun x ↦ ENNReal.ofReal (f x).toReal :=
    funext fun x ↦ (ENNReal.ofReal_toReal (ne_top_of_lintegral_sq hf x)).symm
  have h2 : ∀ x, 0 ≤ (f x).toReal := fun x ↦ ENNReal.toReal_nonneg
  rw [h1, labelsGain_eq h2, toReal_lintegral_sq h2, mul_left_comm]
  refine mul_le_mul_of_nonneg_left (hφ.sum_mul_op_le (fun u ↦ ?_) _) configWeight_pos.le
  rcases u with e | v
  exacts [ha, hJ]

/-- **The energy for fine labels** is at most that of the compact group, up to `ε`. -/
theorem eventually_labels_le (hB : IsBall B) {Y : ℕ → Labels μ} (hY : ∀ k, (Y k).IsNear B)
    (hfine : IsFine Y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ (l : ℝ) (φ : (Link L d ⊕ (Fin d → ZMod L) → (Y k).X) → ℝ),
      VariableRates.IsTop (Squares.rate a J)
          (@labelPot _ ((Y k).values hB (hY k)) L d _ _ b h) l φ →
        torusWeight L d a b J h -
          lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B ⊤ a b J h - ε ≤ l := by
  have hBm := hB.isOpen.measurableSet
  obtain ⟨f, hf, hN0, hNt, hge⟩ := exists_linksGain_ge (μ := μ) (Λ := hypercubicTorus L d)
    (plaq := hypercubicSquares L d) hBm ha hb hJ hh (half_pos hε)
  set N := ∫⁻ U, f U ^ 2 ∂(Measure.pi fun _ ↦ μ) with hN
  set F := withMatter (hypercubicTorus L d) f
  have hFm : Measurable F := measurable_withMatter hf
  have hNF : ∫⁻ U, F U ^ 2 ∂(Measure.pi fun _ ↦ μ) = N := lintegral_sq_withMatter μ hf
  have hNr : 0 < N.toReal := ENNReal.toReal_pos hN0 hNt
  set C : ℝ := b * Fintype.card (Square L d) + h * Fintype.card (Link L d) + 1 with hC
  have hC0 : 0 < C := by positivity
  set δ : ℝ := ε / 2 * N.toReal / C with hδ
  have hδ0 : 0 < δ := by positivity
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
  filter_upwards [h1, h2] with k h1 h2 l φ hφ
  let := (Y k).values hB (hY k)
  set g := condRoot (Y k).toGroup F with hg
  have hκ : Measurable (Y k).toGroup := .of_discrete
  have hNg : ∫⁻ x, g x ^ 2 ∂(Measure.pi fun _ ↦ uniform (Y k).X) = N :=
    (lintegral_sq_condRoot hκ (Y k).bind_toGroup hFm).trans hNF
  have h3 := labelsGain_le ha hJ hφ (hNg ▸ hNt)
  rw [hNg] at h3
  have h4 : linksGain μ (hypercubicTorus L d) (hypercubicSquares L d) B a b J h f ≤
      labelsGain a b J h g + (b * Fintype.card (Square L d) + h * Fintype.card (Link L d)) * δ := by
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
  have h5 : (b * Fintype.card (Square L d) + h * Fintype.card (Link L d)) * δ ≤
      ε / 2 * N.toReal := by
    rw [hδ, mul_div_assoc', div_le_iff₀ hC0, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine le_of_mul_le_mul_right ?_ hNr
  rw [torusWeight]
  have h6 := hge.trans (h4.trans (add_le_add h3 h5))
  nlinarith

end Compare

end LGT.CompactGroup

end
