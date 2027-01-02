/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactLimits
import LGTLean.Examples.DensityLabelEnergy
import LGTLean.Models.PureGauge.DensityBounds
import LGTLean.Net.TileLimit

/-!
# The energy per vertex with the electric energy `1 - ν*`

Let `G` be a compact group with a countable base, `ν ≤ n` a class density
(`LGT.CompactGroup.IsClassDensity`), and `B ⊆ G` an open set with `1` that is invariant under
conjugation and inversion. The lowest energy in two fields on the torus `(ℤ/L)^d`, with the electric
energy `a (1 - ν*)` for every link, is `LGT.CompactGroup.lowestDensityEnergy`.

* `LGT.CompactGroup.exists_classEnergyDensity`: **the lowest energy per vertex has a limit `e` for
  `L → ∞`.**
* `LGT.CompactGroup.IsClassEnergyDensity.bounds`: `(1 - 2 √(n μ(B))) m ≤ e ≤ m`, `m` the least of
  the energies of the three states (`LGT.Hypercubic.leastOfThree`).
* `LGT.CompactGroup.tendsto_mixed_limits`: **`e` is the limit of the energies per vertex of systems
  with finitely many labels** and a stochastic matrix for the new values of the links.

The matrix of `ν` for the labels may have entries `0`. To have positive eigenvectors take
`(1 - δ) K + δ / |X|` in its place (`LGT.CompactGroup.Labels.mixed`), with `δ → 0`. This changes the
energy per vertex by at most `a d δ`.
-/

open MeasureTheory Finset Function Filter
open scoped ENNReal Topology

noncomputable section

namespace LGT.CompactGroup

open Hypercubic GroupElement

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-! ### A matrix with positive entries -/

section Mixed

variable {μ : Measure G} (Y : Labels μ) {ν : G → ℝ≥0∞}

/-- The stochastic matrix of the density, with a small part of the uniform one. -/
def Labels.mixed (ν : G → ℝ≥0∞) (δ : ℝ) (x y : Y.X) : ℝ :=
  (1 - δ) * Y.kernel ν x y + δ * (Fintype.card Y.X : ℝ)⁻¹

variable [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {δ : ℝ}

theorem Labels.isStochastic_kernel (hν : IsClassDensity μ ν) : IsStochastic (Y.kernel ν) :=
  ⟨Y.kernel_nonneg, Y.kernel_symm hν, Y.sum_kernel hν⟩

theorem Labels.isStochastic_mixed (hν : IsClassDensity μ ν) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    IsStochastic (Y.mixed ν δ) where
  nonneg x y := add_nonneg (mul_nonneg (sub_nonneg.2 hδ1) (Y.kernel_nonneg x y)) (by positivity)
  symm x y := by rw [mixed, mixed, Y.kernel_symm hν]
  sum_eq x := by
    have hq : (Fintype.card Y.X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [mixed, sum_add_distrib, ← mul_sum, Y.sum_kernel hν, sum_const, card_univ,
      nsmul_eq_mul, mul_inv_cancel₀ hq]
    ring

theorem Labels.mixed_pos (hδ : 0 < δ) (hδ1 : δ ≤ 1) (x y : Y.X) : 0 < Y.mixed ν δ x y :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hδ1) (Y.kernel_nonneg x y))
    (mul_pos hδ (inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)))

theorem Labels.mixed_rev (hν : IsClassDensity μ ν) (x y : Y.X) :
    Y.mixed ν δ (Y.rev x) (Y.rev y) = Y.mixed ν δ x y := by
  rw [mixed, mixed, Y.kernel_rev hν]

theorem Labels.mixed_le {n : ℝ} (hn : 1 ≤ n) (hC : ∀ g, ν g ≤ .ofReal n) (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (x y : Y.X) : Y.mixed ν δ x y ≤ n / Fintype.card Y.X := by
  have h1 := Y.kernel_le ENNReal.ofReal_ne_top hC x y
  rw [ENNReal.toReal_ofReal (zero_le_one.trans hn)] at h1
  have h2 : (Fintype.card Y.X : ℝ)⁻¹ ≤ n / Fintype.card Y.X := by
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (by positivity) hn
  rw [mixed]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hδ1), mul_le_mul_of_nonneg_left h2 hδ]

end Mixed

/-- **The change of the operator**, if a part of the matrix is replaced. -/
theorem abs_labelOp_sub_le {X : Type} [SquareValues X] [Fintype X] {L d : ℕ} [Fact (1 < L)]
    [NeZero L] {a b J h δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) {K : X → X → ℝ} (hK : IsStochastic K)
    {φ : (Link L d ⊕ (Fin d → ZMod L) → X) → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    |∑ x, φ x * labelOp (fun x y ↦ (1 - δ) * K x y + δ * (Fintype.card X : ℝ)⁻¹) a b J h φ x -
      ∑ x, φ x * labelOp K a b J h φ x| ≤ a * δ * Fintype.card (Link L d) * ∑ x, φ x ^ 2 := by
  have hq : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hU : IsStochastic fun _ _ : X ↦ (Fintype.card X : ℝ)⁻¹ :=
    ⟨fun _ _ ↦ by positivity, fun _ _ ↦ rfl, fun _ ↦ by simp [hq]⟩
  have h1 : ∀ (K : X → X → ℝ), ∑ x, φ x * labelOp K a b J h φ x =
      a * ∑ e : Link L d, ∑ x, φ x * KernelRates.mean K (.inl e) φ x +
        ∑ x, φ x * VariableRates.op (Squares.rate 0 J) (labelPot L d b h) φ x := fun K ↦ by
    simp only [labelOp_eq, mul_add, sum_add_distrib, add_left_inj]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [mul_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun e _ ↦ by ring
  have h2 : ∀ (e : Link L d) x, KernelRates.mean (fun x y ↦ (1 - δ) * K x y +
      δ * (Fintype.card X : ℝ)⁻¹) (.inl e) φ x = (1 - δ) * KernelRates.mean K (.inl e) φ x +
        δ * KernelRates.mean (fun _ _ ↦ (Fintype.card X : ℝ)⁻¹) (.inl e) φ x := fun e x ↦ by
    simp only [KernelRates.mean, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  rw [h1, h1, add_sub_add_right_eq_sub, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg ha,
    mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) ha
  have h3 : ∀ e : Link L d, |∑ x, φ x * KernelRates.mean (fun x y ↦ (1 - δ) * K x y +
      δ * (Fintype.card X : ℝ)⁻¹) (.inl e) φ x - ∑ x, φ x * KernelRates.mean K (.inl e) φ x| ≤
        δ * ∑ x, φ x ^ 2 := fun e ↦ by
    have h4 := KernelRates.sum_mul_mean_mem hK.symm hK.nonneg hK.sum_eq
      (.inl e : Link L d ⊕ (Fin d → ZMod L)) hφ
    have h5 := KernelRates.sum_mul_mean_mem hU.symm hU.nonneg hU.sum_eq
      (.inl e : Link L d ⊕ (Fin d → ZMod L)) hφ
    have h6 : ∑ x, φ x * KernelRates.mean (fun x y ↦ (1 - δ) * K x y +
        δ * (Fintype.card X : ℝ)⁻¹) (.inl e) φ x - ∑ x, φ x * KernelRates.mean K (.inl e) φ x =
          δ * (∑ x, φ x * KernelRates.mean (fun _ _ ↦ (Fintype.card X : ℝ)⁻¹) (.inl e) φ x -
            ∑ x, φ x * KernelRates.mean K (.inl e) φ x) := by
      simp only [h2, mul_sub, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun x _ ↦ by ring
    rw [h6, abs_mul, abs_of_nonneg hδ]
    refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) hδ <;> linarith [h4.1, h4.2, h5.1, h5.2]
  refine (sum_le_sum fun e _ ↦ h3 e).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

variable {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {B : Set G}
  {ν : G → ℝ≥0∞} {d : ℕ} {n a b J h : ℝ}

/-- `l` is the eigenvalue with a positive eigenvector, for labels with a mixed matrix. -/
def IsMixedTop (Y : Labels μ) (hB : IsBall B) (hY : Y.IsNear B) (ν : G → ℝ≥0∞) (δ : ℝ) (L d : ℕ)
    [Fact (1 < L)] [NeZero L] (a b J h l : ℝ) : Prop :=
  ∃ φ, KernelRates.IsTop (Squares.rate a J) (squareKernels L d (Y.mixed ν δ))
    (@labelPot _ (Y.values hB hY) L d _ _ b h) l φ

/-- **The labels with a mixed matrix bound the energy from above.** -/
theorem IsMixedTop.lowest_le (hν : IsClassDensity μ ν) (hB : IsBall B) {Y : Labels μ}
    {hY : Y.IsNear B} (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {δ : ℝ} (hδ : 0 ≤ δ)
    {L : ℕ} [Fact (1 < L)] [NeZero L] {l : ℝ} (hl : IsMixedTop Y hB hY ν δ L d a b J h l) :
    lowestDensityEnergy μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b J h ≤
      torusWeight L d a b J h - (l - a * δ * Fintype.card (Link L d)) := by
  let := Y.values hB hY
  obtain ⟨φ, hφ⟩ := hl
  have hφ0 : ∀ x, 0 ≤ φ x := fun x ↦ (hφ.pos x).le
  refine lowestDensityEnergy_le_labels hν hB Y hY ha hb hJ hh hφ0
    ⟨fun _ ↦ Y.one, (hφ.pos _).ne'⟩ ?_
  have h1 := (abs_le.1 (abs_labelOp_sub_le (L := L) (d := d) (b := b) (J := J) (h := h) ha hδ
    (Y.isStochastic_kernel hν) hφ0)).2
  have h2 : ∑ x, φ x * labelOp (Y.mixed ν δ) a b J h φ x = l * ∑ x, φ x ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ ↦ by rw [labelOp, hφ.op_eq]; ring
  rw [sub_mul]
  have h3 := h2 ▸ h1
  linarith

/-- The parts of the uniform matrix. -/
def mixPart (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem mixPart_pos (k : ℕ) : 0 < mixPart k := by unfold mixPart; positivity

theorem mixPart_le (k : ℕ) : mixPart k ≤ 1 := by
  rw [mixPart, div_le_one (by positivity)]
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem tendsto_mixPart : Tendsto mixPart atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- **The eigenvalues of the labels with mixed matrices converge** on a fixed torus. -/
theorem tendsto_mixed_top (hν : IsClassDensity μ ν) (hB : IsBall B) {Y : ℕ → Labels μ}
    (hY : ∀ k, (Y k).IsNear B) (hfine : IsFine Y) (hdfine : IsDensityFine Y ν) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {L : ℕ} [Fact (1 < L)] [NeZero L] {l : ℕ → ℝ}
    (hl : ∀ k, IsMixedTop (Y k) hB (hY k) ν (mixPart k) L d a b J h (l k)) :
    Tendsto l atTop (𝓝 (torusWeight L d a b J h -
      lowestDensityEnergy μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b J h)) := by
  set w := torusWeight L d a b J h - lowestDensityEnergy μ ν (hypercubicTorus L d)
    (hypercubicSquares L d) B a b J h with hw
  have hlim : Tendsto (fun k ↦ a * mixPart k * Fintype.card (Link L d)) atTop (𝓝 0) := by
    have h1 := (tendsto_mixPart.const_mul a).mul_const (Fintype.card (Link L d) : ℝ)
    rwa [mul_zero, zero_mul] at h1
  have hup : ∀ k, l k ≤ w + a * mixPart k * Fintype.card (Link L d) := fun k ↦ by
    have h1 := (hl k).lowest_le hν hB ha hb hJ hh (mixPart_pos k).le
    linarith
  refine tendsto_order.2 ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hε : 0 < (w - x) / 2 := by linarith
    filter_upwards [eventually_density_labels_le (L := L) (d := d) hν hB hY hfine hdfine ha hb hJ hh
      hε, hlim.eventually (gt_mem_nhds hε)] with k h1 h2
    let := (Y k).values hB (hY k)
    obtain ⟨φ, hφ⟩ := hl k
    have hK := (Y k).isStochastic_mixed hν (mixPart_pos k).le (mixPart_le k)
    have h3 := h1 (l k + a * mixPart k * Fintype.card (Link L d)) fun f hf ↦ by
      have h4 := (abs_le.1 (abs_labelOp_sub_le (L := L) (d := d) (b := b) (J := J) (h := h) ha
        (mixPart_pos k).le ((Y k).isStochastic_kernel hν) hf)).1
      have h5 : ∑ x, f x * labelOp ((Y k).mixed ν (mixPart k)) a b J h f x ≤
          l k * ∑ x, f x ^ 2 := hφ.sum_mul_op_le (fun u ↦ by
        rcases u with e | v
        exacts [ha, hJ]) hK.squareKernels_symm hK.squareKernels_nonneg f
      have h6 : ∑ x, f x * labelOp (fun x y ↦ (1 - mixPart k) * (Y k).kernel ν x y +
          mixPart k * (Fintype.card (Y k).X : ℝ)⁻¹) a b J h f x ≤ l k * ∑ x, f x ^ 2 := h5
      rw [add_mul]
      linarith
    linarith
  · have hε : 0 < x - w := by linarith
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k h2
    linarith [hup k]

/-- There are such eigenvalues. -/
theorem exists_isMixedTop (hν : IsClassDensity μ ν) (hB : IsBall B) (Y : Labels μ)
    (hY : Y.IsNear B) (ha : 0 < a) (hJ : 0 < J) (b h : ℝ) (k : ℕ) (L d : ℕ) [Fact (1 < L)]
    [NeZero L] : ∃ l, IsMixedTop Y hB hY ν (mixPart k) L d a b J h l := by
  let := Y.values hB hY
  have hK := Y.isStochastic_mixed hν (mixPart_pos k).le (mixPart_le k)
  exact KernelRates.exists_isTop (G := Y.X)
    (z := Squares.rate (E := Link L d) (V := Fin d → ZMod L) a J)
    (fun u ↦ by rcases u with e | v; exacts [ha, hJ]) hK.squareKernels_symm
    (squareKernels_pos (Y.mixed_pos (mixPart_pos k) (mixPart_le k))) (labelPot L d b h)

/-! ### The energy per vertex -/

variable (μ ν B) in
/-- **`x` is the lowest energy per vertex** in the limit of large tori, with the electric energy
`a (1 - ν*)`. The limit exists (`LGT.CompactGroup.exists_classEnergyDensity`). -/
def IsClassEnergyDensity (d : ℕ) (a b J h x : ℝ) : Prop :=
  ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], E₀ L =
    lowestDensityEnergy μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b J h) →
      Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ d) atTop (𝓝 x)

variable (μ ν B) in
/-- The lowest energies for all sides. -/
def classTorusEnergy (d : ℕ) (a b J h : ℝ) (L : ℕ) : ℝ :=
  if hL : L = 0 then 0 else
    have : NeZero L := ⟨hL⟩
    lowestDensityEnergy μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b J h

omit [SecondCountableTopology G] in
theorem classTorusEnergy_eq (a b J h : ℝ) (L : ℕ) [NeZero L] :
    classTorusEnergy μ B ν d a b J h L =
      lowestDensityEnergy μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b J h := by
  rw [classTorusEnergy, dite_eq_right (NeZero.ne L)]

omit [SecondCountableTopology G] in
theorem IsClassEnergyDensity.tendsto {x : ℝ} (hx : IsClassEnergyDensity μ B ν d a b J h x) :
    Tendsto (fun L : ℕ ↦ classTorusEnergy μ B ν d a b J h L / (L : ℝ) ^ d) atTop (𝓝 x) :=
  hx _ fun L _ ↦ classTorusEnergy_eq a b J h L

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [μ.IsMulLeftInvariant] in
/-- A bound of a class density is at least `1`. -/
theorem IsClassDensity.one_le_real (hν : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ .ofReal n) :
    1 ≤ n :=
  ENNReal.one_le_ofReal.1 (hν.one_le hC)

/-- **The bounds on a torus.** -/
theorem classTorusEnergy_mem (hν : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ .ofReal n) (hB : IsBall B)
    (hd : 2 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {L : ℕ} (hL : 2 ≤ L) :
    (1 - 2 * √(n * μ.real B)) * leastOfThree d a b J h ≤
      classTorusEnergy μ B ν d a b J h L / (L : ℝ) ^ d ∧
        classTorusEnergy μ B ν d a b J h L / (L : ℝ) ^ d ≤ leastOfThree d a b J h := by
  have : NeZero L := ⟨by omega⟩
  have : Fact (1 < L) := ⟨hL⟩
  have := nonempty_plane hd
  have hL0 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (by omega)) d
  obtain ⟨h0, h1, h2⟩ := cards_hypercubic (L := L) hd
  have h4 := lowestDensityEnergy_mem (plaq := hypercubicSquares L d) hν hC
    ENNReal.ofReal_ne_top hB.isOpen.measurableSet (hB.isOpen.mem_nhds hB.one_mem) hB.conj
    four_pos card_links_eq_length card_links_hypercubicSquares
    (fun e ↦ by convert card_filter_mem_links_hypercubicSquares e)
    (hasUniformLinks_hypercubic hL hd) ha hb hJ hh
  have h3 : min (a * (Fintype.card ((Fin d → ZMod L) × Fin d) : ℝ) +
      h * Fintype.card ((Fin d → ZMod L) × Fin d))
        (min (b * Fintype.card ((Fin d → ZMod L) × Plane d) +
          h * Fintype.card ((Fin d → ZMod L) × Fin d))
            (a * Fintype.card ((Fin d → ZMod L) × Fin d) + J * Fintype.card (Fin d → ZMod L))) =
      leastOfThree d a b J h * (L : ℝ) ^ d := by
    rw [h0, h1, h2, leastOfThree, squaresPerVertex, min_mul_of_nonneg _ _ hL0.le,
      min_mul_of_nonneg _ _ hL0.le]
    congr 1
    · ring
    · congr 1
      · ring
      · ring
  simp only at h4
  rw [h3, ← mul_assoc, ENNReal.toReal_ofReal (zero_le_one.trans (hν.one_le_real hC)),
    ← classTorusEnergy_eq] at h4
  rw [le_div_iff₀ hL0, div_le_iff₀ hL0]
  exact h4

/-- The two-sided bound of the energy per vertex. -/
theorem IsClassEnergyDensity.bounds {x : ℝ} (hx : IsClassEnergyDensity μ B ν d a b J h x)
    (hν : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ .ofReal n) (hB : IsBall B) (hd : 2 ≤ d) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) :
    (1 - 2 * √(n * μ.real B)) * leastOfThree d a b J h ≤ x ∧ x ≤ leastOfThree d a b J h := by
  have h1 := (eventually_ge_atTop 2).mono fun L (hL : 2 ≤ L) ↦
    classTorusEnergy_mem hν hC hB hd ha hb hJ hh hL
  exact ⟨ge_of_tendsto hx.tendsto (h1.mono fun _ h ↦ h.1),
    le_of_tendsto hx.tendsto (h1.mono fun _ h ↦ h.2)⟩

/-- The terms across the boundary of a large cube are a small part. -/
theorem tendsto_boundaryWeight (d : ℕ) (b h : ℝ) :
    Tendsto (fun L : ℕ ↦ boundaryWeight d L b h / (L : ℝ) ^ d) atTop (𝓝 0) := by
  have h3 : Tendsto (fun L : ℕ ↦ (((L - 1 : ℕ) : ℝ) / L) ^ d) atTop (𝓝 1) := by
    have h4 : Tendsto (fun L : ℕ ↦ 1 - 1 / (L : ℝ)) atTop (𝓝 (1 - 0)) :=
      tendsto_one_div_atTop_nhds_zero_nat.const_sub 1
    have h5 := (h4.pow d)
    rw [sub_zero, one_pow] at h5
    refine h5.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have h6 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    rw [Nat.cast_sub hL, Nat.cast_one, sub_div, div_self h6]
  have h4 := (h3.const_sub 1).const_mul (b * Fintype.card (Plane d) + h * d)
  rw [sub_self, mul_zero] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have h6 : (L : ℝ) ^ d ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))
  rw [boundaryWeight, mul_div_assoc, sub_div, div_self h6, div_pow]

/-- **Copies of a small torus in a large one.** -/
theorem tile_classTorusEnergy (hν : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ .ofReal n) (hB : IsBall B)
    (hd : 2 ≤ d) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J) (hh : 0 ≤ h) {k L M : ℕ} (hk : 0 < k)
    (hL : 2 ≤ L) (hM : k * L ≤ M) :
    (k : ℝ) ^ d * (vertexWeight d a b J h * (L : ℝ) ^ d - classTorusEnergy μ B ν d a b J h L -
      boundaryWeight d L b h) ≤
        vertexWeight d a b J h * (M : ℝ) ^ d - classTorusEnergy μ B ν d a b J h M := by
  have hLM : L ≤ M := (Nat.le_mul_of_pos_left L hk).trans hM
  have : Fact (1 < L) := ⟨hL⟩
  have : Fact (1 < M) := ⟨hL.trans hLM⟩
  have : NeZero L := ⟨by omega⟩
  have : NeZero M := ⟨by omega⟩
  obtain ⟨Y, hY, hfine, hdfine⟩ := exists_density_fine_labels μ hB
  have hdf : IsDensityFine Y ν := hdfine ν _ hν.measurable ENNReal.ofReal_ne_top hC
  choose l hl using fun k ↦ exists_isMixedTop hν hB (Y k) (hY k) ha hJ b h k L d
  choose l' hl' using fun k ↦ exists_isMixedTop hν hB (Y k) (hY k) ha hJ b h k M d
  have h1 := tendsto_mixed_top hν hB hY hfine hdf ha.le hb hJ.le hh hl
  have h2 := tendsto_mixed_top hν hB hY hfine hdf ha.le hb hJ.le hh hl'
  rw [torusWeight_eq hd, ← classTorusEnergy_eq] at h1 h2
  refine le_of_tendsto_of_tendsto' ((h1.sub_const (boundaryWeight d L b h)).const_mul
    ((k : ℝ) ^ d)) h2 fun j ↦ ?_
  let := (Y j).values hB (hY j)
  obtain ⟨φ, hφ⟩ := hl j
  obtain ⟨φ', hφ'⟩ := hl' j
  exact mul_top_kernel_le ((Y j).isStochastic_mixed hν (mixPart_pos j).le (mixPart_le j))
    ((Y j).mixed_pos (mixPart_pos j) (mixPart_le j)) hd hk hM ha hb hJ hh hφ' hφ

/-- **The lowest energy per vertex converges** for `L → ∞`. -/
theorem exists_classEnergyDensity (hν : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ .ofReal n)
    (hB : IsBall B) (hd : 2 ≤ d) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J) (hh : 0 ≤ h) :
    ∃ x, IsClassEnergyDensity μ B ν d a b J h x := by
  set x : ℕ → ℝ := fun L ↦ vertexWeight d a b J h - classTorusEnergy μ B ν d a b J h L / (L : ℝ) ^ d
    with hx
  obtain ⟨e, he⟩ := exists_tendsto_of_tile (d := d) (x := x)
    (β := fun L ↦ boundaryWeight d L b h / (L : ℝ) ^ d)
    (C := |vertexWeight d a b J h| + (|(1 - 2 * √(n * μ.real B)) * leastOfThree d a b J h| +
      |leastOfThree d a b J h|)) (fun L hL ↦ by
      have h1 := classTorusEnergy_mem hν hC hB hd ha.le hb hJ.le hh hL
      refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
      rw [abs_le]
      constructor
      · linarith [neg_abs_le ((1 - 2 * √(n * μ.real B)) * leastOfThree d a b J h),
          abs_nonneg (leastOfThree d a b J h)]
      · linarith [le_abs_self (leastOfThree d a b J h),
          abs_nonneg ((1 - 2 * √(n * μ.real B)) * leastOfThree d a b J h)])
    (tendsto_boundaryWeight d b h) fun k L M hk hL hM ↦ by
      have h1 := tile_classTorusEnergy hν hC hB hd ha hb hJ hh hk hL hM
      have hL0 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (by omega)) d
      have hM0 : (0 : ℝ) < (M : ℝ) ^ d :=
        pow_pos (Nat.cast_pos.2 (by have := (Nat.le_mul_of_pos_left L hk).trans hM; omega)) d
      have h2 : ((k * L : ℕ) : ℝ) ^ d / (M : ℝ) ^ d * (x L - boundaryWeight d L b h / (L : ℝ) ^ d) =
          (k : ℝ) ^ d * (vertexWeight d a b J h * (L : ℝ) ^ d - classTorusEnergy μ B ν d a b J h L -
            boundaryWeight d L b h) / (M : ℝ) ^ d := by
        simp only [hx, Nat.cast_mul, mul_pow]
        field_simp
      have h3 : x M = (vertexWeight d a b J h * (M : ℝ) ^ d - classTorusEnergy μ B ν d a b J h M) /
          (M : ℝ) ^ d := by
        simp only [hx]
        field_simp
      rw [h2, h3]
      exact div_le_div_of_nonneg_right h1 hM0.le
  refine ⟨vertexWeight d a b J h - e, fun E₀ hE ↦ ?_⟩
  refine (he.const_sub (vertexWeight d a b J h)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have : NeZero L := ⟨by omega⟩
  simp only [hx, sub_sub_cancel]
  rw [hE, classTorusEnergy_eq]

/-- The energy per vertex is concave in a parameter on which the couplings `b` and `h` depend in an
affine way. -/
theorem concaveOn_classDensity (hν : IsClassDensity μ ν) {e b h : ℝ → ℝ}
    (he : ∀ x, 0 ≤ x → IsClassEnergyDensity μ B ν d a (b x) J (h x) (e x)) (ha : 0 ≤ a)
    (hb : ∀ x, 0 ≤ x → 0 ≤ b x) (hJ : 0 ≤ J) (hh : ∀ x, 0 ≤ x → 0 ≤ h x)
    (hb' : ∀ x y s s' : ℝ, s + s' = 1 → b (s * x + s' * y) = s * b x + s' * b y)
    (hh' : ∀ x y s s' : ℝ, s + s' = 1 → h (s * x + s' * y) = s * h x + s' * h y) :
    ConcaveOn ℝ (Set.Ici 0) e := by
  refine ⟨convex_Ici 0, fun x hx y hy s s' hs hs' hss ↦ ?_⟩
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hz : 0 ≤ s * x + s' * y := by positivity
  refine le_of_tendsto_of_tendsto (((he x hx).tendsto.const_mul s).add
    ((he y hy).tendsto.const_mul s')) (he _ hz).tendsto ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have : NeZero L := ⟨by omega⟩
  have h2 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (by omega)) d
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ h2.le
  rw [classTorusEnergy_eq, classTorusEnergy_eq, classTorusEnergy_eq]
  refine le_lowestValue (exists_ne_zero (μ := μ) (d := d) L) fun f _ ↦ ?_
  have h3 := lowestValue_mul_le (W := ⊤) (densityTwoFieldForm_nonneg (B := B)
    (Λ := hypercubicTorus L d) (plaq := hypercubicSquares L d) hν ha (hb x hx) hJ (hh x hx))
      (f := f) trivial
  have h4 := lowestValue_mul_le (W := ⊤) (densityTwoFieldForm_nonneg (B := B)
    (Λ := hypercubicTorus L d) (plaq := hypercubicSquares L d) hν ha (hb y hy) hJ (hh y hy))
      (f := f) trivial
  have h5 := add_le_add (mul_le_mul_of_nonneg_left h3 hs) (mul_le_mul_of_nonneg_left h4 hs')
  refine (le_of_eq ?_).trans (h5.trans (le_of_eq ?_))
  · simp only [lowestDensityEnergy]; ring
  · simp only [densityTwoFieldForm_eq, twoFieldForm]
    rw [hb' x y s s' hss, hh' x y s s' hss]
    linear_combination (a * ∑ e : Link L d, densityForm
      (act := fun (k : G) (U : Link L d → G) ↦ Pi.mulSingle e k * U) μ ν
        (fun _ ↦ measurePreserving_mul_left _ _) f + J * excitedForm
        (chargeFree μ (hypercubicTorus L d)) f) * hss

/-- **The uniform density.** The limit is that for the energy with the projections. -/
theorem isClassEnergyDensity_one {x : ℝ} :
    IsClassEnergyDensity μ B (fun _ ↦ 1) d a b J h x ↔ IsCompactDensity μ B d a b J h x := by
  simp only [IsClassEnergyDensity, IsCompactDensity, lowestDensityEnergy_one]

/-! ### The energies of the labels -/

/-- **The energies per vertex of the labels converge to that of the compact group.** The sizes go
to infinity along a filter for which the limits `t k` exist. -/
theorem tendsto_mixed_limits (hν : IsClassDensity μ ν) (hd : 2 ≤ d) (hB : IsBall B)
    {Y : ℕ → Labels μ} (hY : ∀ k, (Y k).IsNear B) (hfine : IsFine Y) (hdfine : IsDensityFine Y ν)
    (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J) (hh : 0 ≤ h) {e : ℝ}
    (he : IsClassEnergyDensity μ B ν d a b J h e) {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop)
    {l : ℕ → ℕ → ℝ}
    (hl : ∀ k m, IsMixedTop (Y k) hB (hY k) ν (mixPart k) (2 * (m + 1)) d a b J h (l k m))
    {t : ℕ → ℝ}
    (ht : ∀ k, Tendsto (fun m : ℕ ↦ l k m / ((2 * (m + 1) : ℕ) : ℝ) ^ d) F (𝓝 (t k))) :
    Tendsto t atTop (𝓝 (vertexWeight d a b J h - e)) := by
  have hsize : Tendsto (fun m : ℕ ↦ 2 * (m + 1)) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ by simp only [id]; omega) tendsto_id
  have hup : ∀ k, t k ≤ vertexWeight d a b J h - e + a * mixPart k * d := fun k ↦ by
    refine le_of_tendsto_of_tendsto' (ht k) ((((he.tendsto.comp hsize).mono_left hF).const_sub
      (vertexWeight d a b J h)).add_const (a * mixPart k * d)) fun m ↦ ?_
    have h2 : (0 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) ^ d := by positivity
    have h1 := (hl k m).lowest_le hν hB ha.le hb hJ.le hh (mixPart_pos k).le
    rw [torusWeight_eq hd, ← classTorusEnergy_eq,
      (cards_hypercubic (L := 2 * (m + 1)) hd).2.1] at h1
    simp only [comp_apply]
    rw [div_le_iff₀ h2, add_mul, sub_mul, div_mul_cancel₀ _ h2.ne']
    linarith
  have hlim : Tendsto (fun k ↦ vertexWeight d a b J h - e + a * mixPart k * d) atTop
      (𝓝 (vertexWeight d a b J h - e)) := by
    have h1 := ((tendsto_mixPart.const_mul a).mul_const (d : ℝ)).const_add
      (vertexWeight d a b J h - e)
    rwa [mul_zero, zero_mul, add_zero] at h1
  refine tendsto_order.2 ⟨fun x hx ↦ ?_, fun x hx ↦
    (hlim.eventually (gt_mem_nhds hx)).mono fun k hk ↦ (hup k).trans_lt hk⟩
  set ε := (vertexWeight d a b J h - e - x) / 4 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  obtain ⟨L, h1, h2, hL⟩ := ((he.tendsto.eventually (ge_mem_nhds (lt_add_of_pos_right e hε0))).and
    (((tendsto_boundaryWeight d b h).eventually (ge_mem_nhds hε0)).and
      (eventually_ge_atTop 2))).exists
  have : Fact (1 < L) := ⟨hL⟩
  have : NeZero L := ⟨by omega⟩
  have hL0 : (0 : ℝ) < (L : ℝ) ^ d := pow_pos (Nat.cast_pos.2 (by omega)) d
  choose l' hl' using fun k ↦ exists_isMixedTop hν hB (Y k) (hY k) ha hJ b h k L d
  have htop := tendsto_mixed_top hν hB hY hfine hdfine ha.le hb hJ.le hh hl'
  filter_upwards [htop.eventually (lt_mem_nhds (sub_lt_self _ (mul_pos hε0 hL0)))] with k hk
  let := (Y k).values hB (hY k)
  rw [torusWeight_eq hd, ← classTorusEnergy_eq] at hk
  rw [div_le_iff₀ hL0] at h1 h2
  have h4 : (x + ε) * (L : ℝ) ^ d ≤ l' k - boundaryWeight d L b h := by
    have h5 : x = vertexWeight d a b J h - e - 4 * ε := by rw [hε]; ring
    rw [h5]
    linarith
  have h5 : Tendsto (fun m : ℕ ↦ ((2 * (m + 1) / L : ℕ) : ℝ) ^ d / ((2 * (m + 1) : ℕ) : ℝ) ^ d *
      (l' k - boundaryWeight d L b h)) F
        (𝓝 ((1 / (L : ℝ)) ^ d * (l' k - boundaryWeight d L b h))) :=
    (((tendsto_div_natDiv L (by omega) d).comp hsize).mono_left hF).mul_const _
  have h6 : (1 / (L : ℝ)) ^ d * (l' k - boundaryWeight d L b h) ≤ t k := by
    refine le_of_tendsto_of_tendsto h5 (ht k) ?_
    filter_upwards [hF (hsize.eventually (eventually_ge_atTop L))] with m hm
    obtain ⟨φ, hφ⟩ := hl k m
    obtain ⟨φ', hφ'⟩ := hl' k
    have h7 := mul_top_kernel_le ((Y k).isStochastic_mixed hν (mixPart_pos k).le (mixPart_le k))
      ((Y k).mixed_pos (mixPart_pos k) (mixPart_le k)) hd (Nat.div_pos hm (by omega))
      (Nat.div_mul_le_self (2 * (m + 1)) L) ha hb hJ hh hφ hφ'
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h7 (by positivity)
  refine lt_of_lt_of_le ?_ h6
  rw [one_div, inv_pow, inv_mul_eq_div, lt_div_iff₀ hL0]
  refine lt_of_lt_of_le ?_ h4
  exact mul_lt_mul_of_pos_right (by linarith) hL0

end LGT.CompactGroup

end
