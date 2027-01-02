/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.DensityLimits
import LGTLean.Models.YangMills.HeatCasimir
import LGTLean.Models.YangMills.HeatClassDensity
import LGTLean.Realization.CasimirPartition

/-!
# A corner of the ground-state energy with the electric energy of a class density

Let `G` be a compact group with a countable base and the normalized Haar measure `μ`, for instance
`SU(N)` with a fixed `N`, and `B ⊆ G` an open set that contains `1` and is invariant under
conjugation and inversion. Let `ν ≤ n` be a probability density on `G` that is invariant under
conjugation and inversion (`LGT.CompactGroup.IsClassDensity`). On `L²` of the links of the torus
`(ℤ/L)^d`, `d ≥ 2`, let

`H = a Σ_e (1 - ν*_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)`

be the energy in two fields of `LGTLean/Models/PureGauge/DensityGain.lean`: `ν*_e` is the average
over the multiplications of `U_e` with the weight `ν`, `R_v` that over the gauge transformations at
`v`, and `Q_p` and `P'_e` are the projections on the functions that vanish unless the holonomy of
`p`, or `U_e`, is in `B`. Let `e(h)` be the limit of the lowest energy per vertex
(`LGT.CompactGroup.IsClassEnergyDensity`).

* `LGT.CompactGroup.exists_class_corner`: **if `n μ(B)` is at most a number that depends on `d`, on
  the quotients of the couplings and on `ε` only, then `e` has one corner `h_c`**: all
  slopes of `e` before `h_c` are at least `d (1 - ε)`, and all slopes after it at most `d ε`.
* `LGT.CompactGroup.exists_class_corner_of_infinite`: for every infinite `G` and every bounded `ν`
  there are such sets `B`, and the limit `e` exists.
* `LGT.YangMills.exists_heat_corner`: **so for the heat kernel `ν = p_s` of a compact group of
  matrices, for every `s > 0`** (`LGT.YangMills.heatDensity`). Here `1 - p_s*` is the operator
  `1 - e^{-s C}`, `C` the Casimir operator of the colour basis: its form is
  `Σ_x (1 - e^{-s c_x}) |⟨B_x, f⟩|²` in an orthonormal basis `B_x` of `L²` of products of matrix
  elements, `c_x` the eigenvalue of `C` on the link (`LGT.YangMills.hasSum_heatForm`). So
  `a (1 - ν*)` with `a = λ / s` is `λ (1 - e^{-s C}) / s`.
* `LGT.YangMills.exists_heat_corner_of_le`: **the cutoff `s` may tend to zero with `B`**: the
  condition `(1 + 1/s)^(2 N²) μ(B) ≤ θ` suffices, with `θ` independent of `s` and `B`.

*Proof.* As in `LGTLean/Examples/CompactCorner.lean`, by systems with finitely many labels. The new
value of a link has a stochastic matrix `K` with entries at most `n / |X|`. In the estimate of the
histories with bad cubes the values of the runs are summed in the order of the times. The weight of
a run then costs one factor `n` only (`LGT.RunConstraints.pays_of_time`), and so only the product
`n μ(B)` enters.

**What is not proved.** For the Casimir operator itself, the limit `s → 0` with a fixed `B`, nothing
follows: `p_s(1)` grows without a bound for `s → 0` if `G` is infinite. For a Lie group of dimension
`D` one expects `p_s(1)` to be of the order `s^(-D/2)`, and then `s ≥ M μ(B)^(2/D)` with a large `M`
would suffice; the bound with the exponent `2 N²` of this library is weaker. The term of the
plaquettes is not that of Wilson. The bound for `n μ(B)` is not computed. Nothing is said on gaps,
on states, or on a continuum limit.
-/

open MeasureTheory Finset Function Filter
open scoped ENNReal Topology

noncomputable section

namespace LGT.CompactGroup

open Hypercubic GroupElement

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {B : Set G} {ν : G → ℝ≥0∞} {d : ℕ}
  {n a b J h : ℝ}

/-- The largest eigenvalues are not negative. -/
theorem mixed_top_nonneg (Y : Labels μ) (hν : IsClassDensity μ ν) (hB : IsBall B)
    (hY : Y.IsNear B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hh : 0 ≤ h) {k L : ℕ} [Fact (1 < L)]
    [NeZero L] {l : ℝ} (hl : IsMixedTop Y hB hY ν (mixPart k) L d a b J h l) : 0 ≤ l := by
  let := Y.values hB hY
  have hK := Y.isStochastic_mixed hν (mixPart_pos k).le (mixPart_le k)
  obtain ⟨φ, hφ⟩ := hl
  refine hφ.ge_of_le_op hK.squareKernels_symm (Φ := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    ⟨fun _ ↦ Y.one, one_ne_zero⟩ fun x ↦ ?_
  rw [zero_mul, KernelRates.op]
  refine add_nonneg (sum_nonneg fun u _ ↦ mul_nonneg (rate_nonneg ha hJ u) ?_)
    (mul_nonneg (add_nonneg (mul_nonneg hb (count_mem _ _).1) (mul_nonneg hh (count_mem _ _).1))
      zero_le_one)
  exact sum_nonneg fun y _ ↦ mul_nonneg (hK.squareKernels_nonneg _ _ _) zero_le_one

/-- **The jump of the slope between `0` and `A`**, if the densities of the labels are nearly zero or
nearly one. -/
theorem exists_class_jump (hν : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ .ofReal n)
    (hd : 2 ≤ d) (hB : IsBall B) (ha : 0 < a) (hb : 0 ≤ b) (hJ : 0 < J)
    {η τ A : ℝ} (hη : 0 < η) (hη1 : η < 1 / 2) (hτ : 0 < τ) (hA : 0 < A) {e : ℝ → ℝ}
    (he : ∀ h, 0 ≤ h → IsClassEnergyDensity μ B ν d a b J h (e h))
    (hdens : ∀ (X : Type) [SquareValues X] [Fintype X] [DecidableEq X] (S : X → X → ℝ),
      IsStochastic S → (∀ x y, S (SquareValues.rev x) (SquareValues.rev y) = S x y) →
      (∀ x y, S x y ≤ n / Fintype.card X) → ∀ κ : ℕ,
      SquareValues.IsBounded X κ → (κ : ℝ) ≤ μ.real B * Fintype.card X → ∀ h, 0 ≤ h →
        ∀ᶠ m : ℕ in atTop, ∀ᶠ r : ℕ in atTop, ∀ [NeZero r],
          ∑ g : Hist X d (m + 1) (m + 1) r, CircleLaw.slabKernelLaw τ (Squares.rate a J)
              (squareKernels (2 * (m + 1)) d S) (labelPot (2 * (m + 1)) d b h) r g *
            (CircleLaw.density (squares (2 * (m + 1)) d).Aligned g *
              (1 - CircleLaw.density (squares (2 * (m + 1)) d).Aligned g)) ≤
            η ^ 2 / 2 * ∑ g : Hist X d (m + 1) (m + 1) r,
              CircleLaw.slabKernelLaw τ (Squares.rate a J) (squareKernels (2 * (m + 1)) d S)
                (labelPot (2 * (m + 1)) d b h) r g) :
    ∃ c ∈ Set.Icc 0 A, (∀ x y, 0 < x → x < y → y < c → d * (1 - η) * (y - x) ≤ e y - e x) ∧
      ∀ x y, c < x → x < y → y < A → e y - e x ≤ d * η * (y - x) := by
  obtain ⟨Y, hY, hfine, hdfine⟩ := exists_density_fine_labels μ hB
  have hdf : IsDensityFine Y ν := hdfine ν _ hν.measurable ENNReal.ofReal_ne_top hC
  have hn := hν.one_le_real hC
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hBm := hB.isOpen.measurableSet
  have hF : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  -- the eigenvalues and their limits
  choose l hl using fun (k : ℕ) (h : ℝ) (m : ℕ) ↦
    exists_isMixedTop hν hB (Y k) (hY k) ha hJ b h k (2 * (m + 1)) d
  have hlim : ∀ (k : ℕ) (h : ℝ), ∃ t : ℝ, 0 ≤ h →
      Tendsto (fun m : ℕ ↦ l k h m / ((2 * (m + 1) : ℕ) : ℝ) ^ d) (hyperfilter ℕ) (𝓝 t) :=
    fun k h ↦ by
      by_cases hh : 0 ≤ h
      swap
      · exact ⟨0, fun h1 ↦ absurd h1 hh⟩
      let := (Y k).values hB (hY k)
      have h1 : ∀ m : ℕ, l k h m / ((2 * (m + 1) : ℕ) : ℝ) ^ d ∈
          Set.Icc 0 (vertexWeight d a b J h + a * d) := fun m ↦ by
        have hL0 : (0 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) ^ d := by positivity
        have h2 := (hl k h m).lowest_le hν hB ha.le hb hJ.le hh (mixPart_pos k).le
        have h3 : 0 ≤ lowestDensityEnergy μ ν (hypercubicTorus (2 * (m + 1)) d)
            (hypercubicSquares (2 * (m + 1)) d) B a b J h :=
          lowestValue_nonneg (densityTwoFieldForm_nonneg hν ha.le hb hJ.le hh)
        rw [torusWeight_eq hd, (cards_hypercubic (L := 2 * (m + 1)) hd).2.1] at h2
        have h4 : a * mixPart k * (d * ((2 * (m + 1) : ℕ) : ℝ) ^ d) ≤
            a * 1 * (d * ((2 * (m + 1) : ℕ) : ℝ) ^ d) := by
          gcongr
          exact mixPart_le k
        refine ⟨div_nonneg (mixed_top_nonneg (Y k) hν hB (hY k) ha.le hb hJ.le hh (hl k h m))
          hL0.le, (div_le_iff₀ hL0).2 ?_⟩
        rw [add_mul]
        linarith
      obtain ⟨t, -, ht⟩ := isCompact_Icc.ultrafilter_le_nhds'
        ((hyperfilter ℕ).map fun m : ℕ ↦ l k h m / ((2 * (m + 1) : ℕ) : ℝ) ^ d)
        (Ultrafilter.mem_map.2 (univ_mem' h1))
      exact ⟨t, fun _ ↦ ht⟩
  choose t ht using hlim
  -- the jump for each system of labels
  have hjump : ∀ k, ∃ c ∈ Set.Icc 0 A,
      (∀ x y, 0 < x → x < y → y < c → t k y - t k x ≤ d * η * (y - x)) ∧
        ∀ x y, c < x → x < y → y < A → d * (1 - η) * (y - x) ≤ t k y - t k x := fun k ↦ by
    let := (Y k).values hB (hY k)
    have hK := (Y k).isStochastic_mixed hν (mixPart_pos k).le (mixPart_le k)
    refine exists_jump_kernel_label (X := (Y k).X) hd hK hF ha.le hJ.le hη hη1 hτ hA
      (fun h hh ↦ hdens (Y k).X _ hK ((Y k).mixed_rev hν)
        ((Y k).mixed_le hn hC (mixPart_pos k).le (mixPart_le k)) _
        ((Y k).isBounded B hBm hB.conj hB.inv (hY k).flat (hY k).aligned)
        ?_ h hh.1.le) (l := l k) (hl k) fun h hh ↦ ht k h hh.1.le
    rw [mul_comm]
    exact Nat.floor_le (mul_nonneg measureReal_nonneg (Nat.cast_nonneg _))
  choose c hc hc1 hc2 using hjump
  obtain ⟨c₀, hc₀, ψ, hψ, hcψ⟩ := isCompact_Icc.tendsto_subseq hc
  have hconv : ∀ h, 0 ≤ h → Tendsto (fun n ↦ t (ψ n) h) atTop
      (𝓝 (vertexWeight d a b J h - e h)) := fun h hh ↦
    (tendsto_mixed_limits hν hd hB hY hfine hdf ha hb hJ hh (he h hh) hF (l := fun k ↦ l k h)
      (fun k m ↦ hl k h m) fun k ↦ ht k h hh).comp hψ.tendsto_atTop
  have hw : ∀ x y, vertexWeight d a b J y - e y - (vertexWeight d a b J x - e x) =
      d * (y - x) - (e y - e x) := fun x y ↦ by unfold vertexWeight; ring
  refine ⟨c₀, hc₀, fun x y hx hxy hy ↦ ?_, fun x y hx hxy hy ↦ ?_⟩
  · have h1 := le_of_tendsto ((hconv y (hx.trans hxy).le).sub (hconv x hx.le))
      ((hcψ.eventually (lt_mem_nhds hy)).mono fun n hn ↦ hc1 (ψ n) x y hx hxy hn)
    rw [hw] at h1
    linarith
  · have hx0 : 0 ≤ x := hc₀.1.trans hx.le
    have h1 := ge_of_tendsto ((hconv y (hx0.trans hxy.le)).sub (hconv x hx0))
      ((hcψ.eventually (gt_mem_nhds hx)).mono fun n hn ↦ hc2 (ψ n) x y hn hxy hy)
    rw [hw] at h1
    linarith

/-- **A corner of the energy with the electric energy `1 - ν*`.** Let `d ≥ 2`, `0 < ε ≤ 1/4`, and
let `K` bound `a` and `J` by the least of `a`, `b`, `J`. There is `θ > 0` such that for every
compact group `G` with a countable base, every open set `B` with `1 ∈ B` that is invariant under
conjugation and inversion, every class density `ν ≤ n` with `n μ(B) ≤ θ`, and the lowest energy
`e h` per vertex in the limit of large tori, there is one `h_c > 0` with
`|h_c - h*| ≤ 4 √(n μ(B)) (d a + J) / d`, `d h* = d a + J - min (d a) (d(d-1)/2 b)`, such that all
slopes of `e` before `h_c` are at least `d (1 - ε)` and all slopes after it at most `d ε`. See the
module docstring. -/
theorem exists_class_corner (hd : 2 ≤ d) (K : ℝ) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (B : Set G), IsBall B →
      ∀ n : ℝ, n * μ.real B ≤ θ →
      ∀ ν : G → ℝ≥0∞, IsClassDensity μ ν → (∀ g, ν g ≤ .ofReal n) →
      ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J → max a J ≤ K * min (min a b) J →
      ∀ e : ℝ → ℝ, (∀ h, 0 ≤ h → IsClassEnergyDensity μ B ν d a b J h (e h)) → ∃ h_c : ℝ, 0 < h_c ∧
        |h_c - (d * a + J - min (d * a) (squaresPerVertex d * b)) / d| ≤
          2 * (2 * √(n * μ.real B)) * (d * a + J) / d ∧
        (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x) ∧
        ∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  obtain ⟨θ₁, hθ₁, T, hT, H⟩ := exists_densities_kernel hd hK1 hε
  set θ₂ : ℝ := (1 / (16 * ((d + 1) * max K 1))) ^ 2 with hθ₂
  refine ⟨min θ₁ θ₂, lt_min hθ₁ (by positivity), fun G _ _ _ _ _ _ _ μ _ _ B hB n hμB ν hν hC
    a b J ha hb hJ hK e he ↦ ?_⟩
  have hn := hν.one_le_real hC
  set m := min (min a b) J with hm
  have hm0 : 0 < m := lt_min (lt_min ha hb) hJ
  have hmJ : m ≤ J := min_le_right _ _
  have hK' : max a J ≤ max K 1 * m :=
    hK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm0.le)
  set θ := 2 * √(n * μ.real B) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set m₀ := min (d * a) (squaresPerVertex d * b)
  set m₁ := d * a + J with hm₁
  have hm₁0 : 0 < m₁ := by positivity
  have hθm : θ * m₁ ≤ 1 / 8 * J := by
    have h1 : m₁ ≤ (d + 1) * max K 1 * m := by
      have h2 := mul_le_mul_of_nonneg_left ((le_max_left a J).trans hK') hd0.le
      have h3 := (le_max_right a J).trans hK'
      linarith
    have h2 : θ ≤ 1 / (8 * ((d + 1) * max K 1)) := by
      have h3 : √(n * μ.real B) ≤ 1 / (16 * ((d + 1) * max K 1)) :=
        Real.sqrt_le_iff.2 ⟨by positivity, hμB.trans (min_le_right _ _)⟩
      calc θ ≤ 2 * (1 / (16 * ((d + 1) * max K 1))) := mul_le_mul_of_nonneg_left h3 two_pos.le
        _ = _ := by field_simp; norm_num
    calc θ * m₁ ≤ 1 / (8 * ((d + 1) * max K 1)) * ((d + 1) * max K 1 * m) :=
          mul_le_mul h2 h1 hm₁0.le (by positivity)
      _ = 1 / 8 * m := by field_simp
      _ ≤ _ := by linarith
  have hs : J / d ≤ (m₁ - m₀) / d := div_le_div_of_nonneg_right
    (by linarith [min_le_left (d * a) (squaresPerVertex d * b)]) hd0.le
  have hp : 2 * θ * m₁ / d < J / d := div_lt_div_of_pos_right (by linarith) hd0
  have hp0 : 0 ≤ 2 * θ * m₁ / d := by positivity
  obtain ⟨c, hc, hj1, hj2⟩ := exists_class_jump hν hC hd hB ha hb.le hJ hε (by linarith)
    (div_pos hT hm0) (A := (m₁ - m₀) / d + 2 * θ * m₁ / d + 1) (by linarith) he
    fun X _ _ _ S hS hSr hSn κ hX hκ h hh ↦ H X S hS hSr n hn hSn κ hX
      (by
        have h1 := mul_le_mul_of_nonneg_left hκ (zero_le_one.trans hn)
        have h2 := mul_le_mul_of_nonneg_right (hμB.trans (min_le_left _ _))
          (Fintype.card X).cast_nonneg (α := ℝ)
        linarith) hm0
      ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) hmJ
      ((le_max_left _ _).trans hK') ((le_max_right _ _).trans hK') hh
  obtain ⟨p1, p2, p3⟩ := corner_of_jump (concaveOn_classDensity hν he ha.le hb.le hJ.le) hd0 hθ0
    hm₁0.le hε4 (m₀ := m₀) (m₁ := m₁) (fun x hx ↦ by
      have h1 := (he x hx).bounds hν hC hB hd ha.le hb.le hJ.le hx
      rwa [leastOfThree_eq_field] at h1) le_rfl (by linarith) (by linarith) hc hj1 hj2
  exact ⟨c, by linarith [(abs_le.1 p1).1], p1, p2, p3⟩

/-- **Every infinite compact group and every bounded class density** have Hamiltonians with a corner
of the energy. Let `d ≥ 2`, `0 < ε ≤ 1/4`, and `K` a number. There is an open set `B` around `1`,
invariant under conjugation and inversion, such that for all couplings with
`max a J ≤ K min a b J` the lowest energy per vertex `e h` of the infinite system exists and has one
corner `h_c > 0`: its slopes are at least `d (1 - ε)` before `h_c` and at most `d ε` after it. -/
theorem exists_class_corner_of_infinite (hd : 2 ≤ d) (K : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) [T1Space G] [Infinite G] (hν : IsClassDensity μ ν) {C : ℝ≥0∞} (hCt : C ≠ ∞)
    (hC : ∀ g, ν g ≤ C) : ∃ B : Set G, IsBall B ∧
      ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J → max a J ≤ K * min (min a b) J →
      ∃ e : ℝ → ℝ, (∀ h, 0 ≤ h → IsClassEnergyDensity μ B ν d a b J h (e h)) ∧
        ∃ h_c : ℝ, 0 < h_c ∧
          (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x) ∧
          ∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x) := by
  have hCn : ∀ g, ν g ≤ .ofReal C.toReal := fun g ↦ by rw [ENNReal.ofReal_toReal hCt]; exact hC g
  obtain ⟨θ, hθ, H⟩ := exists_class_corner hd K hε hε4
  have hn0 : 0 < C.toReal := zero_lt_one.trans_le (hν.one_le_real hCn)
  obtain ⟨B, hB, hμ⟩ := exists_small_ball μ (div_pos hθ hn0)
  refine ⟨B, hB, fun a b J ha hb hJ hK ↦ ?_⟩
  have h1 : ∀ h : ℝ, ∃ x, 0 ≤ h → IsClassEnergyDensity μ B ν d a b J h x := fun h ↦ by
    by_cases hh : 0 ≤ h
    · obtain ⟨x, hx⟩ := exists_classEnergyDensity hν hCn hB hd ha hb.le hJ hh
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h2 ↦ absurd h2 hh⟩
  choose e he using h1
  obtain ⟨c, hc, -, h2, h3⟩ := H G μ B hB _ ((le_div_iff₀' hn0).1 hμ) ν hν hCn a b J
    ha hb hJ hK e he
  exact ⟨e, he, c, hc, h2, h3⟩

end LGT.CompactGroup

namespace LGT.YangMills

open Matrix ManyBody LGT.RepFunctions CompactGroup

variable {G : Type} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n ℂ} {κ : Type*} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  [SecondCountableTopology G] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  (hb : ∀ f f', haarInner μ hD hU f f' = basisInner b f f')
  (hev : ∀ k, casimir T (b k) = (ev k : ℂ) • b k) (hT : IsColourBasis T)
  (hfin : ∀ r, {k | ev k ≤ r}.Finite)
  (hsum : ∀ s, 0 < s → Summable fun k ↦ Real.exp (-(s * ev k)))
  (hTh : ∀ i, (T i).val.IsHermitian) (hinj : Function.Injective D) (hev0 : ∀ k, 0 ≤ ev k)
  {d : ℕ} (hd : 2 ≤ d) (K : ℝ) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)

include hb hev hT hsum hTh hinj hev0 hd hε hε4

/-- **A corner of the energy with the electric energy `1 - p_s*` of the heat kernel**, for every
`s > 0` and every infinite compact group of matrices. The hypotheses on the basis and the colour
basis are those of `LGTLean/Models/YangMills/HeatDensity.lean`. -/
theorem exists_heat_corner [T1Space G] [Infinite G] {s : ℝ} (hs : 0 < s) :
    ∃ B : Set G, IsBall B ∧
      ∀ a b' J : ℝ, 0 < a → 0 < b' → 0 < J → max a J ≤ K * min (min a b') J →
      ∃ e : ℝ → ℝ, (∀ h, 0 ≤ h → IsClassEnergyDensity μ B
          (fun u ↦ ENNReal.ofReal (heatDensity b hfin s u)) d a b' J h (e h)) ∧
        ∃ h_c : ℝ, 0 < h_c ∧
          (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x) ∧
          ∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x) :=
  exists_class_corner_of_infinite hd K hε hε4
    (isClassDensity_heatDensity hb hev hT hfin hsum hTh hinj hev0 hs) ENNReal.ofReal_ne_top
    (ofReal_heatDensity_le hb hev hT hfin hsum hs)

/-- **The corner with a cutoff `s` that tends to zero with the set `B`.** For a compact group of
unitary `N × N` matrices there is `θ > 0`, independent of `s`, `B` and the couplings with
`max a J ≤ K min a b J`, such that the energy with the electric energy `1 - p_s*` has one corner as
soon as `(1 + 1/s)^(2 N²) μ(B) ≤ θ`. The exponent is that of
`LGT.RepFunctions.exists_sum_exp_casimir_le_pow` and is not sharp; the corner needs only that
`p_s(1) μ(B)` is small (`LGT.CompactGroup.exists_class_corner`). -/
theorem exists_heat_corner_of_le :
    ∃ θ : ℝ, 0 < θ ∧ ∀ s : ℝ, 0 < s → ∀ B : Set G, IsBall B →
      (1 + 1 / s) ^ (2 * Fintype.card n ^ 2) * μ.real B ≤ θ →
      ∀ a b' J : ℝ, 0 < a → 0 < b' → 0 < J → max a J ≤ K * min (min a b') J →
      ∀ e : ℝ → ℝ, (∀ h, 0 ≤ h → IsClassEnergyDensity μ B
          (fun u ↦ ENNReal.ofReal (heatDensity b hfin s u)) d a b' J h (e h)) →
        ∃ h_c : ℝ, 0 < h_c ∧
          (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x) ∧
          ∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x) := by
  obtain ⟨θ, hθ, H⟩ := exists_class_corner hd K hε hε4
  obtain ⟨Z, hZ1, hZ⟩ := exists_sum_exp_casimir_le_pow μ hD hU hT
  have hZ0 : 0 < Z := zero_lt_one.trans_le hZ1
  refine ⟨θ / Z, div_pos hθ hZ0, fun s hs B hB h a b' J ha hb' hJ hK e he ↦ ?_⟩
  have h1 : heatDensity b hfin s 1 ≤ Z * (1 + 1 / s) ^ (2 * Fintype.card n ^ 2) := by
    rw [heatDensity_one hb hev hT hfin hsum hs]
    exact (hsum s hs).tsum_le_of_sum_le fun t ↦ hZ hb hev hev0 hs t
  have h2 : heatDensity b hfin s 1 * μ.real B ≤ θ := by
    refine (mul_le_mul_of_nonneg_right h1 measureReal_nonneg).trans ?_
    rw [mul_assoc]
    exact (le_div_iff₀' hZ0).1 h
  obtain ⟨c, hc, -, h3, h4⟩ := H G μ B hB _ h2 _
    (isClassDensity_heatDensity hb hev hT hfin hsum hTh hinj hev0 hs)
    (ofReal_heatDensity_le hb hev hT hfin hsum hs) a b' J ha hb' hJ hK e he
  exact ⟨c, hc, h3, h4⟩

end LGT.YangMills

end
