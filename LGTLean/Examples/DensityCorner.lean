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
* `LGT.CompactGroup.exists_class_corner_plaquette`: the same for the energy as a function of the
  coupling `b` of the plaquettes.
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

*Proof.* On a fixed torus the energy is the limit of the energies of systems with finitely many
labels for the group elements, for which a condition allows at most the part `μ(B)` of the values.
The terms across the boundary of a cube change the energy by a part that does not depend on the
labels, so the energies per vertex converge too. For the labels the estimate of bad cubes gives one
jump of the slope, and the jumps converge along a subsequence
(`LGT.CompactGroup.exists_class_jump`). The new value of a link has a stochastic matrix `K` with
entries at most `n / |X|`. In the estimate of the histories with bad cubes the values of the runs
are summed in the order of the times. The weight of a run then costs one factor `n` only
(`LGT.RunConstraints.pays_of_time`), and so only the product `n μ(B)` enters.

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

/-- **From the labels to the compact group.** The couplings `b x` and `h x` depend on a parameter
`x`, and the sum of all couplings for a vertex grows by `w` for each unit of `x`. If the limits of
the largest eigenvalues have one jump of the slope for all systems of labels, the energy has one. -/
theorem exists_class_jump (hν : IsClassDensity μ ν) (hC : ∀ g, ν g ≤ .ofReal n)
    (hd : 2 ≤ d) (hB : IsBall B) (ha : 0 < a) (hJ : 0 < J) {b h : ℝ → ℝ} {A A' w η : ℝ}
    (hA : 0 ≤ A) (hb : ∀ x, 0 ≤ x → 0 ≤ b x) (hh : ∀ x, 0 ≤ x → 0 ≤ h x)
    (hw : ∀ x y, vertexWeight d a (b y) J (h y) - vertexWeight d a (b x) J (h x) = w * (y - x))
    {e : ℝ → ℝ} (he : ∀ x, 0 ≤ x → IsClassEnergyDensity μ B ν d a (b x) J (h x) (e x))
    (hjump : ∀ (X : Type) [SquareValues X] [Fintype X] [DecidableEq X] (S : X → X → ℝ),
      IsStochastic S → (∀ x y, S (SquareValues.rev x) (SquareValues.rev y) = S x y) → 1 ≤ n →
      (∀ x y, S x y ≤ n / Fintype.card X) → ∀ κ : ℕ, SquareValues.IsBounded X κ →
      n * κ ≤ n * μ.real B * Fintype.card X →
      ∀ (l : ℝ → ℕ → ℝ), (∀ x m, ∃ φ, KernelRates.IsTop (Squares.rate a J)
        (squareKernels (2 * (m + 1)) d S) (labelPot (2 * (m + 1)) d (b x) (h x)) (l x m) φ) →
      ∀ t : ℝ → ℝ, (∀ x ∈ Set.Ioo A A', Tendsto
        (fun m : ℕ ↦ l x m / ((2 * (m + 1) : ℕ) : ℝ) ^ d) (hyperfilter ℕ) (𝓝 (t x))) →
      ∃ c ∈ Set.Icc A A', (∀ x y, A < x → x < y → y < c → t y - t x ≤ w * η * (y - x)) ∧
        ∀ x y, c < x → x < y → y < A' → w * (1 - η) * (y - x) ≤ t y - t x) :
    ∃ c ∈ Set.Icc A A', (∀ x y, A < x → x < y → y < c → w * (1 - η) * (y - x) ≤ e y - e x) ∧
      ∀ x y, c < x → x < y → y < A' → e y - e x ≤ w * η * (y - x) := by
  obtain ⟨Y, hY, hfine, hdfine⟩ := exists_density_fine_labels μ hB
  have hdf : IsDensityFine Y ν := hdfine ν _ hν.measurable ENNReal.ofReal_ne_top hC
  have hn := hν.one_le_real hC
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hBm := hB.isOpen.measurableSet
  have hF : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  -- the eigenvalues and their limits
  choose l hl using fun (k : ℕ) (x : ℝ) (m : ℕ) ↦
    exists_isMixedTop hν hB (Y k) (hY k) ha hJ (b x) (h x) k (2 * (m + 1)) d
  have hlim : ∀ (k : ℕ) (x : ℝ), ∃ t : ℝ, 0 ≤ x →
      Tendsto (fun m : ℕ ↦ l k x m / ((2 * (m + 1) : ℕ) : ℝ) ^ d) (hyperfilter ℕ) (𝓝 t) :=
    fun k x ↦ by
      by_cases hx : 0 ≤ x
      swap
      · exact ⟨0, fun h1 ↦ absurd h1 hx⟩
      have hbx := hb x hx
      have hhx := hh x hx
      let := (Y k).values hB (hY k)
      have h1 : ∀ m : ℕ, l k x m / ((2 * (m + 1) : ℕ) : ℝ) ^ d ∈
          Set.Icc 0 (vertexWeight d a (b x) J (h x) + a * d) := fun m ↦ by
        have hL0 : (0 : ℝ) < ((2 * (m + 1) : ℕ) : ℝ) ^ d := by positivity
        have h2 := (hl k x m).lowest_le hν hB ha.le hbx hJ.le hhx (mixPart_pos k).le
        have h3 : 0 ≤ lowestDensityEnergy μ ν (hypercubicTorus (2 * (m + 1)) d)
            (hypercubicSquares (2 * (m + 1)) d) B a (b x) J (h x) :=
          lowestValue_nonneg (densityTwoFieldForm_nonneg hν ha.le hbx hJ.le hhx)
        rw [torusWeight_eq hd, (cards_hypercubic (L := 2 * (m + 1)) hd).2.1] at h2
        have h4 : a * mixPart k * (d * ((2 * (m + 1) : ℕ) : ℝ) ^ d) ≤
            a * 1 * (d * ((2 * (m + 1) : ℕ) : ℝ) ^ d) := by
          gcongr
          exact mixPart_le k
        refine ⟨div_nonneg (mixed_top_nonneg (Y k) hν hB (hY k) ha.le hbx hJ.le hhx (hl k x m))
          hL0.le, (div_le_iff₀ hL0).2 ?_⟩
        rw [add_mul]
        linarith
      obtain ⟨t, -, ht⟩ := isCompact_Icc.ultrafilter_le_nhds'
        ((hyperfilter ℕ).map fun m : ℕ ↦ l k x m / ((2 * (m + 1) : ℕ) : ℝ) ^ d)
        (Ultrafilter.mem_map.2 (univ_mem' h1))
      exact ⟨t, fun _ ↦ ht⟩
  choose t ht using hlim
  choose c hc hc1 hc2 using fun k ↦ by
    let := (Y k).values hB (hY k)
    exact hjump (Y k).X _ ((Y k).isStochastic_mixed hν (mixPart_pos k).le (mixPart_le k))
      ((Y k).mixed_rev hν) hn ((Y k).mixed_le hn hC (mixPart_pos k).le (mixPart_le k)) _
      ((Y k).isBounded B hBm hB.conj hB.inv (hY k).flat (hY k).aligned)
      (by
        rw [mul_assoc, mul_comm (μ.real B)]
        exact mul_le_mul_of_nonneg_left
          (Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg))
          (zero_le_one.trans hn))
      (l k) (hl k) (t k) fun x hx ↦ ht k x (hA.trans hx.1.le)
  obtain ⟨c₀, hc₀, ψ, hψ, hcψ⟩ := isCompact_Icc.tendsto_subseq hc
  have hconv : ∀ x, 0 ≤ x → Tendsto (fun n ↦ t (ψ n) x) atTop
      (𝓝 (vertexWeight d a (b x) J (h x) - e x)) := fun x hx ↦
    (tendsto_mixed_limits hν hd hB hY hfine hdf ha (hb x hx) hJ (hh x hx) (he x hx) hF
      (l := fun k ↦ l k x) (fun k m ↦ hl k x m) fun k ↦ ht k x hx).comp hψ.tendsto_atTop
  refine ⟨c₀, hc₀, fun x y hx hxy hy ↦ ?_, fun x y hx hxy hy ↦ ?_⟩
  · have hx0 : 0 ≤ x := hA.trans hx.le
    have h1 := le_of_tendsto ((hconv y (hx0.trans hxy.le)).sub (hconv x hx0))
      ((hcψ.eventually (lt_mem_nhds hy)).mono fun n hn ↦ hc1 (ψ n) x y hx hxy hn)
    linarith [hw x y]
  · have hx0 : 0 ≤ x := (hA.trans hc₀.1).trans hx.le
    have h1 := ge_of_tendsto ((hconv y (hx0.trans hxy.le)).sub (hconv x hx0))
      ((hcψ.eventually (gt_mem_nhds hx)).mono fun n hn ↦ hc2 (ψ n) x y hn hxy hy)
    linarith [hw x y]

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
  obtain ⟨c, hc, hj1, hj2⟩ := exists_class_jump (b := fun _ ↦ b) (h := fun h ↦ h) (A := 0)
    (A' := (m₁ - m₀) / d + 2 * θ * m₁ / d + 1) (w := d) (η := ε) hν hC hd hB ha hJ le_rfl
    (fun _ _ ↦ hb.le) (fun _ hh ↦ hh) (fun x y ↦ by unfold vertexWeight; ring) he
    fun X _ _ _ S hS hSr _ hSn κ hX hκ l hl t ht ↦ exists_jump_kernel_label hd hS
      Nat.hyperfilter_le_atTop ha.le hJ.le hε (by linarith) (div_pos hT hm0) (by linarith)
      (fun h hh ↦ (H X S hS hSr n hn hSn κ hX (hκ.trans (mul_le_mul_of_nonneg_right
        (hμB.trans (min_le_left _ _)) (Nat.cast_nonneg _))) hm0
        ((min_le_left _ _).trans (min_le_left _ _)) ((min_le_left _ _).trans (min_le_right _ _)) hmJ
        ((le_max_left _ _).trans hK') ((le_max_right _ _).trans hK') hh.1.le).mono
          fun m hm ↦ hm.mono fun r hr _ ↦ hr.1) hl ht
  obtain ⟨p1, p2, p3⟩ := corner_of_jump (concaveOn_classDensity (b := fun _ ↦ b) (h := fun h ↦ h)
    hν he ha.le (fun _ _ ↦ hb.le) hJ.le (fun _ hh ↦ hh)
      (fun x y s s' h ↦ by rw [← add_mul, h, one_mul]) fun _ _ _ _ _ ↦ rfl) hd0 hθ0 hm₁0.le hε4
    (m₀ := m₀) (m₁ := m₁) (fun x hx ↦ by
      have h1 := (he x hx).bounds hν hC hB hd ha.le hb.le hJ.le hx
      rwa [leastOfThree_eq_field] at h1) le_rfl (by linarith) (by linarith) hc hj1 hj2
  exact ⟨c, by linarith [(abs_le.1 p1).1], p1, p2, p3⟩

/-- **A corner in the coupling `b` of the plaquettes**, as
`LGT.CompactGroup.exists_class_corner`. -/
theorem exists_class_corner_plaquette (hd : 2 ≤ d) (K : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (B : Set G), IsBall B →
      ∀ n : ℝ, n * μ.real B ≤ θ →
      ∀ ν : G → ℝ≥0∞, IsClassDensity μ ν → (∀ g, ν g ≤ .ofReal n) →
      ∀ a J h s : ℝ, 0 < a → 0 < J → 0 ≤ h → 0 < s →
      s = (min (d * a + d * h) (d * a + J) - d * h) / squaresPerVertex d →
      max a J ≤ K * min (min a J) s →
      ∀ e : ℝ → ℝ, (∀ b, 0 ≤ b → IsClassEnergyDensity μ B ν d a b J h (e b)) → ∃ b_c : ℝ, 0 < b_c ∧
        |b_c - s| ≤ 2 * (2 * √(n * μ.real B)) * min (d * a + d * h) (d * a + J) /
          squaresPerVertex d ∧
        (∀ x y, 0 ≤ x → x < y → y < b_c →
          squaresPerVertex d * (1 - ε) * (y - x) ≤ e y - e x) ∧
        ∀ x y, b_c < x → x < y → e y - e x ≤ squaresPerVertex d * ε * (y - x) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hD0 := squaresPerVertex_pos hd
  have hD1 := one_le_squaresPerVertex hd
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  obtain ⟨θ₁, hθ₁, T, hT, H⟩ := exists_densities_kernel hd (by linarith : 1 ≤ 2 * max K 1) hε
  set θ₂ : ℝ := (1 / (16 * ((d + 1) * max K 1))) ^ 2 with hθ₂
  refine ⟨min θ₁ θ₂, lt_min hθ₁ (by positivity), fun G _ _ _ _ _ _ _ μ _ _ B hB n hμB ν hν hC
    a J h s ha hJ hh hs0 hs hK e he ↦ ?_⟩
  have hn := hν.one_le_real hC
  set M := min (min a J) s with hM
  have hM0 : 0 < M := lt_min (lt_min ha hJ) hs0
  have hMs : M ≤ s := min_le_right _ _
  have hMa : M ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hMJ : M ≤ J := (min_le_left _ _).trans (min_le_right _ _)
  have hK' : max a J ≤ max K 1 * M :=
    hK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0.le)
  have haK := (le_max_left a J).trans hK'
  have hJK := (le_max_right a J).trans hK'
  set θ := 2 * √(n * μ.real B) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set m₁ := min (d * a + d * h) (d * a + J) with hm₁
  have hm₁0 : 0 < m₁ := lt_min (by positivity) (by positivity)
  have hθm : θ * m₁ ≤ 1 / 8 * s := by
    have h1 : m₁ ≤ (d + 1) * max K 1 * M := by
      have h2 := mul_le_mul_of_nonneg_left haK hd0.le
      have h3 : m₁ ≤ d * a + J := min_le_right _ _
      linarith
    have h2 : θ ≤ 1 / (8 * ((d + 1) * max K 1)) := by
      have h3 : √(n * μ.real B) ≤ 1 / (16 * ((d + 1) * max K 1)) :=
        Real.sqrt_le_iff.2 ⟨by positivity, hμB.trans (min_le_right _ _)⟩
      calc θ ≤ 2 * (1 / (16 * ((d + 1) * max K 1))) := mul_le_mul_of_nonneg_left h3 two_pos.le
        _ = _ := by field_simp; norm_num
    calc θ * m₁ ≤ 1 / (8 * ((d + 1) * max K 1)) * ((d + 1) * max K 1 * M) :=
          mul_le_mul h2 h1 hm₁0.le (by positivity)
      _ = 1 / 8 * M := by field_simp
      _ ≤ _ := by linarith
  have hp : 2 * θ * m₁ / squaresPerVertex d ≤ s / 4 :=
    (div_le_self (by positivity) hD1).trans (by linarith)
  obtain ⟨c, hc, hj1, hj2⟩ := exists_class_jump (b := fun b ↦ b) (h := fun _ ↦ h) (A := s / 2)
    (A' := 2 * s) (w := squaresPerVertex d) (η := ε) hν hC hd hB ha hJ (half_pos hs0).le
    (fun _ hb ↦ hb) (fun _ _ ↦ hh) (fun x y ↦ by unfold vertexWeight; ring) he
    fun X _ _ _ S hS hSr _ hSn κ hX hκ l hl t ht ↦ exists_jump_kernel_label_plaquette hd hS
      Nat.hyperfilter_le_atTop ha.le hJ.le hε (by linarith) (div_pos hT (half_pos hM0))
      (by linarith) (fun b hb ↦ (H X S hS hSr n hn hSn κ hX
        (hκ.trans (mul_le_mul_of_nonneg_right (hμB.trans (min_le_left _ _)) (Nat.cast_nonneg _)))
          (half_pos hM0) (by linarith : M / 2 ≤ a) (by linarith [hb.1]) (by linarith : M / 2 ≤ J)
          (by linarith) (by linarith) hh).mono fun m hm ↦ hm.mono fun r hr _ ↦ hr.2) hl ht
  have hconc := concaveOn_classDensity (b := fun b ↦ b) (h := fun _ ↦ h) hν he ha.le
    (fun _ hb ↦ hb) hJ.le (fun _ _ ↦ hh) (fun _ _ _ _ _ ↦ rfl) fun x y s s' h ↦ by
      rw [← add_mul, h, one_mul]
  obtain ⟨p1, p2, p3⟩ := corner_of_jump hconc hD0 hθ0 hm₁0.le hε4 (m₀ := d * h) (m₁ := m₁)
    (fun x hx ↦ by
      have h1 := (he x hx).bounds hν hC hB hd ha.le hx hJ.le hh
      rwa [leastOfThree_eq_plaquette] at h1) (half_pos hs0).le (by rw [← hs]; linarith)
    (by rw [← hs]; linarith) hc hj1 hj2
  rw [← hs] at p1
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

theorem mul_le_of_pow_mul_le {p Z x m θ : ℝ} (hZ : 0 < Z) (hp : p ≤ Z * x) (hm : 0 ≤ m)
    (h : x * m ≤ θ / Z) : p * m ≤ θ := by
  refine (mul_le_mul_of_nonneg_right hp hm).trans ?_
  rw [mul_assoc]
  exact (le_div_iff₀' hZ).1 h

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

omit [SecondCountableTopology G] hTh hinj hd hε hε4 in
/-- The value of the heat density at the identity is bounded by a power of `1 + 1/s`. -/
theorem exists_heatDensity_one_le : ∃ Z : ℝ, 0 < Z ∧ ∀ s : ℝ, 0 < s →
    heatDensity b hfin s 1 ≤ Z * (1 + 1 / s) ^ (2 * Fintype.card n ^ 2) := by
  obtain ⟨Z, hZ1, hZ⟩ := exists_sum_exp_casimir_le_pow μ hD hU hT
  refine ⟨Z, zero_lt_one.trans_le hZ1, fun s hs ↦ ?_⟩
  rw [heatDensity_one hb hev hT hfin hsum hs]
  exact (hsum s hs).tsum_le_of_sum_le fun t ↦ hZ hb hev hev0 hs t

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
  obtain ⟨Z, hZ0, hZ⟩ := exists_heatDensity_one_le hb hev hT hfin hsum hev0
  refine ⟨θ / Z, div_pos hθ hZ0, fun s hs B hB h a b' J ha hb' hJ hK e he ↦ ?_⟩
  have h2 := mul_le_of_pow_mul_le hZ0 (hZ s hs) measureReal_nonneg h
  obtain ⟨c, hc, -, h3, h4⟩ := H G μ B hB _ h2 _
    (isClassDensity_heatDensity hb hev hT hfin hsum hTh hinj hev0 hs)
    (ofReal_heatDensity_le hb hev hT hfin hsum hs) a b' J ha hb' hJ hK e he
  exact ⟨c, hc, h3, h4⟩

end LGT.YangMills

end
