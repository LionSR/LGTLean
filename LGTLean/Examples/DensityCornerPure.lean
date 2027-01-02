/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.ClassDensities
import LGTLean.Models.PureGauge.CompactPure

/-!
# A corner of the energy of the pure gauge theory for a compact group

Let `G` be a compact group with a countable base, `ν ≤ n` a class density on `G` and `B` an open set
around `1` that is invariant under conjugation and inversion. On the gauge-invariant functions in
`L²` of the links of the torus `(ℤ/L)^d`, `d ≥ 2`, let `H = a Σ_e (1 - ν*_e) + b Σ_p (1 - Q_p)`,
where `ν*_e` is the average over the multiplications of `U_e` with the weight `ν` and `Q_p` the
projection on the functions that vanish unless the holonomy of `p` is in `B`. For `ν = 1`, `ν*_e` is
the average over `U_e`.

* `LGT.CompactGroup.exists_class_corner_pure`: **if `n μ(B)` is at most a number that depends on `d`
  and `ε` only, the lowest energy per vertex of the gauge-invariant functions, as a function of `b`,
  has one corner `b_c`**, near `2 a / (d - 1)`. Before it nearly all plaquettes have a holonomy
  outside of `B` in all gauge-invariant functions with nearly the lowest energy, and after it nearly
  none.
* `LGT.YangMills.exists_heat_corner_pure`: **this for the heat kernel `ν = p_s`**, so that
  `1 - ν*_e` is the function `1 - e^{-s C}` of the Casimir operator `C` of the link
  (`LGT.YangMills.hasSum_heatForm`), for all `s > 0` and `B` with `(1 + 1/s)^(2 N²) μ(B) ≤ θ`.

For `ν = 1` and `SU(N)` see `LGT.CompactGroup.exists_specialUnitary_corner_pure`.

*Proof.* The lowest energy of the gauge-invariant functions is that of all functions for `h = 0` and
any energy `J` of a charge (`LGT.CompactGroup.lowestDensityEnergy_invariant`). So this is the corner
in the coupling of the plaquettes (`LGT.CompactGroup.exists_class_corner_plaquette`) for `J = a`.

**What is not proved.** For the Casimir operator itself, the limit `s → 0` with a fixed `B`, nothing
follows. The term of a plaquette is an indicator, not that of Wilson. Nothing is said on gaps, on a
string tension, or on a continuum limit, and the bound of `n μ(B)` is not computed.
-/

open MeasureTheory Finset Function Filter
open scoped ENNReal Topology

noncomputable section

namespace LGT.CompactGroup

open Hypercubic GroupElement

section Pure

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (B : Set G) (ν : G → ℝ≥0∞) {d : ℕ}
  {a b J : ℝ}

/-- **`x` is the lowest energy per vertex of the gauge-invariant functions** in the limit of large
tori. -/
def IsPureClassDensity (d : ℕ) (a b x : ℝ) : Prop :=
  ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], E₀ L =
    lowestValue (gaugeInvariantL2 μ (hypercubicTorus L d))
      (densityTwoFieldForm μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b 0 0)) →
      Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ d) atTop (𝓝 x)

/-- **A gauge-invariant function with nearly the lowest energy**, up to `η` for each vertex. -/
def IsNearlyLowestPure {L : ℕ} [NeZero L] (a b η : ℝ) (f : TorusL2 μ d L) : Prop :=
  f ∈ gaugeInvariantL2 μ (hypercubicTorus L d) ∧ f ≠ 0 ∧
    densityTwoFieldForm μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b 0 0 f ≤
      (lowestValue (gaugeInvariantL2 μ (hypercubicTorus L d))
        (densityTwoFieldForm μ ν (hypercubicTorus L d) (hypercubicSquares L d) B a b 0 0) +
          η * (L : ℝ) ^ d) * ‖f‖ ^ 2

variable {μ B ν}

theorem isPureClassDensity_iff (hν : IsClassDensity μ ν) (hB : IsBall B) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hJ : 0 ≤ J) {x : ℝ} :
    IsPureClassDensity μ B ν d a b x ↔ IsClassEnergyDensity μ B ν d a b J 0 x := by
  refine forall_congr' fun E₀ ↦ imp_congr_left (forall_congr' fun L ↦ forall_congr' fun _ ↦ ?_)
  rw [lowestDensityEnergy_invariant hν hB.isOpen.measurableSet hB.conj ha hb hJ]

theorem IsNearlyLowestPure.isNearlyLowest (hν : IsClassDensity μ ν) (hB : IsBall B)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) {L : ℕ} [NeZero L] {η : ℝ}
    {f : TorusL2 μ d L} (hf : IsNearlyLowestPure μ B ν a b η f) :
    IsNearlyLowest μ B ν a b J 0 η f := by
  refine ⟨hf.2.1, ?_⟩
  have h1 := hf.2.2
  rw [lowestDensityEnergy_invariant hν hB.isOpen.measurableSet hB.conj ha hb hJ,
    ← classTorusEnergy_eq] at h1
  rwa [densityTwoFieldForm_of_gaugeInvariant hf.1]

end Pure

/-- **A corner of the energy of the pure gauge theory for a compact group and a
class density.** See the module
docstring. -/
theorem exists_class_corner_pure {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (B : Set G), IsBall B →
      ∀ n : ℝ, n * μ.real B ≤ θ →
      ∀ ν : G → ℝ≥0∞, IsClassDensity μ ν → (∀ g, ν g ≤ .ofReal n) → ∀ a : ℝ, 0 < a →
      ∃ e : ℝ → ℝ, (∀ b, 0 ≤ b → IsPureClassDensity μ B ν d a b (e b)) ∧ ∃ b_c : ℝ, 0 < b_c ∧
        |b_c - 2 * a / (d - 1)| ≤ 8 * a * √(n * μ.real B) / (d - 1) ∧
        (∀ x y, 0 ≤ x → x < y → y < b_c →
          squaresPerVertex d * (1 - ε) * (y - x) ≤ e y - e x) ∧
        (∀ x y, b_c < x → x < y → e y - e x ≤ squaresPerVertex d * ε * (y - x)) ∧
        ∀ b δ, 0 ≤ b → b ≠ b_c → 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
          (f : TorusL2 μ d L), IsNearlyLowestPure μ B ν a b η f →
            (b < b_c → 1 - ε - δ ≤ plaquetteDensity μ B f) ∧
              (b_c < b → plaquetteDensity μ B f ≤ ε + δ) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  obtain ⟨θ, hθ, H⟩ := exists_class_corner_plaquette hd d hε hε4
  refine ⟨θ, hθ, fun G _ _ _ _ _ _ _ μ _ _ B hB n hμ ν hν hC a
    ha ↦ ?_⟩
  have h1 : ∀ b : ℝ, ∃ x, 0 ≤ b → IsClassEnergyDensity μ B ν d a b a 0 x := fun b ↦ by
    by_cases hb : 0 ≤ b
    · obtain ⟨x, hx⟩ := exists_classEnergyDensity hν hC hB hd ha hb ha (h := 0) le_rfl
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h2 ↦ absurd h2 hb⟩
  choose e he using h1
  have hmin : min (d * a + d * 0) (d * a + a) = d * a := by
    rw [mul_zero, add_zero]
    exact min_eq_left (by linarith)
  have hs : 2 * a / (d - 1) = (d * a) / squaresPerVertex d := by
    unfold squaresPerVertex
    field_simp
  have hs0 : 0 < 2 * a / (d - 1) := by positivity
  have hK : max a a ≤ d * min (min a a) (2 * a / (d - 1)) := by
    rw [max_self, min_self]
    have h1 : a ≤ d * a := le_mul_of_one_le_left ha.le (by linarith)
    have h2 : a ≤ d * (2 * a / (d - 1)) := by
      rw [← mul_div_assoc, le_div_iff₀ hd1]
      nlinarith
    rcases min_choice a (2 * a / (d - 1)) with h | h <;> rw [h] <;> assumption
  obtain ⟨c, hc0, hc, h1, h2⟩ := H G μ B hB n hμ ν hν hC a a 0 (2 * a / (d - 1)) ha ha le_rfl hs0
    (by rw [hmin, mul_zero, sub_zero, hs]) hK e he
  refine ⟨e, fun b hb ↦ (isPureClassDensity_iff hν hB ha.le hb ha.le).2 (he b hb), c, hc0,
    hc.trans (le_of_eq ?_), h1, h2, fun b δ hb hne hδ ↦ ?_⟩
  · rw [hmin]
    unfold squaresPerVertex
    field_simp
    ring
  · obtain ⟨η, hη, h3⟩ := eventually_plaquetteDensity hν hd ha.le ha.le le_rfl he hc0 h1 h2 hb hne
      hδ
    exact ⟨η, hη, h3.mono fun L h4 _ f hf ↦ h4 f (hf.isNearlyLowest hν hB ha.le hb ha.le)⟩

end LGT.CompactGroup

namespace LGT.YangMills

open Matrix ManyBody LGT.RepFunctions CompactGroup
open Hypercubic (squaresPerVertex)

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
  {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)

include hb hev hT hsum hTh hinj hev0 hd hε hε4

/-- **A corner of the energy of the pure gauge theory with the electric energy `1 - p_s*` of the
heat kernel**, a function of the Casimir operator (`LGT.YangMills.hasSum_heatForm`), on the
gauge-invariant functions. The number `θ > 0` does not depend on `s`, `B` or `a`. -/
theorem exists_heat_corner_pure :
    ∃ θ : ℝ, 0 < θ ∧ ∀ s : ℝ, 0 < s → ∀ B : Set G, IsBall B →
      (1 + 1 / s) ^ (2 * Fintype.card n ^ 2) * μ.real B ≤ θ → ∀ a : ℝ, 0 < a →
      ∃ e : ℝ → ℝ, (∀ t, 0 ≤ t → IsPureClassDensity μ B
          (fun u ↦ ENNReal.ofReal (heatDensity b hfin s u)) d a t (e t)) ∧
        ∃ b_c : ℝ, 0 < b_c ∧
          (∀ x y, 0 ≤ x → x < y → y < b_c →
            squaresPerVertex d * (1 - ε) * (y - x) ≤ e y - e x) ∧
          (∀ x y, b_c < x → x < y → e y - e x ≤ squaresPerVertex d * ε * (y - x)) ∧
          ∀ t δ, 0 ≤ t → t ≠ b_c → 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
            (f : TorusL2 μ d L), IsNearlyLowestPure μ B
              (fun u ↦ ENNReal.ofReal (heatDensity b hfin s u)) a t η f →
              (t < b_c → 1 - ε - δ ≤ plaquetteDensity μ B f) ∧
                (b_c < t → plaquetteDensity μ B f ≤ ε + δ) := by
  obtain ⟨θ, hθ, H⟩ := exists_class_corner_pure hd hε hε4
  obtain ⟨Z, hZ0, hZ⟩ := exists_heatDensity_one_le hb hev hT hfin hsum hev0
  refine ⟨θ / Z, div_pos hθ hZ0, fun s hs B hB h a ha ↦ ?_⟩
  obtain ⟨e, he, c, hc, -, h⟩ := H G μ B hB _
    (mul_le_of_pow_mul_le hZ0 (hZ s hs) measureReal_nonneg h) _
    (isClassDensity_heatDensity hb hev hT hfin hsum hTh hinj hev0 hs)
    (ofReal_heatDensity_le hb hev hT hfin hsum hs) a ha
  exact ⟨e, he, c, hc, h⟩

end LGT.YangMills

end
