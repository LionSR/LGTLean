/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SpecialUnitaryCorner
import LGTLean.Models.PureGauge.CompactPure

/-!
# A corner of the energy of the pure gauge theory for a compact group

Let `G` be a compact group with a countable base and `B` an open set around `1` that is invariant
under conjugation and inversion. On the gauge-invariant functions in `L²` of the links of the torus
`(ℤ/L)^d`, `d ≥ 2`, let `H = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p)`, where `P_e` is the average over
`U_e` and `Q_p` the projection on the functions that vanish unless the holonomy of `p` is in `B`.

* `LGT.CompactGroup.exists_compact_corner_plaquette`: the energy in two fields has one corner as a
  function of the coupling `b` of the plaquettes, if `μ(B)` is small.
* `LGT.CompactGroup.exists_compact_corner_pure`: **if `μ(B)` is at most a number that depends on `d`
  and `ε` only, the lowest energy per vertex of the gauge-invariant functions, as a function of `b`,
  has one corner `b_c`**, near `2 a / (d - 1)`. Before it nearly all plaquettes have a holonomy
  outside of `B` in all gauge-invariant functions with nearly the lowest energy, and after it nearly
  none.
* `LGT.CompactGroup.exists_specialUnitary_corner_pure`: this for `SU(N)`, `N ≥ 2`, and the sets
  `Re tr (1 - g) < δ` for all small `δ`.

*Proof.* The lowest energy of the gauge-invariant functions is that of all functions for `h = 0` and
any energy `J` of a charge (`LGT.CompactGroup.lowestEnergy_invariant`).

**What is not proved.** The electric term is a sum of projections, not the Casimir operator, and the
term of a plaquette is an indicator, not that of Wilson. Nothing is said on gaps, on a string
tension, or on a continuum limit, and the bound of `μ(B)` is not computed.
-/

open MeasureTheory Finset Function Filter Matrix
open scoped Topology

noncomputable section

namespace LGT.CompactGroup

open Hypercubic GroupElement

/-- **A corner in the coupling `b` of the plaquettes**, as
`LGT.CompactGroup.exists_compact_corner`. -/
theorem exists_compact_corner_plaquette {d : ℕ} (hd : 2 ≤ d) (K : ℝ) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (B : Set G), IsBall B →
      μ.real B ≤ θ → ∀ a J h s : ℝ, 0 < a → 0 < J → 0 ≤ h → 0 < s →
      s = (min (d * a + d * h) (d * a + J) - d * h) / squaresPerVertex d →
      max a J ≤ K * min (min a J) s →
      ∀ e : ℝ → ℝ, (∀ b, 0 ≤ b → IsCompactDensity μ B d a b J h (e b)) → ∃ b_c : ℝ, 0 < b_c ∧
        |b_c - s| ≤ 2 * √(μ.real B) * min (d * a + d * h) (d * a + J) / squaresPerVertex d ∧
        (∀ x y, 0 ≤ x → x < y → y < b_c →
          squaresPerVertex d * (1 - ε) * (y - x) ≤ e y - e x) ∧
        ∀ x y, b_c < x → x < y → e y - e x ≤ squaresPerVertex d * ε * (y - x) := by
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (by omega)
  have hD0 := squaresPerVertex_pos hd
  have hD1 := one_le_squaresPerVertex hd
  have hK1 : 1 ≤ max K 1 := le_max_right _ _
  obtain ⟨θ₁, hθ₁, T, hT, H⟩ := exists_densitiesFor hd (by linarith : 1 ≤ 2 * max K 1) hε
  set θ₂ : ℝ := (1 / (8 * ((d + 1) * max K 1))) ^ 2 with hθ₂
  refine ⟨min θ₁ θ₂, lt_min hθ₁ (by positivity), fun G _ _ _ _ _ _ _ μ _ _ B hB hμB a J h s ha hJ
    hh hs0 hs hK e he ↦ ?_⟩
  set ν := min (min a J) s with hν
  have hν0 : 0 < ν := lt_min (lt_min ha hJ) hs0
  have hνs : ν ≤ s := min_le_right _ _
  have hνa : ν ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hνJ : ν ≤ J := (min_le_left _ _).trans (min_le_right _ _)
  have hK' : max a J ≤ max K 1 * ν :=
    hK.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hν0.le)
  have haK := (le_max_left a J).trans hK'
  have hJK := (le_max_right a J).trans hK'
  set θ := √(μ.real B) with hθ
  have hθ0 : 0 ≤ θ := Real.sqrt_nonneg _
  set m₁ := min (d * a + d * h) (d * a + J) with hm₁
  have hm₁0 : 0 < m₁ := lt_min (by positivity) (by positivity)
  have hθm : θ * m₁ ≤ 1 / 8 * s := by
    have h1 : m₁ ≤ (d + 1) * max K 1 * ν := by
      have h2 := mul_le_mul_of_nonneg_left haK hd0.le
      have h3 : m₁ ≤ d * a + J := min_le_right _ _
      linarith
    have h2 : θ ≤ 1 / (8 * ((d + 1) * max K 1)) :=
      Real.sqrt_le_iff.2 ⟨by positivity, hμB.trans (min_le_right _ _)⟩
    calc θ * m₁ ≤ 1 / (8 * ((d + 1) * max K 1)) * ((d + 1) * max K 1 * ν) :=
          mul_le_mul h2 h1 hm₁0.le (by positivity)
      _ = 1 / 8 * ν := by field_simp
      _ ≤ _ := by linarith
  have hp : 2 * θ * m₁ / squaresPerVertex d ≤ s / 4 :=
    (div_le_self (by positivity) hD1).trans (by linarith)
  obtain ⟨c, hc, hj1, hj2⟩ := exists_jump_of_labels (b := fun b ↦ b) (h := fun _ ↦ h) (A := s / 2)
    (A' := 2 * s) (w := squaresPerVertex d) (η := ε) hd hB ha hJ (half_pos hs0).le
    (fun _ hb ↦ hb) (fun _ _ ↦ hh) (fun x y ↦ by unfold vertexWeight; ring) he
    fun X _ _ _ κ hX hκ l hl t ht ↦ exists_jump_label_plaquette hd Nat.hyperfilter_le_atTop ha.le
      hJ.le hε (by linarith) (div_pos hT (half_pos hν0)) (by linarith) (fun b hb ↦ (H X κ hX
        (hκ.trans (mul_le_mul_of_nonneg_right (hμB.trans (min_le_left _ _)) (Nat.cast_nonneg _)))
          (half_pos hν0) (by linarith : ν / 2 ≤ a) (by linarith [hb.1]) (by linarith : ν / 2 ≤ J)
          (by linarith) (by linarith) hh).mono fun m hm ↦ hm.mono fun r hr _ ↦ hr.2) hl ht
  have hconc := concaveOn_density (b := fun b ↦ b) (h := fun _ ↦ h) he ha.le (fun _ hb ↦ hb) hJ.le
    (fun _ _ ↦ hh) (fun _ _ _ _ _ ↦ rfl) fun x y s s' h ↦ by rw [← add_mul, h, one_mul]
  obtain ⟨p1, p2, p3⟩ := corner_of_jump hconc hD0 hθ0 hm₁0.le hε4 (m₀ := d * h) (m₁ := m₁)
    (fun x hx ↦ by
      have h1 := (he x hx).bounds hB hd ha.le hx hJ.le hh
      rwa [leastOfThree_eq_plaquette] at h1) (half_pos hs0).le (by rw [← hs]; linarith)
    (by rw [← hs]; linarith) hc hj1 hj2
  rw [← hs] at p1
  exact ⟨c, by linarith [(abs_le.1 p1).1], p1, p2, p3⟩

section Pure

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (B : Set G) {d : ℕ} {a b J : ℝ}

/-- **`x` is the lowest energy per vertex of the gauge-invariant functions** in the limit of large
tori. -/
def IsPureCompactDensity (d : ℕ) (a b x : ℝ) : Prop :=
  ∀ E₀ : ℕ → ℝ, (∀ (L : ℕ) [NeZero L], E₀ L = lowestEnergy μ (hypercubicTorus L d)
    (hypercubicSquares L d) B (gaugeInvariantL2 μ (hypercubicTorus L d)) a b 0 0) →
      Tendsto (fun L : ℕ ↦ E₀ L / (L : ℝ) ^ d) atTop (𝓝 x)

/-- **A gauge-invariant function with nearly the lowest energy**, up to `η` for each vertex. -/
def IsNearlyLowestPure {L : ℕ} [NeZero L] (a b η : ℝ) (f : TorusL2 μ d L) : Prop :=
  f ∈ gaugeInvariantL2 μ (hypercubicTorus L d) ∧ f ≠ 0 ∧
    twoFieldForm μ (hypercubicTorus L d) (hypercubicSquares L d) B a b 0 0 f ≤
      (lowestEnergy μ (hypercubicTorus L d) (hypercubicSquares L d) B
        (gaugeInvariantL2 μ (hypercubicTorus L d)) a b 0 0 + η * (L : ℝ) ^ d) * ‖f‖ ^ 2

variable {μ B}

theorem isPureCompactDensity_iff (hB : IsBall B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J) {x : ℝ} :
    IsPureCompactDensity μ B d a b x ↔ IsCompactDensity μ B d a b J 0 x := by
  refine forall_congr' fun E₀ ↦ imp_congr_left (forall_congr' fun L ↦ forall_congr' fun _ ↦ ?_)
  rw [lowestEnergy_invariant hB.isOpen.measurableSet hB.conj ha hb hJ]

theorem IsNearlyLowestPure.isNearlyLowest (hB : IsBall B) (ha : 0 ≤ a) (hb : 0 ≤ b) (hJ : 0 ≤ J)
    {L : ℕ} [NeZero L] {η : ℝ} {f : TorusL2 μ d L} (hf : IsNearlyLowestPure μ B a b η f) :
    IsNearlyLowest μ B a b J 0 η f := by
  refine ⟨hf.2.1, ?_⟩
  have h1 := hf.2.2
  rw [lowestEnergy_invariant hB.isOpen.measurableSet hB.conj ha hb hJ, ← torusEnergy_eq] at h1
  refine (le_of_eq ?_).trans h1
  rw [twoFieldForm, twoFieldForm, excitedForm_eq_zero (K := chargeFree μ _) fun v ↦
    gaugeInvariantL2_le_chargeFree v hf.1]
  ring

end Pure

/-- **A corner of the energy of the pure gauge theory for a compact group.** See the module
docstring. -/
theorem exists_compact_corner_pure {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ θ : ℝ, 0 < θ ∧ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (B : Set G), IsBall B →
      μ.real B ≤ θ → ∀ a : ℝ, 0 < a →
      ∃ e : ℝ → ℝ, (∀ b, 0 ≤ b → IsPureCompactDensity μ B d a b (e b)) ∧ ∃ b_c : ℝ, 0 < b_c ∧
        |b_c - 2 * a / (d - 1)| ≤ 4 * a * √(μ.real B) / (d - 1) ∧
        (∀ x y, 0 ≤ x → x < y → y < b_c →
          squaresPerVertex d * (1 - ε) * (y - x) ≤ e y - e x) ∧
        (∀ x y, b_c < x → x < y → e y - e x ≤ squaresPerVertex d * ε * (y - x)) ∧
        ∀ b δ, 0 ≤ b → b ≠ b_c → 0 < δ → ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
          (f : TorusL2 μ d L), IsNearlyLowestPure μ B a b η f →
            (b < b_c → 1 - ε - δ ≤ plaquetteDensity μ B f) ∧
              (b_c < b → plaquetteDensity μ B f ≤ ε + δ) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < d - 1 := by linarith
  obtain ⟨θ, hθ, H⟩ := exists_compact_corner_plaquette hd d hε hε4
  refine ⟨θ, hθ, fun G _ _ _ _ _ _ _ μ _ _ B hB hμ a ha ↦ ?_⟩
  have h1 : ∀ b : ℝ, ∃ x, 0 ≤ b → IsCompactDensity μ B d a b a 0 x := fun b ↦ by
    by_cases hb : 0 ≤ b
    · obtain ⟨x, hx⟩ := exists_compactEnergyDensity (μ := μ) hB.isOpen.measurableSet
        (by omega : d ≠ 0) ha.le hb ha.le le_rfl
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
  obtain ⟨c, hc0, hc, h1, h2⟩ := H G μ B hB hμ a a 0 (2 * a / (d - 1)) ha ha le_rfl hs0
    (by rw [hmin, mul_zero, sub_zero, hs]) hK e he
  refine ⟨e, fun b hb ↦ (isPureCompactDensity_iff hB ha.le hb ha.le).2 (he b hb), c, hc0,
    hc.trans (le_of_eq ?_), h1, h2, fun b δ hb hne hδ ↦ ?_⟩
  · rw [hmin]
    unfold squaresPerVertex
    field_simp
    ring
  · obtain ⟨η, hη, h3⟩ := eventually_plaquetteDensity hd ha.le ha.le le_rfl he hc0 h1 h2 hb hne hδ
    exact ⟨η, hη, h3.mono fun L h4 _ f hf ↦ h4 f (hf.isNearlyLowest hB ha.le hb ha.le)⟩

/-- **A corner of the energy of the pure `SU(N)` theory**, `N ≥ 2`, for all small sets
`Re tr (1 - g) < δ`. The number `δ₀` depends on `N`, `d` and `ε` only. -/
theorem exists_specialUnitary_corner_pure {n : Type} [Fintype n] [DecidableEq n] [Nontrivial n]
    [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]
    (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {d : ℕ}
    (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ a : ℝ, 0 < a →
      ∃ e : ℝ → ℝ, (∀ b, 0 ≤ b → IsPureCompactDensity μ (traceBall n δ) d a b (e b)) ∧
        ∃ b_c : ℝ, 0 < b_c ∧
        (∀ x y, 0 ≤ x → x < y → y < b_c →
          squaresPerVertex d * (1 - ε) * (y - x) ≤ e y - e x) ∧
        (∀ x y, b_c < x → x < y → e y - e x ≤ squaresPerVertex d * ε * (y - x)) ∧
        ∀ b δ', 0 ≤ b → b ≠ b_c → 0 < δ' → ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
          (f : TorusL2 μ d L), IsNearlyLowestPure μ (traceBall n δ) a b η f →
            (b < b_c → 1 - ε - δ' ≤ plaquetteDensity μ (traceBall n δ) f) ∧
              (b_c < b → plaquetteDensity μ (traceBall n δ) f ≤ ε + δ') := by
  obtain ⟨θ, hθ, H⟩ := exists_compact_corner_pure hd hε hε4
  obtain ⟨δ₀, hδ₀, hμ⟩ := exists_measure_traceBall_le μ hθ
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' a ha ↦ ?_⟩
  obtain ⟨e, he, c, hc, -, h1⟩ := H _ μ _ (isBall_traceBall hδ) (hμ δ hδ') a ha
  exact ⟨e, he, c, hc, h1⟩

end LGT.CompactGroup

end
