/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.DensityCornerPure
import LGTLean.Models.Orbifold.InfiniteMass
import LGTLean.Models.PureGauge.MagneticGroundSpace
import LGTLean.Realization.SpecialUnitaryGroup

/-!
# A corner of the energy for `SU(N)`

Let `G = SU(N)`, `N ≥ 2`, and let `B_δ` be the set of the `g` with `Re tr (1 - g) < δ`
(`LGT.CompactGroup.traceBall`). In the energy in two fields of
`LGTLean/Examples/CompactCorner.lean` the term of a plaquette is then the projection on the
functions that vanish where the Wilson term `Re tr (1 - g)` of its holonomy is less than `δ`.

`LGT.CompactGroup.exists_specialUnitary_corner`: **for every `N ≥ 2` and `d ≥ 2` there is a `δ₀ > 0`
such that for all `δ ≤ δ₀` the lowest energy per vertex of the infinite system has one corner as a
function of the field `h`**, and the densities of the links with a value outside of `B_δ` are nearly
one on one side of it and nearly zero on the other. The number `δ₀` depends on `N`, `d`, the error
`ε` and a bound `K` of the quotients of the couplings. It is not computed.

`LGT.CompactGroup.exists_specialUnitary_corner_pure`: **the same for the gauge-invariant functions
without a field and the coupling `b` of the plaquettes.**

**What is not proved.** The electric term is a sum of projections, not the Casimir operator, and the
term of a plaquette is an indicator, not the Wilson term itself.
-/

open MeasureTheory Finset Function Filter Matrix
open scoped Topology

noncomputable section

namespace LGT.CompactGroup

open Hypercubic GroupElement

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The elements `g` of `SU(n)` with `Re tr (1 - g) < δ`. -/
def traceBall (n : Type) [Fintype n] [DecidableEq n] (δ : ℝ) : Set (specialUnitaryGroup n ℂ) :=
  {g | Fintype.card n - (trace (g : Matrix n n ℂ)).re < δ}

theorem continuous_re_trace :
    Continuous fun g : specialUnitaryGroup n ℂ ↦ (trace (g : Matrix n n ℂ)).re :=
  Complex.continuous_re.comp (continuous_subtypeVal.matrix_trace)

theorem isBall_traceBall {δ : ℝ} (hδ : 0 < δ) : IsBall (traceBall n δ) where
  isOpen := isOpen_lt (continuous_const.sub continuous_re_trace) continuous_const
  one_mem := by simpa [traceBall] using hδ
  conj k g hg := by
    have h1 : trace ((k * g * k⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
        trace (g : Matrix n n ℂ) := by
      have h2 : ((k⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) * (k : Matrix n n ℂ) = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel]; rfl
      rw [Submonoid.coe_mul, Submonoid.coe_mul, trace_mul_comm, ← Matrix.mul_assoc, h2,
        Matrix.one_mul]
    change (Fintype.card n : ℝ) -
      (trace ((k * g * k⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ)).re < δ
    rw [h1]
    exact hg
  inv g hg := by
    have h1 : ((g⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ) = (g : Matrix n n ℂ)ᴴ := rfl
    change (Fintype.card n : ℝ) -
      (trace ((g⁻¹ : specialUnitaryGroup n ℂ) : Matrix n n ℂ)).re < δ
    rw [h1, trace_conjTranspose]
    exact hg

/-- `SU(n)` is infinite for `n ≥ 2`. -/
instance infinite_specialUnitaryGroup [Nontrivial n] : Infinite (specialUnitaryGroup n ℂ) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne n
  have hz : ∀ z : Circle, diagonal (update (update (1 : n → ℂ) i z) j (z⁻¹ : Circle)) ∈
      specialUnitaryGroup n ℂ := fun z ↦ by
    have h0 : ∀ l, star (update (update (1 : n → ℂ) i z) j (z⁻¹ : Circle) l) *
        update (update (1 : n → ℂ) i z) j (z⁻¹ : Circle) l = 1 := fun l ↦ by
      have h3 : ∀ w : Circle, star (w : ℂ) * w = 1 := fun w ↦ by
        rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]; rfl
      by_cases hl : l = j
      · subst hl; rw [update_self]; exact h3 _
      · rw [update_of_ne hl]
        by_cases hi : l = i
        · subst hi; rw [update_self]; exact h3 _
        · rw [update_of_ne hi]; simp
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff'.2 ?_, ?_⟩
    · rw [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      exact congrArg diagonal (funext h0)
    · rw [det_diagonal, ← mul_prod_erase univ _ (mem_univ j), update_self,
        ← mul_prod_erase _ _ (mem_erase.2 ⟨hij, mem_univ i⟩), update_of_ne hij, update_self,
        prod_eq_one fun l hl ↦ ?_]
      · simp
      · have h1 := (mem_erase.1 hl).1
        have h2 := (mem_erase.1 (mem_erase.1 hl).2).1
        rw [update_of_ne h2, update_of_ne h1, Pi.one_apply]
  have hinf : Infinite Circle := by
    have h1 : Infinite (Set.Ioc (-Real.pi) Real.pi) :=
      (Set.Ioc_infinite (by linarith [Real.pi_pos])).to_subtype
    exact Infinite.of_injective _ Circle.argEquiv.symm.injective
  refine Infinite.of_injective (fun z : Circle ↦ (⟨_, hz z⟩ : specialUnitaryGroup n ℂ))
    fun z w h ↦ Circle.ext ?_
  have h1 := congrFun (diagonal_injective (Subtype.ext_iff.1 h)) i
  simpa [update_of_ne hij] using h1

variable [MeasurableSpace (specialUnitaryGroup n ℂ)] [BorelSpace (specialUnitaryGroup n ℂ)]

/-- The sets `B_δ` have small measure. -/
theorem exists_measure_traceBall_le [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {θ : ℝ} (hθ : 0 < θ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ≤ δ₀, μ.real (traceBall n δ) ≤ θ := by
  have hmono : Monotone (traceBall n) := fun x y hxy g hg ↦ lt_of_lt_of_le hg hxy
  have hpos : ∀ k : ℕ, (0 : ℝ) < 1 / (k + 1) := fun k ↦ by positivity
  have h1 := tendsto_measure_iInter_atTop (μ := μ) (s := fun k : ℕ ↦ traceBall n (1 / (k + 1)))
    (fun k ↦ (isBall_traceBall (hpos k)).isOpen.measurableSet.nullMeasurableSet)
    (fun k l hkl ↦ hmono (Nat.one_div_le_one_div hkl)) ⟨0, measure_ne_top _ _⟩
  have h2 : ⋂ k : ℕ, traceBall n (1 / (k + 1)) ⊆ {1} := fun g hg ↦ by
    have h3 : (Fintype.card n : ℝ) - (trace (g : Matrix n n ℂ)).re ≤ 0 :=
      ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat
        fun k ↦ (Set.mem_iInter.1 hg k : _ < _).le
    have h4 := re_trace_le_card_of_mem_unitaryGroup g.property.1
    exact Subtype.ext ((re_trace_eq_card_iff_of_mem_unitaryGroup g.property.1).1
      (le_antisymm h4 (by linarith)))
  rw [measure_mono_null h2 measure_one_eq_zero] at h1
  obtain ⟨k, hk⟩ := (h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hθ))).exists
  refine ⟨_, hpos k, fun δ hδ ↦ ENNReal.toReal_le_of_le_ofReal hθ.le ?_⟩
  exact (measure_mono (hmono hδ)).trans hk

/-- **A corner of the energy for `SU(N)`**, `N ≥ 2`, with the densities on its two sides. See the
module docstring. -/
theorem exists_specialUnitary_corner [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {d : ℕ} (hd : 2 ≤ d) (K : ℝ) {ε : ℝ}
    (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∀ a b J : ℝ, 0 < a → 0 < b → 0 < J → max a J ≤ K * min (min a b) J →
      ∃ e : ℝ → ℝ, (∀ h, 0 ≤ h → IsCompactDensity μ (traceBall n δ) d a b J h (e h)) ∧
        ∃ h_c : ℝ, 0 < h_c ∧
        (∀ x y, 0 ≤ x → x < y → y < h_c → d * (1 - ε) * (y - x) ≤ e y - e x) ∧
        (∀ x y, h_c < x → x < y → e y - e x ≤ d * ε * (y - x)) ∧
        ∀ h δ', 0 ≤ h → h ≠ h_c → 0 < δ' → ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
          (f : TorusL2 μ d L), IsNearlyLowest μ (traceBall n δ) (fun _ ↦ 1) a b J h η f →
            (h < h_c → 1 - ε - δ' ≤ fieldDensity μ (traceBall n δ) f) ∧
              (h_c < h → fieldDensity μ (traceBall n δ) f ≤ ε + δ') := by
  obtain ⟨θ, hθ, H⟩ := exists_compact_corner hd K hε hε4
  obtain ⟨δ₀, hδ₀, hμ⟩ := exists_measure_traceBall_le μ hθ
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' a b J ha hb hJ hK ↦ ?_⟩
  have hB := isBall_traceBall (n := n) hδ
  have h1 : ∀ h : ℝ, ∃ x, 0 ≤ h → IsCompactDensity μ (traceBall n δ) d a b J h x := fun h ↦ by
    by_cases hh : 0 ≤ h
    · obtain ⟨x, hx⟩ := exists_compactEnergyDensity (μ := μ) hB.isOpen.measurableSet
        (by omega : d ≠ 0) ha.le hb.le hJ.le hh
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨0, fun h2 ↦ absurd h2 hh⟩
  choose e he using h1
  obtain ⟨c, hc, -, h2, h3⟩ := H _ μ _ hB (hμ δ hδ') a b J ha hb hJ hK e he
  exact ⟨e, he, c, hc, h2, h3, fun h δ' hh hne hδ' ↦
    eventually_fieldDensity isClassDensity_one hd ha.le hb.le hJ.le
      (fun h hh ↦ isClassEnergyDensity_one.2 (he h hh)) hc h2 h3 hh hne hδ'⟩

/-- **A corner of the energy of the pure `SU(N)` theory**, `N ≥ 2`, for all small sets
`Re tr (1 - g) < δ`. The number `δ₀` depends on `N`, `d` and `ε` only. -/
theorem exists_specialUnitary_corner_pure [Nontrivial n]
    (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {d : ℕ}
    (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → ∀ a : ℝ, 0 < a →
      ∃ e : ℝ → ℝ, (∀ b, 0 ≤ b → IsPureClassDensity μ (traceBall n δ) (fun _ ↦ 1) d a b (e b)) ∧
        ∃ b_c : ℝ, 0 < b_c ∧
        (∀ x y, 0 ≤ x → x < y → y < b_c →
          squaresPerVertex d * (1 - ε) * (y - x) ≤ e y - e x) ∧
        (∀ x y, b_c < x → x < y → e y - e x ≤ squaresPerVertex d * ε * (y - x)) ∧
        ∀ b δ', 0 ≤ b → b ≠ b_c → 0 < δ' → ∃ η : ℝ, 0 < η ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L]
          (f : TorusL2 μ d L), IsNearlyLowestPure μ (traceBall n δ) (fun _ ↦ 1) a b η f →
            (b < b_c → 1 - ε - δ' ≤ plaquetteDensity μ (traceBall n δ) f) ∧
              (b_c < b → plaquetteDensity μ (traceBall n δ) f ≤ ε + δ') := by
  obtain ⟨θ, hθ, H⟩ := exists_class_corner_pure hd hε hε4
  obtain ⟨δ₀, hδ₀, hμ⟩ := exists_measure_traceBall_le μ hθ
  refine ⟨δ₀, hδ₀, fun δ hδ hδ' a ha ↦ ?_⟩
  obtain ⟨e, he, c, hc, -, h1⟩ := H _ μ _ (isBall_traceBall hδ) 1
    (by rw [one_mul]; exact hμ δ hδ') _ isClassDensity_one (fun _ ↦ by simp) a ha
  exact ⟨e, he, c, hc, h1⟩

end LGT.CompactGroup

end
