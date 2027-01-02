/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballChargeMass

/-!
# The parity of the lightest glueball of `SU(3)` changes with the sign of the coupling

Let `H = a ∑_e E_e² - x ∑_p (tr U_p + h.c.)` be the Hamiltonian of pure `SU(3)` gauge theory on
the torus `(ℤ/L)^D`, acting on gauge-invariant states, and let `U` be charge conjugation. Let
`r false` and `r true` be the least energies above the vacuum of the states which are even and odd
under `U`. For `D ≥ 2`, `L ≥ 5` and `0 < |x| ≤ x₀ a`,

    r true - r false = 2 x + ((880 D - 1879) / 6120) x² / a + O(|x|³ / a²),

uniformly in `L`. So the lightest glueball is even for `x > 0` and odd for `x < 0`, and the other
parity is heavier by at least `|x|`. The linear term exists because `SU(3)` has the invariant
tensor `ε_{ijk}`, by which the magnetic term couples the two orientations of a plaquette at first
order. For `x < 0` nothing is said about the momentum of the lightest state.

## Main definitions

* `LGT.YangMills.chargeDifferenceThree`: the coefficient `(880 D - 1879) / 6120`.

## Main results

* `LGT.YangMills.exists_glueball_parity_switch`.
-/

open Filter Topology
open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- The coefficient `(880 D - 1879) / 6120` of `x² / a` in the least odd energy minus the least even
energy of `SU(3)`. -/
def chargeDifferenceThree (D : ℕ) : ℝ := (880 * D - 1879 : ℝ) / 6120

/-- For `N = 3` the second-order thresholds of the odd and the even sector differ by
`2 x + chargeDifferenceThree D · x² / a`. -/
theorem parityThreshold_three_sub (D : ℕ) (a x : ℝ) :
    parityThreshold 3 D a x true - parityThreshold 3 D a x false =
      2 * x + chargeDifferenceThree D * (x ^ 2 / a) := by
  rw [parityThreshold_three_even, parityThreshold_three_odd,
    massCoefficientThree, chargeDifferenceThree]
  ring

private theorem abs_charge_difference_three {D : ℕ} {a x K e : ℝ} {r : Bool → ℝ}
    (hK : 0 < K) (ha : 0 < a) (hx : |x| ≤ a)
    (hs : |x| ≤ (|chargeDifferenceThree D| + 2 * K)⁻¹ * a)
    (h : ∀ s, |r s - e - parityThreshold 3 D a x s| ≤ K * (|x| ^ 3 / a ^ 2)) :
    |r true - r false - (2 * x + chargeDifferenceThree D * (x ^ 2 / a))| ≤
      2 * K * (|x| ^ 3 / a ^ 2) ∧ |r true - r false - 2 * x| ≤ |x| := by
  have hh : |r true - r false - (2 * x + chargeDifferenceThree D * (x ^ 2 / a))| ≤
      2 * K * (|x| ^ 3 / a ^ 2) := by
    rw [← parityThreshold_three_sub]
    obtain ⟨hl, hu⟩ := abs_le.1 (h true)
    obtain ⟨hl', hu'⟩ := abs_le.1 (h false)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨hh, ?_⟩
  have hc : |x| ^ 3 / a ^ 2 ≤ x ^ 2 / a := by
    rw [pow_succ, sq_abs]
    field_simp
    exact mul_le_mul_of_nonneg_left hx (sq_nonneg _)
  have he : |chargeDifferenceThree D| + 2 * K > 0 := by positivity
  rw [inv_mul_eq_div, le_div_iff₀ he] at hs
  calc
    _ ≤ |r true - r false - (2 * x + chargeDifferenceThree D * (x ^ 2 / a))| +
        |chargeDifferenceThree D * (x ^ 2 / a)| := by
          have ht := abs_sub_le (r true - r false)
            (2 * x + chargeDifferenceThree D * (x ^ 2 / a)) (2 * x)
          rwa [show 2 * x + chargeDifferenceThree D * (x ^ 2 / a) - 2 * x =
            chargeDifferenceThree D * (x ^ 2 / a) by ring] at ht
    _ ≤ 2 * K * (x ^ 2 / a) + |chargeDifferenceThree D| * (x ^ 2 / a) := by
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 / a)]
          exact add_le_add (hh.trans (mul_le_mul_of_nonneg_left hc (by positivity))) le_rfl
    _ ≤ |x| := by
          rw [← add_mul, add_comm, ← sq_abs]
          field_simp
          nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg x)]

/-- **The sign of the coupling determines the parity of the lightest state.** For `N = 3` and
`D ≥ 2` there are `x₀, K' > 0` such that for `0 < |x| ≤ x₀ a` and all `L ≥ 5` the least energies
`r s` of the two parities `s` (`true` means odd) are attained, differ from
`4 a C_F + parityThreshold N D a x s` by at most `K' |x|³ / a²`, and satisfy: if `x > 0`, then
`r true - r false ≥ x` and the mass gap is `r false`; if `x < 0`, then `r false - r true ≥ -x` and
the mass gap is `r true`. -/
theorem exists_glueball_parity_switch {N : ℕ} (hN : N = 3)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)]
    [BorelSpace (specialUnitaryGroup (Fin N) ℂ)] (μ : Measure (specialUnitaryGroup (Fin N) ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {ι : Type*} {d : ι → Type*}
    [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d)
    {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K' : ℝ, 0 < x₀ ∧ 0 < K' ∧
      ∀ {a x : ℝ}, 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
      ∀ (L : ℕ) [NeZero L], 5 ≤ L → ∃ (e : ℝ)
        (Ω : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (U : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J) →L[ℂ]
          ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
        (r : Bool → ℝ) (φ : Bool → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J)),
        IsLinkBasis.IsFieldConjugation (Fin D → ZMod L) hb (specialUnitaryConj (Fin N)) U ∧
        U Ω = Ω ∧ (∀ w, relabelL2 (torusLinkShift w) Ω = Ω) ∧
        hb.HasTorusChargeMinima L D a (-(x : ℂ)) e Ω U r φ ∧
        (∀ s, |r s - 4 * a * fundamentalCasimir (Fin N) - parityThreshold N D a x s| ≤
          K' * (|x| ^ 3 / a ^ 2)) ∧
        |r true - r false - (2 * x + chargeDifferenceThree D * (x ^ 2 / a))| ≤
          2 * K' * (|x| ^ 3 / a ^ 2) ∧
        (0 < x → x ≤ r true - r false ∧
          hb.IsTorusMassPair L D a (-(x : ℂ)) (r false) e Ω (φ false)) ∧
        (x < 0 → -x ≤ r false - r true ∧
          hb.IsTorusMassPair L D a (-(x : ℂ)) (r true) e Ω (φ true)) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, A, B, hx₀, hK, -, -, H⟩ :=
    exists_glueball_charge_spectrum (by omega : 3 ≤ N) μ R hT hD
  refine ⟨b, C, o, hb, hR, min (min x₀ 1) (|chargeDifferenceThree D| + 2 * K)⁻¹, K,
    by positivity, hK, ?_⟩
  intro a x ha hx hxa L _ hL
  simp only [min_mul_of_nonneg _ _ ha.le, one_mul, le_min_iff] at hxa
  obtain ⟨e, Ω, U, r, φ, hC, hΩ, htr, hmin, hest, -⟩ := H ha hx hxa.1.1 L hL
  refine ⟨e, Ω, U, r, φ, hC, hΩ, htr, hmin, hest, ?_⟩
  subst N
  obtain ⟨hc, hs⟩ := abs_charge_difference_three hK ha hxa.1.2 hxa.2 hest
  refine ⟨hc, fun hp ↦ ?_, fun hn ↦ ?_⟩
  · rw [abs_of_pos hp] at hs
    have hl := (abs_le.1 hs).1
    exact ⟨by linarith, (hmin false).2.2.2.2.2.2.2 (by simp; linarith)⟩
  · rw [abs_of_neg hn] at hs
    have hu := (abs_le.1 hs).2
    exact ⟨by linarith, (hmin true).2.2.2.2.2.2.2 (by simp; linarith)⟩

end LGT.YangMills
