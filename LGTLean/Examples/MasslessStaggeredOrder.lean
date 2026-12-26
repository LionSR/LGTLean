/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.MasslessWalls
import LGTLean.Net.TorusPeierls
import LGTLean.Reduction.OccupationDistribution

/-!
# Long-range order of the staggered density at positive temperature, from reflection positivity

The Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 3`, with one species of massless fermions on
`(ℤ/L)^D`, without a truncation of the links, at strong coupling and a fixed lattice spacing. Let
`n_x` be the number of fermions at `x`, and `s_x = ± (2 n_x / N - 1)` with the sign of the
sublattice of `x`.

`LGT.YangMills.exists_staggered_order_of_reflectionPositive`: for `D ≥ 2`, `K ≥ 1` and every
`δ > 0` there are `x₀ > 0`, `y₀ > 0` and `L₀` with the following property. Let `θ ≤ x₀ a`,
`4 ∣ L`, `L ≥ L₀`, and let the temperature be at most `j / y₀`, `j = θ²/(a C_F)`. **If the
distribution of the numbers `n_x` in the Gibbs state on the gauge-invariant states is reflection
positive** (`LGT.IsTorusReflectionPositive`), then `⟨s_x s_y⟩ ≥ 1 - δ` for all vertices `x`, `y`.

**Conditional statement.** Reflection positivity is a hypothesis of the theorem. It is not proved
here, and it is not claimed for all hopping amplitudes and plaquette coefficients that the theorem
admits. The case in which it is expected is described in
`docs/conjectures/chiral_order_temperature.md`.

*Proof.* The probability of `(L/2)^D` bad links is at most `r^{2^{D+1} (L/2)^D}` for any given
`r > 0` (`LGT.YangMills.exists_exp_badLink_le_torus`). The rest is a statement on probability
distributions on the torus (`LGT.IsTorusReflectionPositive.staggered_order`).

The statement concerns a fixed lattice spacing. It says nothing on the continuum limit, and nothing
on higher temperatures.
-/

open ManyBody MeasureTheory LGT.FluxTail
open Matrix (specialUnitaryGroup)
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open MatterSites RepFunctions GaugeSystem

/-- The bad links of a configuration are those of its numbers of fermions. -/
theorem badLinkCount_eq_card_torusBadLinks {D L N : ℕ} [NeZero L] {κ : Type*}
    (x : ((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L) → κ × Finset (Fin N)) :
    badLinkCount (hypercubicTorus L D) x = (torusBadLinks (occupation x)).card := by
  classical
  unfold badLinkCount
  congr 1
  ext e
  rw [mem_torusBadLinks]
  simp [badLink, IsBadPair, occupation, Fin.ext_iff]

/-- **Long-range order of the staggered density at low temperature, if the numbers of fermions are
reflection positive.** Let `N ≥ 3`. There is an eigenbasis `b` of the electric energy of a link of
`SU(N)`, such that for `D ≥ 2`, `K ≥ 1` and `δ > 0` there are `x₀ > 0`, `y₀ > 0` and `L₀` with the
following property. Let `L ≥ L₀` be a multiple of four, let the hopping amplitudes on the torus
`(ℤ/L)^D` be real with `|t_e| = θ`, `0 < θ ≤ x₀ a`, let the coefficients of the plaquettes be real
with `|β_p| ≤ K θ`, and let `b₀` be an inverse temperature with `b₀ j ≥ y₀`, `j = θ²/(a C_F)`.

Let `ψ_k`, `p_k` be the Gibbs state on the gauge-invariant states (`LGT.YangMills.IsGaugeGibbs`),
which exists by `LGT.YangMills.exists_exp_badLink_le_torus`. If the distribution of the numbers of
fermions `n : (ℤ/L)^D → {0, …, N}` in it is reflection positive, then for all vertices `v` and `w`

`⟨s_v s_w⟩ = ∑_k p_k ∑_x s_v(x) s_w(x) |ψ_k(x)|² ≥ 1 - δ`,

where `s_v = ± (2 n_v / N - 1)` with the sign `+` on the even vertices. -/
theorem exists_staggered_order_of_reflectionPositive {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      (∃ f, IsUnitaryLink b f (linkU (specialUnitaryHom (Fin N)))
        (linkUrev (specialUnitaryHom (Fin N)))) ∧
      ∀ (D : ℕ), 2 ≤ D → ∀ (K δ : ℝ), 1 ≤ K → 0 < δ →
      ∃ (x₀ y₀ : ℝ) (L₀ : ℕ), 0 < x₀ ∧ 0 < y₀ ∧ ∀ (L : ℕ) [NeZero L], 4 ∣ L → L₀ ≤ L →
        ∀ {a θ b₀ : ℝ} {t : (Fin D → ZMod L) × Fin D → ℂ}
          {β : (Fin D → ZMod L) × {μν : Fin D × Fin D // μν.1 < μν.2} → ℂ}
          (r : (Fin D → ZMod L) ↪ ℕ),
        0 < a → 0 < θ → θ ≤ x₀ * a → (∀ e, star (t e) = t e) → (∀ e, ‖t e‖ = θ) →
        (∀ p, star (β p) = β p) → (∀ p, ‖β p‖ ≤ K * θ) →
        y₀ ≤ b₀ * (θ ^ 2 / (a * fundamentalCasimir (Fin N))) →
        ∀ {η : Type} {ψ : η → ConfigL2 (((Fin D → ZMod L) × Fin D) ⊕ (Fin D → ZMod L))
            (κ × Finset (Fin N))} {lam p : η → ℝ} {z : ℝ},
          IsGaugeGibbs b ev o (hypercubicTorus L D) (hypercubicSquares L D) β t a r b₀
            ψ lam p z →
          IsTorusReflectionPositive (stateDistribution occupation p ψ) →
          ∀ v w : Fin D → ZMod L,
            1 - δ ≤ ∑' k, p k * ∑' x, staggeredDensity N (evenVertex L D) v (occupation x v) *
              staggeredDensity N (evenVertex L D) w (occupation x w) * ‖ψ k x‖ ^ 2 := by
  obtain ⟨κ, b, ev, o, hb, hf, H⟩ := exists_exp_badLink_le_torus hN μ hT
  refine ⟨κ, b, ev, o, hb, hf, fun D hD K δ hK hδ ↦ ?_⟩
  -- The probability `r₀` of a wall, for which the bound of Peierls is close to one.
  set A : ℝ := 256 * Real.exp 1 * D + 4 with hA
  have hA0 : 0 < A := by positivity
  set r₀ : ℝ := min (1 / (16 * Real.exp 1)) (δ / A) with hr₀
  have hr0 : 0 < r₀ := lt_min (by positivity) (by positivity)
  have hr1 : 16 * Real.exp 1 * r₀ ≤ 1 := by
    have h := min_le_left (1 / (16 * Real.exp 1)) (δ / A)
    rwa [← hr₀, le_div_iff₀ (by positivity), mul_comm] at h
  have hrδ : A * r₀ ≤ δ := by
    have h := min_le_right (1 / (16 * Real.exp 1)) (δ / A)
    rwa [← hr₀, le_div_iff₀ hA0, mul_comm] at h
  have hr1' : r₀ ≤ 1 := by nlinarith [Real.one_le_exp (zero_le_one (α := ℝ))]
  have hlog : 0 ≤ -Real.log r₀ := by linarith [Real.log_nonpos hr0.le hr1']
  obtain ⟨x₀, y₀, L₀, hx₀, hy₀, H⟩ := H D (by omega) K (1 + 2 ^ (D + 1) * -Real.log r₀)
    (1 / 2 ^ D) hK (by positivity) (by positivity)
  refine ⟨x₀, y₀, L₀, hx₀, hy₀, ?_⟩
  intro L _ hL4 hL a θ b₀ t β r ha hθ hθa ht hteq hβ hβle hb₀ η ψ lam p z hG hRP v w
  have hLeven : Even L := (by norm_num : Even 4).trans_dvd hL4
  obtain ⟨-, -, hP⟩ := (H L hLeven hL r ha hθ hθa ht hteq hβ hβle hb₀).2 hG
  have hp : ∀ k, 0 ≤ p k := fun k ↦ (hG.1.weight_pos k).le
  have hψ : ∀ k, ‖ψ k‖ = 1 := hG.1.orthonormal.1
  have hc : ∀ (x : Fin D → ZMod L) i, evenVertex L D (x + Pi.single i 1) = !evenVertex L D x :=
    fun x i ↦ evenVertex_dst hLeven (x, i)
  have hhalf : ((L / 2 : ℕ) : ℝ) * 2 = L := by
    exact_mod_cast Nat.div_mul_cancel hLeven.two_dvd
  have hev : eventWeight (stateDistribution occupation p ψ)
      {n | (L / 2) ^ D ≤ (torusBadLinks n).card} ≤ r₀ ^ (2 ^ (D + 1) * (L / 2) ^ D) := by
    rw [eventWeight_stateDistribution hp hG.1.hasSum.summable hψ]
    refine (hP _ (((L / 2 : ℕ) : ℝ) ^ D) fun x hx ↦ ?_).trans_eq ?_
    · rw [badLinkCount_eq_card_torusBadLinks]
      exact_mod_cast hx
    · have h1 : r₀ ^ (2 ^ (D + 1) * (L / 2) ^ D) =
          Real.exp (Real.log r₀ * (2 ^ (D + 1) * ((L / 2 : ℕ) : ℝ) ^ D)) := by
        conv_lhs => rw [← Real.exp_log hr0, ← Real.exp_natCast_mul]
        push_cast
        rw [mul_comm]
      rw [h1, ← hhalf, mul_pow]
      congr 1
      field_simp
      ring
  have h := hRP.staggered_order hL4 (by omega) hD (stateDistribution_nonneg hp)
    (sum_stateDistribution hp hG.1.hasSum hψ) hr0.le hr1 hev hc v w
  rw [sum_stateDistribution_mul hp hG.1.hasSum.summable hψ fun n : (Fin D → ZMod L) → Fin (N + 1) ↦
    staggeredDensity N (evenVertex L D) v (n v) * staggeredDensity N (evenVertex L D) w (n w)] at h
  linarith

end YangMills

end LGT
