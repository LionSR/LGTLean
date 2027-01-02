/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballReturn
import LGTLean.Models.YangMills.GlueballList
import LGTLean.Reduction.FiniteBandTrace

/-!
# Recurrence of the glueball traces: large volume and large time do not commute

Let `H = a ∑_e E_e² + x ∑_p (tr U_p + h.c.)` be the Kogut–Susskind Hamiltonian of pure `SU(N)` gauge
theory on `ℤ^D`, with `a > 0` and `x` real of either sign, in the gauge-invariant sector of the
Hilbert space of the vacuum (`hb.gaugeInvariantFlow`; the vacuum has energy `0`). For small
`|x| / a` the energies near `4 a C_F`, the electric energy of one plaquette loop with
`C_F = (N² - 1) / (2 N)`, form the first band: at real momentum `k` they are the `D (D - 1)`
eigenvalues of a matrix `M(k)` whose indices are the coordinate planes with an orientation
(`IsLinkBasis.IsInfiniteBlochMatrix`).

On the torus of side `L` let `Y_j` be the energies of the band above the vacuum, and put
`T_L(t) = (2π / L)^D ∑_j e^{i t Y_j}`. Let `ν` be the sum of the distributions of the eigenvalues
of `M(k)` under Lebesgue measure on one momentum cube (`blochEnergyMeasure`), and `f` the number
of flat energies, that is, those independent of `k`, with multiplicity. For `N ≥ 3`, `D ≥ 2` and
`0 < |x| ≤ x₀ a`:

* for fixed `t`, `T_L(t) → ν̂(t) = ∫ e^{i t y} dν(y)` as `L → ∞`;
* for fixed `L`, `limsup_{t → ∞} |T_L(t)| = D (D - 1) (2 π)^D`, since finitely many phases return
  close to `1`;
* `limsup_{t → ∞} |ν̂(t)| = f (2 π)^D`, and `f < D (D - 1)`.

So the convergence is not uniform in `t`.

## Main results

* `LGT.YangMills.limsup_norm_torusTrace`: the second statement.
* `LGT.YangMills.exists_glueball_recurrence`: all three.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail
  LGT.PatternGap LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- For any list `E` of `L^D D (D - 1)` real energies,
`limsup_{t → ∞} |(2π / L)^D ∑_j e^{i t E_j}| = D (D - 1) (2 π)^D`. -/
theorem limsup_norm_torusTrace {L D m : ℕ} (hL : 0 < L)
    (hc : m = L ^ D * Fintype.card (Plane D × Bool)) (E : Fin m → ℝ) :
    limsup (fun t ↦ ‖finiteBandTrace ((2 * Real.pi / L) ^ D) E t‖) atTop =
      ↑(D * (D - 1)) * (2 * Real.pi) ^ D := by
  rw [limsup_norm_finiteBandTrace (by positivity), hc, card_oriented_directions,
    Nat.cast_mul, Nat.cast_pow, div_pow]
  field_simp

/-- **The limits of large volume and large time do not commute.** Let `N ≥ 3`, `D ≥ 2` and
`0 < |x| ≤ x₀ a`. The weighted traces `T i` of the band on the tori of side `i + 5` converge at each
time to the characteristic function of the energy measure `ν` of the infinite lattice. At fixed `i`
the limit superior of `|T i t|` as `t → ∞` is `D (D - 1) (2 π)^D`, and that of the limit is
`f (2 π)^D`, with the number `f < D (D - 1)` of flat energies. So for every `i` and every
`δ < (2 π)^D` the difference exceeds `δ` at arbitrarily large times. -/
theorem exists_glueball_recurrence {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T)
    {D : ℕ} (hD : 2 ≤ D) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 < K ∧ 0 < g ∧
        ∀ {a x : ℝ}, 0 < a → x ≠ 0 → |x| ≤ x₀ * a →
          ∃ (hs : IsUniformStrongCoupling (Fintype.card (Fin N)) D
               (fundamentalCasimir (Fin N)) a (x : ℂ) (1 / 2))
            (M : (Fin D → ℂ) → Matrix (Plane D × Bool) (Plane D × Bool) ℂ)
            (F : (Fin D → ℝ) → Fin (Fintype.card (Plane D × Bool)) → ℝ),
            hb.HasGlueballMotionOnTori D a x K g ∧
            hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (x : ℂ) a |x| K g (blochConstant K D) M ∧
            HasGlueballMotion N a x K M ∧
            let A := fun k : Fin D → ℝ ↦ M fun i ↦ k i
            let S := {e : ℝ | (e : ℂ) ∈ spectrumSet (hb.gaugeInvariantFlow hT hs).generator ∧
              0 < e ∧ e < a * (4 * fundamentalCasimir (Fin N) + g / 2)}
            blochEnergies A = S ∧ ∃ hF : IsOrderedBlochSpectrum A F,
              hF.flatCount < D * (D - 1) ∧
              ∃ (m : ℕ → ℕ) (E : ∀ i, Fin (m i + 1) → ℝ),
                (∀ i, hb.IsTorusGlueballList (i + 5) D (x : ℂ) a |x| K g (E i)) ∧
                let w := fun i : ℕ ↦ (2 * Real.pi / ((i + 5 : ℕ) : ℝ)) ^ D
                let Y := fun i (j : Fin (m i)) ↦ E i j.succ - E i 0
                let T := fun i ↦ finiteBandTrace (w i) (Y i)
                let ν := blochEnergyMeasure F
                IsEnergyMeasureLimit w Y ν ∧
                (∀ t, Tendsto (fun i ↦ T i t) atTop (𝓝 (charFun ν t))) ∧
                (∀ i, limsup (fun t ↦ ‖T i t‖) atTop =
                  ↑(D * (D - 1)) * (2 * Real.pi) ^ D) ∧
                limsup (fun t ↦ ‖charFun ν t‖) atTop =
                  hF.flatCount * (2 * Real.pi) ^ D ∧
                ∀ i, ∀ δ : ℝ, δ < (2 * Real.pi) ^ D →
                  ∃ᶠ t in atTop, δ < ‖T i t - charFun ν t‖ := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_return hN μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, fun {a x} ha hx hxa ↦ ?_⟩
  obtain ⟨hs, M, F, ht, hM, hm, hS, hF, hlt, -, hret, -⟩ := H ha hx hxa
  have he (i : ℕ) : ∃ (m : ℕ) (E : Fin (m + 1) → ℝ),
      hb.IsTorusGlueballList (i + 5) D (x : ℂ) a |x| K g E := by
    obtain ⟨m, Ψ, E, Φ, t, -, h, -, hsep⟩ := ht (i + 5) (by omega)
    exact ⟨m, E, Ψ, Φ, t, h, hsep⟩
  choose m E h using he
  have hl : IsEnergyMeasureLimit (m := m)
      (fun i ↦ (2 * Real.pi / ((i + 5 : ℕ) : ℝ)) ^ D)
      (fun i j ↦ E i j.succ - E i 0) (blochEnergyMeasure F) :=
    hM.isEnergyMeasureLimit_of_lists hF (tendsto_add_atTop_nat 5) (fun _ ↦ by omega) h
  have h₁ (i : ℕ) := limsup_norm_torusTrace (by omega : 0 < i + 5)
    (h i).card (fun j ↦ E i j.succ - E i 0)
  refine ⟨hs, M, F, ht, hM, hm, hS, hF, hlt, m, E, h, hl, hl.tendsto_trace, h₁, hret,
    fun i δ hδ ↦ frequently_lt_norm_sub_charFun (h₁ i) hret ?_⟩
  have h₂ : (hF.flatCount : ℝ) + 1 ≤ ↑(D * (D - 1)) := by exact_mod_cast hlt
  linarith only [hδ, mul_le_mul_of_nonneg_right h₂
    (by positivity : 0 ≤ (2 * Real.pi) ^ D)]

end LGT.YangMills
