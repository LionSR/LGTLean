/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballPackets
import LGTLean.Reduction.PacketOrbit

/-!
# The time evolution of a glueball localized in one cell

Let `H = a ∑_e E_e² + x ∑_p (tr U_p + h.c.)` be the Kogut–Susskind Hamiltonian of pure `SU(N)` gauge
theory on `ℤ^D`, with `a > 0` and `x` real of either sign, in the gauge-invariant sector of the
Hilbert space of the vacuum (`hb.gaugeInvariantFlow`; the vacuum has energy `0`). For small
`|x| / a` the energies near `4 a C_F`, the electric energy of one plaquette loop with
`C_F = (N² - 1) / (2 N)`, form the first band: at real momentum `k` they are the `D (D - 1)`
eigenvalues of a matrix `M(k)` whose indices are the coordinate planes with an orientation
(`IsLinkBasis.IsInfiniteBlochMatrix`).

Let `v_q`, `q` a plane with an orientation, be the orthonormal states of the band at the site `0`
in the Bloch coordinates (`OneParticleBand.cellPacket`). They are not claimed to be the states
created by single Wilson loops. For a state `v`, `T > 0` and `ε > 0`, let `d(v, T, ε)` be the
least dimension of a subspace of the vacuum Hilbert space that approximates `e^{itH} v` with norm
error `ε` for all times `t ∈ [0, T]` (`UnitaryFlow.orbitDimension`).

Let `f` be the number of flat energies of `M(k)`, that is, those independent of `k`, with
multiplicity (`flatCount`). Then `f < D (D - 1)`, and for at least `D (D - 1) - f` indices `q` and
every `ε > 0` with `ε² (f + 1) < 1` the quotient `d(v_q, T, ε) / T` has a positive limit as
`T → ∞`. In particular this holds for at least one `q` if `ε² < 1 / (D (D - 1))`.

## Main results

* `LGT.YangMills.exists_glueball_cell_rates`.
-/

open Filter Matrix ManyBody MeasureTheory Topology LGT.CompactGroup LGT.FluxTail
  LGT.PatternGap LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT.YangMills

open MatterSites

/-- **Linear growth of the approximating dimension.** Let `N ≥ 3`, `D ≥ 2` and `0 < |x| ≤ x₀ a`, and
let `f < D (D - 1)` be the number of flat energies of the band. For at least `D (D - 1) - f` of the
states `v_q` at the site `0`, and every `ε > 0` with `ε² (f + 1) < 1`, the least dimension of a
subspace approximating `e^{itH} v_q` with error `ε` for `0 ≤ t ≤ T` is asymptotic to `v T` with some
`v > 0`. -/
theorem exists_glueball_cell_rates {N : ℕ} (hN : 3 ≤ N)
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
            (F : (Fin D → ℝ) → Fin (Fintype.card (Plane D × Bool)) → ℝ)
            (B : hb.GlueballRepresentation Prod.fst Prod.snd hs |x| K g M),
            hb.IsInfiniteBlochMatrix Prod.fst Prod.snd (x : ℂ) a |x| K g (blochConstant K D) M ∧
            (∀ z X, B.translation z (hb.localVacuumVector hs X) =
              hb.localVacuumVector hs (localShift z X)) ∧
            let A := fun k : Fin D → ℝ ↦ M fun i ↦ k i
            ∃ hF : IsOrderedBlochSpectrum A F, hF.flatCount < D * (D - 1) ∧
              ∃ J : Finset (Plane D × Bool), D * (D - 1) - hF.flatCount ≤ J.card ∧
                ∀ q ∈ J, ∀ ε : ℝ, 0 < ε → ε ^ 2 * (hF.flatCount + 1 : ℝ) < 1 →
                  ∃ v : ℝ, 0 < v ∧ Tendsto (fun t : ℝ ↦
                    ((hb.vacuumFlow hs).orbitDimension
                      (OneParticleBand.cellPacket (A := A) B q).val t ε : ℝ) / t)
                    atTop (𝓝 v) := by
  obtain ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, H⟩ :=
    exists_glueball_packet_laws hN μ R hT hD
  refine ⟨b, C, o, hb, hR, x₀, K, g, hx₀, hK, hg, ?_⟩
  intro a x ha hx hxa
  obtain ⟨hs, M, F, B, hM, htr, hF, -, -, -, -, hk⟩ := H ha hx hxa
  refine ⟨hs, M, F, B, hM, htr, hF, hk, ?_⟩
  simpa only [card_oriented_directions] using
    OneParticleBand.exists_cellPackets_positive_rate (B := M) B hF hM.differentiableOn

end LGT.YangMills
