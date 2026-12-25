/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupGap
import LGTLean.Reduction.PlanarSubvolume

/-!
# The sub-volume law for the gauge theory of a compact group without a cutoff

Let `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + β̄_p tr U_p†)` be the Hamiltonian of the pure theory of a
compact matrix group on the `L × L` square lattice, on all square-summable functions of the
configurations of the links. Let `Ω` be a normalized gauge-invariant ground state with a gap `Δ`
among the gauge-invariant states. Then the entropy of the links that begin at a vertex of a
rectangle of side `r` is at most

`C r^(1 + e₀)`, `e₀ < 1`,

with `C` and `e₀` depending on the group, on `Δ` and on bounds `a₀ ≤ a_e ≤ a₁`, `|β_p| ≤ B` of the
couplings, not on `L` (`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_rpow`). The space of a
link is infinite-dimensional; the electric energy is not cut off. The group may have several
components.

*Proof.* The gap is one on all states for the Hamiltonian with a penalty for the violation of Gauss'
law (`LGT.YangMills.IsLinkBasis.exists_isGappedGroundState_gaugeTerm`), which is a planar
Hamiltonian whose terms are sums of a bounded number of products of operators on single links. The
statement is then the sub-volume law for planar Hamiltonians
(`LGT.LocalCutoff.exists_configEntropy_le_rpow`).

**The gap is a hypothesis. This is not an area law**: the exponent `1 + e₀` is larger than one. For
the set of all vertices every rectangle is allowed; for a rectangle and a second set `A` of vertices
the bound for `A ∩ Q` is stated if `Q` is far from the boundary of `A`, the form in which the proofs
of area laws use it.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks TNLean.PEPS
open scoped Matrix InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)}
  {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **The sub-volume law for the gauge theory of a compact group, without a cutoff.** Let `b` be an
orthonormal eigenbasis of the electric energy of a link. For all bounds `0 < a₀ ≤ a₁` and `B` of the
couplings and every `Δ > 0` there are `C ≥ 0` and `e₀ ∈ (0, 1)` with the following property. Let `L
≥ 1`, `a₀ ≤ a_e ≤ a₁` and `|β_p| ≤ B`, and let `Ω` be a normalized gauge-invariant ground state of
`H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + β̄_p tr U_p†)` on the `L × L` square lattice, with a gap `Δ`
among the gauge-invariant states. Then the entropy of the links that begin at a vertex of `A ∩ Q` is
at most `C r^(1 + e₀)`, for every set `A` of vertices and every rectangle `Q` of side `r` at a
distance more than `15 r` from the boundary of `A`; for the set `A` of all vertices every rectangle
is allowed (`LGT.SubvolumeLaw.isSafe_univ`).

`C` and `e₀` do not depend on `L`, on `Ω` or on the couplings within the bounds. **The gap is a
hypothesis.** -/
theorem IsLinkBasis.exists_configEntropy_le_rpow [DecidableEq ι]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {a₀ a₁ B Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B)
    (hΔ : 0 < Δ) :
    ∃ C e₀ : ℝ, 0 ≤ C ∧ 0 < e₀ ∧ e₀ < 1 ∧
      ∀ {L : ℕ}, 1 ≤ L → ∀ {a : Link L → ℝ} {β : Corner L → ℂ} {Ω : ConfigL2 (Link L) κ} {E₀ : ℝ},
        (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) → (∀ p, ‖β p‖ ≤ B) → ‖Ω‖ = 1 →
        (∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) →
        (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
          (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) →
        (∀ y ∈ (system (squareLinks L) (noMatter _ D)).physical,
          E₀ * ‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 +
            Δ * (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
              ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
            energyForm (fun k ↦ ∑ e, a e * ev (k e))
              (∑ p, hb.magneticOperator (β p) (plaquette p).steps)
                (toL2 (configBasis b _ (Link L)) y)) →
        ∀ (A : Finset ↥(rectangularDomain L L)) (Q : IntRect),
          IsSafe (rectangularDomain L L) A 15 Q →
          configEntropy Ω (Finset.univ.filter fun e ↦ linkPos e ∈ rectRegion A Q) ≤
            ENNReal.ofReal (C * (Q.size : ℝ) ^ (1 + e₀)) := by
  obtain ⟨s, hs⟩ := hb.exists_isGappedGroundState_gaugeTerm hT hTh ha₀ hΔ.le
  obtain ⟨C', -, -, H⟩ := exists_isPlanarHamiltonian_vertexTerm hb hT
  have hr : 0 ≤ 32 * Δ := by positivity
  obtain ⟨D₀, hR, H⟩ := H ha₀ ha₁ hB (2 * (32 * Δ) * s.card)
  obtain ⟨C, e₀, hC, h0, h1, hent⟩ := LocalCutoff.exists_configEntropy_le_rpow D₀
    (max (2 * Fintype.card n ^ 4) (3 * s.card)) (J := max B (32 * Δ)) (le_max_of_le_left hB) hΔ
  refine ⟨C, e₀, hC, h0, h1, fun {L} hL {a β Ω E₀} ha ha' hβ hΩ1 hΩg hΩe hgap A Q hQ ↦ ?_⟩
  have : Nonempty (Link L) := ⟨((⟨0, hL⟩, ⟨0, hL⟩), 0)⟩
  refine hent (H ha ha' hβ (hb.isVertexTerm_vertexPenaltyL2 hT C' s hr))
    (hasSiteProducts_gaugeTerm hb hβ fun x ↦ hb.hasSiteProducts_vertexPenaltyL2 _ s hr
      fun e he ↦ Finset.mem_filter.2 ⟨Finset.mem_univ e, he⟩) (hs ha hΩ1 hΩg hΩe hgap) A Q ?_
  rw [hR]
  exact hQ

end YangMills

end LGT

end
