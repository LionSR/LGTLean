/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermions
import LGTLean.Examples.CompactGroupMatterPEPS

/-!
# Projected entangled pair states for fermions coupled to a compact gauge group

The ground state with fermions at strong coupling is `Ψ = W Ω`, with the ground state `Ω` of the
dressed Hamiltonian and the sign `W` of the interlaced pairs of links
(`LGT.YangMills.IsLinkBasis.exists_dressed_groundState`). The dressed Hamiltonian has commuting
matter and close terms, so that the theorem for commuting matter applies to `Ω`.

* `LGT.YangMills.IsLinkBasis.exists_dressed_hasGaussPEPS`: `Ω` is within `3/(2 (L + 1))` of a
  gauge-invariant vector that is a multiple of a projected entangled pair state with bond dimensions
  at most `A (L + 1)^w`, **without a hypothesis on the gap**, for `43264 e N B < Δ₀`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks LGT.PEPS
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED

namespace MatterSites

/-- **The dressed ground state is near a gauge-invariant projected entangled pair state.** For the
couplings and the fermions of `LGT.YangMills.IsLinkBasis.exists_dressed_groundState` there are
`C > 0`, `h₀`, `A` and `w` such that for every `L ≥ 1` and every order `r` of the vertices the
ground state with fermions on the gauge-invariant states is `W Ω`, with a gap of at least
`(12/13) Δ₀` there, and `Ω` is within `3/(2 (L + 1))` of a vector as in `LGT.YangMills.MatterSites.HasGaussPEPS`. The
constants do not depend on `L` or on the order. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_dressed_hasGaussPEPS {G : Type*} [Group G]
    {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*}
    [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) {z : G} {s : κ → ℂ}
    (hs : ∀ k, leftHom D z (b k) = s k • b k)
    {a₀ a₁ B Δ₀ M₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ₀ : 0 < Δ₀)
    (hc : Δ₀ ≤ a₀ * c) (hM₁ : Δ₀ ≤ M₁)
    (hstrong : 43264 * Real.exp 1 * Fintype.card n * B < Δ₀) :
    ∃ (C : ℝ) (h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧ ∀ {L : ℕ}
      {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ} {τ : Vertex L → Module.End ℂ Mm}
      {cτ : Vertex L → ℂ}, 1 ≤ L →
      IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁ → IsFermionic bm matter τ z cτ →
      ∀ r : Vertex L ↪ ℕ, ∃ (Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) (E₀ : ℝ),
        IsGappedGroundStateOn (gaugeInvariantL2 b bm (squareLinks L) matter)
          (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
          (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
          (orderSignL2 b bm matter z r Ω) E₀ (12 / 13 * Δ₀) ∧
        (∀ g, gaugeL2 b bm (squareLinks L) matter g Ω = Ω) ∧
        (∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0) ∧
        ∀ j : ∀ v, ({e : Link L ⊕ Vertex L // siteVertex e = v} →
            ↥(states (fun x : κ × m ↦ casimirHeight C (ev x.1)) (uniformHeight (L + 1 + h₀)))) ↪
            Fin (Fintype.card (states (fun x : κ × m ↦ casimirHeight C (ev x.1))
              (uniformHeight (L + 1 + h₀))) ^ 3),
          HasGaussPEPS b bm matter o μ₀ j A w (3 / (2 * (L + 1 : ℕ))) Ω := by
  obtain ⟨C₀, -, H₀⟩ := hb.exists_dressed_groundState hT hTh bm μ₀ hs ha₀ ha₁ hB hΔ₀ hc hM₁ hstrong
  obtain ⟨C, hC, hf, H⟩ := hb.exists_hasGaussPEPS_closeTerms hT hTh bm μ₀
  obtain ⟨h₀, A, w, hA, hw, H⟩ := H (termProducts (Fintype.card n)) 12 13 (R := 6) (by norm_num)
    ha₀ ha₁ hB hΔ₀.le hM₁ (Δ := 12 / 13 * Δ₀) (by positivity)
  refine ⟨C, h₀, A, w, hC, hA, hw, fun {L matter a β t M τ cτ} hL h hF r ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, -, -, h2, h3, h4, -⟩ := H₀ h hF r
  have hP : RaisesBy b (fun k ↦ casimirHeight C (ev k)) 0 (leftHom D z) :=
    raisesBy_zero_of_eigen hs
  exact ⟨Ω, E₀, h1, h3, h4, H hL h (isCloseTerms_dress hF hf hP
    (fun g ↦ (hb.isAdjoint_translations g).1) (fun g ↦ (hb.isAdjoint_translations g).2)
    h.unitary r) h2 h3 h4⟩

end MatterSites

end YangMills

end LGT

end
