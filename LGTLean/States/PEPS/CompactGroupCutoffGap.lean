/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PenaltyOperator
import LGTLean.States.PEPS.CompactGroupCutoff

/-!
# The cutoff of the electric energy from a gap on the gauge-invariant states

Let `G` be a compact matrix group and `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + β̄_p tr U_p†)`,
`a_e ≥ a₀ > 0`, `|β_p| ≤ B`, the pure theory on the `L × L` square lattice, and let `Ω` be a
normalized gauge-invariant eigenvector with a gap `Δ` **on the gauge-invariant states**. Nothing is
assumed about the states with static charges.

There are a finite set `s ⊆ G` and a number `N₀`, which do not depend on `L`, with the following
property (`LGT.YangMills.IsLinkBasis.exists_isGapped_boxMatrix_of_physical_gap`). Let `R` be the
penalty of `LGTLean/Models/YangMills/PenaltyOperator.lean` with this set and the coefficient `32 Δ`.
Then for `N ≥ N₀` and every point `x` the operator `H + R` on the states with
`⌈√(E_e²/C)⌉ ≤ ⌈log (N + d(e, x))⌉` for every link has a unique ground state, a gap of at least
`Δ/2` above it, and the ground state is within `N^{-m}` of `Ω`.

This combines the penalty for static charges
(`LGT.YangMills.IsLinkBasis.exists_finset_isGappedGroundState`) with the cutoff for a gap on all
states (`LGT.YangMills.IsLinkBasis.exists_isGapped_boxMatrix_logHeight`). **The gap on the
gauge-invariant states, uniform in `L`, is a hypothesis.** The statement is not an area law.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff
open scoped Matrix lp InnerProductSpace TensorProduct

noncomputable section

namespace LGT

namespace PlanarLinks

/-- A vertex of the square lattice has at most four link ends. -/
theorem linkDegree_squareLinks_le {L : ℕ} (v : Fin (L + 1) × Fin (L + 1)) :
    (squareLinks L).linkDegree Finset.univ v ≤ 4 := by
  have h1 : (Finset.univ.filter fun e ↦ (squareLinks L).src e = v).card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 2))) Prod.snd
      (fun _ _ ↦ Finset.mem_univ _) ?_).trans (by simp)
    rintro ⟨⟨a, b⟩, i⟩ h ⟨⟨a', b'⟩, i'⟩ h' hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h h' hi
    have h2 := h.trans h'.symm
    simp only [squareLinks, Prod.mk.injEq, Fin.castSucc_inj] at h2
    rw [h2.1, h2.2, hi]
  have h2 : (Finset.univ.filter fun e ↦ (squareLinks L).dst e = v).card ≤ 2 := by
    refine (Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin 2))) Prod.snd
      (fun _ _ ↦ Finset.mem_univ _) ?_).trans (by simp)
    rintro ⟨⟨a, b⟩, i⟩ h ⟨⟨a', b'⟩, i'⟩ h' hi
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at h h' hi
    subst hi
    have h2 := h.trans h'.symm
    simp only [squareLinks] at h2
    split_ifs at h2 <;> simp only [Prod.mk.injEq, Fin.castSucc_inj, Fin.succ_inj] at h2 <;>
      rw [h2.1, h2.2]
  exact add_le_add h1 h2

end PlanarLinks

namespace YangMills

open RepFunctions PlanarLinks

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **The cutoff `⌈log (N + d(e, x))⌉` from a gap on the gauge-invariant states**, for a compact
gauge group on the square lattice. Let `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + β̄_p tr U_p†)`,
`a_e ≥ a₀ > 0`, `|β_p| ≤ B`, and `Δ > 0`. There is a finite set `s ⊆ G` and for every power `m` a
number `N₀` such that for every `L`: if `Ω` is a normalized gauge-invariant vector with `H Ω = E₀ Ω`
and

`E₀ ‖y‖² + Δ (‖y‖² - |⟨Ω, y⟩|²) ≤ ⟨y, H y⟩`

for the gauge-invariant algebraic states `y` (**a hypothesis**), then for `N ≥ N₀` and every point
`x` the operator `H + 32 Δ Σ_v Σ_{h ∈ s} (1 - (Θ_v(h) + Θ_v(h)†)/2)` on the states with
`⌈√(E_e²/C)⌉ ≤ ⌈log (N + d(e, x))⌉` for every link has a unique ground state `Φ`, with a gap of at
least `Δ/2`, and `‖Ω - Φ‖ ≤ N^{-m}` for a suitable phase of `Φ`. -/
theorem IsLinkBasis.exists_isGapped_boxMatrix_of_physical_gap
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (hev : ∀ k, 0 ≤ ev k) {C : ℝ} (hC : 0 < C)
    (h : IsUnitaryLink b (fun k ↦ casimirHeight C (ev k)) (linkU D) (linkUrev D)) {a₀ B : ℝ}
    (ha₀ : 0 < a₀) (hB : 0 ≤ B) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ s : Finset G, ∀ m : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {L : ℕ} {I : Type*} [Fintype I]
      [DecidableEq I] {a : Link L → ℝ} {β : Corner L → ℂ} {Ω : ConfigL2 (Link L) κ} {E₀ : ℝ}
      (x : ℤ × ℤ), (∀ e, a₀ ≤ a e) → (∀ p, ‖β p‖ ≤ B) → ‖Ω‖ = 1 →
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
      ∀ e : I ↪ (Link L → κ),
        Set.range e = heightBox (fun k ↦ casimirHeight C (ev k)) (logHeight N x) →
        ∃ (E₁ : ℝ) (Φ : EuclideanSpace ℂ I), ‖Φ‖ = 1 ∧
          IsGapped (boxMatrix e (fun k ↦ ∑ e, a e * ev (k e))
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps +
              penaltyOperator b (squareLinks L) s (32 * Δ))) E₁ (Δ / 2) ∧
          groundSpace (boxMatrix e (fun k ↦ ∑ e, a e * ev (k e))
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps +
              penaltyOperator b (squareLinks L) s (32 * Δ))) E₁ = Submodule.span ℂ {Φ} ∧
          ‖Ω - boxIncl e Φ‖ ≤ ((N : ℝ) ^ m)⁻¹ := by
  obtain ⟨s, hs⟩ := hb.exists_finset_isGappedGroundState hT hTh 4 ha₀ hΔ.le
  refine ⟨s, fun m ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hb.exists_isGapped_boxMatrix_logHeight hev hC h ha₀ hB hΔ m
  refine ⟨N₀, fun N hN {L I _ _ a β Ω E₀} x ha hβ hΩ1 hΩg hΩe hgap e he ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hs (squareLinks L) ha linkDegree_squareLinks_le β (plaquettes L) le_rfl hΩ1 hΩg
    hΩe hgap
  exact hN₀ N hN x ha hβ h1 hΩe (hb.isSelfAdjoint_penaltyOperator _ s _)
    (hb.cut_penaltyOperator _ hT s _ fun k k' hk ↦ by
      simp only [heightBox, Set.mem_ofPred_eq, hk]) h2 e he

end YangMills

end LGT
