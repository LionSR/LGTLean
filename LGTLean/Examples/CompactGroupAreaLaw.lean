/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupStrongCouplingGap
import LGTLean.Models.YangMills.EntropyBasis
import LGTLean.Reduction.GroundStateSector
import LGTLean.States.PlanarAreaLaw
import LGTLean.States.RectangularDomain

/-!
# The area law for the pure gauge theory of a compact group in two space dimensions

Let `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + β̄_p tr U_p†)` be the Hamiltonian of the pure theory of a
compact matrix group on the `L × L` square lattice, with `a₀ ≤ a_e ≤ a₁` and `|β_p| ≤ B`, on the
untruncated space `ℓ²(links → κ)`, where `κ` labels an orthonormal eigenbasis of the electric energy
of a link. The entropy of a set `A` of vertices is that of the links that begin at a vertex of `A`,
in the tensor product of the spaces of all links (`LGT.BoxEntropy.configEntropy`). No cutoff of the
link spaces is used in the statements.

* `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_physical_gap`: **the area law from a gap on
  the gauge-invariant states**. If a gauge-invariant ground vector `Ω` has a gap `Δ` on the
  gauge-invariant states, then its entropy on `A` is at most `C |∂A|`, with a constant that depends
  on the group, `a₀`, `a₁`, `B` and `Δ` only. **The gap is a hypothesis.**
* `LGT.YangMills.IsLinkBasis.exists_groundVector_configEntropy_le`: **the area law at strong
  coupling, without a hypothesis on the gap**, for `160 e N B < a₀ c`, with `c` a gap of `E²` above
  the constant functions and `N` the dimension of the representation. The ground vector is unique up
  to a phase among all states, and the bound holds for every normalized one.
* `LGT.YangMills.IsLinkBasis.exists_groundVector_configEntropy_le_of_scalar_commutant`: the same for
  `20 N B ≤ a₀ c`, if the commutant of the representation is the scalars and `N ≥ 2`.
* `LGT.YangMills.exists_configEntropy_le_specialUnitary`: the same for `SU(N)`, `N ≥ 2`, with the
  Kogut–Susskind couplings, for `20 N ≤ g⁴ C_F`.

**The entropy** is defined through the eigenbasis and does not depend on it
(`LGT.YangMills.IsLinkBasis.configEntropy_eq`): it is that of the state in the tensor product of the
spaces `L²(G)` of the links. It is not the entropy of the algebra of gauge-invariant operators in
`A`. For a nonabelian group it contains the entropy of the representation labels on the boundary and
the logarithms of their dimensions.

These are statements about a lattice at a fixed coupling, uniform in its size, and not about a
continuum limit. The condition of strong coupling is sufficient and not sharp. For smaller `g`
the gap stays a hypothesis.

*Proof.* The gap on the gauge-invariant states is a gap on all states for the Hamiltonian with
penalties for the violation of Gauss' law
(`LGT.YangMills.IsLinkBasis.exists_isGappedGroundState_gaugeTerm`), which has the same ground vector
and is a planar Hamiltonian whose terms are sums of few products. The general theorem
`LGT.LocalCutoff.exists_configEntropy_le` applies.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open Matrix (specialUnitaryGroup)
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **The area law for a compact gauge group on the square lattice, from a gap on the
gauge-invariant states.** For all bounds `0 < a₀ ≤ a₁` and `B` of the couplings and every `Δ > 0`
there is `C ≥ 0` with the following property. Let `Ω` be a normalized gauge-invariant vector with
`H Ω = E₀ Ω` and `E₀ ‖y‖² + Δ (‖y‖² - |⟨Ω, y⟩|²) ≤ ⟨y, H y⟩` for the gauge-invariant algebraic
states `y`. Then for every set `A` of vertices the entropy of `Ω` on the links that begin in `A` is
at most `C |∂A|`, with `|∂A|` the number of links between `A` and its complement.

`C` does not depend on the size `L`, on the couplings within the bounds, on `Ω` or on `A`. **The gap
`Δ` is a hypothesis.**

The entropy is that of the state in the tensor product of the spaces `L²(G)` of the links, and does
not depend on the basis `b` (`LGT.YangMills.IsLinkBasis.configEntropy_eq`). It is not the entropy of
the algebra of gauge-invariant operators in `A`. -/
theorem IsLinkBasis.exists_configEntropy_le_of_physical_gap (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) {a₀ a₁ B : ℝ} (ha₀ : 0 < a₀)
    (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ} {Ω : ConfigL2 (Link L) κ}
      {E₀ : ℝ}, (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) → (∀ p, ‖β p‖ ≤ B) → ‖Ω‖ = 1 →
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
      ∀ A : Finset ↥(rectangularDomain L L), configEntropy Ω (sitesOver (linkPos (L := L)) A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  have hev (k : κ) : 0 ≤ ev k :=
    casimir_eigenvalue_nonneg hD hU μ hTh hb.haarInner_eq hb.casimir_eq k
  obtain ⟨M, hM, hMD⟩ := exists_coeff_mem_casimirCutoff hb.casimir_eq
  have h := isUnitaryLink_linkU hD hU μ hT hb.haarInner_eq hM hb.casimir_eq hMD
  obtain ⟨Z, hZ⟩ := exists_sum_exp_casimir_le μ hD hU hT ha₀
  obtain ⟨s, hs⟩ := hb.exists_isGappedGroundState_gaugeTerm hT hTh ha₀ hΔ.le
  have hr : 0 ≤ 32 * Δ := by positivity
  obtain ⟨C, hC, H⟩ := exists_configEntropy_le
    (gaugeBounds (Fintype.card n) hM ha₀ ha₁ hB (2 * (32 * Δ) * s.card) Z) (max B (32 * Δ))
    (max (2 * Fintype.card n ^ 4) (3 * s.card)) hΔ
  refine ⟨C, hC, fun {L a β Ω E₀} ha ha' hβ hΩ1 hΩg hΩe hgap A ↦ ?_⟩
  exact H (preconnected_rectangularDomain L)
    (isPlanarHamiltonian_vertexTerm hb hev hM ha₀ ha₁ hB h (hZ hb.haarInner_eq hb.casimir_eq)
      ha ha' hβ (hb.isVertexTerm_vertexPenaltyL2 hT M s hr))
    (hb.hasSiteProducts_gaugeTerm_vertexPenaltyL2 s hr hβ) (hs ha hΩ1 hΩg hΩe hgap) A

/-- **The area law from gapped ground vectors on all states.** For bounds `0 < a₀ ≤ a₁` and `B` of
the couplings suppose that for every `L` and all couplings within the bounds there is a normalized
gauge-invariant vector `Ω` with `H Ω = E₀ Ω` and a gap `δ > 0` on all states, with or without static
charges. There is `C ≥ 0` such that for every `L` and all these couplings every normalized vector
`Ω'` with `H Ω' = E₀ Ω'` is `z Ω` with `|z| = 1`, and for every set `A` of vertices its entropy on
the links that leave from `A` is at most `C |∂A|`. -/
theorem IsLinkBasis.exists_configEntropy_le_of_groundVector (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) {a₀ a₁ B δ : ℝ} (ha₀ : 0 < a₀)
    (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < δ)
    (h : ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ}, (∀ e, a₀ ≤ a e) → (∀ p, ‖β p‖ ≤ B) →
      ∃ (Ω : ConfigL2 (Link L) κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧
        (∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) ∧
        (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
          (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) ∧
        ∀ y, E₀ * ‖toL2 (configBasis b (Fin (L + 1) × Fin (L + 1)) (Link L)) y‖ ^ 2 +
            δ * (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
              ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
          energyForm (fun k ↦ ∑ e, a e * ev (k e))
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps)
              (toL2 (configBasis b _ (Link L)) y)) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ},
        (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) → (∀ p, ‖β p‖ ≤ B) →
        ∃ (Ω : ConfigL2 (Link L) κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧
          (∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) ∧
          (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) ∧
          (∀ y, E₀ * ‖toL2 (configBasis b (Fin (L + 1) × Fin (L + 1)) (Link L)) y‖ ^ 2 +
              δ * (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
                ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
            energyForm (fun k ↦ ∑ e, a e * ev (k e))
              (∑ p, hb.magneticOperator (β p) (plaquette p).steps)
                (toL2 (configBasis b _ (Link L)) y)) ∧
          ∀ Ω' : ConfigL2 (Link L) κ, ‖Ω'‖ = 1 →
            (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω' k +
              (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω' k = E₀ * Ω' k) →
            (∃ z : ℂ, ‖z‖ = 1 ∧ Ω' = z • Ω) ∧
            ∀ A : Finset ↥(rectangularDomain L L),
              configEntropy Ω' (sitesOver (linkPos (L := L)) A) ≤ ENNReal.ofReal
                (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  obtain ⟨C, hC, H⟩ := hb.exists_configEntropy_le_of_physical_gap hT hTh ha₀ ha₁ hB hΔ
  refine ⟨C, hC, fun {L a β} ha ha' hβ ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, h2, h3, h4⟩ := h ha hβ
  refine ⟨Ω, E₀, h1, h2, h3, h4, fun Ω' h1' h3' ↦ ?_⟩
  have hgap : FluxTail.IsGappedGroundState (fun k : Link L → κ ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω E₀ δ := by
    refine ⟨h1, h3, fun y hy hy0 ↦ ?_⟩
    obtain ⟨x, rfl⟩ := exists_toL2_eq
      (J := configBasis b (Fin (L + 1) × Fin (L + 1)) (Link L)) hy
    have h5 := h4 x
    rw [hy0, norm_zero] at h5
    rw [energyForm] at h5
    linarith
  have hz := hgap.eq_smul hΔ h3'
  set z := ⟪Ω, Ω'⟫_ℂ
  have hz1 : ‖z‖ = 1 := by
    have h5 := congrArg norm hz
    rwa [norm_smul, h1, h1', mul_one, eq_comm] at h5
  refine ⟨⟨z, hz1, hz⟩, H ha ha' hβ h1' (fun v g ↦ ?_) h3' fun y _ ↦ ?_⟩
  · rw [hz, map_smul, h2]
  · rw [hz, inner_smul_left, norm_mul, RCLike.norm_conj, hz1, one_mul]
    exact h4 y

/-- **The area law at strong coupling, without a hypothesis on the gap.** Let the electric energy
`E²` of a link have a gap `c > 0` above the constant functions, and let `160 e N B < a₀ c`, `N` the
size of the matrices. There is `C ≥ 0` such that for every `L`, all `a₀ ≤ a_e ≤ a₁` and all
`|β_p| ≤ B` there are a normalized vector `Ω` and a number `E₀` with the following properties.

* `Ω` is gauge invariant and `H Ω = E₀ Ω`.
* `E₀` is the lowest energy on all states, with or without static charges, with the gap
  `(4/5) a₀ c` above it.
* Every normalized vector `Ω'` with `H Ω' = E₀ Ω'` is `z Ω` with `|z| = 1`, and for every set `A` of
  vertices its entropy on the links that leave from `A` is at most `C |∂A|`.

`C` depends on the group and its representation, on `E²`, `a₀`, `a₁` and `B` only. The entropy is
that of the state in the tensor product of the spaces `L²(G)` of the links, not that of the algebra
of gauge-invariant operators in `A`. -/
theorem IsLinkBasis.exists_groundVector_configEntropy_le (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) (hc : 0 < c) {a₀ a₁ B : ℝ}
    (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B)
    (hstrong : 160 * Real.exp 1 * Fintype.card n * B < a₀ * c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ},
        (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) → (∀ p, ‖β p‖ ≤ B) →
        ∃ (Ω : ConfigL2 (Link L) κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧
          (∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) ∧
          (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) ∧
          (∀ y, E₀ * ‖toL2 (configBasis b (Fin (L + 1) × Fin (L + 1)) (Link L)) y‖ ^ 2 +
              4 / 5 * (a₀ * c) * (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
                ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
            energyForm (fun k ↦ ∑ e, a e * ev (k e))
              (∑ p, hb.magneticOperator (β p) (plaquette p).steps)
                (toL2 (configBasis b _ (Link L)) y)) ∧
          ∀ Ω' : ConfigL2 (Link L) κ, ‖Ω'‖ = 1 →
            (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω' k +
              (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω' k = E₀ * Ω' k) →
            (∃ z : ℂ, ‖z‖ = 1 ∧ Ω' = z • Ω) ∧
            ∀ A : Finset ↥(rectangularDomain L L),
              configEntropy Ω' (sitesOver (linkPos (L := L)) A) ≤ ENNReal.ofReal
                (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  exact hb.exists_configEntropy_le_of_groundVector hT hTh ha₀ ha₁ hB (by positivity)
    fun ha hβ ↦ hb.exists_groundVector_square hT hc ha₀ hB hstrong ha hβ

/-- **The area law at strong coupling, from the vacuum links of the plaquettes.** The statement of
`LGT.YangMills.IsLinkBasis.exists_groundVector_configEntropy_le` for a representation of dimension
`N ≥ 2` whose commutant is the scalars, under the weaker condition `20 N B ≤ a₀ c`, with the gap
`a₀ c - (36/5) N B ≥ (16/25) a₀ c`. -/
theorem IsLinkBasis.exists_groundVector_configEntropy_le_of_scalar_commutant [Nontrivial n]
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (hc : 0 < c)
    (hcomm : ∀ X : Matrix n n ℂ, (∀ g, D g * X = X * D g) → X ∈ Set.range (Matrix.scalar n))
    {a₀ a₁ B : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B)
    (hstrong : 20 * Fintype.card n * B ≤ a₀ * c) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ},
        (∀ e, a₀ ≤ a e) → (∀ e, a e ≤ a₁) → (∀ p, ‖β p‖ ≤ B) →
        ∃ (Ω : ConfigL2 (Link L) κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧
          (∀ v g, vertexGaugeL2 b (squareLinks L) v g Ω = Ω) ∧
          (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω k +
            (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω k = E₀ * Ω k) ∧
          (∀ y, E₀ * ‖toL2 (configBasis b (Fin (L + 1) × Fin (L + 1)) (Link L)) y‖ ^ 2 +
              (a₀ * c - 36 / 5 * (Fintype.card n * B)) *
                (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
                ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
            energyForm (fun k ↦ ∑ e, a e * ev (k e))
              (∑ p, hb.magneticOperator (β p) (plaquette p).steps)
                (toL2 (configBasis b _ (Link L)) y)) ∧
          ∀ Ω' : ConfigL2 (Link L) κ, ‖Ω'‖ = 1 →
            (∀ k, ((∑ e, a e * ev (k e) : ℝ) : ℂ) * Ω' k +
              (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω' k = E₀ * Ω' k) →
            (∃ z : ℂ, ‖z‖ = 1 ∧ Ω' = z • Ω) ∧
            ∀ A : Finset ↥(rectangularDomain L L),
              configEntropy Ω' (sitesOver (linkPos (L := L)) A) ≤ ENNReal.ofReal
                (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  have hac : 0 < a₀ * c := mul_pos ha₀ hc
  exact hb.exists_configEntropy_le_of_groundVector hT hTh ha₀ ha₁ hB (by linarith)
    fun ha hβ ↦ hb.exists_groundVector_square_of_scalar_commutant hT hc hcomm ha₀ hB hstrong ha hβ

end General

/-- **The area law for `SU(N)` at strong coupling, without a cutoff and without a hypothesis on the
gap.** Let `N ≥ 2` and `H = (g²/2) Σ_e E_e² - (1/(2 g²)) Σ_p (tr U_p + tr U_p†)`, with
`20 N ≤ g⁴ C_F`, `C_F = (N² - 1)/(2 N)`. There are an orthonormal eigenbasis `b` of the electric
energy of a link and `C ≥ 0` such that for every `L`, on the `L × L` square lattice, there are a
normalized gauge-invariant `Ω` and a number `E₀` with `H Ω = E₀ Ω`, such that `E₀` is the lowest
energy on all states, with or without static charges, with the gap
`(g²/2) C_F - (18/5) N/g² ≥ (8/25) g² C_F` above it, and
every normalized vector `Ω'` with `H Ω' = E₀ Ω'` is `z Ω` with `|z| = 1`, and has at most the
entropy `C |∂A|` on the links that leave from `A`, for every set `A` of vertices.

`C` does not depend on `L` or `A`. The entropy is that of the state in the tensor product of the
spaces `L²(SU(N))` of the links. It does not depend on the basis `b`
(`LGT.YangMills.IsLinkBasis.configEntropy_eq`), and it is not the entropy of the algebra of
gauge-invariant operators in `A`. The condition on `g` is sufficient and not sharp; nothing is said
about smaller `g` or about the continuum limit. -/
theorem exists_configEntropy_le_specialUnitary {n : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g : ℝ}
    (hg : 20 * Fintype.card n ≤ g ^ 4 * fundamentalCasimir n) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ), 0 ≤ C ∧
      ∀ L : ℕ, ∃ (Ω : ConfigL2 (Link L) κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧
        (∀ v h, vertexGaugeL2 b (squareLinks L) v h Ω = Ω) ∧
        (∀ k, ((∑ e, g ^ 2 / 2 * ev (k e) : ℝ) : ℂ) * Ω k +
          (∑ p, hb.magneticOperator (-(1 / (2 * (g : ℂ) ^ 2))) (plaquette p).steps) Ω k =
            E₀ * Ω k) ∧
        (∀ y, E₀ * ‖toL2 (configBasis b (Fin (L + 1) × Fin (L + 1)) (Link L)) y‖ ^ 2 +
            (g ^ 2 / 2 * fundamentalCasimir n - 18 / 5 * (Fintype.card n / g ^ 2)) *
            (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
              ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
          energyForm (fun k ↦ ∑ e, g ^ 2 / 2 * ev (k e))
            (∑ p, hb.magneticOperator (-(1 / (2 * (g : ℂ) ^ 2))) (plaquette p).steps)
              (toL2 (configBasis b _ (Link L)) y)) ∧
        ∀ Ω' : ConfigL2 (Link L) κ, ‖Ω'‖ = 1 →
          (∀ k, ((∑ e, g ^ 2 / 2 * ev (k e) : ℝ) : ℂ) * Ω' k +
            (∑ p, hb.magneticOperator (-(1 / (2 * (g : ℂ) ^ 2))) (plaquette p).steps) Ω' k =
              E₀ * Ω' k) →
          (∃ z : ℂ, ‖z‖ = 1 ∧ Ω' = z • Ω) ∧
          ∀ A : Finset ↥(rectangularDomain L L),
            configEntropy Ω' (sitesOver (linkPos (L := L)) A) ≤ ENNReal.ofReal
              (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  have hF : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  have hn : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
  have hg0 : g ≠ 0 := by
    rintro rfl
    norm_num at hg
    linarith
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
  obtain ⟨hstrong, h4⟩ := kogutSusskind_strong hg0 hg
  obtain ⟨C, hC, H⟩ := hb.exists_groundVector_configEntropy_le_of_scalar_commutant hT hTh hF
    (fun _ ↦ mem_range_scalar_of_commute_specialUnitary) (a₀ := g ^ 2 / 2)
    (a₁ := g ^ 2 / 2) (B := 1 / (2 * g ^ 2)) (by positivity) le_rfl (by positivity) hstrong
  refine ⟨κ, b, ev, o, hb, C, hC, fun L ↦ ?_⟩
  rw [← h4]
  exact H (L := L) (a := fun _ ↦ g ^ 2 / 2) (β := fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2)))
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) fun _ ↦ by
      rw [norm_neg, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, sq_abs]

end YangMills

end LGT

end
