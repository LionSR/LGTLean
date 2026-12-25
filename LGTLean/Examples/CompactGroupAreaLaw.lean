/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupGap
import LGTLean.Examples.CompactGroupStrongCouplingGap
import LGTLean.Examples.CompactQEDAreaLawReduction
import LGTLean.Models.YangMills.EntropyBasis
import LGTLean.Reduction.GroundStateSector
import LGTLean.States.PlanarAreaLaw

/-!
# The area law for the gauge theory of a compact group without a cutoff, from a gap

Let `H = Σ_e a_e E_e² + Σ_p (β_p tr U_p + β̄_p tr U_p†)` be the Hamiltonian of the pure theory of a
compact matrix group on the `L × L` square lattice with open boundary, on all square-summable
functions of the configurations of the links. The electric energy is not cut off.

* **A gap gives an area law** (`LGT.YangMills.IsLinkBasis.exists_configEntropy_le`). Let `Ω` be a
  normalized gauge-invariant ground state with a gap `Δ` among the gauge-invariant states. Then for
  every set `A` of vertices the entropy of `Ω` on the links that leave from `A` is at most
  `C |∂A|`, with `C` independent of `L`, of `Ω` and of `A`. The group may have several components.
* **At strong coupling no gap is assumed**
  (`LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_strong`): if the electric energy of a link
  has a gap `c > 0` above the constant functions and `160 e N B < a₀ c`, the ground state exists, is
  unique up to a phase among all states, and satisfies the area law. For `SU(N)`, `N ≥ 2`, with the
  Kogut–Susskind couplings the condition is `160 e N < g⁴ C_F`
  (`LGT.YangMills.exists_configEntropy_le_specialUnitary`).

**The entropy.** It is the entropy of the state in the tensor product of the spaces `L²(G)` of all
links, for the links that leave from `A`. It is defined through an orthonormal eigenbasis of the
electric energy of a link, and does not depend on it (`LGT.YangMills.IsLinkBasis.configEntropy_eq`).
It is not the entropy of the algebra of gauge-invariant operators in `A`: for a nonabelian group it
contains the entropy of the representation labels on the boundary and the logarithms of their
dimensions.

*Proof.* A gap among the gauge-invariant states is a gap on all states of the Hamiltonian with a
penalty for the violation of Gauss' law
(`LGT.YangMills.IsLinkBasis.exists_isGappedGroundState_gaugeTerm`). That is a planar Hamiltonian
whose terms are sums of a bounded number of products of operators on single links, with bounds that
do not depend on `L`, so the area law for planar Hamiltonians applies
(`LGT.LocalCutoff.exists_configEntropy_le`).

**What is not here.** In the first statement the gap, uniform in `L`, is a hypothesis; it is proved
at strong coupling only. All statements are on a lattice of fixed spacing in two space dimensions,
without matter. Nothing is said about the continuum limit.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks LGT.BoxEntropy TNLean.PEPS
open scoped Matrix InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ : Type*} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **The area law for the gauge theory of a compact group without a cutoff, given the gap.** Let
`b` be an orthonormal eigenbasis of the electric energy of a link. For all bounds `0 < a₀ ≤ a₁` and
`B` of the couplings and every `Δ > 0` there is `C ≥ 0` with the following property. Let `a₀ ≤ a_e ≤
a₁` and `|β_p| ≤ B`, and let `Ω` be a normalized gauge-invariant ground state of `H = Σ_e a_e E_e² +
Σ_p (β_p tr U_p + β̄_p tr U_p†)` on the `L × L` square lattice, for any `L`, with a gap `Δ` among
the gauge-invariant states. Then for every set `A` of vertices the entropy of `Ω` on the links that
leave from `A` is at most `C |∂A|`, with `|∂A|` the number of edges between `A` and its complement.

`C` depends on the group and its representation, on the electric energy `E²`, and on `a₀`, `a₁`,
`B` and `Δ` only: not on `L`, on `Ω` or on `A`. **The gap `Δ` is a hypothesis.**

The entropy is that of the state in the tensor product of the spaces `L²(G)` of the links, and does
not depend on the basis `b` (`LGT.YangMills.IsLinkBasis.configEntropy_eq`). It is not the entropy of
the algebra of gauge-invariant operators in `A`. -/
theorem IsLinkBasis.exists_configEntropy_le (hb : IsLinkBasis μ hD hU T b ev o c)
    (hT : IsColourBasis T) (hTh : ∀ c, (T c).val.IsHermitian) {a₀ a₁ B Δ : ℝ} (ha₀ : 0 < a₀)
    (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ} {Ω : ConfigL2 (Link L) κ} {E₀ : ℝ},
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
        ∀ A : Finset ↥(rectangularDomain L L), configEntropy Ω (linksOf A) ≤ ENNReal.ofReal
          (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  classical
  obtain ⟨s, hs⟩ := hb.exists_isGappedGroundState_gaugeTerm hT hTh ha₀ hΔ.le
  obtain ⟨C', -, -, H⟩ := exists_isPlanarHamiltonian_vertexTerm hb hT
  have hr : 0 ≤ 32 * Δ := by positivity
  obtain ⟨D₀, -, H⟩ := H ha₀ ha₁ hB (2 * (32 * Δ) * s.card)
  obtain ⟨C, hC, hent⟩ := LocalCutoff.exists_configEntropy_le D₀ (max B (32 * Δ))
    (max (2 * Fintype.card n ^ 4) (3 * s.card)) hΔ
  exact ⟨C, hC, fun {L a β Ω E₀} ha ha' hβ hΩ1 hΩg hΩe hgap A ↦
    hent (preconnected_rectangularDomain L)
      (H ha ha' hβ (hb.isVertexTerm_vertexPenaltyL2 hT C' s hr))
      (hb.hasSiteProducts_gaugeTerm_vertexPenaltyL2 s hr hβ) (hs ha hΩ1 hΩg hΩe hgap) A⟩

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
theorem IsLinkBasis.exists_configEntropy_le_of_strong (hb : IsLinkBasis μ hD hU T b ev o c)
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
            ∀ A : Finset ↥(rectangularDomain L L), configEntropy Ω' (linksOf A) ≤ ENNReal.ofReal
              (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  have hΔ : 0 < 4 / 5 * (a₀ * c) := by positivity
  obtain ⟨C, hC, H⟩ := hb.exists_configEntropy_le hT hTh ha₀ ha₁ hB hΔ
  refine ⟨C, hC, fun {L a β} ha ha' hβ ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, h2, h3, h4⟩ := hb.exists_groundVector_square hT hc ha₀ hB hstrong ha hβ
  refine ⟨Ω, E₀, h1, h2, h3, h4, fun Ω' h1' h3' ↦ ?_⟩
  have hgap : FluxTail.IsGappedGroundState (fun k : Link L → κ ↦ ∑ e, a e * ev (k e))
      (∑ p, hb.magneticOperator (β p) (plaquette p).steps) Ω E₀ (4 / 5 * (a₀ * c)) := by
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

end General

/-- **The area law for `SU(N)` at strong coupling, without a cutoff and without a hypothesis on the
gap.** Let `N ≥ 2` and `H = (g²/2) Σ_e E_e² - (1/(2 g²)) Σ_p (tr U_p + tr U_p†)`, with
`160 e N < g⁴ C_F`, `C_F = (N² - 1)/(2 N)`. There are an orthonormal eigenbasis `b` of the electric
energy of a link and `C ≥ 0` such that for every `L`, on the `L × L` square lattice, there are a
normalized gauge-invariant `Ω` and a number `E₀` with `H Ω = E₀ Ω`, such that `E₀` is the lowest
energy on all states, with or without static charges, with the gap `(2/5) g² C_F` above it, and
every normalized vector `Ω'` with `H Ω' = E₀ Ω'` is `z Ω` with `|z| = 1`, and has at most the
entropy `C |∂A|` on the links that leave from `A`, for every set `A` of vertices.

`C` does not depend on `L` or `A`. The entropy is that of the state in the tensor product of the
spaces `L²(SU(N))` of the links. It does not depend on the basis `b`
(`LGT.YangMills.IsLinkBasis.configEntropy_eq`), and it is not the entropy of the algebra of
gauge-invariant operators in `A`. The condition on `g` is sufficient and not sharp; nothing is said
about smaller `g` or about the continuum limit. -/
theorem exists_configEntropy_le_specialUnitary {n : Type*} [Fintype n] [DecidableEq n]
    [Nontrivial n] (μ : Measure (Matrix.specialUnitaryGroup n ℂ)) [IsProbabilityMeasure μ]
    [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g : ℝ}
    (hg : 160 * Real.exp 1 * Fintype.card n < g ^ 4 * fundamentalCasimir n) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (hb : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ), 0 ≤ C ∧
      ∀ L : ℕ, ∃ (Ω : ConfigL2 (Link L) κ) (E₀ : ℝ), ‖Ω‖ = 1 ∧
        (∀ v h, vertexGaugeL2 b (squareLinks L) v h Ω = Ω) ∧
        (∀ k, ((∑ e, g ^ 2 / 2 * ev (k e) : ℝ) : ℂ) * Ω k +
          (∑ p, hb.magneticOperator (-(1 / (2 * (g : ℂ) ^ 2))) (plaquette p).steps) Ω k =
            E₀ * Ω k) ∧
        (∀ y, E₀ * ‖toL2 (configBasis b (Fin (L + 1) × Fin (L + 1)) (Link L)) y‖ ^ 2 +
            2 / 5 * (g ^ 2 * fundamentalCasimir n) * (‖toL2 (configBasis b _ (Link L)) y‖ ^ 2 -
              ‖⟪Ω, toL2 (configBasis b _ (Link L)) y⟫_ℂ‖ ^ 2) ≤
          energyForm (fun k ↦ ∑ e, g ^ 2 / 2 * ev (k e))
            (∑ p, hb.magneticOperator (-(1 / (2 * (g : ℂ) ^ 2))) (plaquette p).steps)
              (toL2 (configBasis b _ (Link L)) y)) ∧
        ∀ Ω' : ConfigL2 (Link L) κ, ‖Ω'‖ = 1 →
          (∀ k, ((∑ e, g ^ 2 / 2 * ev (k e) : ℝ) : ℂ) * Ω' k +
            (∑ p, hb.magneticOperator (-(1 / (2 * (g : ℂ) ^ 2))) (plaquette p).steps) Ω' k =
              E₀ * Ω' k) →
          (∃ z : ℂ, ‖z‖ = 1 ∧ Ω' = z • Ω) ∧
          ∀ A : Finset ↥(rectangularDomain L L), configEntropy Ω' (linksOf A) ≤ ENNReal.ofReal
            (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  have hF : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  have hg0 : g ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) ≤ 160 * Real.exp 1 * Fintype.card n := by positivity
    norm_num at hg
    linarith
  have hg2 : 0 < g ^ 2 := by positivity
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
  have hstrong : 160 * Real.exp 1 * Fintype.card n * (1 / (2 * g ^ 2)) <
      g ^ 2 / 2 * fundamentalCasimir n := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    calc _ < g ^ 4 * fundamentalCasimir n := hg
      _ = _ := by ring
  obtain ⟨C, hC, H⟩ := hb.exists_configEntropy_le_of_strong hT hTh hF (a₀ := g ^ 2 / 2)
    (a₁ := g ^ 2 / 2) (B := 1 / (2 * g ^ 2)) (by positivity) le_rfl (by positivity) hstrong
  refine ⟨κ, b, ev, o, hb, C, hC, fun L ↦ ?_⟩
  have h4 : 4 / 5 * (g ^ 2 / 2 * fundamentalCasimir n) =
      2 / 5 * (g ^ 2 * fundamentalCasimir n) := by ring
  rw [← h4]
  exact H (L := L) (a := fun _ ↦ g ^ 2 / 2) (β := fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2)))
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) fun _ ↦ by
      rw [norm_neg, norm_div, norm_one, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, sq_abs]

end YangMills

end LGT

end
