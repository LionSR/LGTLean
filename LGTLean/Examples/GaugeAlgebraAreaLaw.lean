/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupAreaLaw
import LGTLean.Examples.CompactGroupMatter
import LGTLean.Examples.CompactQEDClosedFluxAreaLaw
import LGTLean.Models.YangMills.GaugeAlgebraEntropy
import LGTLean.Reduction.UniformTrotter.DiagonalPhase

/-!
# The area law for the gauge-invariant operators of a region

The area laws of `LGTLean/Examples/CompactGroupAreaLaw.lean`,
`LGTLean/Examples/CompactGroupMatter.lean` and `LGTLean/Examples/CompactQEDAreaLaw.lean` bound the
entropy of a set of links in the tensor product of the spaces of all links. Here the same bounds
are stated for `S(𝒜_B, Ω)` (`ManyBody.algebraEntropy`), `𝒜_B` the algebra of the bounded operators
on the links of `B` that commute with all gauge transformations. The hypotheses and the constants
are the same.

* `LGT.YangMills.exists_algebraEntropy_le_specialUnitary` — **`SU(N)` at strong coupling**, for
  `20 N ≤ g⁴ C_F`, without a hypothesis on the gap.
* `LGT.YangMills.IsLinkBasis.exists_algebraEntropy_le_of_physical_gap` — a compact group of
  matrices, given a gap on the gauge-invariant states.
* `LGT.YangMills.IsLinkBasis.exists_algebraEntropy_le_matter` — a compact group of matrices with
  massive matter at strong coupling. The algebra contains the gauge-invariant operators of the
  matter in the region.
* `LGT.CompactQED.exists_algebraEntropy_le` — compact QED, given a gap on the states without static
  charges; `LGT.CompactQED.exists_algebraEntropy_le_of_le` — for `21 ≤ g⁴`, without a hypothesis on
  the gap.

**The infimum.** For compact QED `S(𝒜_B, Ω)` is the entropy of the links
(`LGT.CompactQED.algebraEntropy_gaugeAlgebra_eq`). For a compact group of matrices the infimum
`ManyBody.algebraEntropy` is the entropy of the state on the algebra `𝒜_B`, with its electric
centre (`LGT.YangMills.IsLinkBasis.algebraEntropy_gaugeAlgebra_eq_sectors` in
`LGTLean/Models/YangMills/GaugeAlgebraSectors.lean`, for the theory without matter). All statements
are about the square lattice at a fixed lattice spacing and not about a continuum limit.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks TNLean.PEPS
open Matrix (specialUnitaryGroup)
open scoped lp InnerProductSpace TensorProduct

noncomputable section

namespace ManyBody

/-! ### Phases that depend on some of the sites -/

section Phase

open LGT.UniformTrotter

/-- Phases are unitary. -/
theorem phase_mem_unitary {X : Type*} (f : X → ℝ) (s : ℝ) :
    phase f s ∈ unitary (ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) :=
  mem_unitary_of_isometry_of_mul_eq_one (norm_phase_apply f s) (W := phase f (-s))
    (ContinuousLinearMap.ext fun ψ ↦ (phase_phase f s (-s) ψ).trans (by simp))

/-- A phase that depends on the states of the sites of `S` only is an operator on these sites. -/
theorem phase_mem_region {𝔼 κ : Type*} {S : Finset 𝔼} {f : (𝔼 → κ) → ℝ}
    (hf : ∀ x y, (∀ e ∈ S, x e = y e) → f x = f y) (s : ℝ) :
    phase f s ∈ (configNet 𝔼 κ).region S := by
  classical
  refine mem_configNet_region_iff.2 ⟨fun x y ⟨e, _, hxy⟩ ↦ ?_, fun x y x' y' hx hy hxy hxy' ↦ ?_⟩
  · rw [phase_apply, ketL2_apply, ite_eq_right fun h ↦ hxy (congrFun h e), mul_zero]
  · have h1 : x = y ↔ x' = y' := by
      constructor <;> intro h <;> funext e
      · by_cases he : e ∈ S
        · rw [← hx e he, ← hy e he, h]
        · exact hxy' e he
      · by_cases he : e ∈ S
        · rw [hx e he, hy e he, h]
        · exact hxy e he
    rw [phase_apply, phase_apply, ketL2_apply, ketL2_apply, hf x x' hx]
    simp only [h1]

end Phase

end ManyBody

namespace LGT

/-! ### Compact QED -/

namespace CompactQED

open LGT.UniformTrotter LGT.StrongCoupling

section Algebra

variable {V E : Type*} [DecidableEq V] [Fintype E] [DecidableEq E]

/-- **The algebra of the gauge-invariant operators on the links of `B`** for the gauge group `U(1)`,
on all integer fluxes: the bounded operators on these links that commute with the gauge
transformations `e^{-i θ (div l)(v)}`. -/
def gaugeAlgebra (Λ : Lattice V E) (B : Finset E) :
    Subalgebra ℂ (ConfigL2 E ℤ →L[ℂ] ConfigL2 E ℤ) :=
  invariantAlgebra B (Set.range fun p : V × ℝ ↦
    phase (fun l : E → ℤ ↦ ((Λ.divergence l p.1 : ℤ) : ℝ)) p.2)

/-- A gauge transformation is a product of a phase on the links of `B` and one on the others. -/
theorem phase_divergence_mem_productUnitaries (Λ : Lattice V E) (v : V) (θ : ℝ) (B : Finset E) :
    phase (fun l : E → ℤ ↦ ((Λ.divergence l v : ℤ) : ℝ)) θ ∈ productUnitaries B := by
  let f : Finset E → (E → ℤ) → ℝ := fun S l ↦
    ((Λ.divergence (fun e ↦ if e ∈ S then l e else 0) v : ℤ) : ℝ)
  have hf : ∀ S, ∀ x y : E → ℤ, (∀ e ∈ S, x e = y e) → f S x = f S y := fun S x y h ↦ by
    have h1 : (fun e ↦ if e ∈ S then x e else 0) = fun e ↦ if e ∈ S then y e else 0 :=
      funext fun e ↦ by
        by_cases he : e ∈ S
        · simp [he, h e he]
        · simp [he]
    simp only [f, h1]
  have h1 : (fun l : E → ℤ ↦ ((Λ.divergence l v : ℤ) : ℝ)) = fun l ↦ f B l + f Bᶜ l := by
    funext l
    simp only [f]
    rw [← Int.cast_add, ← Lattice.divergence_add]
    congr 3
    funext e
    by_cases he : e ∈ B <;> simp [he]
  rw [h1, phase_add]
  exact mul_mem
    (mem_productUnitaries_of_subset subset_rfl (phase_mem_region (hf B) θ) (phase_mem_unitary _ _))
    (mem_productUnitaries_of_disjoint disjoint_compl_left (phase_mem_region (hf Bᶜ) θ)
      (phase_mem_unitary _ _))

/-- **For the gauge group `U(1)` the entropy of the gauge-invariant operators of a set of links is
the entropy of the links**, for a state of integer fluxes with the static charges `q`. The algebra
contains the projections onto the fluxes, so its minimal projections have rank one on the links. -/
theorem algebraEntropy_gaugeAlgebra_eq (Λ : Lattice V E) {Ω : ConfigL2 E ℤ} (hΩ : ‖Ω‖ = 1)
    {q : V → ℤ} (hq : ∀ l ∉ fluxSector Λ q, Ω l = 0) (B : Finset E) :
    algebraEntropy (gaugeAlgebra Λ B) Ω = fluxEntropy Ω B := by
  refine algebraEntropy_invariantAlgebra_eq ?_ hΩ ?_ ?_
  · rintro _ ⟨⟨v, θ⟩, rfl⟩
    exact phase_divergence_mem_productUnitaries Λ v θ B
  · rintro _ ⟨⟨v, θ⟩, rfl⟩
    refine ⟨Complex.exp (((-(θ * q v) : ℝ) : ℂ) * Complex.I), lp.ext (funext fun l ↦ ?_)⟩
    change phase _ θ Ω l = _ * Ω l
    rw [phase_apply]
    by_cases hl : l ∈ fluxSector Λ q
    · have h1 : Λ.divergence l v = q v := congrFun hl v
      rw [h1]
    · rw [hq l hl, mul_zero, mul_zero]
  · rintro _ ⟨⟨v, θ⟩, rfl⟩ a
    refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun l ↦ ?_)
    obtain ⟨⟨b, a'⟩, rfl⟩ := (configSplit ℤ B).symm.surjective l
    change phase _ θ (ampliation _ _ ψ) _ = ampliation _ _ (phase _ θ ψ) _
    rw [phase_apply, ampliation_apply, ampliation_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, inner_ketL2, inner_ketL2, sliceL2_apply, sliceL2_apply,
      phase_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, ketL2_apply]
    by_cases h : a' = a
    · subst h
      simp
    · simp [h]

end Algebra

/-- **The area law for the gauge-invariant operators of compact QED, given the gap.** The statement
of `LGT.CompactQED.exists_fluxEntropy_le` for the infimum `S(𝒜_B, Ω)` over the minimal projections
of the algebra of the gauge-invariant operators on the outgoing links of `A`. **The gap `Δ` is a
hypothesis.** -/
theorem exists_algebraEntropy_le {g : ℝ} (hg : g ≠ 0) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ Δ →
      ∀ A : Finset ↥(rectangularDomain L L),
        algebraEntropy (gaugeAlgebra (squareLinks L) (linksOf A)) Ω ≤ ENNReal.ofReal
          (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  obtain ⟨C, hC, H⟩ := exists_fluxEntropy_le hg hΔ
  exact ⟨C, hC, fun L Ω E₀ h A ↦
    (algebraEntropy_gaugeAlgebra_eq _ h.norm_eq_one h.eq_zero _).trans_le (H L Ω E₀ h A)⟩

/-- **The area law for the gauge-invariant operators of compact QED for `g⁴ ≥ 21`, without a
hypothesis on the gap.** There is `C` such that for every `L` compact QED on the `L × L` square
lattice, on all integer fluxes, has a ground state `Ω` with a gap of at least `(5/4) g²` among the
states without static charges, and `S(𝒜_B, Ω) ≤ C |∂A|` for the algebra `𝒜_B` of the gauge-invariant
operators on the outgoing links of every set `A` of vertices. -/
theorem exists_algebraEntropy_le_of_le {g : ℝ} (hg : 21 ≤ g ^ 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, ∃ (Ω : ℓ²(Link L → ℤ, ℂ)) (E₀ : ℝ),
      (hopData (squareLinks L) (plaquettes L) g).IsGappedGroundStateOn
        (fluxSector (squareLinks L) 0) Ω E₀ (5 / 4 * g ^ 2) ∧
      ∀ A : Finset ↥(rectangularDomain L L),
        algebraEntropy (gaugeAlgebra (squareLinks L) (linksOf A)) Ω ≤ ENNReal.ofReal
          (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  obtain ⟨C, hC, H⟩ := exists_fluxEntropy_le_of_le hg
  refine ⟨C, hC, fun L ↦ ?_⟩
  obtain ⟨Ω, E₀, h, h'⟩ := H L
  exact ⟨Ω, E₀, h, fun A ↦
    (algebraEntropy_gaugeAlgebra_eq _ h.norm_eq_one h.eq_zero _).trans_le (h' A)⟩

end CompactQED

/-! ### Compact groups of matrices -/

namespace YangMills

open RepFunctions CompactQED

section General

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
  {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D} {κ : Type*}
  {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}

/-- **The area law for the gauge-invariant operators, from a gap on the gauge-invariant states.**
The statement of `LGT.YangMills.IsLinkBasis.exists_configEntropy_le_of_physical_gap` for the infimum
`S(𝒜_B, Ω)` over the minimal projections of the algebra of the gauge-invariant operators on the
links that begin in `A`. **The gap `Δ` is a hypothesis.** -/
theorem IsLinkBasis.exists_algebraEntropy_le_of_physical_gap (hb : IsLinkBasis μ hD hU T b ev o c)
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
      ∀ A : Finset ↥(rectangularDomain L L),
        algebraEntropy
            (YangMills.gaugeAlgebra b (squareLinks L) (sitesOver (linkPos (L := L)) A)) Ω ≤
          ENNReal.ofReal
            (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  obtain ⟨C, hC, H⟩ := hb.exists_configEntropy_le_of_physical_gap hT hTh ha₀ ha₁ hB hΔ
  exact ⟨C, hC, fun ha ha' hβ hΩ hg he hgap A ↦
    (hb.algebraEntropy_gaugeAlgebra_le _ hΩ hg _).trans (H ha ha' hβ hΩ hg he hgap A)⟩

end General

/-- **The area law for the gauge-invariant operators of `SU(N)` at strong coupling, without a cutoff
and without a hypothesis on the gap.** Let `N ≥ 2` and
`H = (g²/2) Σ_e E_e² - (1/(2 g²)) Σ_p (tr U_p + tr U_p†)`, with `20 N ≤ g⁴ C_F`. There are an
orthonormal eigenbasis `b` of the electric energy of a link and `C ≥ 0` such that for every `L`, on
the `L × L` square lattice, there are a normalized gauge-invariant `Ω` and a number `E₀` with
`H Ω = E₀ Ω`, such that `E₀` is the lowest energy on all states, with the gap
`(g²/2) C_F - (18/5) N/g² > 0` above it, and for every set `A` of vertices

`S(𝒜_B, Ω) ≤ C |∂A|`,

with the algebra `𝒜_B` of the bounded operators on the links `B` that leave from `A` which commute
with all gauge transformations, and the infimum `S` (`ManyBody.algebraEntropy`) over the families of
minimal projections of `𝒜_B`. `C` does not depend on `L` or `A`. The condition on `g` is
sufficient and not sharp; nothing is said about smaller `g` or about the continuum limit. -/
theorem exists_algebraEntropy_le_specialUnitary {n : Type*} [Fintype n] [DecidableEq n]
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
        ∀ A : Finset ↥(rectangularDomain L L),
          algebraEntropy
            (YangMills.gaugeAlgebra b (squareLinks L) (sitesOver (linkPos (L := L)) A)) Ω ≤
            ENNReal.ofReal
              (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card) := by
  obtain ⟨κ, b, ev, o, hb, C, hC, H⟩ := exists_configEntropy_le_specialUnitary μ hT hTh hg
  refine ⟨κ, b, ev, o, hb, C, hC, fun L ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, h2, h3, h4, h5⟩ := H L
  exact ⟨Ω, E₀, h1, h2, h3, h4, fun A ↦
    (hb.algebraEntropy_gaugeAlgebra_le _ h1 h2 _).trans ((h5 Ω h1 h3).2 A)⟩

/-! ### Matter -/

open MatterSites in
/-- **The area law for the gauge-invariant operators of a compact gauge group with massive matter at
strong coupling.** The hypotheses are those of
`LGT.YangMills.IsLinkBasis.exists_groundState_matter`. The ground state `Ω` satisfies
`S(𝒜_A, Ω) ≤ C |∂A|` for the algebra `𝒜_A` of the bounded operators on the matter at the vertices in
`A` and the links that begin there which commute with all gauge transformations. The gap is not a
hypothesis. -/
theorem IsLinkBasis.exists_algebraEntropy_le_matter {G : Type*} [Group G] {n : Type*} [Fintype n]
    [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*}
    [AddCommGroup Mm] [Module ℂ Mm] [Finite m] [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
    {T : ι → lieAlgebra D} {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B Δ₀ M₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ₀ : 0 < Δ₀)
    (hc : Δ₀ ≤ a₀ * c) (hM₁ : Δ₀ ≤ M₁)
    (hstrong : 320 * Real.exp 1 * Fintype.card n * B < Δ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ},
      IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁ →
      ∃ (Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) (E₀ : ℝ),
        FluxTail.IsGappedGroundState (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
          (∑ p, matterTerm b bm matter β t p) Ω E₀ (4 / 5 * Δ₀) ∧
        (∀ g, MatterSites.gaugeL2 b bm (squareLinks L) matter g Ω = Ω) ∧
        ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
          algebraEntropy (MatterSites.gaugeAlgebra b bm (squareLinks L) matter
            (sitesOver sitePos A)) Ω ≤ ENNReal.ofReal (C *
              (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  classical
  obtain ⟨C, hC, H⟩ := hb.exists_groundState_matter hT hTh bm μ₀ ha₀ ha₁ hB hΔ₀ hc hM₁ hstrong
  refine ⟨C, hC, fun h ↦ ?_⟩
  obtain ⟨Ω, E₀, h1, h2, -, h3⟩ := H h
  exact ⟨Ω, E₀, h1, h2, fun A ↦ (MatterSites.algebraEntropy_gaugeAlgebra_le
    (fun g ↦ (hb.isAdjoint_translations g).1) (fun g ↦ (hb.isAdjoint_translations g).2) h.unitary
      h1.norm_eq_one h2 _).trans (h3 A)⟩

end YangMills

end LGT

end
