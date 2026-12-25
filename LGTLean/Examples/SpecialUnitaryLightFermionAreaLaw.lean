/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupSignFermionAreaLaw
import LGTLean.Examples.SpecialUnitaryLightFermions
import LGTLean.Models.YangMills.ParitySectorGauss

/-!
# The area law for `SU(N)` with fermions of any mass at any coupling, for every `N`

`LGTLean/Examples/SpecialUnitaryLightFermions.lean` treats `SU(N)` with `N` even, where `-1` is an
element of the group. For odd `N`, `SU(3)` among them, the theorem of
`LGTLean/Examples/CompactGroupSignFermionAreaLaw.lean` applies: the sign is the determinant of the
representation `s U` of `SU(N) × ℤ₂` (`LGT.RepFunctions.hasSign_of_det`). Together they give the
area law for every `N ≥ 2` (`LGT.YangMills.exists_lightFermions_areaLaw_specialUnitary`), for the
Kogut–Susskind Hamiltonian on the square lattice, any `g ≠ 0` and any bounded masses.

The gap is needed only on the gauge-invariant states with the parity of the ground state
(`LGT.YangMills.exists_lightFermions_areaLaw_specialUnitary_of_sector_gap`). For even `N` the Gauss
law fixes this parity, so that nothing is gained; for odd `N` there are gauge-invariant states of
both parities.

**The gap on the gauge-invariant states and the bound of the electric energy of the links are
hypotheses on the ground state.** Whether they hold for light fermions at a given coupling is not
known here, and nothing is said about a continuum limit. For odd `N` the approximation by projected
entangled pair states is not contained.

**The corner of the lattice.** The last corner of the lattice `squareLinks L` is a vertex without
links. The empty and the full vertex are gauge invariant there, and their energies differ by
`N m`, `m` the mass of this corner. So the gap `Δ` on the gauge-invariant states implies
`Δ ≤ N |m|`, and **the hypotheses cannot hold if all masses vanish**. The corner is not coupled to
the other vertices. For zero or light masses at the other vertices the theorem applies with a mass
`|m| ≥ Δ / N` at the corner only. For odd `N` the empty and the full corner lie in different parity
sectors, so that the theorem for a gap on one sector does not need this mass.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open Matrix (specialUnitaryGroup)
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED GaugeSystem MatterSites MatterLattice

/-- The fermions with the colours `n` are canonical fermions, for every representation. -/
theorem MatterSites.isFermionMatter_fock {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {L : ℕ} (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) :
    IsFermionMatter (FermionFock.basis n) (fun _ : Vertex L ↦ FermionFock.matter D)
      (fun _ ↦ FermionFock.parity) fun _ (s : Finset n) ↦ (-1) ^ s.card where
  string _ := FermionFock.isJWString_parity D
  car _ := FermionFock.isCAR D
  isAdjoint_string _ := (FermionFock.isFermionSite_massiveMatter D 0).isAdjoint_string
  string_apply _ s := FermionFock.involute_basis s
  unitary := (isBoundedMatter_fock (a := fun _ ↦ 0) (β := fun _ ↦ 0) (t := fun _ ↦ 0)
    (m := fun _ ↦ 0) (a₀ := 0) (a₁ := 0) (B := 0) (m₁ := 0) hU (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ by simp) (fun _ ↦ by simp) fun _ ↦ by simp).unitary

/-- The conditions on the couplings and on the matter for the Kogut–Susskind Hamiltonian. -/
theorem MatterSites.isBoundedMatter_kogutSusskind {n : Type*} [Fintype n] [LinearOrder n] {L : ℕ}
    {g t₀ m₁ : ℝ} {t : Link L → ℂ} {m : Vertex L → ℝ} (ht : ∀ e, ‖t e‖ ≤ t₀)
    (hm : ∀ v, |m v| ≤ m₁) : IsBoundedLatticeMatter (FermionFock.basis n)
      (fun _ : Vertex L ↦ FermionFock.matter (specialUnitaryHom n)) (fun _ : Link L ↦ g ^ 2 / 2)
      (fun _ : Corner L ↦ -(1 / (2 * (g : ℂ) ^ 2))) t (fun v s ↦ m v * s.card) (g ^ 2 / 2)
      (g ^ 2 / 2) (max (1 / (2 * g ^ 2)) t₀) (m₁ * Fintype.card n) :=
  isBoundedMatter_fock specialUnitaryHom_mem_unitaryGroup (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
    (fun _ ↦ (norm_magnetic_coupling g).trans_le (le_max_left _ _))
    (fun e ↦ (ht e).trans (le_max_right _ _)) hm

/-- **`SU(N)` with fermions of any mass, at any coupling, for every `N ≥ 2`.** Let `n` be the set of
colours, `g ≠ 0`, let `t₀` and `m₁` be bounds of the hopping amplitudes and of the masses, `Δ > 0`
and `ε` any number. There are an orthonormal basis `b` of the states of a link, of eigenvectors of
the electric energy, and `C ≥ 0` with the following property, for every `L`, all `|t_e| ≤ t₀` and
`|m_v| ≤ m₁` and every order `r` of the vertices. Let `Ψ` be a normalized eigenvector of

`(g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

in the space of the gauge-invariant states, with

* a gap `Δ` **on the gauge-invariant states**;
* `P(E_e² > ε) ≤ 1/4` for every link `e`.

Then the entropy of the fermions and the links of every set `A` of vertices is at most `C |∂A|`.

**Both properties of `Ψ` are hypotheses.** There is no condition on the size of `g`, `t₀` or `m₁`,
and none on `N`. By the corner without links the gap implies `Δ ≤ N |m|` for the mass
`m` of this corner, see the introduction of the file. -/
theorem exists_lightFermions_areaLaw_specialUnitary {n : Type*} [Fintype n] [LinearOrder n]
    [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g Δ : ℝ} (t₀ m₁ ε : ℝ) (hg : g ≠ 0) (hΔ : 0 < Δ) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ), 0 ≤ C ∧
      ∀ {L : ℕ} {t : Link L → ℂ} {m : Vertex L → ℝ}, (∀ e, ‖t e‖ ≤ t₀) → (∀ v, |m v| ≤ m₁) →
        ∀ (r : Vertex L ↪ ℕ) {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)} {E₀ : ℝ},
        let matter := fun _ : Vertex L ↦ FermionFock.matter (specialUnitaryHom n)
        IsGappedGroundStateOn (physicalSubspace b (FermionFock.basis n) (squareLinks L) matter o ∅)
          (latticeEnergy ev (fun _ ↦ g ^ 2 / 2) fun v s ↦ m v * s.card)
          (∑ p, couplingTerm
            (fermionEnd b (FermionFock.basis n) matter (fun _ ↦ FermionFock.parity) r)
            (fermionEndAdjoint b (FermionFock.basis n) matter (fun _ ↦ FermionFock.parity) r)
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t p) Ψ E₀ Δ →
        (∀ e : Link L,
          ‖cut {k : Link L ⊕ Vertex L → κ × Finset n | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
        ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
          fermionEntropy (squareLinks L) (fun _ (s : Finset n) ↦ (-1) ^ s.card) r Ψ
            (vertexSet A) ≤ ENNReal.ofReal (C *
              (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  rcases Nat.even_or_odd (Fintype.card n) with hn | hn
  · obtain ⟨κ, b, ev, o, hb, C, C₁, K, h₀, A, w, hC, -, -, -, H⟩ :=
      exists_lightFermions_specialUnitary hn μ hT hTh t₀ m₁ ε hg hΔ
    exact ⟨κ, b, ev, o, hb, C, hC, fun ht hm r _ _ hΨ hε ↦ (H ht hm r hΨ hε).1⟩
  · have hg2 : 0 < g ^ 2 / 2 := by positivity
    have hB : 0 ≤ max (1 / (2 * g ^ 2)) t₀ := le_max_of_le_left (by positivity)
    obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
    obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_of_physical_gap_of_hasSign hT hTh
      (hasSign_of_det (fun g ↦ g.property.2) hn) (FermionFock.basis n) ∅
      (M₁ := m₁ * Fintype.card n) hg2 le_rfl hB hΔ ε
    refine ⟨κ, b, ev, o, hb, C, hC, fun {L t m} ht hm r Ψ E₀ hΨ hε ↦ ?_⟩
    exact H (isBoundedMatter_kogutSusskind ht hm)
      (isFermionMatter_fock specialUnitaryHom_mem_unitaryGroup) r hΨ hε

/-- **`SU(N)` with fermions of any mass, at any coupling, for every `N ≥ 2`, from a gap on one
parity sector.** This is `LGT.YangMills.exists_lightFermions_areaLaw_specialUnitary` with a weaker
hypothesis: the gap `Δ` is needed only on the gauge-invariant states in the parity sector of the
signs `σ_v` (`LGT.YangMills.MatterSites.paritySector`) that contains `Ψ`. In such a state the
product of the parities `(-1)^{n_v}` of the fermions over the vertices that have links is that of
the `σ_v`, and the same holds for the last corner, which has no link
(`LGT.YangMills.MatterSites.prod_eq_of_mem_paritySector`).

For even `N` the Gauss law fixes the parity, and the two hypotheses on the gap are the same
(`LGT.YangMills.MatterSites.physicalSubspace_inf_paritySector`). For odd `N` this one is weaker, and
the corner is no obstruction to it when all masses vanish: of the two gauge-invariant states of the
corner, the empty and the full one, only one lies in the sector. -/
theorem exists_lightFermions_areaLaw_specialUnitary_of_sector_gap {n : Type*} [Fintype n]
    [LinearOrder n] [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g Δ : ℝ} (t₀ m₁ ε : ℝ) (hg : g ≠ 0) (hΔ : 0 < Δ) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ), 0 ≤ C ∧
      ∀ {L : ℕ} {t : Link L → ℂ} {m : Vertex L → ℝ}, (∀ e, ‖t e‖ ≤ t₀) → (∀ v, |m v| ≤ m₁) →
        ∀ {σ : Vertex L → ℂ}, (∀ v, σ v * σ v = 1) →
        ∀ (r : Vertex L ↪ ℕ) {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)} {E₀ : ℝ},
        let matter := fun _ : Vertex L ↦ FermionFock.matter (specialUnitaryHom n)
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis n) (squareLinks L) matter o ∅ ⊓
            paritySector κ (squareLinks L) σ fun _ (s : Finset n) ↦ (-1) ^ s.card)
          (latticeEnergy ev (fun _ ↦ g ^ 2 / 2) fun v s ↦ m v * s.card)
          (∑ p, couplingTerm
            (fermionEnd b (FermionFock.basis n) matter (fun _ ↦ FermionFock.parity) r)
            (fermionEndAdjoint b (FermionFock.basis n) matter (fun _ ↦ FermionFock.parity) r)
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t p) Ψ E₀ Δ →
        (∀ e : Link L,
          ‖cut {k : Link L ⊕ Vertex L → κ × Finset n | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
        ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
          fermionEntropy (squareLinks L) (fun _ (s : Finset n) ↦ (-1) ^ s.card) r Ψ
            (vertexSet A) ≤ ENNReal.ofReal (C *
              (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  have hB : 0 ≤ max (1 / (2 * g ^ 2)) t₀ := le_max_of_le_left (by positivity)
  rcases Nat.even_or_odd (Fintype.card n) with hn | hn
  · obtain ⟨z, hz, hz2, hDz⟩ := exists_parity_specialUnitary hn
    obtain ⟨κ, b, ev, o, s, hb, hs⟩ := exists_isLinkBasis_parity μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup hT hTh (hasLinkGap_specialUnitary hT) hz2
    obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_of_physical_gap hT hTh (FermionFock.basis n) ∅
      hs (M₁ := m₁ * Fintype.card n) hg2 le_rfl hB hΔ ε
    refine ⟨κ, b, ev, o, hb, C, hC, fun {L t m} ht hm σ hσ r Ψ E₀ hΨ hε ↦ ?_⟩
    have hF := isFermionMatter_fock (L := L) (specialUnitaryHom_mem_unitaryGroup (n := n))
    have h1 := isFermionic_fock (V := Vertex L) hz hz2 hDz
    have h0 : Ψ ≠ 0 := norm_pos_iff.1 (by rw [hΨ.norm_eq_one]; exact one_pos)
    have h2 := physicalSubspace_inf_paritySector h1 hs hF.string_apply
      (fun g ↦ (hb.isAdjoint_translations g).1) (fun g ↦ (hb.isAdjoint_translations g).2)
      hF.unitary h0 hΨ.mem
    rw [h2] at hΨ
    exact H (isBoundedMatter_kogutSusskind ht hm) h1 hF.string_apply r hΨ hε
  · obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
    obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_of_sector_gap hT hTh
      (hasSign_of_det (fun g ↦ g.property.2) hn) (FermionFock.basis n) ∅
      (M₁ := m₁ * Fintype.card n) hg2 le_rfl hB hΔ ε
    exact ⟨κ, b, ev, o, hb, C, hC, fun ht hm σ hσ r Ψ E₀ hΨ hε ↦
      H (isBoundedMatter_kogutSusskind ht hm)
        (isFermionMatter_fock specialUnitaryHom_mem_unitaryGroup) hσ r hΨ hε⟩

end YangMills

end LGT

end
