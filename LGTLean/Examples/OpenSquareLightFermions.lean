/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OpenSquarePlane
import LGTLean.Examples.PlacedFermionAreaLaw
import LGTLean.Examples.SpecialUnitaryLightFermions

/-!
# `SU(N)` with fermions of any mass on the open square

The area law for the Kogut–Susskind Hamiltonian of `SU(N)`, `N ≥ 2`, `SU(3)` included,

`H = (g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`,

on the open `L × L` square with all links between neighbours (`LGT.hypercubicOpen L 2`), `L ≥ 2`,
at any `g ≠ 0`, with any bounded masses `m_v` and hopping amplitudes `t_e`
(`LGT.YangMills.exists_lightFermions_areaLaw_openSquare`).

**Massless fermions.** On the lattice `LGT.PlanarLinks.squareLinks` the last corner has no link, the
empty and the full vertex are both gauge invariant there, and a gap `Δ` implies `Δ ≤ N |m|` for the
mass `m` of the corner. On the lattice used here every vertex has a link if `L ≥ 2`
(`LGT.YangMills.MatterLattice.exists_link_hypercubicOpen`), so this argument against `m = 0` does
not apply. **Nothing is said about whether a gap exists for `m = 0`**: the gap on the
gauge-invariant states and the bound of the electric energy are hypotheses on the ground state.

The gap is needed only on the states with the parity of the number of the fermions of the ground
state (`LGT.YangMills.exists_lightFermions_areaLaw_openSquare_of_parity`).

*Proof.* This is the case of `LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph`,
which has no condition on the group, in which the lattice is its own graph of positions
(`LGT.YangMills.MatterLattice.isPlaneGraph_hypercubicOpen`).
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open Matrix (specialUnitaryGroup)
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED GaugeSystem MatterLattice MatterSites

/-- **The area law for `SU(N)` with fermions of any mass on the open square, for every `N ≥ 2`.**
Let `n` be the set of colours, `N = |n|`, `g ≠ 0`, let `t₀` and `m₁` be bounds of the
hopping amplitudes and of the masses, `Δ > 0` and `ε` any number. There are an orthonormal basis `b`
of the states of a link, of eigenvectors of the electric energy, and `C ≥ 0` with the following
property, for every `L ≥ 2`, all `|t_e| ≤ t₀` and `|m_v| ≤ m₁`, **zero masses included**, and every
order `r` of the vertices of the open `L × L` square with all links between neighbours. Let `Ψ` be a
normalized eigenvector of

`(g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

in the space of the gauge-invariant states, with

* a gap `Δ` **on the gauge-invariant states**;
* `P(E_e² > ε) ≤ 1/4` for every link `e`.

Then for every set `A` of vertices the entropy of the fermions at the vertices in `A` and of the
links that begin there is at most `C |∂A|`.

**Both properties of `Ψ` are hypotheses.** There is no condition on the size of `g`, `t₀` or
`m₁`, and none on `N`. -/
theorem exists_lightFermions_areaLaw_openSquare {n : Type*} [Fintype n] [LinearOrder n]
    [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g Δ : ℝ} (t₀ m₁ ε : ℝ) (hg : g ≠ 0) (hΔ : 0 < Δ) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ), 0 ≤ C ∧
      ∀ {L : ℕ}, 2 ≤ L → ∀ {t : HypercubicOpenLink L 2 → ℂ} {m : (Fin 2 → Fin L) → ℝ},
        (∀ e, ‖t e‖ ≤ t₀) → (∀ v, |m v| ≤ m₁) →
        ∀ (r : (Fin 2 → Fin L) ↪ ℕ)
          {Ψ : ConfigL2 (HypercubicOpenLink L 2 ⊕ (Fin 2 → Fin L)) (κ × Finset n)} {E₀ : ℝ},
        let matter := fun _ : Fin 2 → Fin L ↦ FermionFock.matter (specialUnitaryHom n)
        let parity := fun _ : Fin 2 → Fin L ↦ FermionFock.parity (n := n)
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis n) (hypercubicOpen L 2) matter o ∅)
          (latticeEnergy ev (fun _ ↦ g ^ 2 / 2) fun v s ↦ m v * s.card)
          (∑ p, couplingTerm
            (fermionTerm b (FermionFock.basis n) (hypercubicOpen L 2) matter parity r
              (hypercubicOpenSquares L 2))
            (fermionTermAdjoint b (FermionFock.basis n) (hypercubicOpen L 2) matter parity r
              (hypercubicOpenSquares L 2))
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t p) Ψ E₀ Δ →
        (∀ e : HypercubicOpenLink L 2, ‖cut {k : HypercubicOpenLink L 2 ⊕ (Fin 2 → Fin L) →
          κ × Finset n | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
        ∀ A : Finset ↥(rectangularDomain L L),
          fermionEntropy (hypercubicOpen L 2) (fun _ (s : Finset n) ↦ (-1) ^ s.card) r Ψ
            (Finset.univ.filter fun v ↦ openVertexPos v ∈ A) ≤
              ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card)
                := by
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  have hB : 0 ≤ max (1 / (2 * g ^ 2)) t₀ := le_max_of_le_left (by positivity)
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_of_isPlaneGraph hT hTh (FermionFock.basis n) ∅
    3 4 2 (M₁ := m₁ * Fintype.card n) hg2 le_rfl hB hΔ ε
  refine ⟨κ, b, ev, o, hb, C, hC, fun {L} hL {t m} ht hm r Ψ E₀ hΨ hε A ↦ ?_⟩
  have _ : NeZero L := ⟨by omega⟩
  exact H (preconnected_rectangularDomain L) isPlacedLattice_hypercubicOpen
    (isPlaneGraph_hypercubicOpen hL)
    (isBoundedLatticeMatter_fock specialUnitaryHom_mem_unitaryGroup (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) (fun _ ↦ (norm_magnetic_coupling g).trans_le (le_max_left _ _))
      (fun e ↦ (ht e).trans (le_max_right _ _)) hm)
    (isFermionMatter_fock_lattice specialUnitaryHom_mem_unitaryGroup) r hΨ hε A

/-- **The area law on the open square from a gap on the states with one parity of the number of the
fermions**, for `SU(N)` with every `N ≥ 2`. This is
`LGT.YangMills.exists_lightFermions_areaLaw_openSquare` with a weaker hypothesis: `Ψ` is a
normalized eigenvector in the space of the gauge-invariant states in which the parity of the number
of all fermions is `s = ±1` (`LGT.YangMills.MatterSites.fermionParity`), and the gap `Δ` is needed
only on this space. For even `N` every gauge-invariant state has an even number of fermions, and
nothing is gained; for odd `N` there are gauge-invariant states of both parities.

**The gap and `P(E_e² > ε) ≤ 1/4` for every link are hypotheses.** -/
theorem exists_lightFermions_areaLaw_openSquare_of_parity {n : Type*} [Fintype n] [LinearOrder n]
    [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g Δ : ℝ} (t₀ m₁ ε : ℝ) (hg : g ≠ 0) (hΔ : 0 < Δ) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ), 0 ≤ C ∧
      ∀ {L : ℕ}, 2 ≤ L → ∀ {t : HypercubicOpenLink L 2 → ℂ} {m : (Fin 2 → Fin L) → ℝ},
        (∀ e, ‖t e‖ ≤ t₀) → (∀ v, |m v| ≤ m₁) →
        ∀ {s : ℂ}, s * s = 1 → ∀ (r : (Fin 2 → Fin L) ↪ ℕ)
          {Ψ : ConfigL2 (HypercubicOpenLink L 2 ⊕ (Fin 2 → Fin L)) (κ × Finset n)} {E₀ : ℝ},
        let matter := fun _ : Fin 2 → Fin L ↦ FermionFock.matter (specialUnitaryHom n)
        let parity := fun _ : Fin 2 → Fin L ↦ FermionFock.parity (n := n)
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis n) (hypercubicOpen L 2) matter o ∅ ⊓
            fermionParity κ (fun _ (S : Finset n) ↦ (-1) ^ S.card) s)
          (latticeEnergy ev (fun _ ↦ g ^ 2 / 2) fun v s ↦ m v * s.card)
          (∑ p, couplingTerm
            (fermionTerm b (FermionFock.basis n) (hypercubicOpen L 2) matter parity r
              (hypercubicOpenSquares L 2))
            (fermionTermAdjoint b (FermionFock.basis n) (hypercubicOpen L 2) matter parity r
              (hypercubicOpenSquares L 2))
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t p) Ψ E₀ Δ →
        (∀ e : HypercubicOpenLink L 2, ‖cut {k : HypercubicOpenLink L 2 ⊕ (Fin 2 → Fin L) →
          κ × Finset n | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
        ∀ A : Finset ↥(rectangularDomain L L),
          fermionEntropy (hypercubicOpen L 2) (fun _ (s : Finset n) ↦ (-1) ^ s.card) r Ψ
            (Finset.univ.filter fun v ↦ openVertexPos v ∈ A) ≤
              ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph (rectangularDomain L L)) A).card)
                := by
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  have hB : 0 ≤ max (1 / (2 * g ^ 2)) t₀ := le_max_of_le_left (by positivity)
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_of_isPlaneGraph_of_parity hT hTh
    (FermionFock.basis n) ∅ 3 4 2 (M₁ := m₁ * Fintype.card n) hg2 le_rfl hB hΔ ε
  refine ⟨κ, b, ev, o, hb, C, hC, fun {L} hL {t m} ht hm s hs r Ψ E₀ hΨ hε A ↦ ?_⟩
  have _ : NeZero L := ⟨by omega⟩
  exact H (preconnected_rectangularDomain L) isPlacedLattice_hypercubicOpen
    (isPlaneGraph_hypercubicOpen hL)
    (isBoundedLatticeMatter_fock specialUnitaryHom_mem_unitaryGroup (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) (fun _ ↦ (norm_magnetic_coupling g).trans_le (le_max_left _ _))
      (fun e ↦ (ht e).trans (le_max_right _ _)) hm)
    (isFermionMatter_fock_lattice specialUnitaryHom_mem_unitaryGroup) hs r hΨ hε A

end YangMills

end LGT

end
