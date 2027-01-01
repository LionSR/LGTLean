/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AddedFermionAreaLaw
import LGTLean.Examples.TorusEveryGroup

/-!
# The area law with fermions on the torus for a Hamiltonian with additional local terms

Let `H` be the Kogut–Susskind Hamiltonian of a compact matrix group with canonical fermions on the
`L × L` torus, `L ≥ 2`, on the untruncated link spaces and at any coupling, and let `h_i` be
finitely many bounded, self-adjoint, gauge-invariant even operators as in
`LGT.YangMills.MatterLattice.IsAddedInteraction`. **Neither `H` nor the terms `h_i` need be
periodic.** If `Ψ` is a ground state of `H + Σ_i h_i` with a gap on the gauge-invariant states, or
on those with one parity of the number of the fermions, and the electric energy of every link is
larger than `ε` with probability at most `1/4`, then the entropy of the fermions and the links of
every `a' × b'` rectangle is at most `C (a' + b')`, and `C` does not depend on `L`
(`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_torus`,
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_torus_of_parity`).

The torus is folded to a lattice that is placed in a square of the plane, and
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_of_isPlaneGraph` applies. **The gap and the
bound of the electric energy are hypotheses.** Without translations the bound of the electric energy
does not follow from the gap by the proof for periodic Hamiltonians.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
  LGT.TorusFolding
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites GaugeSystem

/-- **The area law with fermions on the torus for a Hamiltonian with additional local terms**, from
a gap on the gauge-invariant states with one parity `s = ±1` of the number of the fermions and a
bound of the electric energy of every link. **Both properties of `Ψ` are hypotheses.** -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_torus_of_parity
    {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
    {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε J ε₁ : ℝ)
    (N n₁ R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L →
      ∀ {matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm)}
      {a : (ZMod L × ZMod L) × Bool → ℝ} {β : ZMod L × ZMod L → ℂ}
      {t : (ZMod L × ZMod L) × Bool → ℂ} {M : ZMod L × ZMod L → m → ℝ}
      {τ : ZMod L × ZMod L → Module.End ℂ Mm} {q : ZMod L × ZMod L → m → ℂ}
      {I : Type} [Fintype I]
      {hh : I → ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m) →L[ℂ]
        ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m)} {ch : I → ℝ}
      {S : I → Finset ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L)} {s : ℂ}
      {Ψ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      s * s = 1 → ∀ r : ZMod L × ZMod L ↪ ℕ,
      IsAddedInteraction b bm (squareTorus L) matter o μ₀ ev (evenNet κ q μ₀ r) hh ch S J ε₁ N n₁
        R →
      IsGappedGroundStateOn
        (physicalSubspace b bm (squareTorus L) matter o μ₀ ⊓ fermionParity κ q s)
        (latticeEnergy ev a M)
        (∑ p, couplingTerm
          (fermionTerm b bm (squareTorus L) matter τ r (squareTorusPlaquettes L))
          (fermionTermAdjoint b bm (squareTorus L) matter τ r (squareTorusPlaquettes L)) β t p +
          ∑ i, hh i)
        Ψ E₀ Δ →
      (∀ e, ‖cut {k : (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L → κ × m |
        ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ (v : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
        fermionEntropy (squareTorus L) q r Ψ (torusRectangle v a' b') ≤
          ENNReal.ofReal (C * (a' + b')) := by
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_add_of_isPlaneGraph_of_parity (M₁ := M₁)
    hT hTh bm μ₀ 12 4 2 ha₀ ha₁ hB hΔ ε J ε₁ N n₁ R
  refine ⟨C, hC, ?_⟩
  intro L _ hL matter a β t M τ q I _ hh ch S s Ψ E₀ h hF hs r hH hΨ hε v a' b' ha haL hb' hbL
  obtain ⟨pos, A, hΛ, -, hA, hk⟩ := exists_isPlacedLattice_rectangle hL v ha haL hb' hbL
  have h1 := H (preconnected_rectangularDomain L) hΛ (isPlaneGraph_hypercubicOpen hL) h hF
    hs r hH hΨ hε A
  rw [hA] at h1
  exact h1.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hC))

/-- **The area law with fermions on the torus for a Hamiltonian with additional local terms.** Let
`b` be an orthonormal basis of eigenvectors of the electric energy of a link. For all bounds `0 < a₀
≤ a₁`, `B`, `M₁`, every gap `Δ > 0`, every `ε` and all bounds `J`, `ε₁`, `N`, `n₁`, `R` there is `C
≥ 0` with the following property. Let `L ≥ 2`, let the couplings and the matter satisfy the bounds
(`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`), let the matter be canonical fermions whose
parity is diagonal in the basis `bm` with the eigenvalues `q`
(`LGT.YangMills.MatterSites.IsFermionMatter`), let `r` be any order of the vertices, and let `h_i`
be an additional interaction with the bounds (`LGT.YangMills.MatterLattice.IsAddedInteraction`). Let
`Ψ` be a normalized eigenvector of `H + Σ_i h_i`, in the space of the physical states, with a gap
`Δ` on the physical states and with `P(ev(k_e) > ε) ≤ 1/4` for every link `e`. Then for every `a' ×
b'` rectangle of the torus, `1 ≤ a', b' ≤ L`, the entropy of the fermions at its vertices and of the
links that begin there is at most `C (a' + b')`.

**There is no condition on the group and no periodicity. Both properties of `Ψ` are hypotheses.** -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_add_torus
    {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
    {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε J ε₁ : ℝ)
    (N n₁ R : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L →
      ∀ {matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm)}
      {a : (ZMod L × ZMod L) × Bool → ℝ} {β : ZMod L × ZMod L → ℂ}
      {t : (ZMod L × ZMod L) × Bool → ℂ} {M : ZMod L × ZMod L → m → ℝ}
      {τ : ZMod L × ZMod L → Module.End ℂ Mm} {q : ZMod L × ZMod L → m → ℂ}
      {I : Type} [Fintype I]
      {hh : I → ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m) →L[ℂ]
        ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m)} {ch : I → ℝ}
      {S : I → Finset ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L)}
      {Ψ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      ∀ r : ZMod L × ZMod L ↪ ℕ,
      IsAddedInteraction b bm (squareTorus L) matter o μ₀ ev (evenNet κ q μ₀ r) hh ch S J ε₁ N n₁
        R →
      IsGappedGroundStateOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ p, couplingTerm
          (fermionTerm b bm (squareTorus L) matter τ r (squareTorusPlaquettes L))
          (fermionTermAdjoint b bm (squareTorus L) matter τ r (squareTorusPlaquettes L)) β t p +
          ∑ i, hh i)
        Ψ E₀ Δ →
      (∀ e, ‖cut {k : (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L → κ × m |
        ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ (v : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
        fermionEntropy (squareTorus L) q r Ψ (torusRectangle v a' b') ≤
          ENNReal.ofReal (C * (a' + b')) := by
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_add_of_isPlaneGraph (M₁ := M₁) hT hTh bm μ₀
    12 4 2 ha₀ ha₁ hB hΔ ε J ε₁ N n₁ R
  refine ⟨C, hC, ?_⟩
  intro L _ hL matter a β t M τ q I _ hh ch S Ψ E₀ h hF r hH hΨ hε v a' b' ha haL hb' hbL
  obtain ⟨pos, A, hΛ, -, hA, hk⟩ := exists_isPlacedLattice_rectangle hL v ha haL hb' hbL
  have h1 := H (preconnected_rectangularDomain L) hΛ (isPlaneGraph_hypercubicOpen hL) h hF
    r hH hΨ hε A
  rw [hA] at h1
  exact h1.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hC))

end MatterLattice

end YangMills

end LGT

end
