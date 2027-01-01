/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AddedFermionAreaLaw

/-!
# The area law with fermions for every compact matrix group on a placed lattice

`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph`: let a lattice gauge theory of
a compact matrix group with canonical fermions, of any mass and at any coupling, be placed in a
region of the plane whose graph has plaquettes that fill every closed set of edges
(`LGT.YangMills.MatterLattice.IsPlaneGraph`). Let `Ψ` be a gauge-invariant ground state with a gap
`Δ > 0` on the gauge-invariant states, and let the electric energy of every link be larger than `ε`
with probability at most `1/4`. Then the entropy of the fermions and the links in a set `A` of
positions is at most `C |∂A|`, and `C` does not depend on the lattice, the region, `Ψ`, `A` or the
order of the vertices.

The gap is needed only on the gauge-invariant states with the parity of the number of the fermions
of `Ψ` (`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph_of_parity`), which is
definite (`LGT.YangMills.IsLinkBasis.exists_mem_fermionParity`).

**There is no condition on the group**: no element has to act as the parity of the fermions, so that
`SU(3)` is covered. **The gap and the bound of the electric energy are hypotheses.** A region with a
hole is not covered, since a closed path around the hole is not a sum of plaquettes.

The theorems are those of `LGTLean/Examples/AddedFermionAreaLaw.lean` for a Hamiltonian without
additional terms; the proof is described there.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PositionParity
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites GaugeSystem

/-- No additional terms. -/
theorem isAddedInteraction_empty {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
    {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E]
    (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm) (Λ : Lattice V E)
    (matter : V → Matter D (Module.End ℂ Mm)) (o : κ) (μ₀ : m) (ev : κ → ℝ)
    (𝔄 : LocalNet ℂ (E ⊕ V) (ConfigL2 (E ⊕ V) (κ × m) →L[ℂ] ConfigL2 (E ⊕ V) (κ × m))) :
    IsAddedInteraction b bm Λ matter o μ₀ ev 𝔄 (Empty.elim : Empty → _) Empty.elim
      (fun _ ↦ ∅) 0 0 0 0 0 where
  mem i := i.elim
  isSelfAdjoint i := i.elim
  norm_le i := i.elim
  physical i := i.elim
  card_le i := i.elim
  card_filter_le s := by simp
  exists_path i := i.elim
  constant_le i := i.elim
  energy_le i := i.elim

/-- **A ground state with a gap on the physical states has a definite parity of the number of the
fermions.** -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_mem_fermionParity {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {bm : Module.Basis m ℂ Mm} {μ₀ : m} {b₀ d d' : ℕ}
    {a₀ a₁ B M₁ Δ : ℝ} (hΔ : 0 < Δ) {V E Pq P F Q : Type} [LinearOrder V] [DecidableEq E]
    [Fintype V] [Fintype E] [Fintype Pq] [LinearOrder P] [Fintype P] [Fintype F]
    [DecidableEq F] [Fintype Q] {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x}
    {Λ' : Finset (ℤ × ℤ)} {φ : P ≃ ↥Λ'} {pos : E ⊕ V → P} {Γ : Lattice P F}
    {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
    {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
    {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
    {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ}
    (hconn : (planeDomainGraph Λ').Preconnected) (hΛ : IsPlacedLattice Λ pl (φ ∘ pos) b₀ d)
    (hΓ : IsPlaneGraph φ Γ plaq ctr d') (h : IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁)
    (hF : IsFermionMatter bm matter τ q)
    (hΨ : IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
      (∑ p, couplingTerm
        (Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (pl p).2)
          fun e ↦ (siteSystem b bm Λ matter).fermionHopping τ (.forward e (.nil _)))
        (Sum.elim (fun p ↦ (siteSystem b bm Λ matter).wilsonLoop (pl p).2.reverse)
          fun e ↦ (siteSystem b bm Λ matter).fermionHopping τ (.backward e (.nil _))) β t p)
      Ψ E₀ Δ) : ∃ s : ℂ, s * s = 1 ∧ Ψ ∈ fermionParity κ q s := by
  refine hb.exists_mem_fermionParity_of_cut hT hTh hΔ hconn hΛ hΓ h hF 0 (fun σ hσ ψ ↦ ?_)
    (by rw [add_zero]; exact hΨ)
  rw [_root_.zero_apply, _root_.zero_apply, map_zero]

/-- **The area law with fermions from a gap on the physical states with one parity of the number of
the fermions**, for every compact matrix group, on a lattice that is placed in the plane. This is
`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph` with a weaker hypothesis: `Ψ`
is a normalized eigenvector in the space of the physical states with the parity `s = ±1`
(`LGT.YangMills.MatterSites.fermionParity`), and the gap `Δ` is needed only on this space. The bound
`P(ev(k_e) > ε) ≤ 1/4` for every link is the other hypothesis. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph_of_parity
    {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (b₀ d d' : ℕ)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq P F Q : Type} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] [DecidableEq P] [Fintype P] [Fintype F]
      [DecidableEq F] [Fintype Q]
      {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
      {φ : P ≃ ↥Λ'} {Γ : Lattice P F} {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {s : ℂ} {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      (planeDomainGraph Λ').Preconnected → IsPlacedLattice Λ pl pos b₀ d →
      IsPlaneGraph φ Γ plaq ctr d' →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      s * s = 1 → ∀ r : V ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀ ⊓ fermionParity κ q s)
        (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ψ E₀ Δ →
      (∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥Λ', fermionEntropy Λ q r Ψ (Finset.univ.filter fun v ↦ pos (.inr v) ∈ A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ') A).card) := by
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_add_of_isPlaneGraph_of_parity hT hTh bm μ₀ b₀ d
    d' (M₁ := M₁) ha₀ ha₁ hB hΔ ε 0 0 0 0 0
  refine ⟨C, hC, fun hconn hΛ hΓ h hF hs r hΨ hε A ↦ H hconn hΛ hΓ h hF hs r
    (isAddedInteraction_empty b bm _ _ o μ₀ ev _)
      (by simp only [Finset.univ_eq_empty (α := Empty), Finset.sum_empty, add_zero]; exact hΨ) hε A⟩

/-- **The area law with fermions of any mass at any coupling, for every compact matrix group, on a
lattice that is placed in the plane.** Let `b` be an orthonormal basis of eigenvectors of the
electric energy of a link. For all numbers `b₀`, `d` and `d'`, all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`,
every gap `Δ > 0` and every `ε` there is `C ≥ 0` with the following property. Let a finite lattice
be placed in a connected region of the plane (`LGT.YangMills.MatterLattice.IsPlacedLattice`), let
`Γ` be the graph of the region with plaquettes that fill every closed set of edges
(`LGT.YangMills.MatterLattice.IsPlaneGraph`), whose vertices a bijection `φ` maps to the positions,
let the couplings and the matter satisfy the bounds
(`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`), let the matter be canonical fermions whose
parity is diagonal in the basis `bm` with the eigenvalues `q`
(`LGT.YangMills.MatterSites.IsFermionMatter`), and let `r` be any order of the vertices. Let `Ψ` be
a normalized eigenvector, in the space of the physical states, of the Hamiltonian with the strings
of the order `r`, with

* a gap `Δ` **on the physical states**;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e`.

Then for every set `A` of positions the entropy of the fermions at the vertices with positions in
`A` and of the links that begin there is at most `C |∂A|`.

**There is no condition on the group. Both properties of `Ψ` are hypotheses.** The plaquettes of `Γ`
exclude a region with a hole: a closed path around it is not a sum of plaquettes. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_isPlaneGraph {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) (b₀ d d' : ℕ)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {V E Pq P F Q : Type} [DecidableEq V] [DecidableEq E]
      [Fintype V] [Fintype E] [Fintype Pq] [Nonempty V] [DecidableEq P] [Fintype P] [Fintype F]
      [DecidableEq F] [Fintype Q]
      {Λ : Lattice V E} {pl : Pq → Σ x : V, Λ.Path x x} {Λ' : Finset (ℤ × ℤ)} {pos : E ⊕ V → ↥Λ'}
      {φ : P ≃ ↥Λ'} {Γ : Lattice P F} {plaq : Q → Σ x : P, Γ.Path x x} {ctr : Q → ↥Λ'}
      {matter : V → Matter D (Module.End ℂ Mm)} {a : E → ℝ} {β : Pq → ℂ}
      {t : E → ℂ} {M : V → m → ℝ} {τ : V → Module.End ℂ Mm} {q : V → m → ℂ}
      {Ψ : ConfigL2 (E ⊕ V) (κ × m)} {E₀ : ℝ},
      (planeDomainGraph Λ').Preconnected → IsPlacedLattice Λ pl pos b₀ d →
      IsPlaneGraph φ Γ plaq ctr d' →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionMatter bm matter τ q →
      ∀ r : V ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm Λ matter o μ₀) (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionTerm b bm Λ matter τ r pl)
          (fermionTermAdjoint b bm Λ matter τ r pl) β t p) Ψ E₀ Δ →
      (∀ e : E, ‖cut {k : E ⊕ V → κ × m | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ A : Finset ↥Λ', fermionEntropy Λ q r Ψ (Finset.univ.filter fun v ↦ pos (.inr v) ∈ A) ≤
        ENNReal.ofReal (C * (edgeBoundary (planeDomainGraph Λ') A).card) := by
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_add_of_isPlaneGraph hT hTh bm μ₀ b₀ d d'
    (M₁ := M₁) ha₀ ha₁ hB hΔ ε 0 0 0 0 0
  refine ⟨C, hC, fun hconn hΛ hΓ h hF r hΨ hε A ↦ H hconn hΛ hΓ h hF r
    (isAddedInteraction_empty b bm _ _ o μ₀ ev _)
      (by simp only [Finset.univ_eq_empty (α := Empty), Finset.sum_empty, add_zero]; exact hΨ) hε A⟩

end MatterLattice

end YangMills

end LGT

end
