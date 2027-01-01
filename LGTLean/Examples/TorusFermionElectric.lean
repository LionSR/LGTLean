/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.FermionLatticePlanar
import LGTLean.Examples.TorusPlaced

/-!
# The area law with fermions on the torus, given the electric energy of the links

Let `H` be the Kogut–Susskind Hamiltonian of a compact matrix group with fermions of any mass on the
`L × L` torus, `L ≥ 2`, at any coupling, with a central element of the group that acts as the parity
of the fermions. The couplings and the masses are bounded and may be different everywhere.

`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_electric`: if `Ψ` is a gauge-invariant
ground state with a gap `Δ > 0` on the gauge-invariant states, and the electric energy of every link
is larger than `ε` with probability at most `1/4`, then the entropy of the fermions and the links of
every `a × b` rectangle is at most `C (a + b)`.

**Both properties of `Ψ` are hypotheses here.** For couplings with a period the second one follows
from the first, see `LGTLean/Examples/TorusFermionAreaLaw.lean`, and
`LGTLean/Examples/TorusUnitCell.lean` for commuting matter.

*Proof.* The folded torus is a lattice that is placed in the plane
(`LGT.YangMills.MatterLattice.exists_isPlacedLattice_rectangle`), and the area law for fermions on
such a lattice (`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_of_placed`) holds for every
order of the vertices, so that the strings on the torus need no special order.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
  LGT.TorusFolding
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites GaugeSystem

/-- **The area law with fermions on the torus**, from a gap on the gauge-invariant states and a
bound of the electric energy of every link. Let `b` be an orthonormal basis of eigenvectors of the
electric energy of a link and of the translation by `z`. For all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`,
every gap `Δ > 0` and every `ε` there is `C ≥ 0` with the following property. Let `L ≥ 2`, let the
couplings and the matter satisfy the bounds (`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`),
let the matter be canonical fermions with the parity element `z`
(`LGT.YangMills.MatterSites.IsFermionic`), whose parity is diagonal in the basis `bm` with the
eigenvalues `q`, and let `r` be any order of the vertices. Let `Ψ` be a normalized eigenvector, in
the space of the physical states, of the Hamiltonian with the strings of the order `r`, with a gap
`Δ` on the physical states and with `P(ev(k_e) > ε) ≤ 1/4` for every link `e`. Then for every `a' ×
b'` rectangle of the torus, `1 ≤ a', b' ≤ L`, the entropy of the fermions at its vertices and of the
links that begin there is at most `C (a' + b')`.

`C` does not depend on `L`, on the rectangle, on `Ψ` or `r`, or on the couplings and the matter
within the bounds. **Both properties of `Ψ` are hypotheses.** -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_electric {G : Type*}
    [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*}
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) {z : G} {s : κ → ℂ}
    (hs : ∀ k, leftHom D z (b k) = s k • b k)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L →
      ∀ {matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm)}
      {a : (ZMod L × ZMod L) × Bool → ℝ} {β : ZMod L × ZMod L → ℂ}
      {t : (ZMod L × ZMod L) × Bool → ℂ} {M : ZMod L × ZMod L → m → ℝ}
      {τ : ZMod L × ZMod L → Module.End ℂ Mm} {cτ : ZMod L × ZMod L → ℂ}
      {q : ZMod L × ZMod L → m → ℂ}
      {Ψ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionic bm matter τ z cτ →
      (∀ v ν, τ v (bm ν) = q v ν • bm ν) → ∀ r : ZMod L × ZMod L ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ p, couplingTerm
          (fermionTerm b bm (squareTorus L) matter τ r (squareTorusPlaquettes L))
          (fermionTermAdjoint b bm (squareTorus L) matter τ r (squareTorusPlaquettes L)) β t p)
        Ψ E₀ Δ →
      (∀ e, ‖cut {k : (ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L → κ × m |
        ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
      ∀ (v : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
        fermionEntropy (squareTorus L) q r Ψ (torusRectangle v a' b') ≤
          ENNReal.ofReal (C * (a' + b')) := by
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_of_placed (M₁ := M₁) hT hTh bm μ₀ hs 12 4 ha₀ ha₁
    hB hΔ ε
  refine ⟨C, hC, ?_⟩
  intro L _ hL matter a β t M τ cτ q Ψ E₀ h hF hq r hΨ hε v a' b' ha haL hb' hbL
  obtain ⟨pos, A, hΛ, -, hA, hk⟩ := exists_isPlacedLattice_rectangle hL v ha haL hb' hbL
  have h1 := H (preconnected_rectangularDomain L) hΛ h hF hq r hΨ hε A
  rw [hA] at h1
  exact h1.trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hC))

end MatterLattice

end YangMills

end LGT

end
