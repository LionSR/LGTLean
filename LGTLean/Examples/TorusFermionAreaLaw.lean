/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.TorusFermionElectric
import LGTLean.Examples.TorusFermionEnergy

/-!
# The area law with light fermions on the torus from the gap alone

Let `H` be the Kogut–Susskind Hamiltonian of a compact matrix group with fermions of any mass on the
`L × L` torus, `L ≥ 2`, on the untruncated link spaces and at any coupling, with a central element
of the group that acts as the parity of the fermions, such as `-1` in `SU(N)` with even `N`. The
couplings, the masses and the fermions have a period `ℓ` that divides `L`, as for staggered
fermions with `ℓ = 2`.

`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus`: if `Ψ` is a gauge-invariant ground state
with a gap `Δ > 0` **on the gauge-invariant states**, then the entropy of the fermions and the links
of every `a × b` rectangle is at most `C (a + b)`, and `C` does not depend on `L`.

**The gap is a hypothesis, the only one on `Ψ`.** The electric energy of the links is bounded by the
translations and the uniqueness of the ground state
(`LGT.YangMills.IsLinkBasis.norm_cut_electric_fermions_torus_sq_le`); the area law is that for a
bounded electric energy (`LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus_of_electric`).
Groups without a parity element, such as `SU(3)`, are not covered here.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.TorusFolding
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

namespace MatterLattice

open RepFunctions MatterSites

/-- **The area law with light fermions on the torus from a gap on the gauge-invariant states.** Let
`b` be an orthonormal basis of eigenvectors of the electric energy of a link and of the translation
by `z`. For all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`, every gap `Δ > 0` and every period `ℓ` there is
`C ≥ 0` with the following property. Let `L ≥ 2` be a multiple of `ℓ`, let the couplings and the
matter have the period `ℓ` (`LGT.YangMills.MatterLattice.IsPeriodic`) and satisfy the bounds
(`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`), let the matter be canonical fermions with
the parity element `z` (`LGT.YangMills.MatterSites.IsFermionic`), and let every vertex have a
gauge-invariant vector `χ_v ≠ 0`, for example the empty state. Let `Ψ` be a normalized eigenvector,
in the space of the physical states, of the Hamiltonian with the strings of any order `r` of the
vertices, with a gap `Δ` on the physical states. Then for every `a' × b'` rectangle of the torus,
`1 ≤ a', b' ≤ L`, the entropy of the fermions at its vertices and of the links that begin there is
at most `C (a' + b')`.

**The gap is a hypothesis**, the only one on `Ψ`. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_fermionEntropy_le_torus {G : Type*}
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
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ℓ : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} [NeZero L], 2 ≤ L → ℓ ∣ L →
      ∀ {matter : ZMod L × ZMod L → Matter D (Module.End ℂ Mm)}
      {a : (ZMod L × ZMod L) × Bool → ℝ} {β : ZMod L × ZMod L → ℂ}
      {t : (ZMod L × ZMod L) × Bool → ℂ} {M : ZMod L × ZMod L → m → ℝ}
      {τ : ZMod L × ZMod L → Module.End ℂ Mm} {cτ : ZMod L × ZMod L → ℂ}
      {q : ZMod L × ZMod L → m → ℂ} {χ : ZMod L × ZMod L → Mm}
      {Ψ : ConfigL2 ((ZMod L × ZMod L) × Bool ⊕ ZMod L × ZMod L) (κ × m)} {E₀ : ℝ},
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsPeriodic ℓ matter a β t M →
      IsFermionic bm matter τ z cτ → (∀ w v, τ (v + ℓ • w) = τ v) →
      (∀ v ν, τ v (bm ν) = q v ν • bm ν) →
      (∀ v, χ v ≠ 0) → (∀ v g, ((matter v).charge g).val (χ v) = χ v) →
      ∀ r : ZMod L × ZMod L ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm (squareTorus L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ p, couplingTerm
          (fermionTerm b bm (squareTorus L) matter τ r (squareTorusPlaquettes L))
          (fermionTermAdjoint b bm (squareTorus L) matter τ r (squareTorusPlaquettes L)) β t p)
        Ψ E₀ Δ →
      ∀ (v : ZMod L × ZMod L) (a' b' : ℕ), 1 ≤ a' → a' ≤ L → 1 ≤ b' → b' ≤ L →
        fermionEntropy (squareTorus L) q r Ψ (torusRectangle v a' b') ≤
          ENNReal.ofReal (C * (a' + b')) := by
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_torus_of_electric (M₁ := M₁) hT hTh bm μ₀ hs ha₀
    ha₁ hB hΔ (4 * (2 * (ℓ : ℝ) ^ 2 * (M₁ + 2 * Fintype.card n * B * 3) / a₀ + 1))
  refine ⟨C, hC, ?_⟩
  intro L _ hL hℓ matter a β t M τ cτ q χ Ψ E₀ h hper hF hτ hq hχ0 hχ r hΨ
  exact H hL h hF hq r hΨ (hb.norm_cut_electric_fermions_torus_sq_le hT hTh ha₀ hB hΔ hL hℓ h hper
    (hF.isFermionMatter hq h.unitary) hτ r hχ0 hχ hΨ)

end MatterLattice

end YangMills

end LGT

end
