/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermionPEPS
import LGTLean.Examples.CompactGroupFermionPhysicalGap
import LGTLean.Examples.CompactGroupMatterPhysicalGapPEPS

/-!
# Fermionic projected entangled pair states from a gap on the gauge-invariant states

Let `H` be the Hamiltonian of a compact matrix group with fermions on the `(L + 1) × (L + 1)` square
of vertices, on the untruncated link spaces, with **no condition on the size of the couplings or of
the mass**, as in `LGTLean/Examples/CompactGroupFermionPhysicalGap.lean`. A central element of the
group acts on the fermions as their parity, which excludes `SU(3)`.

**The theorem** (`LGT.YangMills.IsLinkBasis.exists_hasFermionicPEPS_of_physical_gap`). Let `Ψ` be a
gauge-invariant ground state with a gap `Δ > 0` **on the gauge-invariant states**, and let the
electric energy of every link be larger than `ε` with probability at most `1/4`. Then `Ψ` is within
`3/(2 (L + 1))` of a gauge-invariant **fermionic** projected entangled pair state, with bond spaces
of dimension at most `A (L + 1)^w`, where `A` and `w` are functions of the bounds, of `Δ` and
of `ε` (`LGT.YangMills.MatterSites.HasFermionicPEPS`).

**Both properties of `Ψ` are hypotheses, and the second is not a part of the first.** The exponent
`w` is very large. The tensors are even; they are not shown to be symmetric under a group action on
the bonds.

*Proof.* The sign `W` maps `Ψ` to a ground state of a Hamiltonian with commuting matter and close
terms, with the same gap (`LGT.YangMills.MatterSites.isGappedGroundStateOn_dress`). This one is near
a gauge-invariant projected entangled pair state
(`LGT.YangMills.IsLinkBasis.exists_hasGaussPEPS_closeTerms_of_physical_gap`), and `W` turns such a
state into a fermionic one (`LGT.YangMills.MatterSites.HasGaussPEPS.fermionic`).
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED MatterLattice

namespace MatterSites

/-- **Ground states with fermions are near gauge-invariant fermionic projected entangled pair
states, from a gap on the gauge-invariant states.** Let `b` be an orthonormal basis of eigenvectors
of the electric energy of a link and of the translation by `z`, and let the states of a vertex be
labelled by the occupied modes `S` in such a way that `z` acts on them as `(-1)^{|S|}`, up to a
constant sign. For all bounds `0 < a₀ ≤ a₁`, `B`, `M₁`, every gap `Δ > 0` and every `ε` there are `C
> 0`, `K`, `h₀`, `A` and `w` with the following property. Let `L ≥ 1`, let the couplings and the
matter satisfy the bounds (`LGT.YangMills.MatterLattice.IsBoundedLatticeMatter`), let the matter be
canonical fermions (`LGT.YangMills.MatterSites.IsFermionic`), and let `r` be any order of the
vertices. Let `Ψ` be a normalized eigenvector of the Hamiltonian in the space of the physical
states, with

* a gap `Δ` **on the physical states**;
* `P(ev(k_e) > ε) ≤ 1/4` for every link `e`.

Then `Ψ` is within `3/(2 (L + 1))` of a vector as in
`LGT.YangMills.MatterSites.HasFermionicPEPS`, on the states of the links with
`E² ≤ C ((K + 1) ⌈log (L + 1 + h₀)⌉ + K)²`, with bond spaces of dimension at most `A (L + 1)^w`.

The constants do not depend on `L`, on the order or on the couplings within the bounds. **Both
properties of `Ψ` are hypotheses**, and the second is not a part of the first. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_hasFermionicPEPS_of_physical_gap {G : Type*}
    [Group G] {n' : Type*} [Fintype n'] [DecidableEq n'] {D : G →* Matrix n' n' ℂ} {κ n : Type*}
    [Fintype n] [LinearOrder n] {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n' ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis (Finset n) ℂ Mm) (μ₀ : Finset n) {z : G}
    {s : κ → ℂ} (hs : ∀ k, leftHom D z (b k) = s k • b k)
    {a₀ a₁ B M₁ Δ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ : 0 < Δ) (ε : ℝ) :
    ∃ (C : ℝ) (K h₀ : ℕ) (A w : ℝ), 0 < C ∧ 0 < A ∧ 0 < w ∧ ∀ {L : ℕ}
      {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ} {β : Corner L → ℂ}
      {t : Link L → ℂ} {M : Vertex L → Finset n → ℝ} {τ : Vertex L → Module.End ℂ Mm}
      {cτ : Vertex L → ℂ} {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)} {E₀ : ℝ}, 1 ≤ L →
      IsBoundedLatticeMatter bm matter a β t M a₀ a₁ B M₁ → IsFermionic bm matter τ z cτ →
      (∀ v S, τ v (bm S) = (cτ v * (-1) ^ S.card) • bm S) → ∀ r : Vertex L ↪ ℕ,
      IsGappedGroundStateOn (physicalSubspace b bm (squareLinks L) matter o μ₀)
        (latticeEnergy ev a M)
        (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
        Ψ E₀ Δ →
      (∀ e : Link L, ‖cut {k : Link L ⊕ Vertex L → κ × Finset n | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤
        1 / 4) →
      HasFermionicPEPS b bm matter o μ₀
        (states (fun x : κ × Finset n ↦ casimirHeight C (ev x.1))
          ((K + 1) * uniformHeight (L + 1 + h₀) + K))
        r (A * ((L + 1 : ℕ) : ℝ) ^ w) (3 / (2 * (L + 1 : ℕ))) Ψ := by
  obtain ⟨C, hC, hf, H⟩ := hb.exists_hasGaussPEPS_closeTerms_of_physical_gap hT hTh bm μ₀
  obtain ⟨K, h₀, A, w, hA, hw, H⟩ := H (loopProducts (Fintype.card n')) 34 40 6 (by norm_num)
    (by norm_num) (M₁ := M₁) ha₀ ha₁ hB hΔ ε
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hP : RaisesBy b (fun k ↦ casimirHeight C (ev k)) 0 (leftHom D z) :=
    raisesBy_zero_of_eigen hs
  refine ⟨C, K, h₀, 4 * A, w, hC, by positivity, hw,
    fun {L matter a β t M τ cτ Ψ E₀} hL h hF hq r hΨ hε ↦ ?_⟩
  have h1 := isGappedGroundStateOn_dress hF hf hP hs hl hr h.unitary r
    isSquareLattice_squareLinks hΨ
  have h2 := H hL h
    (isPlacedLattice_squareLinks.isGaugeCloseTerms_dress hF hf hP hl hr h.unitary r o μ₀)
    h1 fun e ↦ by
    rw [norm_cut_orderSignL2 hF hs hl]
    exact hε e
  have h3 := HasGaussPEPS.fermionic hL h2 hF hs hq hl hr h.unitary r
  let _ := rankOrder r
  have h4 : orderSignL2 b bm (squareLinks L) matter z r
      (orderSignL2 b bm (squareLinks L) matter z r Ψ) = Ψ :=
    signL2_signL2 hF.mul_self hs hl Ψ
  rwa [h4, ← mul_assoc] at h3

end MatterSites

end YangMills

end LGT

end
