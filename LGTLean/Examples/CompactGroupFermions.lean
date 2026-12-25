/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.SquareLinkNeighbours
import LGTLean.Models.YangMills.FermionDressing
import LGTLean.Reduction.GroundStateTransform

/-!
# Fermions coupled to a compact gauge group at strong coupling: the gap

The Hamiltonian of a compact matrix group with fermions on the square lattice is conjugate, on the
gauge-invariant states, to one with commuting matter whose terms act on at most twelve sites
(`LGT.YangMills.MatterSites.sum_fermionTerm_eq`). The general theorem for close terms
(`LGT.YangMills.IsLinkBasis.exists_groundState_closeTerms`) gives a gap of the second one on all
states and an area law, and so a gap of the first one on the gauge-invariant states
(`LGT.YangMills.IsLinkBasis.exists_dressed_groundState`).

The conjugation is the sign `W` of `LGTLean/Models/YangMills/FermionSign.lean`. It depends on the
order `r` of the vertices, which is given by an injective rank. The consequence for the entropy of a
region is in `LGTLean/Examples/CompactGroupFermionAreaLaw.lean`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open scoped InnerProductSpace lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

namespace MatterSites

open RepFunctions CompactQED GaugeSystem

/-! ### The Hamiltonian with fermions on the square lattice -/

section Square

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {κ m : Type*} {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ}

section Terms

variable (b : Module.Basis κ ℂ (Space D)) (bm : Module.Basis m ℂ Mm)
  (matter : Vertex L → Matter D (Module.End ℂ Mm)) (τ : Vertex L → Module.End ℂ Mm)
  (r : Vertex L ↪ ℕ)

/-- **The Wilson loops of the plaquettes and the hopping terms `ψ†_x U_e ψ_y` of the fermions**,
with the Jordan–Wigner strings `τ` in the order `r` of the vertices
(`LGT.YangMills.MatterSites.fermionTerm`). -/
abbrev fermionEnd : Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ) :=
  fermionTerm b bm (squareLinks L) matter τ r (plaquettes L)

/-- The adjoints of the terms. -/
abbrev fermionEndAdjoint :
    Corner L ⊕ Link L → Module.End ℂ ((Link L ⊕ Vertex L → κ × m) →₀ ℂ) :=
  fermionTermAdjoint b bm (squareLinks L) matter τ r (plaquettes L)

end Terms

variable {b : Module.Basis κ ℂ (Space D)} {bm : Module.Basis m ℂ Mm}
  {matter : Vertex L → Matter D (Module.End ℂ Mm)} {τ : Vertex L → Module.End ℂ Mm}
  {z : G} {c : Vertex L → ℂ} {f : κ → ℕ} (h : IsFermionic bm matter τ z c)
  (hU : IsUnitaryLink b f (linkU D) (linkUrev D)) (hP : RaisesBy b f 0 (leftHom D z))
  (hl : ∀ g, IsAdjoint b (leftHom D g) (leftHom D g⁻¹))
  (hr : ∀ g, IsAdjoint b (rightHom D g) (rightHom D g⁻¹))
  (hM : ∀ v, IsUnitaryMatter bm (matter v)) (r : Vertex L ↪ ℕ)

include h hU hP hl hr hM

/-- **The dressed plaquettes and hopping terms** act on at most twelve sites within distance six,
and at most thirteen of them act at a site. -/
theorem isCloseTerms_dress :
    IsCloseTerms sitePos f dressedSites
      (dress b bm (squareLinks L) matter r z (fermionEnd b bm matter τ r))
      (dress b bm (squareLinks L) matter r z (fermionEndAdjoint b bm matter τ r)) (Fintype.card n)
      (MatterLattice.loopProducts (Fintype.card n)) 12 13 6 where
  isSiteTerm p := isSiteTerm_dress (pl := plaquettes L) h hU hP hl hr hM r
    isSquareLattice_squareLinks p
  card_le := card_dressedSites_le
  degree_le := card_filter_mem_dressedSites_le
  edist_le := edist_dressedSites_le

end Square

/-! ### The ground state -/

/-- **The gap with fermions at strong coupling, and the dressed ground state.** For the couplings
and the fermions of `LGT.YangMills.IsLinkBasis.exists_groundState_fermions` and every order `r` of
the vertices there is a unit vector `Ω` such that `W Ω` is the ground state of the Hamiltonian with
fermions on the gauge-invariant states, with a gap of at least `(12/13) Δ₀` there; it is unique up
to a factor and has the lowest energy of all gauge-invariant eigenvectors. `Ω` is the ground state
of the dressed Hamiltonian, with this gap on all states, and is gauge invariant. It satisfies the
area law, with a constant that does not depend on the lattice or on the order. -/
theorem _root_.LGT.YangMills.IsLinkBasis.exists_dressed_groundState {G : Type*} [Group G]
    {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} {κ m : Type*} {Mm : Type*}
    [AddCommGroup Mm] [Module ℂ Mm] [Finite m]
    [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι] {μ : Measure G}
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {hD : Continuous D}
    {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ} {T : ι → lieAlgebra D}
    {b : Module.Basis κ ℂ (Space D)} {ev : κ → ℝ} {o : κ} {c : ℝ}
    (hb : IsLinkBasis μ hD hU T b ev o c) (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) (bm : Module.Basis m ℂ Mm) (μ₀ : m) {z : G} {s : κ → ℂ}
    (hs : ∀ k, leftHom D z (b k) = s k • b k)
    {a₀ a₁ B Δ₀ M₁ : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B) (hΔ₀ : 0 < Δ₀)
    (hc : Δ₀ ≤ a₀ * c) (hM₁ : Δ₀ ≤ M₁)
    (hstrong : 43264 * Real.exp 1 * Fintype.card n * B < Δ₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {a : Link L → ℝ}
      {β : Corner L → ℂ} {t : Link L → ℂ} {M : Vertex L → m → ℝ} {τ : Vertex L → Module.End ℂ Mm}
      {cτ : Vertex L → ℂ},
      IsMassive bm matter a β t M μ₀ a₀ a₁ B Δ₀ M₁ → IsFermionic bm matter τ z cτ →
      ∀ r : Vertex L ↪ ℕ, ∃ (Ω : ConfigL2 (Link L ⊕ Vertex L) (κ × m)) (E₀ : ℝ),
        IsGappedGroundStateOn (gaugeInvariantL2 b bm (squareLinks L) matter)
          (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
          (∑ p, couplingTerm (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p)
          (orderSignL2 b bm (squareLinks L) matter z r Ω) E₀ (12 / 13 * Δ₀) ∧
        (∀ Ψ ∈ gaugeInvariantL2 b bm (squareLinks L) matter,
          (∀ k, ((∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) : ℝ) : ℂ) * Ψ k + (∑ p, couplingTerm
            (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p) Ψ k =
              E₀ * Ψ k) → ∃ y : ℂ, Ψ = y • orderSignL2 b bm (squareLinks L) matter z r Ω) ∧
        (∀ Ψ ∈ gaugeInvariantL2 b bm (squareLinks L) matter, Ψ ≠ 0 → ∀ E : ℝ,
          (∀ k, ((∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) : ℝ) : ℂ) * Ψ k + (∑ p, couplingTerm
            (fermionEnd b bm matter τ r) (fermionEndAdjoint b bm matter τ r) β t p) Ψ k =
              E * Ψ k) → E₀ ≤ E) ∧
        FluxTail.IsGappedGroundState (fun k ↦ ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s))
          (∑ p, couplingTerm (dress b bm (squareLinks L) matter r z (fermionEnd b bm matter τ r))
            (dress b bm (squareLinks L) matter r z (fermionEndAdjoint b bm matter τ r)) β t p) Ω E₀
              (12 / 13 * Δ₀) ∧
        (∀ g, gaugeL2 b bm (squareLinks L) matter g Ω = Ω) ∧
        (∀ k s, idleValue o μ₀ s k ≠ 1 → Ω k = 0) ∧
        ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)), configEntropy Ω (sitesOver sitePos A) ≤
          ENNReal.ofReal
            (C * (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  obtain ⟨C₁, hC₁, hf, H⟩ := hb.exists_groundState_closeTerms hT hTh bm μ₀
  have h4 : 4 * Real.exp 1 * √2 ^ 12 * (13 : ℕ) * ((12 : ℕ) + 1) * Fintype.card n * B < Δ₀ := by
    have h2 : (√2 : ℝ) ^ 12 = 64 := by
      rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [h2]
    push_cast
    linarith
  obtain ⟨C, hC, H⟩ := H (MatterLattice.loopProducts (Fintype.card n)) 13 6 ha₀ ha₁ hB hΔ₀ hc hM₁
    (by norm_num) h4
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  have hP : RaisesBy b (fun k ↦ casimirHeight C₁ (ev k)) 0 (leftHom D z) :=
    raisesBy_zero_of_eigen hs
  refine ⟨C, hC, fun {L matter a β t M τ cτ} h hF r ↦ ?_⟩
  let _ := rankOrder r
  have hX := isCloseTerms_dress hF hf hP hl hr h.unitary r
  obtain ⟨Ω, E₀, hΩ, hsymm, hA⟩ := H h hX
  have h5 : ((12 : ℕ) : ℝ) / ((12 : ℕ) + 1) = 12 / 13 := by norm_num
  rw [h5] at hΩ
  have hg := h.gaugeL2_eq hX hsymm (fun g p ↦
    ⟨conj_gauge_dress hF r g (fun p ↦ (conj_gauge_fermionTerm hF r g p).1) p,
      conj_gauge_dress hF r g (fun p ↦ (conj_gauge_fermionTerm hF r g p).2) p⟩) hl hr hT
      hb.casimir_eq hb.vacuum
  have hinv : orderSignL2 b bm (squareLinks L) matter z r Ω ∈
      gaugeInvariantL2 b bm (squareLinks L) matter :=
    orderSignL2_mem_gaugeInvariantL2 hF hl hr h.unitary r hg
  have hT := fun ψ (hψ : ψ ∈ gaugeInvariantL2 b bm (squareLinks L) matter) ↦
    sum_fermionTerm_eq hF hf hP hl hr h.unitary r isSquareLattice_squareLinks β t hψ
  have hcut := fun (y : ℝ) ψ ↦ cut_signL2 (bm := bm) (Λ := squareLinks L) (matter := matter)
    hF.mul_self hs hl {k | ∑ s, siteWeight ev a a₀ Δ₀ μ₀ M s (k s) = y} ψ
  have hpos : 0 < 12 / 13 * Δ₀ := by positivity
  refine ⟨Ω, E₀, hΩ.transform (signL2_isometry hF.mul_self hs hl) (signL2_signL2 hF.mul_self hs hl)
    hcut (fun y hy ↦ finite_support_signL2 hF.mul_self hs hl hy) hinv hT, fun Ψ hΨ hΨe ↦ ?_,
      fun Ψ hΨ h0 E hE ↦ hΩ.le_of_eigen_transform hpos (signL2_signL2 hF.mul_self hs hl) hcut hT
        hΨ h0 hE, hΩ, hg,
      fun k s hk ↦ IsFixedBySymmetries.eq_zero_of_idleValue hX hsymm
        (commute_idleSign_dress hF r isSquareLattice_squareLinks o μ₀) hk, hA⟩
  exact ⟨_, hΩ.eq_smul_transform hpos (signL2_signL2 hF.mul_self hs hl) hcut hT hΨ hΨe⟩

end MatterSites

end YangMills

end LGT

end
