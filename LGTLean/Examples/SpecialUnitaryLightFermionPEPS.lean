/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupSignFermionPEPS
import LGTLean.Examples.SpecialUnitaryLightFermions
import LGTLean.Models.YangMills.ParitySectorGauss

/-!
# Fermionic projected entangled pair states for `SU(N)` with fermions of any mass

For the Kogut–Susskind Hamiltonian of `SU(N)` with canonical fermions in the defining
representation, `N ≥ 2`, at any coupling `g ≠ 0` and with any bounded masses and hopping amplitudes,
a gauge-invariant ground state with an even number of fermions, with a gap on the gauge-invariant
states of this sector and with bounded electric energy of the links, is near a gauge-invariant
fermionic projected entangled pair state
(`LGT.YangMills.exists_lightFermions_hasFermionicPEPS_specialUnitary`).

For even `N` this is `LGT.YangMills.exists_lightFermions_specialUnitary`, and every gauge-invariant
state is in this sector. For odd `N`, `SU(3)` included, it is the case of
`LGT.YangMills.IsLinkBasis.exists_hasFermionicPEPS_of_sector_gap`.

For odd `N` there are gauge-invariant states with an odd number of fermions, for example with one
baryon. A ground state in such a sector, with a gap there, becomes near a fermionic projected
entangled pair state if one more mode, always occupied, is added at one vertex
(`LGT.YangMills.exists_lightFermions_hasLabelledFermionicPEPS_specialUnitary`).

**The gap and the bound of the electric energy are hypotheses on `Ψ`.** Whether they hold for light
fermions at a given coupling is not known here, and nothing is said about a continuum limit.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open Matrix (specialUnitaryGroup)
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED GaugeSystem MatterSites MatterLattice

/-- A larger distance and larger bond spaces. -/
theorem MatterSites.HasFermionicPEPS.mono {G : Type*} [Group G] {n' : Type*} [Fintype n']
    [DecidableEq n'] {D : G →* Matrix n' n' ℂ} {κ : Type*} {n : Type*} [Fintype n] [LinearOrder n]
    {Mm : Type*} [AddCommGroup Mm] [Module ℂ Mm] {L : ℕ} {b : Module.Basis κ ℂ (Space D)}
    {bm : Module.Basis (Finset n) ℂ Mm} {matter : Vertex L → Matter D (Module.End ℂ Mm)} {o : κ}
    {μ₀ : Finset n} {st : Finset (κ × Finset n)} {r : Vertex L ↪ ℕ} {Dmax Dmax' ε ε' : ℝ}
    {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)}
    (h : HasFermionicPEPS b bm matter o μ₀ st r Dmax ε Ψ) (hD : Dmax ≤ Dmax') (hε : ε ≤ ε') :
    HasFermionicPEPS b bm matter o μ₀ st r Dmax' ε' Ψ := by
  obtain ⟨χ, y, N, T, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨χ, y, N, T, h1, h2.trans hε, h3, h4, h5, h6.trans hD, h7⟩

/-- **`SU(N)` with fermions of any mass, at any coupling, for every `N ≥ 2`: ground states with an
even number of fermions are near fermionic projected entangled pair states.** Let `n` be the set of
colours, `g ≠ 0`, let `t₀` and `m₁` be bounds of the hopping amplitudes and of the masses, `Δ > 0`
and `ε` any number. There are an orthonormal basis `b` of the states of a link, of eigenvectors of
the electric energy, and `C₁ > 0`, `K`, `h₀`, `A` and `w` with the following property, for every
`L ≥ 1`, all `|t_e| ≤ t₀` and `|m_v| ≤ m₁` and every order `r` of the vertices. Let `Ψ` be a
normalized eigenvector of

`(g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

in the space of the gauge-invariant states of the even sector, in which the number of the fermions
is even on every connected component of the lattice, with

* a gap `Δ` **on the gauge-invariant states of this sector**;
* `P(E_e² > ε) ≤ 1/4` for every link `e`.

Then `Ψ` is within `3/(L + 1)` of a gauge-invariant fermionic projected entangled pair state
(`LGT.YangMills.MatterSites.HasFermionicPEPS`), with bond spaces of dimension at most `A (L + 1)^w`.

**Both properties of `Ψ` are hypotheses.** There is no condition on the size of `g`, `t₀` or `m₁`,
and none on `N`. For states with an odd number of fermions see
`LGT.YangMills.exists_lightFermions_hasLabelledFermionicPEPS_specialUnitary`. -/
theorem exists_lightFermions_hasFermionicPEPS_specialUnitary {n : Type*} [Fintype n]
    [LinearOrder n] [Nontrivial n] (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g Δ : ℝ} (t₀ m₁ ε : ℝ) (hg : g ≠ 0) (hΔ : 0 < Δ) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C₁ : ℝ) (K h₀ : ℕ) (A w : ℝ), 0 < C₁ ∧ 0 < A ∧ 0 < w ∧
      ∀ {L : ℕ} {t : Link L → ℂ} {m : Vertex L → ℝ}, 1 ≤ L → (∀ e, ‖t e‖ ≤ t₀) →
        (∀ v, |m v| ≤ m₁) →
        ∀ (r : Vertex L ↪ ℕ) {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)} {E₀ : ℝ},
        let matter := fun _ : Vertex L ↦ FermionFock.matter (specialUnitaryHom n)
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis n) (squareLinks L) matter o ∅ ⊓
            paritySector κ (squareLinks L) (fun _ ↦ 1) fun _ (s : Finset n) ↦ (-1) ^ s.card)
          (latticeEnergy ev (fun _ ↦ g ^ 2 / 2) fun v s ↦ m v * s.card)
          (∑ p, couplingTerm
            (fermionEnd b (FermionFock.basis n) matter (fun _ ↦ FermionFock.parity) r)
            (fermionEndAdjoint b (FermionFock.basis n) matter (fun _ ↦ FermionFock.parity) r)
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t p) Ψ E₀ Δ →
        (∀ e : Link L,
          ‖cut {k : Link L ⊕ Vertex L → κ × Finset n | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
        HasFermionicPEPS b (FermionFock.basis n) matter o ∅
          (states (fun x : κ × Finset n ↦ casimirHeight C₁ (ev x.1))
            ((K + 1) * uniformHeight (L + 1 + h₀) + K))
          r (A * ((L + 1 : ℕ) : ℝ) ^ w) (3 / (L + 1 : ℕ)) Ψ := by
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  have hB : 0 ≤ max (1 / (2 * g ^ 2)) t₀ := le_max_of_le_left (by positivity)
  rcases Nat.even_or_odd (Fintype.card n) with hn | hn
  · obtain ⟨z, hz, hz2, hDz⟩ := exists_parity_specialUnitary hn
    obtain ⟨κ, b, ev, o, s, hb, hs⟩ := exists_isLinkBasis_parity μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup hT hTh (hasLinkGap_specialUnitary hT) hz2
    obtain ⟨C₁, K, h₀, A, w, hC₁, hA, hw, H⟩ := hb.exists_hasFermionicPEPS_of_physical_gap hT hTh
      (FermionFock.basis n) ∅ hs (M₁ := m₁ * Fintype.card n) hg2 le_rfl hB hΔ ε
    refine ⟨κ, b, ev, o, hb, C₁, K, h₀, A, w, hC₁, hA, hw,
      fun {L t m} hL ht hm r Ψ E₀ hΨ hε ↦ ?_⟩
    have hF := isFermionMatter_fock_lattice (V := Vertex L)
      (specialUnitaryHom_mem_unitaryGroup (n := n))
    have h1 := isFermionic_fock (V := Vertex L) hz hz2 hDz
    have h0 : Ψ ≠ 0 := norm_pos_iff.1 (by rw [hΨ.norm_eq_one]; exact one_pos)
    have h2 := physicalSubspace_inf_paritySector h1 hs hF.string_apply
      (fun g ↦ (hb.isAdjoint_translations g).1) (fun g ↦ (hb.isAdjoint_translations g).2)
      hF.unitary h0 hΨ.mem
    rw [h2] at hΨ
    refine (H hL (isBoundedMatter_kogutSusskind ht hm) h1
      (fun v S ↦ by rw [one_mul]; exact hF.string_apply v S) r hΨ hε).mono le_rfl ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (le_mul_of_one_le_left (by positivity) (by norm_num))
  · obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
      specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
    obtain ⟨C₁, K, h₀, A, w, hC₁, hA, hw, H⟩ := hb.exists_hasFermionicPEPS_of_sector_gap (n₁ := n)
      hT hTh
      (hasSign_of_det (fun g ↦ g.property.2) hn) (FermionFock.basis n) ∅
      (M₁ := m₁ * Fintype.card n) hg2 le_rfl hB hΔ ε
    exact ⟨κ, b, ev, o, hb, C₁, K, h₀, A, w, hC₁, hA, hw, fun hL ht hm r Ψ E₀ hΨ hε ↦
      H hL (isBoundedMatter_kogutSusskind ht hm)
        (isFermionMatter_fock_lattice specialUnitaryHom_mem_unitaryGroup) (fun _ ↦ one_mul 1)
        (x := fun _ S ↦ S) (fun _ _ _ h ↦ h)
        (fun _ _ ↦ (one_mul _).symm) r hΨ hε⟩

/-- **`SU(N)`, `N` odd, `SU(3)` included, with fermions of any mass, at any coupling: ground states
in every parity sector are near fermionic projected entangled pair states.** The Hamiltonian, the
bounds and the constants are as in
`LGT.YangMills.exists_lightFermions_hasFermionicPEPS_specialUnitary`; the constants do not depend on
`Q`. Let `Q` be a set of vertices, and let `Ψ` be a normalized eigenvector in the space of the
gauge-invariant states in which **the number of the fermions on every connected component of the
lattice has the parity of the number of the vertices of `Q` there**
(`LGT.YangMills.MatterSites.paritySector` for the signs `-1` on `Q` and `1` elsewhere), with

* a gap `Δ` **on the gauge-invariant states of this sector**;
* `P(E_e² > ε) ≤ 1/4` for every link `e`.

Then `Ψ` is within `3/(L + 1)` of a gauge-invariant unit vector that becomes a fermionic projected
entangled pair state with even tensors if **one more mode, always occupied, is added at every vertex
of `Q`** (`LGT.YangMills.MatterSites.HasLabelledFermionicPEPS`,
`LGT.YangMills.MatterSites.addMode`), with bond spaces of dimension at most `A (L + 1)^w`.

For an odd number of fermions on the vertices that have links, for example in a state with one
baryon, take `Q = {v}` for any of these vertices. **Both
properties of `Ψ` are hypotheses.** For even `N` the sectors with an odd number of fermions have no
gauge-invariant states. -/
theorem exists_lightFermions_hasLabelledFermionicPEPS_specialUnitary {n : Type*} [Fintype n]
    [LinearOrder n] [Nontrivial n] (hn : Odd (Fintype.card n))
    (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g Δ : ℝ} (t₀ m₁ ε : ℝ) (hg : g ≠ 0) (hΔ : 0 < Δ) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C₁ : ℝ) (K h₀ : ℕ) (A w : ℝ), 0 < C₁ ∧ 0 < A ∧ 0 < w ∧
      ∀ {L : ℕ} {t : Link L → ℂ} {m : Vertex L → ℝ}, 1 ≤ L → (∀ e, ‖t e‖ ≤ t₀) →
        (∀ v, |m v| ≤ m₁) →
        ∀ (Q : Finset (Vertex L)) (r : Vertex L ↪ ℕ)
          {Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)} {E₀ : ℝ},
        let matter := fun _ : Vertex L ↦ FermionFock.matter (specialUnitaryHom n)
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis n) (squareLinks L) matter o ∅ ⊓
            paritySector κ (squareLinks L) (fun v ↦ if v ∈ Q then -1 else 1)
              fun _ (s : Finset n) ↦ (-1) ^ s.card)
          (latticeEnergy ev (fun _ ↦ g ^ 2 / 2) fun v s ↦ m v * s.card)
          (∑ p, couplingTerm
            (fermionEnd b (FermionFock.basis n) matter (fun _ ↦ FermionFock.parity) r)
            (fermionEndAdjoint b (FermionFock.basis n) matter (fun _ ↦ FermionFock.parity) r)
            (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t p) Ψ E₀ Δ →
        (∀ e : Link L,
          ‖cut {k : Link L ⊕ Vertex L → κ × Finset n | ε < ev (k (.inl e)).1} Ψ‖ ^ 2 ≤ 1 / 4) →
        HasLabelledFermionicPEPS (addMode Q) b (FermionFock.basis n) matter o ∅
          (states (fun x : κ × Finset n ↦ casimirHeight C₁ (ev x.1))
            ((K + 1) * uniformHeight (L + 1 + h₀) + K))
          r (A * ((L + 1 : ℕ) : ℝ) ^ w) (3 / (L + 1 : ℕ)) Ψ := by
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  have hB : 0 ≤ max (1 / (2 * g ^ 2)) t₀ := le_max_of_le_left (by positivity)
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT (hasLinkGap_specialUnitary hT)
  obtain ⟨C₁, K, h₀, A, w, hC₁, hA, hw, H⟩ := hb.exists_hasFermionicPEPS_of_sector_gap
    (n₁ := WithTop n) hT hTh
    (hasSign_of_det (fun g ↦ g.property.2) hn) (FermionFock.basis n) ∅
    (M₁ := m₁ * Fintype.card n) hg2 le_rfl hB hΔ ε
  refine ⟨κ, b, ev, o, hb, C₁, K, h₀, A, w, hC₁, hA, hw, fun hL ht hm Q r Ψ E₀ hΨ hε ↦
    H hL (isBoundedMatter_kogutSusskind ht hm)
      (isFermionMatter_fock_lattice specialUnitaryHom_mem_unitaryGroup) (fun v ↦ ?_)
      (addMode_injective Q) (fun v S ↦ ?_) r hΨ hε⟩
  · split_ifs <;> norm_num
  · rw [card_addMode]
    split_ifs
    · rw [pow_succ]
      ring
    · rw [add_zero, one_mul]

end YangMills

end LGT

end
