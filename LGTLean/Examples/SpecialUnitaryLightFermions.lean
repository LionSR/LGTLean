/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermionPhysicalGapPEPS
import LGTLean.Examples.StaggeredFermionAreaLaw

/-!
# `SU(N)`, `N` even, with fermions of any mass at any coupling

The theorems of `LGTLean/Examples/CompactGroupFermionPhysicalGap.lean` and
`LGTLean/Examples/CompactGroupFermionPhysicalGapPEPS.lean` for the Kogut–Susskind Hamiltonian of
`SU(N)` with `N` even, for example `SU(2)`,

`H = (g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

with canonical fermions `ψ` in the defining representation, one species at a vertex: **any
`g ≠ 0`, any bounded masses `m_v` and any bounded hopping amplitudes**
(`LGT.YangMills.exists_lightFermions_specialUnitary`). A ground state `Ψ` with a gap on the
gauge-invariant states and with bounded electric energy of the links satisfies the area law and is
near a gauge-invariant fermionic projected entangled pair state.

**The gap and the bound of the electric energy are hypotheses on `Ψ`.** Whether they hold for light
fermions at a given coupling is not known here, and nothing is said about a continuum limit.

**The corner of the lattice.** The last corner of the lattice `squareLinks L` is a vertex without
links. The empty and the full vertex are gauge invariant there, and their energies differ by
`N m`, `m` the mass of this corner. So the gap `Δ` on the gauge-invariant states implies
`Δ ≤ N |m|`, and **the hypotheses cannot hold if all masses vanish**. The corner is not coupled to
the other vertices. For zero or light masses at the other vertices the theorem applies with a mass
`|m| ≥ Δ / N` at the corner only.

The matter is that of `LGT.FermionFock.matter`, with the empty vertex as the state without fermions
and without the exchange of occupied and empty modes that the theorems at strong coupling need for
negative masses.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open Matrix (specialUnitaryGroup)
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED GaugeSystem MatterLattice

namespace MatterSites

/-- **Fermions with any bounded masses satisfy the conditions on the matter.** -/
theorem isBoundedMatter_fock {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {L : ℕ} (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {a : Link L → ℝ}
    {β : Corner L → ℂ} {t : Link L → ℂ} {m : Vertex L → ℝ} {a₀ a₁ B m₁ : ℝ} (h0 : ∀ e, a₀ ≤ a e)
    (h1 : ∀ e, a e ≤ a₁) (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B) (hm : ∀ v, |m v| ≤ m₁) :
    IsBoundedLatticeMatter (FermionFock.basis n) (fun _ : Vertex L ↦ FermionFock.matter D) a β t
      (fun v s ↦ m v * s.card) a₀ a₁ B (m₁ * Fintype.card n) where
  le_electric := h0
  electric_le := h1
  plaquette_le := hβ
  hopping_le := ht
  mass_le v s := by
    rw [abs_mul, Nat.abs_cast]
    exact mul_le_mul (hm v) (by exact_mod_cast Finset.card_le_univ s) (Nat.cast_nonneg _)
      ((abs_nonneg _).trans (hm v))
  unitary := (isMassive_fock hU h0 h1 hβ ht le_rfl le_rfl).unitary
  mass_invariant v g := by
    have h2 : diagonalEnd (FermionFock.basis n) (fun s ↦ ((m v * s.card : ℝ) : ℂ)) =
        (m v : ℂ) • FermionFock.totalNumber n := by
      refine (FermionFock.basis n).ext fun s ↦ ?_
      rw [diagonalEnd_basis, LinearMap.smul_apply, FermionFock.totalNumber_basis, smul_smul]
      push_cast
      rfl
    rw [h2]
    exact (FermionFock.commute_totalNumber_secondQ (D g)).symm.smul_right _

end MatterSites

open MatterSites

/-- **Fermions with any bounded masses satisfy the conditions on the matter**, on every lattice. -/
theorem MatterLattice.isBoundedLatticeMatter_fock {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {V E Pq : Type*}
    (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {a : E → ℝ} {β : Pq → ℂ} {t : E → ℂ} {m : V → ℝ}
    {a₀ a₁ B m₁ : ℝ} (h0 : ∀ e, a₀ ≤ a e) (h1 : ∀ e, a e ≤ a₁) (hβ : ∀ p, ‖β p‖ ≤ B)
    (ht : ∀ e, ‖t e‖ ≤ B) (hm : ∀ v, |m v| ≤ m₁) :
    IsBoundedLatticeMatter (FermionFock.basis n) (fun _ : V ↦ FermionFock.matter D) a β t
      (fun v s ↦ m v * s.card) a₀ a₁ B (m₁ * Fintype.card n) := by
  -- the conditions on the matter are conditions on one vertex
  have h2 (v : V) := isBoundedMatter_fock (L := 0) hU (a := fun _ ↦ 0) (β := fun _ ↦ 0)
    (t := fun _ ↦ 0) (m := fun _ ↦ m v) (a₀ := 0) (a₁ := 0) (B := 0) (m₁ := m₁) (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) (fun _ ↦ by simp) (fun _ ↦ by simp) fun _ ↦ hm v
  exact ⟨h0, h1, hβ, ht, fun v ↦ (h2 v).mass_le 0, fun v ↦ (h2 v).unitary 0,
    fun v ↦ (h2 v).mass_invariant 0⟩

/-- The fermions with the colours `n` are canonical fermions, on every lattice and for every
representation. -/
theorem MatterLattice.isFermionMatter_fock_lattice {G : Type*} [Group G] {n : Type*} [Fintype n]
    [LinearOrder n] {D : G →* Matrix n n ℂ} {V : Type*} (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) :
    IsFermionMatter (FermionFock.basis n) (fun _ : V ↦ FermionFock.matter D)
      (fun _ ↦ FermionFock.parity) fun _ (s : Finset n) ↦ (-1) ^ s.card where
  string _ := FermionFock.isJWString_parity D
  car _ := FermionFock.isCAR D
  isAdjoint_string _ := (FermionFock.isFermionSite_massiveMatter D 0).isAdjoint_string
  string_apply _ s := FermionFock.involute_basis s
  unitary := fun _ ↦ (isBoundedMatter_fock (L := 0) (a := fun _ ↦ 0) (β := fun _ ↦ 0)
    (t := fun _ ↦ 0) (m := fun _ ↦ 0) (a₀ := 0) (a₁ := 0) (B := 0) (m₁ := 0) hU (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) (fun _ ↦ by simp) (fun _ ↦ by simp) fun _ ↦ by simp).unitary 0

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

/-- **`SU(N)` with `N` even and fermions of any mass, at any coupling.** Let `n` be the set of
colours, `N = |n|` even and at least two, `g ≠ 0`, let `t₀` and `m₁` be bounds of the hopping
amplitudes and of the masses, `Δ > 0` and `ε` any number. There are an orthonormal basis `b` of the
states of a link, of eigenvectors of the electric energy and of the center, and `C ≥ 0`, `C₁ > 0`,
`K`, `h₀`, `A` and `w` with the following property, for every `L`, all `|t_e| ≤ t₀` and
`|m_v| ≤ m₁` and every order `r` of the vertices. Let `Ψ` be a normalized eigenvector of

`(g²/2) Σ_e E_e² + Σ_v m_v ψ†_v ψ_v - (1/(2 g²)) Σ_p (tr U_p + h.c.)
  + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

in the space of the gauge-invariant states, with

* a gap `Δ` **on the gauge-invariant states**;
* `P(E_e² > ε) ≤ 1/4` for every link `e`.

Then

* the entropy of the fermions and the links of every set `A` of vertices is at most `C |∂A|`;
* for `L ≥ 1`, `Ψ` is within `3/(2 (L + 1))` of a gauge-invariant fermionic projected entangled pair
  state (`LGT.YangMills.MatterSites.HasFermionicPEPS`), with bond spaces of dimension at most
  `A (L + 1)^w`.

**Both properties of `Ψ` are hypotheses.** There is no condition on the size of `g`, `t₀` or
`m₁`. By the corner without
links the gap implies `Δ ≤ N |m|` for the mass `m` of this corner, see the introduction of the
file. -/
theorem exists_lightFermions_specialUnitary {n : Type*} [Fintype n] [LinearOrder n]
    [Nontrivial n] (hn : Even (Fintype.card n)) (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {g Δ : ℝ} (t₀ m₁ ε : ℝ) (hg : g ≠ 0) (hΔ : 0 < Δ) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C C₁ : ℝ) (K h₀ : ℕ) (A w : ℝ),
      0 ≤ C ∧ 0 < C₁ ∧ 0 < A ∧ 0 < w ∧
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
        (∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
          fermionEntropy (squareLinks L) (fun _ (s : Finset n) ↦ (-1) ^ s.card) r Ψ
            (vertexSet A) ≤ ENNReal.ofReal (C *
              (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card)) ∧
        (1 ≤ L → HasFermionicPEPS b (FermionFock.basis n) matter o ∅
          (states (fun x : κ × Finset n ↦ casimirHeight C₁ (ev x.1))
            ((K + 1) * uniformHeight (L + 1 + h₀) + K))
          r (A * ((L + 1 : ℕ) : ℝ) ^ w) (3 / (2 * (L + 1 : ℕ))) Ψ) := by
  obtain ⟨z, hz, hz2, hDz⟩ := exists_parity_specialUnitary hn
  have hg2 : 0 < g ^ 2 / 2 := by positivity
  have hB : 0 ≤ max (1 / (2 * g ^ 2)) t₀ := le_max_of_le_left (by positivity)
  obtain ⟨κ, b, ev, o, s, hb, hs⟩ := exists_isLinkBasis_parity μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT hTh (hasLinkGap_specialUnitary hT) hz2
  obtain ⟨C, hC, H⟩ := hb.exists_fermionEntropy_le_of_physical_gap hT hTh (FermionFock.basis n) ∅ hs
    (M₁ := m₁ * Fintype.card n) hg2 le_rfl hB hΔ ε
  obtain ⟨C₁, K, h₀, A, w, hC₁, hA, hw, H'⟩ := hb.exists_hasFermionicPEPS_of_physical_gap hT hTh
    (FermionFock.basis n) ∅ hs (M₁ := m₁ * Fintype.card n) hg2 le_rfl hB hΔ ε
  refine ⟨κ, b, ev, o, hb, C, C₁, K, h₀, A, w, hC, hC₁, hA, hw,
    fun {L t m} ht hm r Ψ E₀ hΨ hε ↦ ?_⟩
  have h1 : IsBoundedLatticeMatter (FermionFock.basis n)
      (fun _ : Vertex L ↦ FermionFock.matter (specialUnitaryHom n)) (fun _ : Link L ↦ g ^ 2 / 2)
      (fun _ ↦ -(1 / (2 * (g : ℂ) ^ 2))) t (fun v s ↦ m v * s.card) (g ^ 2 / 2) (g ^ 2 / 2)
      (max (1 / (2 * g ^ 2)) t₀) (m₁ * Fintype.card n) :=
    isBoundedMatter_fock specialUnitaryHom_mem_unitaryGroup (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
      (fun _ ↦ (norm_magnetic_coupling g).trans_le (le_max_left _ _))
      (fun e ↦ (ht e).trans (le_max_right _ _)) hm
  have h2 := isFermionic_fock (V := Vertex L) hz hz2 hDz
  have h3 : ∀ (v : Vertex L) (S : Finset n), (fun _ : Vertex L ↦ FermionFock.parity) v
      (FermionFock.basis n S) = (-1 : ℂ) ^ S.card • FermionFock.basis n S :=
    fun _ S ↦ FermionFock.involute_basis S
  exact ⟨H h1 h2 h3 r hΨ hε, fun hL ↦ H' hL h1 h2 (fun v S ↦ by rw [one_mul]; exact h3 v S) r hΨ hε⟩

end YangMills

end LGT

end
