/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.CompactGroupFermionAreaLaw
import LGTLean.Models.YangMills.ParityBasis
import LGTLean.Models.YangMills.StaggeredMassGap
import LGTLean.Models.YangMills.StaticFermionsUnitary

/-!
# Fermions in the defining representation of `SU(N)`, `N` even

The fermion site of the library, the Fock space of the colours with the second quantization of the
gauge group (`LGT.FermionFock.matter`), satisfies the conditions of
`LGT.YangMills.IsLinkBasis.exists_groundState_fermions` for every compact matrix group with a
central element `z` such that `z² = 1` and `D(z) = -1`
(`LGT.YangMills.MatterSites.isFermionic_fock`, `LGT.YangMills.MatterSites.isMassive_fock`). For
`SU(N)` with even `N` the element is `z = -1`, and there is a basis of the states of a link as the
theorem asks for. The result is **the gap on the gauge-invariant states and the area law for `SU(N)`
with `N` even and one flavour of heavy fermions at strong coupling**, without a hypothesis that is
not a bound of the couplings (`LGT.YangMills.exists_fermionEntropy_le_specialUnitary`).

For odd `N`, in particular for `SU(3)`, there is no such element, and the statement is open here;
see `docs/conjectures/area_law_matter.md`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff LGT.BoxEntropy LGT.PlanarLinks
open Matrix (specialUnitaryGroup)
open scoped InnerProductSpace lp TensorProduct ENNReal

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions CompactQED GaugeSystem

namespace MatterSites

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n] {D : G →* Matrix n n ℂ}
  {L : ℕ}

/-- **The fermions of the library have a parity element** if the group has one. -/
theorem isFermionic_fock {V : Type*} {z : G} (hz : z ∈ Subgroup.center G) (hz2 : z * z = 1)
    (hD : D z = -1) :
    IsFermionic (FermionFock.basis n) (fun _ : V ↦ FermionFock.matter D)
      (fun _ ↦ FermionFock.parity) z fun _ ↦ 1 where
  mem_center := hz
  mul_self := hz2
  neg_one := hD
  charge _ := by
    change FermionFock.secondQ (D z) = _
    rw [hD, FermionFock.secondQ_neg_one, one_smul]
  sign_mul_self _ := one_mul 1
  string _ := FermionFock.isJWString_parity D
  car _ := FermionFock.isCAR D
  isAdjoint _ a u v := FermionFock.inner_c a u v
  isAdjoint_string _ := (FermionFock.isFermionSite_massiveMatter D 0).isAdjoint_string

/-- **Heavy fermions satisfy the conditions on the matter**, with the mass `M ψ†ψ`, `M ≥ Δ₀`, and
the empty vertex as the lowest state. -/
theorem isMassive_fock (hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ) {a : Link L → ℝ}
    {β : Corner L → ℂ} {t : Link L → ℂ} {M a₀ a₁ B Δ₀ : ℝ} (h0 : ∀ e, a₀ ≤ a e)
    (h1 : ∀ e, a e ≤ a₁) (hβ : ∀ p, ‖β p‖ ≤ B) (ht : ∀ e, ‖t e‖ ≤ B) (hΔ₀ : 0 ≤ Δ₀) (hM : Δ₀ ≤ M) :
    IsMassive (FermionFock.basis n) (fun _ : Vertex L ↦ FermionFock.matter D) a β t
      (fun _ s ↦ M * s.card) ∅ a₀ a₁ B Δ₀ (M * Fintype.card n) where
  le_electric := h0
  electric_le := h1
  plaquette_le := hβ
  hopping_le := ht
  mass_vacuum _ := by rw [Finset.card_empty, Nat.cast_zero, mul_zero]
  le_mass _ s hs := by
    have h2 : (1 : ℝ) ≤ s.card := by
      exact_mod_cast Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hs)
    nlinarith
  mass_le _ s := mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_univ s)
    (hΔ₀.trans hM)
  unitary _ := by
    have h2 : ∀ a, (FermionFock.matter D).ψ a * (FermionFock.matter D).ψdag a +
        (FermionFock.matter D).ψdag a * (FermionFock.matter D).ψ a = 1 := fun a ↦ by
      simpa using (FermionFock.isCAR D).ψ_ψdag a a
    refine ⟨fun g ↦ ?_, fun a ↦ .of_car (fun u v ↦ FermionFock.inner_c a u v)
      (by rw [add_comm]; exact h2 a), fun a ↦ .of_car
        (IsAdjoint.symm fun u v ↦ FermionFock.inner_c a u v) (h2 a)⟩
    change IsAdjoint _ (FermionFock.secondQ (D g)) (FermionFock.secondQ (D g⁻¹))
    have h3 : D g⁻¹ = (D g).conjTranspose := by
      have h4 : (D g).conjTranspose * D g = 1 := (Matrix.mem_unitaryGroup_iff'.1 (hU g))
      calc D g⁻¹ = (D g).conjTranspose * D g * D g⁻¹ := by rw [h4, one_mul]
        _ = _ := by rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]
    rw [h3]
    exact FermionFock.isAdjoint_secondQ _
  charge_vacuum _ g := by
    change FermionFock.secondQ (D g) (FermionFock.basis n ∅) = _
    rw [FermionFock.basis_empty, FermionFock.secondQ_apply_one]
  mass_invariant _ g := by
    have h2 : diagonalEnd (FermionFock.basis n) (fun s ↦ ((M * s.card : ℝ) : ℂ)) =
        (M : ℂ) • FermionFock.totalNumber n := by
      refine (FermionFock.basis n).ext fun s ↦ ?_
      rw [diagonalEnd_basis, LinearMap.smul_apply, FermionFock.totalNumber_basis, smul_smul]
      push_cast
      rfl
    rw [h2]
    exact (FermionFock.commute_totalNumber_secondQ (D g)).symm.smul_right _

end MatterSites

open MatterSites

/-- **`SU(N)` with `N` even has a parity element**, `-1`. -/
theorem exists_parity_specialUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (hn : Even (Fintype.card n)) : ∃ z ∈ Subgroup.center (specialUnitaryGroup n ℂ),
      z * z = 1 ∧ specialUnitaryHom n z = -1 := by
  have hdet : (-1 : Matrix n n ℂ).det = 1 := by
    rw [Matrix.det_neg, hn.neg_one_pow, Matrix.det_one, mul_one]
  refine ⟨⟨-1, Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2
    (by rw [star_neg, star_one, neg_mul_neg, one_mul]), hdet⟩⟩, Subgroup.mem_center_iff.2 fun g ↦
      Subtype.ext ?_, Subtype.ext ?_, rfl⟩
  · change g.val * -1 = -1 * g.val
    rw [mul_neg, neg_mul, one_mul, mul_one]
  · change (-1 : Matrix n n ℂ) * -1 = 1
    rw [neg_mul_neg, one_mul]

/-- **The gap and the area law for `SU(N)`, `N` even, with heavy fermions at strong coupling.** Let
`n` be the set of colours, `N = |n|` even and at least two, `0 < a₀ ≤ a₁`, `C_F = (N² - 1)/(2N)`,
and let `M > 0` be the mass of the fermions with

`43264 e N B < min (M, a₀ C_F)`.

There are an orthonormal basis `b` of the states of a link, of eigenvectors of the electric energy
and of the center, and `C ≥ 0` such that for every `L`, all `a₀ ≤ a_e ≤ a₁`, `|β_p| ≤ B` and
`|t_e| ≤ B` and every order `r` of the vertices, the Hamiltonian

`Σ_e a_e E_e² + M Σ_v ψ†_v ψ_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

with canonical fermions `ψ` in the defining representation has a normalized gauge-invariant ground
state `Ψ`, unique up to a factor, with a gap of at least `(12/13) min (M, a₀ C_F)` on the
gauge-invariant states, and the entropy of the fermions and the links of every set `A` of vertices
is at most `C |∂A|`.

`C` does not depend on `L`, on the couplings within the bounds, on `r` or on `A`. There is no
hypothesis on the gap. The condition is one of strong coupling and heavy fermions, and is not
sharp. The idle factors of the sites (`LGTLean/Models/YangMills/MatterSites.lean`) have an energy of
their own in the Hamiltonian of the statement, and `Ψ` vanishes unless they are idle. -/
theorem exists_fermionEntropy_le_specialUnitary {n : Type*} [Fintype n] [LinearOrder n]
    [Nontrivial n] (hn : Even (Fintype.card n)) (μ : Measure (specialUnitaryGroup n ℂ))
    [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : ι → lieAlgebra (specialUnitaryHom n)} (hT : IsColourBasis T)
    (hTh : ∀ c, (T c).val.IsHermitian) {a₀ a₁ B M : ℝ} (ha₀ : 0 < a₀) (ha₁ : a₀ ≤ a₁) (hB : 0 ≤ B)
    (hM : 0 < M)
    (hstrong : 43264 * Real.exp 1 * Fintype.card n * B < min M (a₀ * fundamentalCasimir n)) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom n))) (ev : κ → ℝ) (o : κ)
      (_ : IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir n)) (C : ℝ), 0 ≤ C ∧
      ∀ {L : ℕ} {a : Link L → ℝ} {β : Corner L → ℂ} {t : Link L → ℂ}, (∀ e, a₀ ≤ a e) →
        (∀ e, a e ≤ a₁) → (∀ p, ‖β p‖ ≤ B) → (∀ e, ‖t e‖ ≤ B) → ∀ r : Vertex L ↪ ℕ,
        ∃ (Ψ : ConfigL2 (Link L ⊕ Vertex L) (κ × Finset n)) (E₀ : ℝ),
          let matter := fun _ : Vertex L ↦ FermionFock.matter (specialUnitaryHom n)
          let energy := fun k : Link L ⊕ Vertex L → κ × Finset n ↦
            ∑ s, siteWeight ev a a₀ (min M (a₀ * fundamentalCasimir n)) ∅
              (fun _ s ↦ M * s.card) s (k s)
          let coupling := ∑ p, couplingTerm
            (fermionEnd b (FermionFock.basis n) matter (fun _ ↦ FermionFock.parity) r)
            (fermionEndAdjoint b (FermionFock.basis n) matter (fun _ ↦ FermionFock.parity) r) β t p
          IsGappedGroundStateOn
            (gaugeInvariantL2 b (FermionFock.basis n) (squareLinks L) matter) energy coupling Ψ E₀
              (12 / 13 * min M (a₀ * fundamentalCasimir n)) ∧
          (∀ Φ ∈ gaugeInvariantL2 b (FermionFock.basis n) (squareLinks L) matter,
            (∀ k, (energy k : ℂ) * Φ k + coupling Φ k = E₀ * Φ k) → ∃ y : ℂ, Φ = y • Ψ) ∧
          (∀ k s, idleValue o ∅ s k ≠ 1 → Ψ k = 0) ∧
          ∀ A : Finset ↥(rectangularDomain (L + 1) (L + 1)),
            fermionEntropy (squareLinks L) (fun _ (s : Finset n) ↦ (-1) ^ s.card) r Ψ
              (vertexSet A) ≤ ENNReal.ofReal (C *
                (edgeBoundary (planeDomainGraph (rectangularDomain (L + 1) (L + 1))) A).card) := by
  obtain ⟨z, hzc, hz2, hDz⟩ := exists_parity_specialUnitary hn
  have hF : 0 < fundamentalCasimir n := fundamentalCasimir_pos
  have hΔ₀ : 0 < min M (a₀ * fundamentalCasimir n) := lt_min hM (by positivity)
  have hcard : (1 : ℝ) ≤ Fintype.card n := by exact_mod_cast Fintype.card_pos
  obtain ⟨κ, b, ev, o, s, hb, hs⟩ := exists_isLinkBasis_parity μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT hTh (hasLinkGap_specialUnitary hT) hz2
  obtain ⟨C, hC, H⟩ := hb.exists_groundState_fermions hT hTh (FermionFock.basis n) ∅ hs ha₀ ha₁ hB
    hΔ₀ (min_le_right _ _) (M₁ := M * Fintype.card n)
    ((min_le_left _ _).trans (le_mul_of_one_le_right hM.le hcard)) hstrong
  refine ⟨κ, b, ev, o, hb, C, hC, fun {L a β t} h0 h1 hβ ht r ↦ ?_⟩
  exact H (isMassive_fock specialUnitaryHom_mem_unitaryGroup h0 h1 hβ ht hΔ₀.le (min_le_left _ _))
    (isFermionic_fock hzc hz2 hDz) (fun _ s ↦ FermionFock.involute_basis s) r

end YangMills

end LGT

end
