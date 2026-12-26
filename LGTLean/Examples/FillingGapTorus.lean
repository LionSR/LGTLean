/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PatternTorus
import LGTLean.Examples.SpecialUnitaryLightFermions
import LGTLean.Examples.TorusMatterAreaLaw
import LGTLean.Models.YangMills.FillingGap

/-!
# The gap of `SU(N)` with staggered quarks at fractional filling

The bound `LGT.YangMills.MatterSites.IsRingDirection.gap_le_of_not_dvd` for the group `SU(N)`,
`N ≥ 2`, with one species of fermions in the fundamental representation at every vertex of the torus
`(ℤ/L)^d`. The Hamiltonian is

`Σ_e a_e E_e² + Σ_v m_v n_v + Σ_p (β_p tr U_p + h.c.) + Σ_e (t_e ψ†_x U_e ψ_y + h.c.)`

with couplings that do not change under the translation by one step in **one** direction `ν`. The
usual signs of massless staggered fermions, `t_{x,μ} = (-1)^{x_0 + ⋯ + x_{μ-1}} t`, satisfy this for
the last direction `ν = d - 1`; a staggered mass `(-1)^x m` does not.

* `LGT.YangMills.exists_gap_le_torus_of_not_dvd`: a ground state of the physical states with the gap
  `Δ > 0` has a number `Q` of quarks, and `Δ ≤ 4 π² t₀ L^d / (N L²)` unless `N L` divides `Q`. The
  bound holds for **all** electric and magnetic couplings and on-site energies.
* `LGT.YangMills.exists_gap_le_ring_halfFilling`: on the ring, `d = 1`, the gap above a ground state
  with half filling, `2 Q = N L`, is at most `4 π² t₀ / (N L)`.

For `d ≥ 2` and `L` sites in every direction the bound does not tend to zero. The theorem for a
general lattice with a periodic direction, such as a ladder with a fixed cross section, is
`LGT.YangMills.MatterSites.IsRingDirection.gap_le_of_not_dvd`.
-/

open ManyBody MeasureTheory LGT.FluxTail LGT.LocalCutoff
open Matrix (specialUnitaryGroup)
open scoped lp TensorProduct

noncomputable section

namespace LGT

namespace YangMills

open RepFunctions GaugeSystem MatterSites MatterLattice

/-! ### The number of the quarks -/

/-- **The number of the fermions of a vertex** is the number of the occupied colours. -/
theorem isNumberedMatter_fock {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {V : Type*} :
    IsNumberedMatter (FermionFock.basis n) (fun _ : V ↦ FermionFock.matter D) Finset.card where
  creation _ i s s' h := by
    change (FermionFock.basis n).repr (FermionFock.cdag i (FermionFock.basis n s')) s ≠ 0 at h
    by_cases hi : i ∈ s'
    · rw [FermionFock.cdag_basis_of_mem hi, map_zero, Finsupp.zero_apply] at h
      exact absurd rfl h
    · rw [FermionFock.cdag_basis_of_notMem hi, map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply] at h
      rw [← (ite_ne_right_iff.1 (right_ne_zero_of_smul h)).1, Finset.card_insert_of_notMem hi]
  annihilation _ i s s' h := by
    change (FermionFock.basis n).repr (FermionFock.c i (FermionFock.basis n s')) s ≠ 0 at h
    by_cases hi : i ∈ s'
    · rw [FermionFock.c_basis_of_mem hi, map_smul, Finsupp.smul_apply,
        Module.Basis.repr_self, Finsupp.single_apply] at h
      rw [← (ite_ne_right_iff.1 (right_ne_zero_of_smul h)).1, Finset.card_erase_add_one hi]
    · rw [FermionFock.c_basis_of_notMem hi, map_zero, Finsupp.zero_apply] at h
      exact absurd rfl h
  charge _ g s s' h := by
    change (FermionFock.basis n).repr (FermionFock.secondQ (D g) (FermionFock.basis n s')) s ≠ 0
      at h
    have h1 : ∀ s, FermionFock.totalNumber n (FermionFock.basis n s) =
        ((s.card : ℝ) : ℂ) • FermionFock.basis n s := fun s ↦ by
      rw [FermionFock.totalNumber_basis, Complex.ofReal_natCast]
    have h2 := repr_apply_of_eigenbasis (FermionFock.basis n) h1
      (FermionFock.secondQ (D g) (FermionFock.basis n s')) s
    rw [← mul_apply_eq_comp, (FermionFock.commute_totalNumber_secondQ (D g)).eq,
      mul_apply_eq_comp, h1, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at h2
    exact_mod_cast (mul_right_cancel₀ h h2).symm

/-- A group element that is represented by the scalar `ω` acts on the fermions as `ω` to the power
of their number. -/
theorem charge_fock_of_smul_one {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {Z : G} {ω : ℂˣ} (h : D Z = (ω : ℂ) • (1 : Matrix n n ℂ)) :
    (FermionFock.matter D).charge Z = numberUnit (FermionFock.basis n) Finset.card ω :=
  Units.ext <| (FermionFock.basis n).ext fun s ↦ by
    change FermionFock.secondQ (D Z) (FermionFock.basis n s) = _
    rw [h, FermionFock.secondQ_smul_one_basis, numberUnit_basis]

/-- **The generator of the center of `SU(N)`**, the scalar matrix `e^{2πi/N}`. -/
theorem exists_center_specialUnitaryGroup_exp (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] : ∃ (Z : specialUnitaryGroup n ℂ) (ω : ℂˣ),
      Z ∈ Subgroup.center (specialUnitaryGroup n ℂ) ∧
        (ω : ℂ) = Complex.exp (2 * Real.pi * Complex.I / Fintype.card n) ∧
          specialUnitaryHom n Z = (ω : ℂ) • (1 : Matrix n n ℂ) := by
  have hN : Fintype.card n ≠ 0 := Fintype.card_ne_zero
  have hζ := Complex.isPrimitiveRoot_exp (Fintype.card n) hN
  set ζ := Complex.exp (2 * Real.pi * Complex.I / Fintype.card n) with hζdef
  have h1 : ζ * star ζ = 1 := by
    have h := Complex.mul_conj' ζ
    rw [Complex.norm_eq_one_of_pow_eq_one hζ.pow_eq_one hN] at h
    simpa using h
  have hz : ζ • (1 : Matrix n n ℂ) ∈ specialUnitaryGroup n ℂ := by
    refine Matrix.mem_specialUnitaryGroup_iff.2 ⟨Matrix.mem_unitaryGroup_iff.2 ?_, ?_⟩
    · rw [star_smul, star_one, smul_mul_smul_comm, h1, one_smul, mul_one]
    · rw [Matrix.det_smul, Matrix.det_one, mul_one, hζ.pow_eq_one]
  refine ⟨⟨_, hz⟩, Units.mk0 ζ (Complex.exp_ne_zero _),
    Subgroup.mem_center_iff.2 fun g ↦ Subtype.ext ?_, rfl, rfl⟩
  change (g : Matrix n n ℂ) * (ζ • 1) = (ζ • 1) * g
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-! ### The directions of the torus -/

section Torus

variable {L d : ℕ} [NeZero L]

/-- The links of the torus in the direction `ν`. -/
def directionLinks (L : ℕ) {d : ℕ} [NeZero L] (ν : Fin d) :
    Finset ((Fin d → ZMod L) × Fin d) :=
  Finset.univ.filter fun e ↦ e.2 = ν

theorem card_directionLinks (ν : Fin d) : (directionLinks L ν).card = L ^ d := by
  have h1 : directionLinks L ν = Finset.univ ×ˢ {ν} := by
    ext ⟨x, i⟩
    simp [directionLinks, eq_comm]
  rw [h1, Finset.card_product, Finset.card_singleton, mul_one, Finset.card_univ]
  simp [ZMod.card]

/-- **Every direction of the torus is a periodic direction.** -/
theorem isRingDirection_hypercubicTorus (ν : Fin d) :
    IsRingDirection (hypercubicTorus L d) (hypercubicSquares L d) (fun x ↦ x ν)
      (directionLinks L ν) where
  along e he := by
    have h1 : e.2 = ν := (Finset.mem_filter.1 he).2
    change (e.1 + Pi.single e.2 1 : Fin d → ZMod L) ν = e.1 ν + 1
    rw [h1, Pi.add_apply, Pi.single_eq_same]
  transverse e he := by
    have h1 : ν ≠ e.2 := fun h0 ↦ he (Finset.mem_filter.2 ⟨Finset.mem_univ _, h0.symm⟩)
    change (e.1 + Pi.single e.2 1 : Fin d → ZMod L) ν = e.1 ν
    rw [Pi.add_apply, Pi.single_eq_of_ne h1, add_zero]
  plaquette ω p := by
    obtain ⟨x, ⟨⟨i, j⟩, hij⟩⟩ := p
    change i < j at hij
    change (hypercubicPlaquette x i j).holonomy _ = 1
    have h1 : ∀ (y : Fin d → ZMod L) (k l : Fin d), k ≠ l →
        ((y + Pi.single l 1, k) ∈ crossing (hypercubicTorus L d) (fun x ↦ x ν)
          (directionLinks L ν) ↔
        (y, k) ∈ crossing (hypercubicTorus L d) (fun x ↦ x ν) (directionLinks L ν)) := by
      intro y k l hkl
      simp only [crossing, directionLinks, Finset.mem_filter, Finset.mem_univ, true_and]
      refine and_congr_right fun hk ↦ ?_
      subst hk
      rw [Pi.add_apply, Pi.add_apply, Pi.single_eq_of_ne hkl, add_zero, Pi.add_apply]
    rw [holonomy_hypercubicPlaquette]
    simp only [h1 x i j hij.ne, h1 x j i hij.ne']
    rw [mul_assoc, ← mul_inv, mul_inv_cancel]

end Torus

/-! ### The gap -/

/-- **The gap of `SU(N)`, `N ≥ 2`, with quarks at fractional filling on the torus** `(ℤ/L)^d`. There
is an orthonormal basis of the states of a link, of eigenvectors of the electric energy, with the
following property for all `L ≥ 1`, `d`, all orders `r` of the vertices and all couplings `a`, `β`,
`t` and on-site energies `M` that do not change under the translation by one step in the direction
`ν`. A ground state on the gauge-invariant states with the gap `Δ > 0` has a definite number `Q` of
quarks. If `N L` does not divide `Q`, then `Δ ≤ 4 π² t₀ L^d / (N L²)`, where `t₀` bounds the hopping
amplitudes in the direction `ν`. -/
theorem exists_gap_le_torus_of_not_dvd {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ (L d : ℕ) [NeZero L] (ν : Fin d) (r : (Fin d → ZMod L) ↪ ℕ)
        {a : (Fin d → ZMod L) × Fin d → ℝ}
        {β : (Fin d → ZMod L) × {μν : Fin d × Fin d // μν.1 < μν.2} → ℂ}
        {t : (Fin d → ZMod L) × Fin d → ℂ} {M : (Fin d → ZMod L) → Finset (Fin N) → ℝ} {t₀ : ℝ},
        (∀ x i, a (x + Pi.single ν 1, i) = a (x, i)) →
        (∀ x p, β (x + Pi.single ν 1, p) = β (x, p)) →
        (∀ x i, t (x + Pi.single ν 1, i) = t (x, i)) →
        (∀ x, M (x + Pi.single ν 1) = M x) → 0 ≤ t₀ → (∀ x, ‖t (x, ν)‖ ≤ t₀) →
        ∀ {Ω : ConfigL2 (((Fin d → ZMod L) × Fin d) ⊕ (Fin d → ZMod L)) (κ × Finset (Fin N))}
          {E₀ Δ : ℝ}, 0 < Δ →
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis (Fin N)) (hypercubicTorus L d)
            (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
          (latticeEnergy ev a M)
          (∑ i, quarkTerm b (hypercubicTorus L d) (hypercubicSquares L d) β t r i) Ω E₀ Δ →
        ∃ Q, Ω ∈ numberSubspace κ (Fin d → ZMod L) ((Fin d → ZMod L) × Fin d) Finset.card Q ∧
          (¬N * L ∣ Q → Δ ≤ 4 * Real.pi ^ 2 * t₀ * L ^ d / (N * (L : ℝ) ^ 2)) := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hgap := hasLinkGap_specialUnitary hT
  obtain ⟨κ, b, ev, o, hb⟩ := exists_isLinkBasis μ continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup hT hgap
  have hC := hT.sum_mul_self_eq_fundamentalCasimir
  have hU := isUnitaryLink_linkU continuous_specialUnitaryHom
    specialUnitaryHom_mem_unitaryGroup μ hT hb.haarInner_eq hgap.pos hb.casimir_eq
      fun i j ↦ ⟨coeff_mem_casimirCutoff hC i j, coeffInv_mem_casimirCutoff hC i j⟩
  refine ⟨κ, b, ev, o, hb, ?_⟩
  intro L d _ ν r a β t M t₀ ha hβ ht hM ht0 ht₀ Ω E₀ Δ hΔ hΩ
  have hF := isFermionMatter_fock_lattice (V := Fin d → ZMod L) (D := specialUnitaryHom (Fin N))
    specialUnitaryHom_mem_unitaryGroup
  have hl := fun g ↦ (hb.isAdjoint_translations g).1
  have hr := fun g ↦ (hb.isAdjoint_translations g).2
  obtain ⟨Q, hQ⟩ := exists_mem_numberSubspace hF isNumberedMatter_fock hU hl hr hT hb.casimir_eq
    (hb.ev_nonneg hgap.pos) hb.finite r hΔ hΩ
  refine ⟨Q, hQ, fun hdvd ↦ ?_⟩
  obtain ⟨Z, ω, hZ, hω, hDZ⟩ := exists_center_specialUnitaryGroup_exp (Fin N)
  have h := (isRingDirection_hypercubicTorus (L := L) ν).gap_le_of_not_dvd (t₀ := t₀) hF
    isNumberedMatter_fock hU hl hr hT hb.casimir_eq (hb.ev_nonneg hgap.pos) hb.finite r
    (isLatticeSymmetry_hypercubicTorus (Pi.single ν 1)) (fun x ↦ by
      change (x + Pi.single ν 1 : Fin d → ZMod L) ν = x ν + 1
      rw [Pi.add_apply, Pi.single_eq_same]) (fun e ↦ by
      simp [directionLinks, hypercubicLinkTranslation]) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun e ↦ ha e.1 e.2) (fun p ↦ hβ p.1 p.2) (fun e ↦ ht e.1 e.2) hM hω hZ hDZ
    (fun _ ↦ charge_fock_of_smul_one hDZ) (fun e he ↦ by
      have h1 : e.2 = ν := (Finset.mem_filter.1 he).2
      rw [← h1] at ht₀
      exact ht₀ e.1) (by rwa [Fintype.card_fin]) (hΩ.inf_numberSubspace hQ) ht0
  rwa [card_directionLinks, Fintype.card_fin, Nat.cast_pow] at h

/-- **Two-dimensional `SU(N)` lattice gauge theory with staggered quarks at half filling.** On the
ring with `L` sites, for `N ≥ 2`, a uniform hopping amplitude `t` and a uniform electric coupling
`a`, both arbitrary, the gap above a ground state with `N L / 2` quarks is at most
`4 π² |t| / (N L)`. -/
theorem exists_gap_le_ring_halfFilling {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    [μ.IsOpenPosMeasure] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : ι → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) :
    ∃ (κ : Type) (b : Module.Basis κ ℂ (Space (specialUnitaryHom (Fin N)))) (ev : κ → ℝ) (o : κ),
      IsLinkBasis μ continuous_specialUnitaryHom specialUnitaryHom_mem_unitaryGroup T b ev o
        (fundamentalCasimir (Fin N)) ∧
      ∀ (L : ℕ) [NeZero L] (r : (Fin 1 → ZMod L) ↪ ℕ) (a : ℝ) (t : ℂ) {Q : ℕ}
        {Ω : ConfigL2 (((Fin 1 → ZMod L) × Fin 1) ⊕ (Fin 1 → ZMod L)) (κ × Finset (Fin N))}
        {E₀ Δ : ℝ}, 0 < Δ → 2 * Q = N * L →
        Ω ∈ numberSubspace κ (Fin 1 → ZMod L) ((Fin 1 → ZMod L) × Fin 1) Finset.card Q →
        IsGappedGroundStateOn
          (physicalSubspace b (FermionFock.basis (Fin N)) (hypercubicTorus L 1)
            (fun _ ↦ FermionFock.matter (specialUnitaryHom (Fin N))) o ∅)
          (latticeEnergy ev (fun _ ↦ a) fun _ _ ↦ 0)
          (∑ i, quarkTerm b (hypercubicTorus L 1) (hypercubicSquares L 1) 0 (fun _ ↦ t) r i)
          Ω E₀ Δ →
        Δ ≤ 4 * Real.pi ^ 2 * ‖t‖ / (N * L) := by
  obtain ⟨κ, b, ev, o, hb, h⟩ := exists_gap_le_torus_of_not_dvd hN μ hT
  refine ⟨κ, b, ev, o, hb, ?_⟩
  intro L _ r a t Q Ω E₀ Δ hΔ hQ hΩQ hΩ
  obtain ⟨Q', hQ', h1⟩ := h L 1 0 r (t₀ := ‖t‖) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (norm_nonneg t) (fun _ ↦ le_rfl) hΔ hΩ
  have h2 : Q' = Q := by
    by_contra h0
    refine one_ne_zero (α := ℝ) ?_
    rw [← hΩ.norm_eq_one, show Ω = 0 from lp.ext (funext fun k ↦ ?_), norm_zero]
    by_cases hk : totalNumber Finset.card k = Q
    · exact hQ' k fun h3 ↦ h0 (h3.symm.trans hk)
    · exact hΩQ k hk
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hNL : 0 < N * L := Nat.mul_pos (by omega) hL
  have h3 := h1 fun h0 ↦ by
    have h4 := Nat.le_of_dvd (by omega) h0
    omega
  refine h3.trans (le_of_eq ?_)
  have h5 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have h6 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  field_simp

end YangMills

end LGT

end
