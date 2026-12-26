/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PureGaugeSpectrum
import LGTLean.Models.YangMills.CasimirEquality
import LGTLean.Models.YangMills.GlueballLevels

/-!
# The band of glueballs of `SU(N)` at strong coupling

The pure gauge theory with the gauge group `SU(N)`, `N ≥ 2`, on the hypercubic torus of period
`L ≥ 5` and dimension `D`, with the Hamiltonian

`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)`, `|β_p| ≤ θ ≤ x₀ a`,

on the gauge-invariant states, without a cutoff of the links. Let `C_F = (N² - 1)/(2N)`, and let
`m` be the number of the plaquettes, times two if `N ≥ 3`. Above the ground state with the energy
`E_0` there are `m` eigenvalues `E` with

`|E - E_0 - 4 a C_F| ≤ K (θ / a) 4 a C_F`,

with multiplicity, and all other states have at least the energy
`E_0 + (1 - K θ / a) a (4 C_F + g)` (`LGT.YangMills.exists_glueball_band`). The numbers `x₀`,
`g > 0` and `K` depend on `N` and `D` only, not on the volume, and `K x₀ (4 C_F + g) ≤ g / 4`. So
the band lies below `E_0 + a (4 C_F + g / 4)`, and the energies above it are at least
`E_0 + a (4 C_F + 3 g / 4)`: the band is isolated, uniformly in the volume.

At `θ = 0` the states of the band are those with the flux of the fundamental representation around
one plaquette, in one of its two orientations; for `N = 2` the orientations are the same. So the
number of the states is that of one particle that can be at every plaquette. This is a statement on
the eigenvalues in a finite volume: it is not shown that the states of the band are localized
excitations that move, there is no dispersion relation, and for `D ≤ 1` the band is empty. The
coupling is strong, and there is no statement on the continuum limit.
-/

open Finset Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.RepFunctions
open scoped InnerProductSpace lp

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- There is a gap above the least Casimir number. -/
theorem exists_gap_above_least {X : Type*} {C : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hfin : ∀ r, {k | C k ≤ r}.Finite) : ∃ g : ℝ, 0 < g ∧ g ≤ c ∧ ∀ k, c < C k → c + g ≤ C k := by
  classical
  set F := (hfin (2 * c)).toFinset.filter fun k ↦ c < C k with hF
  rcases F.eq_empty_or_nonempty with h0 | h0
  · refine ⟨c, hc, le_rfl, fun k hk ↦ ?_⟩
    by_contra h
    have h1 : k ∈ F := Finset.mem_filter.2 ⟨(hfin (2 * c)).mem_toFinset.2
      (show C k ≤ 2 * c by linarith), hk⟩
    rw [h0] at h1
    exact absurd h1 (Finset.notMem_empty k)
  · obtain ⟨k₀, hk₀, hmin⟩ := F.exists_min_image C h0
    have h1 := Finset.mem_filter.1 hk₀
    have h2 : C k₀ ≤ 2 * c := (hfin (2 * c)).mem_toFinset.1 h1.1
    refine ⟨C k₀ - c, sub_pos.2 h1.2, by linarith, fun k hk ↦ ?_⟩
    by_cases h3 : C k ≤ 2 * c
    · linarith [hmin k (Finset.mem_filter.2 ⟨(hfin (2 * c)).mem_toFinset.2 h3, hk⟩)]
    · linarith

/-- **The band of glueballs of `SU(N)` at strong coupling.** There is an orthonormal basis `b` of
the functions of a link, the matrix elements of the irreducible representations `J` with the
electric energies `C(J)`, and there are `x₀, g > 0` and `K ≥ 0` that depend on `N` and `D` only,
with `K x₀ (4 C_F + g) ≤ g / 4` and the following property.
On the hypercubic torus of period `L ≥ 5` and dimension `D` let `0 < a`,
`|β_p| ≤ θ ≤ x₀ a`, and let `m` be the number of the plaquettes, times two if `N ≠ 2`. Then
`H = a Σ_e E_e² + Σ_p (β_p tr U_p + h.c.)` has `m + 1` orthonormal gauge-invariant eigenvectors
`Ψ_0, …, Ψ_m` with eigenvalues `E_0, …, E_m` such that

* `|E_i - E_0 - 4 a C_F| ≤ K (θ / a) 4 a C_F` for `1 ≤ i ≤ m`;
* the energy of the gauge-invariant states orthogonal to all `Ψ_i` is at least
  `E_0 + (1 - K θ / a) a (4 C_F + g)`. -/
theorem exists_glueball_band {N : ℕ} (hN : 2 ≤ N)
    [MeasurableSpace (specialUnitaryGroup (Fin N) ℂ)] [BorelSpace (specialUnitaryGroup (Fin N) ℂ)]
    (μ : Measure (specialUnitaryGroup (Fin N) ℂ)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
    {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)]
    (R : IrrepFamily (specialUnitaryGroup (Fin N) ℂ) d) {κ : Type*} [Fintype κ] [DecidableEq κ]
    {T : κ → lieAlgebra (specialUnitaryHom (Fin N))} (hT : IsColourBasis T) (D : ℕ) :
    ∃ (b : Module.Basis (Σ J, d J × d J) ℂ (Space (specialUnitaryHom (Fin N)))) (C : ι → ℝ)
      (o : Σ J, d J × d J) (hb : IsLinkBasis μ continuous_specialUnitaryHom
        specialUnitaryHom_mem_unitaryGroup T b (fun k ↦ C k.1) o (fundamentalCasimir (Fin N))),
      IsIrrepBasis R b ∧ ∃ x₀ K g : ℝ, 0 < x₀ ∧ 0 ≤ K ∧ 0 < g ∧
      K * x₀ * (4 * fundamentalCasimir (Fin N) + g) ≤ g / 4 ∧
      ∀ {L : ℕ} [NeZero L] {β : PlaquetteIndex L D → ℂ} {a θ : ℝ} {m : ℕ}, 5 ≤ L → 0 < a → 0 ≤ θ →
        θ ≤ x₀ * a → (∀ p, ‖β p‖ ≤ θ) →
        m = Fintype.card (PlaquetteIndex L D) * (if N = 2 then 1 else 2) →
        ∃ (Ψ : Fin (m + 1) → ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J))
          (E : Fin (m + 1) → ℝ), (∀ i, Ψ i ∈ invariantLinks b (hypercubicTorus L D)) ∧
          Orthonormal ℂ Ψ ∧
          (∀ i x, ((∑ e, a * C (x e).1 : ℝ) : ℂ) * Ψ i x +
            (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) (Ψ i) x =
              E i * Ψ i x) ∧
          (∀ i, i ≠ 0 → |E i - E 0 - 4 * a * fundamentalCasimir (Fin N)| ≤
            K * (θ / a) * (4 * a * fundamentalCasimir (Fin N))) ∧
          ∀ w ∈ invariantLinks b (hypercubicTorus L D),
            ∀ z : ConfigL2 ((Fin D → ZMod L) × Fin D) (Σ J, d J × d J),
            (∀ x, z x = ((∑ e, a * C (x e).1 : ℝ) : ℂ) * w x +
              (∑ p, hb.magneticOperator (β p) (hypercubicSquares L D p).2.steps) w x) →
            (∀ i, ⟪Ψ i, w⟫_ℂ = 0) →
              (E 0 + (1 - K * (θ / a)) * (a * (4 * fundamentalCasimir (Fin N) + g))) * ‖w‖ ^ 2 ≤
                (⟪w, z⟫_ℂ).re := by
  have : NeZero N := ⟨by omega⟩
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 hN
  have hU := specialUnitaryHom_mem_unitaryGroup (n := Fin N)
  have hD := isIrreducible_specialUnitaryHom (N := N)
  have hcF := (hasLinkGap_specialUnitary hT).pos
  obtain ⟨b, C, o, hb, hR, x₀, K, hx₀, hK, hKx, H⟩ :=
    exists_spectrum_specialUnitary hN μ R hT (2 * (D - 1))
  -- the fundamental representation and its conjugate
  obtain ⟨A, ⟨φ⟩⟩ := R.complete N _ continuous_specialUnitaryHom hU hD
  obtain ⟨A', ⟨φ'⟩⟩ := R.complete N (conjRep (specialUnitaryHom (Fin N)))
    (continuous_matrix fun i j ↦ continuous_star.comp
      (continuous_specialUnitaryHom.matrix_elem i j))
    (conjRep_mem_unitaryGroup hU) (isIrreducible_conjRep hU hD)
  have hCA : C A = fundamentalCasimir (Fin N) := by
    obtain ⟨i⟩ := nonempty_index R A
    have h1 := casimir_eq_of_equiv hT.sum_mul_self_eq_fundamentalCasimir hR φ i i
    rw [hb.casimir_eq] at h1
    exact_mod_cast smul_left_injective ℂ (b.ne_zero ⟨A, i, i⟩) h1
  have hCA' : C A' = fundamentalCasimir (Fin N) := by
    obtain ⟨i⟩ := nonempty_index R A'
    have h1 := casimir_eq_of_conjRep_equiv hT.sum_mul_self_eq_fundamentalCasimir hU hR φ' i i
    rw [hb.casimir_eq] at h1
    exact_mod_cast smul_left_injective ℂ (b.ne_zero ⟨A', i, i⟩) h1
  have hconj : IsConjugate R A A' := by
    obtain ⟨χ⟩ := nonempty_equiv_conjRep hU (R.unitary A) hD (R.irreducible A) ⟨φ⟩
    exact ⟨χ.symm.trans φ'⟩
  have hO := isTrivialIrrep_of_eq_algebraMap hR hb.vacuum
  obtain ⟨g, hg0, hgc, hg⟩ := exists_gap_above_least hcF hb.finite
  have hgap : ∀ J, C J < fundamentalCasimir (Fin N) + g → J = o.1 ∨ J = A ∨ J = A' := fun J hJ ↦ by
    obtain ⟨i⟩ := nonempty_index R J
    by_cases h0 : (⟨J, i, i⟩ : Σ J, d J × d J) = o
    · exact .inl (congrArg Sigma.fst h0)
    refine .inr (eq_or_eq_of_casimir_eq μ hN hR hT hb.casimir_eq φ φ' ?_)
    refine le_antisymm (not_lt.1 fun h1 ↦ ?_) (hb.le_ev _ h0)
    exact absurd (hg ⟨J, i, i⟩ h1) (not_le.2 hJ)
  -- the number of the orientations
  have hcard : ∀ [DecidableEq ι], ({A, A'} : Finset ι).card = if N = 2 then 1 else 2 := by
    intro _
    obtain ⟨z₀, hz₀, hz⟩ := exists_centre_rootN (N := N)
    have h1 := centre_conjugate hR φ' hz₀ hz
    split_ifs with h2
    · subst h2
      have h3 : (rootN 2)⁻¹ = rootN 2 := by
        have h4 : rootN 2 ^ 2 = 1 := isPrimitiveRoot_rootN.pow_eq_one
        exact inv_eq_of_mul_eq_one_left (by rw [← sq, h4])
      rw [h3] at h1
      rw [eq_fundamental_of_casimir_eq hN hR hT hb.casimir_eq φ hCA' hz₀ h1]
      simp
    · refine Finset.card_pair fun h3 ↦ h2 ?_
      have h4 : R.rep A z₀ = rootN N • 1 := by
        obtain ⟨i⟩ := nonempty_index R A
        obtain ⟨F, hF0, hF⟩ := exists_mul_eq_of_equiv ⟨φ⟩
        obtain ⟨ζ, hζ, -⟩ := exists_centre_scalar hR hz A
        have h5 := hF z₀
        rw [hζ, hz₀, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one] at h5
        rw [hζ, smul_left_injective ℂ hF0 h5]
      obtain ⟨i⟩ := nonempty_index R A'
      rw [h3, h1] at h4
      have h5 := congrFun (congrFun h4 i) i
      rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, smul_eq_mul,
        mul_one, mul_one] at h5
      have h6 : rootN N ^ 2 = 1 := by
        calc rootN N ^ 2 = (rootN N)⁻¹ * rootN N := by rw [sq, h5]
          _ = 1 := inv_mul_cancel₀ rootN_ne_zero
      exact le_antisymm (Nat.le_of_dvd two_pos (isPrimitiveRoot_rootN.dvd_of_pow_eq_one _ h6)) hN
  set q : ℝ := 4 * fundamentalCasimir (Fin N) + g with hq
  have hq0 : 0 < q := by positivity
  refine ⟨b, C, o, hb, hR, min x₀ (g / (4 * (K + 1) * q)), K, g, lt_min hx₀ (by positivity), hK,
    hg0, ?_, ?_⟩
  · calc K * min x₀ (g / (4 * (K + 1) * q)) * q ≤ (K + 1) * (g / (4 * (K + 1) * q)) * q := by
          gcongr
          · linarith
          · exact min_le_right _ _
      _ = g / 4 := by field_simp
  intro L _ β a θ m hL ha hθ hθx' hβ hm
  have hθx : θ ≤ x₀ * a := hθx'.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ha.le)
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  have h4 : ∀ p, (hypercubicSquares L D p).2.steps.length = 4 := fun p ↦ by
    simp [hypercubicSquares, hypercubicPlaquette, Lattice.Path.steps, Lattice.Path.length_steps,
      Lattice.Path.length]
  obtain ⟨hne, h0, hband, habove⟩ := electric_levels_torus hL hb hR hO hconj hcF hgc hgap hg0 hCA
    hCA' ha (m := m) (by rw [hcard, hm])
  obtain ⟨-, Ψ, hΨK, hΨ, hΨE, hΨg⟩ := H h4 (fun e ↦ card_filter_mem_links_hypercubicSquares_le e)
    ha hθ hθx hβ m (hne m le_rfl)
  have hKθ : K * (θ / a) ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left ((div_le_iff₀ ha).2 hθx) hK).trans hKx
  refine ⟨Ψ, _, hΨK, hΨ, hΨE, fun i hi ↦ ?_, fun w hw z hz hwΨ ↦ ?_⟩
  · have h1 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.2 fun h ↦ hi (Fin.ext h)
    have h2 : (i : ℕ) ≤ m := Nat.lt_succ_iff.1 i.isLt
    have h3 := (H h4 (fun e ↦ card_filter_mem_links_hypercubicSquares_le e) ha hθ hθx hβ i
      (hne i h2)).1
    rw [hband i h1 h2] at h3
    exact h3
  · by_cases hw0 : w = 0
    · rw [hw0]; simp
    have h1 := levelBounds_nonempty_of_eigen hΨK hΨ hΨE hw hw0 hwΨ hz
    have h2 := (abs_le.1 (H h4 (fun e ↦ card_filter_mem_links_hypercubicSquares_le e) ha hθ hθx hβ
      (m + 1) h1).1).1
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (hΨg w hw hwΨ z hz)
    have h3 := mul_le_mul_of_nonneg_left (habove h1) (by linarith : 0 ≤ 1 - K * (θ / a))
    change level _ _ _ 0 + _ ≤ _
    linarith

end YangMills

end LGT

end
