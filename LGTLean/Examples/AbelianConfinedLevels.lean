/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianConfinedBoxDecay
import LGTLean.Examples.AbelianGapClosing
import LGTLean.Examples.AbelianStringTension
import LGTLean.Net.OrderedTraces

/-!
# One ground state above the critical coupling, in two fields

`H(a, b, J, h) = a Σ_e (1 - P_e) + b Σ_p (1 - Q_p) + J Σ_v (1 - R_v) + h Σ_e (1 - P'_e)` on all
functions of the configurations of the links of the `L × L` torus, for a finite abelian group `G`
(`LGT.AbelianFields.twoFieldOperator`).

* `LGT.AbelianFields.exists_confinedChargedTrace`: for `h = 0` and `a' ≤ a ≤ ρ a'` the traces of
  `e^{-u H}` at the times `u = L, 2 L, 3 L` are those of one level, if chains of bad cells decay in
  the dual quantum Potts model at the coupling `a'`.
* `LGT.AbelianFields.exists_oneLevel`: **then for every `J > 0` there are `h₀, g > 0` and `L₀` such
  that for all `a' ≤ a ≤ ρ a'`, `0 ≤ h ≤ h₀` and `L ≥ L₀` the operator `H` has one ground state and
  a gap of at least `g`** (`LGT.AbelianFields.HasOneLevel`).

*Proof.* At `h = 0` the states with flux, those with charges and all others above the ground state
have exponentially small traces (`LGT.SpaceTime.exists_invariant_traces`,
`LGT.AbelianFields.abs_chargedTrace_sub_le`). The mean of `P'_e` in the state `e^{-u H}` hardly
depends on `u ≥ L`, since the influence of the surface of a box decays exponentially
(`LGT.AbelianFields.exists_confinedCellDecay`). So the traces remain those of one level for small
`h` (`LGT.AbelianFields.matrixLevels_of_traces`).

**What is assumed.** The decay of the chains of bad cells is a hypothesis in this file. For groups
of large order it is `LGT.AbelianPotts.exists_badDecays`.
-/

open Finset Matrix Filter Topology
open scoped Matrix.Norms.Operator

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.AbelianFields

open AbelianDuality AbelianPotts GroupElement
open TwistedPotts (spaceTwists)
open SpaceTime (BadDecaysWith RejoinedAgree pottsMatrix globalSum)

variable {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]

/-! ### The traces without the second field -/

/-- **The gauge-invariant trace is that of one level.** -/
theorem exists_confinedSectorTrace {a' b C c ρ : ℝ} {R : ℕ} (hc : 0 < c) (ha' : 0 < a')
    (hb : 0 < b) (hρ : 1 ≤ ρ) (H : BadDecaysWith (Dual G) 2 (Fintype.card (Dual G)) a' b C c R)
    (HR : RejoinedAgree (Dual G) 2 a' b) : ∃ A c' : ℝ, 0 ≤ A ∧ 0 < c' ∧ ∃ L₀ : ℕ,
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ a ∈ Set.Icc a' (ρ * a'), ∃ E : ℝ, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        ((Fintype.card G : ℝ) ^ L ^ 2)⁻¹ * ((∑ g, gaugeMatrix (G := G) (L := L) g) *
          NormedSpace.exp ((k * L : ℝ) • groupMatrix G L a b)).trace ∈ Set.Icc
            (1 * Real.exp (k * L * E - A * L * Real.exp (-(c' * L))))
            (1 * Real.exp (k * L * E + A * L * Real.exp (-(c' * L)))) := by
  classical
  obtain ⟨A, c', hA, hc', M₀, h⟩ := SpaceTime.exists_invariant_traces (K := Dual G) le_rfl hc ha' hb
    hρ H HR
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hqD : (Fintype.card (Dual G) : ℝ) = q := by rw [card_dual]
  refine ⟨A + q ^ 3, c', by positivity, hc', M₀, fun L _ hL a ha ↦ ?_⟩
  have ha0 : 0 < a := ha'.trans_le ha.1
  obtain ⟨E, hE⟩ := h L hL a ha
  refine ⟨E, fun k hk1 hk3 ↦ ?_⟩
  obtain ⟨h1, h2, h3⟩ := hE k hk1 hk3
  rw [hqD] at h1 h2 h3
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le (n := L)
  set x := Real.exp (-(c' * L)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  rw [trace_gauge_eq_sum, ← hq, mul_sum, one_mul, one_mul,
    ← add_sum_erase _ _ (mem_univ (1 : Dual G × Dual G)), spaceTwists_eq_one.2 rfl]
  constructor
  · refine le_trans (Real.exp_le_exp.2 ?_) (h1.trans (le_add_of_nonneg_right (sum_nonneg
      fun γ _ ↦ mul_nonneg (inv_nonneg.2 hq0.le) ?_)))
    · have : 0 ≤ q ^ 3 * L * x := by positivity
      linarith
    · exact (SpaceTime.trace_exp_pottsMatrix_pos _ _ _ _).le.trans
        (SpaceTime.trace_le_trace_globalSum (d := 2) _ hb.le (by positivity))
  · set X := Real.exp (k * L * E + A * L * x) with hX
    have hX0 : 0 < X := Real.exp_pos _
    have h4 : ∑ γ ∈ univ.erase (1 : Dual G × Dual G), q⁻¹ * (globalSum 2 L (Dual G) *
        NormedSpace.exp ((k * L : ℝ) • pottsMatrix (spaceTwists γ) a b)).trace ≤
          q ^ 2 * (q * x * X) := by
      refine (sum_le_card_nsmul _ _ (q * x * X) fun γ hγ ↦ h3 _ fun h ↦ ne_of_mem_erase hγ
        (spaceTwists_eq_one.1 h)).trans ?_
      rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h5 : (Fintype.card (Dual G × Dual G) : ℝ) = q ^ 2 := by
        rw [Fintype.card_prod, Nat.cast_mul, hqD, sq]
      rw [← h5, ← card_univ]
      exact Nat.cast_le.2 (card_le_card (erase_subset _ _))
    have h5 := Real.add_one_le_exp (q ^ 3 * L * x)
    have h6 : q ^ 3 * x ≤ q ^ 3 * L * x := by
      have : q ^ 3 * 1 ≤ q ^ 3 * L := mul_le_mul_of_nonneg_left hL1 (by positivity)
      nlinarith
    calc _ ≤ X + q ^ 2 * (q * x * X) := add_le_add h2 h4
      _ = X * (q ^ 3 * x + 1) := by ring
      _ ≤ X * Real.exp (q ^ 3 * L * x) := mul_le_mul_of_nonneg_left (by linarith) hX0.le
      _ = _ := by rw [hX, ← Real.exp_add]; congr 1; ring

/-- **The traces on all functions are those of one level.** -/
theorem exists_confinedChargedTrace {a' b J C c ρ : ℝ} {R : ℕ} (hc : 0 < c) (ha' : 0 < a')
    (hb : 0 < b) (hJ : 0 < J) (hρ : 1 ≤ ρ)
    (H : BadDecaysWith (Dual G) 2 (Fintype.card (Dual G)) a' b C c R)
    (HR : RejoinedAgree (Dual G) 2 a' b) : ∃ A c' : ℝ, 0 ≤ A ∧ 0 < c' ∧ ∃ L₀ : ℕ,
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ a ∈ Set.Icc a' (ρ * a'), ∃ Λ : ℝ, ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        |∑ i, Real.exp (k * L * ((isHermitian_chargedMatrix (G := G) (L := L) a b J).eigenvalues i
          - Λ)) - ((1 : ℕ) : ℝ)| ≤
            ((1 : ℕ) : ℝ) * (Real.exp (A * L ^ 3 * Real.exp (-(c' * L))) - 1) := by
  obtain ⟨A, c₁, hA, hc₁, L₁, h⟩ := exists_confinedSectorTrace hc ha' hb hρ H HR
  obtain ⟨L₂, hL₂⟩ := Filter.eventually_atTop.1 (SpaceTime.eventually_mul_pow_le hJ 2 0)
  refine ⟨A + 2 * Fintype.card G, min c₁ J, by positivity, lt_min hc₁ hJ, max L₁ L₂,
    fun L _ hL a ha ↦ ?_⟩
  obtain ⟨E, hE⟩ := h L ((le_max_left _ _).trans hL) a ha
  have hsmall := hL₂ L ((le_max_right _ _).trans hL)
  simp only [pow_zero, mul_one, zero_mul, neg_zero, Real.exp_zero] at hsmall
  refine ⟨E + J * L ^ 2, fun k hk1 hk3 ↦ ?_⟩
  have h1 := abs_chargedTrace_sub_le (G := G) (L := L) (b := b) (ha'.le.trans ha.1) hJ one_pos
    (by linarith) hk1 (hE k hk1 hk3)
  rw [Nat.cast_one, one_mul]
  rw [one_mul] at h1
  exact h1.trans (sub_le_sub_right (Real.exp_le_exp.2 (charged_error_le hA (Nat.cast_nonneg _))) _)

/-! ### The levels in the second field -/

/-- One level from the eigenvalues of the matrix. -/
theorem hasOneLevel_of_matrix {L : ℕ} [NeZero L] {a b J h c g x₀ : ℝ} {i₀ : TorusLink L L → G}
    (hnear : x₀ - (isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues i₀ ≤ c - g)
    (hfar : ∀ i ≠ i₀,
      (isHermitian_fieldMatrix (G := G) (L := L) a b J h).eigenvalues i ≤ x₀ - c) :
    HasOneLevel G L a b J h g := by
  set hM := isHermitian_fieldMatrix (G := G) (L := L) a b J h with hMdef
  set K : ℝ := (2 * a + b + J + 2 * h) * L ^ 2 with hK
  refine ⟨K - hM.eigenvalues i₀, hM.complexEigenfunction i₀,
    hM.linearIndependent_complexEigenfunction.ne_zero i₀, ?_, fun φ hφ μ hμ ↦ ?_⟩
  · rw [twoFieldEnd_apply, twoFieldOperator_eq, hM.mulVec_complexEigenfunction, ← sub_smul,
      ← Complex.ofReal_sub]
  · have h1 : (fieldMatrix G L a b J h).map ((↑) : ℝ → ℂ) *ᵥ φ = ((K : ℂ) - μ) • φ := by
      rw [twoFieldEnd_apply, twoFieldOperator_eq] at hμ
      rw [sub_smul, ← hμ, sub_sub_cancel]
    obtain ⟨i, hi⟩ : ∃ i, hM.coefficient φ i ≠ 0 := by
      by_contra! h2
      exact hφ (funext fun U ↦ by rw [hM.eq_sum_coefficient φ U]; simp [h2])
    have h2 := hM.eigenvalue_eq_of_coefficient_ne_zero h1 hi
    have h3 : μ = ((K - hM.eigenvalues i : ℝ) : ℂ) := by
      push_cast
      rw [← h2]
      ring
    refine ⟨K - hM.eigenvalues i, h3, ?_⟩
    by_cases hall : ∀ j ∉ ({i₀} : Finset (TorusLink L L → G)), hM.coefficient φ j = 0
    · left
      have h4 := hM.mem_span_of_coefficient hall
      have h5 : (Set.range fun i : ({i₀} : Finset (TorusLink L L → G)) ↦
          hM.complexEigenfunction i) = {hM.complexEigenfunction i₀} := by
        ext f
        simp only [Set.mem_range, Subtype.exists, mem_singleton, Set.mem_singleton_iff]
        exact ⟨fun ⟨a, h, h'⟩ ↦ by rw [← h', h], fun h ↦ ⟨i₀, rfl, h.symm⟩⟩
      rwa [h5] at h4
    · right
      push Not at hall
      obtain ⟨j, hj, h4⟩ := hall
      have h5 := hM.eigenvalue_eq_of_coefficient_ne_zero h1 h4
      have h6 : hM.eigenvalues i = hM.eigenvalues j := by exact_mod_cast h2.symm.trans h5
      have h7 := hfar j fun h ↦ hj (mem_singleton.2 h)
      rw [h6]
      linarith

/-- **One ground state and a gap above the critical coupling, with a second field.** See the module
docstring. -/
theorem exists_oneLevel {a' b J C c ρ : ℝ} {R : ℕ} (hc : 0 < c) (ha' : 0 < a')
    (hb : 0 < b) (hJ : 0 < J) (hρ : 1 ≤ ρ)
    (H : BadDecaysWith (Dual G) 2 (Fintype.card (Dual G)) a' b C c R)
    (HR : RejoinedAgree (Dual G) 2 a' b) : ∃ h₀ g : ℝ, 0 < h₀ ∧ 0 < g ∧ ∃ L₀ : ℕ,
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ a ∈ Set.Icc a' (ρ * a'), ∀ h ∈ Set.Icc 0 h₀,
        HasOneLevel G L a b J h g := by
  obtain ⟨A₁, c₁, hA₁, hc₁, L₁, hest⟩ := exists_confinedChargedTrace hc ha' hb hJ hρ H HR
  obtain ⟨h₀, C', θ, hh₀, hC', hθ, hbox⟩ := exists_confinedCellDecay (B := Additive G) (C := C) ha'
    hb hJ hc
  have hcard : (Nat.card (Additive G) : ℝ) = Fintype.card (Dual G) := by
    rw [card_dual, Nat.card_eq_fintype_card, Fintype.card_additive]
  obtain ⟨C₂, c₂, hC₂, hc₂, L₂, hst⟩ := unitStability_of_box (G := G)
    (A := Set.Icc a' (ρ * a')) (fun a ha ↦ ha'.trans_le ha.1) hb hJ hh₀ hC' hθ
    (P := fun m ↦ CubicCells.CellDecay (Additive G) (m + 1) a' b C c)
    (Filter.Eventually.frequently (Eventually.mono H fun m hm ↦ ⟨R, fun M N _ _ hM hN k x ↦ by
      have h1 := hm M N hM hN k x
      rw [hcard]
      push_cast
      exact h1⟩)) fun m hm a ha s hs n i ↦ hbox (m + 1) hm a ha.1 s hs n i
  obtain ⟨c₃, hc₃, L₃, hlev⟩ := matrixLevels_of_traces le_rfl hh₀ hA₁ hC₂ hc₁ hc₂ hest hst
  obtain ⟨L₄, hL₄⟩ := Filter.eventually_atTop.1 (SpaceTime.eventually_mul_pow_le hc₃ (2 / c₃) 0)
  refine ⟨h₀, c₃ / 2, hh₀, by positivity, max L₃ L₄, fun L _ hL a ha h hh ↦ ?_⟩
  obtain ⟨x₀, S, hS, hnear, hfar, -⟩ := hlev L ((le_max_left _ _).trans hL) a ha h hh
  obtain ⟨i₀, rfl⟩ := card_eq_one.1 hS
  have hsmall := hL₄ L ((le_max_right _ _).trans hL)
  simp only [pow_zero, mul_one, zero_mul, neg_zero, Real.exp_zero] at hsmall
  rw [div_mul_eq_mul_div, div_le_one hc₃] at hsmall
  refine hasOneLevel_of_matrix (x₀ := x₀) (c := c₃) (i₀ := i₀) ?_ fun i hi ↦
    hfar i fun h ↦ hi (mem_singleton.1 h)
  have h1 := (abs_le.1 (hnear i₀ (mem_singleton_self _)).1).1
  linarith

end LGT.AbelianFields

end
