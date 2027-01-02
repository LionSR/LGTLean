/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.ThermalMoments
import LGTLean.Net.GappedVacua
import LGTLean.Examples.Z2Square.StableLocalOrder

/-!
# Four low levels of the toric code, uniformly in a rectangle of fields

Let `H(κ, s) = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - s Σ_e Z_e`, with `b = -2β > 0` and
`J > 0`, be the Hamiltonian of the toric code in two fields on the states of the links of the
`L × L` torus; its matrix is `-LGT.Z2.fieldMatrix` up to a constant. Let `κ₀ > 0`, and let the
finite criterion for the exponential decay of the correlations of the dual Ising model hold at
`(κ₀, β)` (`LGT.GroupElement.HasFiniteCriterion`), which is the case below the critical point of the
`ℤ₂` gauge theory. We prove that there are `h₀ > 0`, `c > 0` and `L₀` such that for all `L ≥ L₀` and
all

`0 ≤ κ ≤ κ₀`, `0 ≤ s ≤ h₀`,

the four lowest energies lie in an interval of length `e^{-cL}`, and all others are higher by at
least `c - e^{-cL}`. The constants do not depend on the fields, and the axes `κ = 0` and `s = 0`
are included.

At the origin the statement follows from the traces of `e^{-uH}` for `u = L, 2L, 3L`
(`LGT.Z2.exists_trace_estimate`). Along a straight segment from the origin these traces change
little, since the correlation of each single link at two distant times is exponentially small
(`LGT.Z2.exists_hasCellCovariance`, `LGT.TraceSpectrum.abs_thermalVariation_le`). Only the
criterion at `κ₀` is used.

## Main results

* `LGT.Z2.exists_uniformMatrixLevels_of_criterion`: the levels of the matrix.
* `LGT.Z2.exists_uniformRectangle_of_criterion`: four orthonormal states.
* `LGT.Z2.exists_uniformGappedVacua_of_criterion`: the inequalities of quadratic forms.
-/

open Matrix Finset
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.Z2

open GroupElement Ising TraceSpectrum

variable {L : ℕ} [NeZero L]

local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝒞" => ℰ → ℤˣ

private theorem fieldMatrix_decomposition (κ b J s : ℝ) :
    fieldMatrix L κ b J s = chargedMatrix 0 b J +
      κ • (∑ e : ℰ, localMatrix ∅ {e}) + s • (∑ e : ℰ, localMatrix {e} ∅) -
        (κ * Fintype.card ℰ) • (1 : Matrix 𝒞 𝒞 ℝ) := by
  have hx (e : ℰ) : localMatrix ∅ {e} = flipMatrix (Pi.mulSingle e (-1)) := by
    rw [localMatrix, signProduct_empty, diagonal_one, one_mul, ← prod_mulSingle_eq_flipOn,
      prod_singleton]
  have hz (e : ℰ) : localMatrix {e} ∅ = linkZMatrix e := by
    simp [localMatrix, flipOn_empty, signProduct, linkZMatrix]
  have hc (x : ℝ) := chargedMatrix_add_eq (L := L) x b J 0
  simp only [zero_smul, add_zero, flipPart] at hc
  simp only [fieldMatrix, hx, hz, hc]
  module

private theorem abs_thermalVariation_field_le {κ b J s r x z : ℝ} {k : ℕ}
    (hκ : 0 ≤ κ) (hs : 0 ≤ s) (hr : 0 ≤ r) (hk : 1 ≤ k)
    (h : ∀ (v : ZMod L × ZMod L) (G F : Finset ℰ), (∀ e ∈ G ∪ F, InSquare v 1 e) →
      twoTimeVariance x b J L z (localMatrix G F) ≤ r ^ 2) :
    |thermalVariation (fieldMatrix L x b J z) (2 * L) k
      (fieldMatrix L κ b J s - chargedMatrix 0 b J)| ≤ (κ + s) * (2 * L ^ 2 * r) := by
  let V := thermalVariation (fieldMatrix L x b J z) (2 * L) k
  have hM := isHermitian_fieldMatrix (L := L) x b J z
  have h₁ : V 1 = 0 := thermalVariation_one hM _ _
  have hev (e : ℰ) : InSquare e.1 1 e := ⟨0, 0, by decide, by decide, by simp⟩
  have hsum (O : ℰ → Matrix 𝒞 𝒞 ℝ)
      (ho : ∀ e, twoTimeVariance x b J L z (O e) ≤ r ^ 2) :
      |V (∑ e, O e)| ≤ 2 * L ^ 2 * r := by
    rw [map_sum]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
      (g := fun _ ↦ r) (fun e _ ↦ abs_thermalVariation_le hM (O e) hk hr (ho e))).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_prod,
      ZMod.card, Fintype.card_bool]
    push_cast
    ring
  have hx := hsum (fun e ↦ localMatrix ∅ {e}) fun e ↦
    h e.1 _ _ (by simpa using hev e)
  have hz := hsum (fun e ↦ localMatrix {e} ∅) fun e ↦
    h e.1 _ _ (by simpa using hev e)
  change |V _| ≤ _
  rw [fieldMatrix_decomposition]
  simp only [map_sub, map_add, map_smul, h₁, mul_zero, sub_zero, smul_eq_mul]
  rw [show ∀ a b c : ℝ, a + b + c - a = b + c by intros; ring, add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hκ]
    exact mul_le_mul_of_nonneg_left hx hκ
  · rw [abs_mul, abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left hz hs

private theorem abs_thermalMoment_field_sub_le {κ b J s r κ₀ h₀ : ℝ} {k : ℕ}
    (hκ : κ ∈ Set.Icc 0 κ₀) (hs : s ∈ Set.Icc 0 h₀) (hr : 0 ≤ r)
    (hk : 1 ≤ k) (hk' : k ≤ 3)
    (h : ∀ x ∈ Set.Icc 0 κ₀, ∀ z ∈ Set.Icc 0 h₀, ∀ (v : ZMod L × ZMod L) (G F : Finset ℰ),
      (∀ e ∈ G ∪ F, InSquare v 1 e) → twoTimeVariance x b J L z (localMatrix G F) ≤ r ^ 2) :
    |4 ^ k * thermalMoment (fieldMatrix L κ b J s) (2 * L) k -
      4 ^ k * thermalMoment (chargedMatrix (L := L) 0 b J) (2 * L) k| ≤
        768 * (κ₀ + h₀) * L ^ 3 * r := by
  let A := chargedMatrix (L := L) 0 b J
  let B := fieldMatrix L κ b J s - A
  have hA : A.IsHermitian := isHermitian_chargedMatrix 0 b J
  have hB : B.IsHermitian := (isHermitian_fieldMatrix κ b J s).sub hA
  have hseg (t : ℝ) : A + t • B = fieldMatrix L (t * κ) b J (t * s) := by
    unfold B A
    rw [fieldMatrix_decomposition, fieldMatrix_decomposition]
    module
  have hvar (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
      |thermalVariation (A + t • B) (2 * L) k B| ≤ (κ + s) * (2 * L ^ 2 * r) := by
    rw [hseg]
    have hx : t * κ ∈ Set.Icc 0 κ₀ :=
      ⟨mul_nonneg ht.1 hκ.1, (mul_le_of_le_one_left hκ.1 ht.2).trans hκ.2⟩
    have hz : t * s ∈ Set.Icc 0 h₀ :=
      ⟨mul_nonneg ht.1 hs.1, (mul_le_of_le_one_left hs.1 ht.2).trans hs.2⟩
    exact abs_thermalVariation_field_le hκ.1 hs.1 hr hk (h _ hx _ hz)
  -- The factor 768 comes from 4^k ≤ 64, k ≤ 3, time 2L and 2L² links.
  have hdiff := abs_thermalMoment_sub_le hA hB (by positivity) hvar
  rw [show A + B = fieldMatrix L κ b J s by unfold B; abel] at hdiff
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (4 : ℝ) ^ k)]
  refine (mul_le_mul_of_nonneg_left hdiff (by positivity)).trans ?_
  have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk'
  have hκ0 := hκ.1
  have hs0 := hs.1
  have hκ' := hκ.2
  have hs' := hs.2
  calc
    _ ≤ 4 ^ 3 * (3 * (2 * L) * ((κ₀ + h₀) * (2 * L ^ 2 * r))) := by gcongr; norm_num
    _ = _ := by ring

private theorem abs_initial_moment_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {T Λ η q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hη : 0 ≤ η) (hη' : η ≤ (1 / 20000000) ^ 2 / 8 * (q ^ 2) ^ 2)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
      |∑ i, Real.exp (j * T * (hM.eigenvalues i - Λ)) - (4 : ℕ)| ≤ 4 * (Real.exp η - 1))
    {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 3) :
    |4 ^ k * thermalMoment M (2 * T) k - 4| ≤ 1 / 1000 * q ^ 2 := by
  -- The normalization estimate at rank four costs a factor 12 * 6^4 < 20000.
  have hq2 := pow_le_one₀ (n := 2) hq hq'
  have hq4 := pow_le_one₀ (n := 2) (sq_nonneg q) hq2
  have he := Real.abs_exp_sub_one_le (x := η) (by rw [abs_of_nonneg hη]; linarith)
  rw [abs_of_nonneg hη] at he
  have h₀ (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3) :
      |∑ i, Real.exp (j * T * (hM.eigenvalues i - Λ)) - 4| ≤
        (1 / 20000000 * q ^ 2) ^ 2 := by
    have hh := h j hj hj'
    push_cast at hh
    rw [mul_pow]
    linarith [(abs_le.mp he).2]
  refine (abs_thermalMoment_double_le hM (by norm_num) (by positivity)
    (by linarith) h₀ hk hk').trans ?_
  linarith [sq_nonneg q]

private theorem matrix_levels_of_moments {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {T c : ℝ}
    (hT : 1 ≤ T) (hc : 0 < c)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      |4 ^ k * thermalMoment M (2 * T) k - 4| ≤ 1 / 400 * Real.exp (-(c * T)) ^ 2) :
    ∃ (E₀ : ℝ) (S : Finset ι), S.card = 4 ∧
      (∀ i ∈ S, E₀ ≤ -hM.eigenvalues i ∧
        -hM.eigenvalues i ≤ E₀ + Real.exp (-(c * T))) ∧
      ∀ i ∉ S, E₀ + c ≤ -hM.eigenvalues i := by
  let Z := (NormedSpace.exp ((2 * T) • M)).trace
  -- The rescaled Gibbs weights 4 pᵢ have sum four. Those outside the four
  -- largest are at most q², giving a separation c from the lower edge.
  let Λ := Real.log (Z / 4)
  let q := Real.exp (-(c * T))
  have hZ : 0 < Z := (hM.smul (IsSelfAdjoint.all (2 * T))).trace_exp_pos
  have hT0 : 0 < T := by linarith
  have hq : 0 < q := Real.exp_pos _
  have hq' : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hp (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) :
      |∑ i, Real.exp (2 * T * hM.eigenvalues i - Λ) ^ k - (4 : ℕ)| ≤ 1 / 400 * q ^ 2 := by
    have he (i) : Real.exp (2 * T * hM.eigenvalues i - Λ) =
        4 * (Real.exp (2 * T * hM.eigenvalues i) / Z) := by
      rw [Real.exp_sub, Real.exp_log (by positivity : 0 < Z / 4)]
      field_simp
    simp only [he, Z, mul_pow, ← mul_sum, ← thermalMoment_eq_sum hM, Nat.cast_ofNat]
    exact h k hk hk'
  obtain ⟨S, hcard, hnear, hfar⟩ := exists_card_eq_of_powerSums
    (fun _ ↦ (Real.exp_pos _).le) (by linarith [pow_le_one₀ (n := 2) hq.le hq']) hp
  refine ⟨-Λ / (2 * T) - q / 2, S, hcard, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · have hsmall : |1 - Real.exp (2 * T * hM.eigenvalues i - Λ)| ≤ q / 2 := by
      refine abs_le_of_sq_le_sq ?_ (by positivity)
      nlinarith [hnear i hi, sq_nonneg q]
    have he := abs_le.mp (SpaceTime.abs_le_of_abs_one_sub_exp (by linarith) hsmall)
    change _ ∧ -hM.eigenvalues i ≤ -Λ / (2 * T) - q / 2 + q
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < 2 * T),
      ← sub_le_iff_le_add, le_sub_iff_add_le, le_div_iff₀ (by positivity : 0 < 2 * T)]
    constructor <;> nlinarith
  · have hf : Real.exp (2 * T * hM.eigenvalues i - Λ) ≤ Real.exp (-(2 * c * T)) := by
      refine (hfar i hi).trans ?_
      rw [show Real.exp (-(2 * c * T)) = q ^ 2 by
        unfold q
        rw [sq, ← Real.exp_add]
        congr 1
        ring]
      linarith [sq_nonneg q]
    have hgap := Real.exp_le_exp.mp hf
    rw [← le_sub_iff_add_le, sub_le_iff_le_add, div_le_iff₀ (by positivity : 0 < 2 * T)]
    nlinarith

/-- Let the finite criterion hold at `(κ₀, β)`, `κ₀ > 0`, `β < 0`, and let `J > 0`. There are
`h₀, c > 0` such that for all large `L` and all `0 ≤ κ ≤ κ₀`, `0 ≤ s ≤ h₀` exactly four
eigenvalues of `-fieldMatrix` lie in an interval `[E₀, E₀ + e^{-cL}]`, and all others are at least
`E₀ + c`. -/
theorem exists_uniformMatrixLevels_of_criterion {κ₀ β J : ℝ} (hκ₀ : 0 < κ₀)
    (hβ : β < 0) (hJ : 0 < J) (h : HasFiniteCriterion κ₀ β) :
    ∃ h₀ > 0, ∃ c > 0, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ κ ∈ Set.Icc 0 κ₀, ∀ s ∈ Set.Icc 0 h₀,
        ∃ (E₀ : ℝ) (S : Finset ((ZMod L × ZMod L) × Bool → ℤˣ)), S.card = 4 ∧
        (∀ i ∈ S, E₀ ≤ -(isHermitian_fieldMatrix κ (-(2 * β)) J s).eigenvalues i ∧
          -(isHermitian_fieldMatrix κ (-(2 * β)) J s).eigenvalues i ≤
            E₀ + Real.exp (-(c * L))) ∧
        ∀ i ∉ S, E₀ + c ≤ -(isHermitian_fieldMatrix κ (-(2 * β)) J s).eigenvalues i := by
  let b := -(2 * β)
  have hb : 0 ≤ b := by unfold b; linarith
  obtain ⟨h₀, hh₀, hcov⟩ := exists_hasCellCovariance hκ₀.le hβ hJ h
  obtain ⟨C, c₂, hC, hc₂, L₂, hvar⟩ := twoTimeVariance_le hκ₀ hb hJ.le hh₀ hcov 1
  obtain ⟨A, c₁, hA, hc₁, L₁, htrace⟩ := exists_trace_estimate le_rfl hβ hJ
    (hasFiniteCriterion_mono le_rfl hκ₀.le hβ h)
  let d := min c₁ c₂
  have hd : 0 < d := lt_min hc₁ hc₂
  have hd₁ : d ≤ c₁ := min_le_left _ _
  have hd₂ : d ≤ c₂ := min_le_right _ _
  -- Take L large enough to assign each of the initial and transport errors
  -- a bound of q² / 1000, where q = exp(-d L/8).
  obtain ⟨L₃, hsmall⟩ := exists_pow_mul_exp_le A hd (ν := (1 / 20000000) ^ 2 / 8)
    (by norm_num)
  obtain ⟨L₄, hchange⟩ := exists_pow_mul_exp_le (768 * (κ₀ + h₀) * Real.sqrt C) (half_pos hd)
    (ν := 1 / 1000) (by norm_num)
  refine ⟨h₀, hh₀, d / 8, by positivity, max (max L₁ L₂) (max L₃ L₄),
    fun L _ hL κ hκ s hs ↦ ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨⟨hL₁, hL₂⟩, hL₃, hL₄⟩ := hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le (n := L)
  let q := Real.exp (-(d / 8 * L))
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hq' : q ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hq2 : Real.exp (-(d / 2 / 2 * L)) = q ^ 2 := by
    unfold q
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hq4 : Real.exp (-(d / 2 * L)) = (q ^ 2) ^ 2 := by
    rw [← hq2, sq, ← Real.exp_add]
    congr 1
    ring
  obtain ⟨Λ, hΛ⟩ := htrace L hL₁
  have hη : A * L ^ 3 * Real.exp (-(c₁ * L)) ≤ (1 / 20000000) ^ 2 / 8 * (q ^ 2) ^ 2 := by
    rw [← hq4]
    exact le_trans (by gcongr) (hsmall L hL₃)
  let r := Real.sqrt C * Real.exp (-(d / 2 * L))
  have hr : 0 ≤ r := by unfold r; positivity
  have hr' : C * Real.exp (-(c₂ * L)) ≤ r ^ 2 := by
    unfold r
    rw [mul_pow, Real.sq_sqrt hC, sq, ← Real.exp_add,
      show -(d / 2 * L) + -(d / 2 * L) = -(d * L) by ring]
    gcongr
  have hr'' : 768 * (κ₀ + h₀) * L ^ 3 * r ≤ 1 / 1000 * q ^ 2 := by
    rw [← hq2]
    exact le_trans (le_of_eq (by unfold r; ring)) (hchange L hL₄)
  refine matrix_levels_of_moments (isHermitian_fieldMatrix (L := L) κ b J s) hL1
    (by positivity) fun k hk hk' ↦ ?_
  have h₁ := abs_initial_moment_le (isHermitian_chargedMatrix (L := L) 0 b J)
    hq hq' (by positivity) hη hΛ hk hk'
  have h₂ := abs_thermalMoment_field_sub_le (L := L) (b := b) (J := J) hκ hs hr hk hk'
    (fun x hx z hz v G F hGF ↦ (hvar L hL₂ x hx z hz v G F hGF).trans hr')
  refine (abs_sub_le _ (4 ^ k * thermalMoment (chargedMatrix (L := L) 0 b J) (2 * L) k)
    _).trans ((add_le_add (h₂.trans hr'') h₁).trans ?_)
  change _ ≤ 1 / 400 * q ^ 2
  linarith [sq_nonneg q]

/-- Under the same hypotheses there are, for all large `L` and all fields with `0 ≤ κ ≤ κ₀` and
`0 ≤ s ≤ h₀`, four orthonormal eigenstates of the toric code in two fields with energies within
`e^{-cL}` of a number `E₀`, and all eigenvectors outside of their span have an energy of at least
`E₀ + c`. The constant `c` does not depend on the fields, which may be zero. -/
theorem exists_uniformRectangle_of_criterion {κ₀ β J : ℝ} (hκ₀ : 0 < κ₀)
    (hβ : β < 0) (hJ : 0 < J) (h : HasFiniteCriterion κ₀ β) :
    ∃ h₀ > 0, ∃ c > 0, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ κ ∈ Set.Icc 0 κ₀, ∀ s ∈ Set.Icc 0 h₀,
        ∃ ψ : Fin 4 → StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool),
          IsLowStates L κ (-(2 * β)) J s 1 c c ψ := by
  classical
  obtain ⟨h₀, hh₀, c, hc, L₀, H⟩ := exists_uniformMatrixLevels_of_criterion hκ₀ hβ hJ h
  refine ⟨h₀, hh₀, c, hc, L₀, fun L _ hL κ hκ s hs ↦ ?_⟩
  obtain ⟨E₀, S, hcard, hnear, hfar⟩ := H L hL κ hκ s hs
  obtain ⟨Ψ, hΨ⟩ := exists_eigenstates (L := L) κ (-(2 * β)) J s
  let σ : Fin 4 ≃ S := (S.equivFinOfCardEq hcard).symm
  refine ⟨fun i ↦ Ψ (σ i), fun i j ↦ ?_, E₀,
    fun i ↦ -(isHermitian_fieldMatrix (L := L) κ (-(2 * β)) J s).eigenvalues (σ i),
    fun i ↦ ⟨twoFieldHamiltonian_eigenstate hΨ _, ?_⟩,
    fun φ hφ μ hμ ↦ mem_span_or_le (x₀ := E₀ + c) hΨ hfar σ hφ hμ⟩
  · rw [stateInner_eigenstates hΨ]
    exact if_congr (Subtype.val_injective.eq_iff.trans σ.injective.eq_iff) rfl rfl
  · obtain ⟨hlo, hhi⟩ := hnear _ (σ i).property
    rw [abs_of_nonneg (sub_nonneg.mpr hlo), one_mul]
    exact sub_le_iff_le_add'.mpr hhi

open scoped InnerProductSpace

private theorem gappedVacua_of_real_levels {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {E₀ δ Δ : ℝ} {S : Finset ι}
    (hnear : ∀ i ∈ S, E₀ ≤ -hM.eigenvalues i ∧ -hM.eigenvalues i ≤ E₀ + δ)
    (hfar : ∀ i ∉ S, E₀ + Δ ≤ -hM.eigenvalues i) {N : ℕ} (σ : Fin N ≃ S) :
    ∃ (v : Fin N → EuclideanSpace ℂ ι) (E : Fin N → ℝ),
      IsGappedVacua (-(M.map ((↑) : ℝ → ℂ))) v E₀ δ Δ ∧
        ∀ j, toEuclideanLin (-(M.map ((↑) : ℝ → ℂ))) (v j) = (E j : ℂ) • v j ∧
          E₀ ≤ E j ∧ E j ≤ E₀ + δ := by
  let H := -(M.map ((↑) : ℝ → ℂ))
  let e (i : ι) := -hM.eigenvalues i
  let b (i : ι) : EuclideanSpace ℂ ι := WithLp.toLp 2 (hM.complexEigenfunction i)
  have hH : H.IsHermitian := (hM.map ((↑) : ℝ → ℂ) (fun x ↦ by simp)).neg
  have hb : Orthonormal ℂ b := by
    refine orthonormal_iff_ite.mpr fun i j ↦ ?_
    have he := congrArg (fun x : ℝ ↦ (x : ℂ)) (hM.sum_eigenfunction_mul i j)
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
      Complex.ofReal_one, Complex.ofReal_zero] at he
    rw [PiLp.inner_apply]
    refine Eq.trans (sum_congr rfl fun x _ ↦ ?_) he
    simp [b, Matrix.IsHermitian.complexEigenfunction, RCLike.inner_apply, mul_comm]
  have hsp := hb.linearIndependent.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm
  let B := OrthonormalBasis.mk hb hsp.ge
  have hB : ⇑B = b := OrthonormalBasis.coe_mk _ _
  have heig (i : ι) : toEuclideanLin H (b i) = (e i : ℂ) • b i := by
    apply WithLp.ofLp_injective 2
    change -(M.map ((↑) : ℝ → ℂ)) *ᵥ hM.complexEigenfunction i =
      ((-hM.eigenvalues i : ℝ) : ℂ) • hM.complexEigenfunction i
    rw [Matrix.neg_mulVec, hM.mulVec_complexEigenfunction, Complex.ofReal_neg, neg_smul]
  have hnorm (y : EuclideanSpace ℂ ι) : ‖y‖ ^ 2 = ∑ i, ‖⟪b i, y⟫_ℂ‖ ^ 2 := by
    rw [← hB, B.sum_sq_norm_inner_right]
  have henergy (y : EuclideanSpace ℂ ι) :
      (⟪y, toEuclideanLin H y⟫_ℂ).re = ∑ i, e i * ‖⟪b i, y⟫_ℂ‖ ^ 2 := by
    rw [← B.sum_inner_mul_inner y, hB, Complex.re_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [inner_toEuclideanLin_comm hH, heig, inner_smul_left, Complex.conj_ofReal,
      ← inner_conj_symm y (b i), mul_left_comm, Complex.conj_mul', Complex.re_ofReal_mul]
    norm_cast
  let v (j) := b (σ j)
  let W := Submodule.span ℂ (Set.range v)
  have hoff {i : ι} (hi : i ∉ S) {y : EuclideanSpace ℂ ι} (hy : y ∈ W) :
      ⟪b i, y⟫_ℂ = 0 := by
    have hle : W ≤ (ℂ ∙ b i)ᗮ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      exact Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (hb.inner_eq_zero (show i ≠ (σ j).val from fun h ↦ hi (h ▸ (σ j).property)))
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hy)
  refine ⟨v, fun j ↦ e (σ j), ⟨hH, hb.comp _ (Subtype.val_injective.comp σ.injective),
    fun j ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩,
    fun j ↦ ⟨heig _, hnear _ (σ j).property⟩⟩
  · change toEuclideanLin H (b (σ j)) ∈ W
    rw [heig]
    exact W.smul_mem _ (Submodule.subset_span (Set.mem_range_self j))
  · rw [hnorm, mul_sum, henergy]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · exact mul_le_mul_of_nonneg_right (hnear _ hi).1 (sq_nonneg _)
    · simp [hoff hi hy]
  · rw [hnorm, mul_sum, henergy]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · exact mul_le_mul_of_nonneg_right (hnear _ hi).2 (sq_nonneg _)
    · simp [hoff hi hy]
  · rw [hnorm, mul_sum, henergy]
    refine sum_le_sum fun i _ ↦ ?_
    by_cases hi : i ∈ S
    · have hmem : b i ∈ W := by
        obtain ⟨j, hj⟩ := σ.surjective ⟨i, hi⟩
        exact Submodule.subset_span ⟨j, by unfold v; rw [hj]⟩
      simp [Submodule.inner_right_of_mem_orthogonal hmem hy]
    · exact mul_le_mul_of_nonneg_right (hfar _ hi) (sq_nonneg _)

/-- Under the same hypotheses the matrix of the Hamiltonian on the space `ℓ²` of the link
configurations has, for all large `L` and uniformly in the fields, a four-dimensional span of
orthonormal eigenvectors on which the energy lies in `[E₀, E₀ + e^{-cL}]`, while it is at least
`E₀ + c` on the orthogonal complement (`LGT.IsGappedVacua`). -/
theorem exists_uniformGappedVacua_of_criterion {κ₀ β J : ℝ} (hκ₀ : 0 < κ₀)
    (hβ : β < 0) (hJ : 0 < J) (h : HasFiniteCriterion κ₀ β) :
    ∃ h₀ > 0, ∃ c > 0, ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L], L₀ ≤ L →
      ∀ κ ∈ Set.Icc 0 κ₀, ∀ s ∈ Set.Icc 0 h₀,
        let H := -((fieldMatrix L κ (-(2 * β)) J s).map ((↑) : ℝ → ℂ))
        ∃ (E₀ : ℝ) (v : Fin 4 → EuclideanSpace ℂ ((ZMod L × ZMod L) × Bool → ℤˣ))
          (E : Fin 4 → ℝ), IsGappedVacua H v E₀ (Real.exp (-(c * L))) c ∧
          ∀ j, toEuclideanLin H (v j) = (E j : ℂ) • v j ∧
            E₀ ≤ E j ∧ E j ≤ E₀ + Real.exp (-(c * L)) := by
  obtain ⟨h₀, hh₀, c, hc, L₀, H⟩ := exists_uniformMatrixLevels_of_criterion hκ₀ hβ hJ h
  refine ⟨h₀, hh₀, c, hc, L₀, fun L _ hL κ hκ s hs ↦ ?_⟩
  obtain ⟨E₀, S, hcard, hnear, hfar⟩ := H L hL κ hκ s hs
  exact ⟨E₀, gappedVacua_of_real_levels (isHermitian_fieldMatrix κ (-(2 * β)) J s)
    hnear hfar (S.equivFinOfCardEq hcard).symm⟩

end LGT.Z2
