/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Z2Pseudogenerator.Resonance

/-!
# A noncompliant sequence of local pseudogenerators does not protect the gauge symmetry

Halimeh, Homeier, Schweizer, Aidelsburger, Hauke and Grusdt, arXiv:2108.02203v2, protect the `ℤ₂`
gauge theory on an open chain by `V Σ_j c_j (W_j - 1)` with local pseudogenerators `W_j`. For the
sequence `c_j = (6 (-1)^j + 5) / 11`, which is not compliant, they find by exact diagonalization
that the violation caused by the local error `λ H₁` has a plateau of the order `λ² / V²` "persisting
over indefinite times at large enough `V`", and write that the protection "works for generic initial
states within a gauge-invariant sector".

For the same Hamiltonian, error and sequence this file proves the opposite for every number `L ≥ 3`
of sites and every even number `N` of bosons with `2 ≤ N < L`
(`LGT.Z2Pseudogenerator.exists_le_violation`): there is a state in the target sector whose violation
is at least a constant `c > 0` at times of the order `V`, however large `V` is. For every large `V`
one of the product states in the target sector has this property too
(`LGT.Z2Pseudogenerator.exists_le_meanViolation_product`).

The state is the dimer state of `LGTLean/Models/Z2Pseudogenerator/DimerState.lean`. It is resonant
in second order with a state with `G₁ = G₃ = -1`, which the protection does not see because
`c₁ = c₃`.

The assumptions are `λ ≠ 0`, that the two amplitudes `J ± λ (α₁ - α₂) / 2` of the hopping are not
zero, and that the coupling of second order is not zero. For `J ≠ 0` and
`44 α₃ (α₃ - α₄) ≠ 5 (α₁ + α₂)²` they hold for all small `λ ≠ 0`. The constant `c` depends on `L`
and on the parameters and can be very small, because the two states have different energies of the
order `1/V`.

The numerical results of the source are for `L = 6` sites with three bosons. In the target sector
with an odd number of bosons there is no dimer state, and these results are not contradicted. See
`docs/paper-gaps/hhsahg21_pseudogenerator_sequence.tex`.

## Main results

* `LGT.Z2Pseudogenerator.exists_le_violation`.
* `LGT.Z2Pseudogenerator.exists_le_meanViolation_product`.
-/

open Finset ManyBody Matrix NormedSpace LGT.PeriodicAverage ProductFormula WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace Z2Pseudogenerator

open QuantumLinkRing Z2Staircase

variable {L : ℕ} [NeZero L]

/-- Each generator is at most `1`, and at the violated configurations the sum is at most `L - 4`. -/
theorem sum_gaussVal_le (b : Config L) : ∑ j, (gaussVal j b : ℝ) ≤ L := by
  have h1 : ∀ j ∈ (univ : Finset (Fin L)), (gaussVal j b : ℝ) ≤ 1 := fun j _ ↦ by
    have h2 : gaussVal j b ≤ 1 := by
      rw [gaussVal_eq]
      cases b.2 j <;> cases prevLink j b <;> cases b.1 j <;> decide
    exact_mod_cast h2
  refine (sum_le_card_nsmul _ _ 1 h1).trans ?_
  simp

theorem sum_gaussVal_violated (hL : 3 ≤ L) {r : ℝ} {K : ℤ} {b : Config L}
    (hb : violatedVec r K b ≠ 0) : ∑ j, (gaussVal j b : ℝ) = L - 4 := by
  obtain ⟨n1, n2, n3⟩ := ne_first hL
  obtain ⟨g0, g1, g2, g3⟩ := gaussVal_violated hL hb
  have h1 : ∀ j, (gaussVal j b : ℝ) = 1 - if j ∈ ({0, 1 + 1} : Finset (Fin L)) then 2 else 0 :=
    fun j ↦ by
      by_cases j0 : j = 0
      · rw [j0, g0]
        norm_num
      by_cases j2 : j = 1 + 1
      · rw [j2, g2]
        norm_num
      rw [g3 j j0 j2, ite_eq_right (by simp [j0, j2])]
      norm_num
  rw [sum_congr rfl fun j _ ↦ h1 j, sum_sub_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter,
    sum_pair n2.symm]
  simp
  norm_num

/-- **The violation is at least `4 / L` times the weight of the violated configurations.** -/
theorem le_violation (hL : 3 ≤ L) (r : ℝ) (K : ℤ) {H : Matrix (Config L) (Config L) ℂ}
    (hH : H.IsHermitian) {ψ : Config L → ℂ} (hψ : ‖toLp 2 ψ‖ = 1) (t : ℝ) :
    4 / L * ‖star (violatedVec r K : Config L → ℂ) ⬝ᵥ exp ((-t) • (Complex.I • H)) *ᵥ ψ‖ ^ 2 ≤
      ‖toLp 2 (violatedVec r K : Config L → ℂ)‖ ^ 2 * violation H ψ t := by
  set χ := exp ((-t) • (Complex.I • H)) *ᵥ ψ with hχ
  set φ := (violatedVec r K : Config L → ℂ) with hφ
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have h1 : ∑ b, ‖χ b‖ ^ 2 = 1 := by
    have h2 : ‖toLp 2 χ‖ = 1 := by
      rw [hχ, norm_toLp_mulVec_of_mem_unitary (exp_smul_I_smul_mem_unitary hH (-t)), hψ]
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h2
    exact h2
  have h2 : violation H ψ t = ∑ b, (1 - (1 / L) * ∑ j, (gaussVal j b : ℝ)) * ‖χ b‖ ^ 2 := by
    rw [violation, ← hχ]
    simp only [sub_mul, one_mul, sum_sub_distrib, h1, mul_assoc, ← mul_sum]
  -- the part of the evolved state on the violated configurations
  let χ' : Config L → ℂ := fun b ↦ if φ b = 0 then 0 else χ b
  have h3 : star φ ⬝ᵥ χ = star φ ⬝ᵥ χ' := by
    refine sum_congr rfl fun b _ ↦ ?_
    by_cases hb : φ b = 0 <;> simp [χ', hb]
  have h4 : 4 / L * ‖toLp 2 χ'‖ ^ 2 ≤ violation H ψ t := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun b _ ↦ sq_nonneg _), h2, mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    by_cases hb : φ b = 0
    · have h5 : (1 / L) * ∑ j, (gaussVal j b : ℝ) ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ hL0, mul_one]
        exact sum_gaussVal_le b
      simpa [χ', hb] using mul_nonneg (sub_nonneg.mpr h5) (sq_nonneg ‖χ b‖)
    · refine le_of_eq ?_
      rw [sum_gaussVal_violated hL hb]
      simp only [χ', hb, ite_false]
      field_simp
      ring
  rw [h3]
  have h5 := pow_le_pow_left₀ (norm_nonneg _) (norm_star_dotProduct_le φ χ') 2
  calc 4 / L * ‖star φ ⬝ᵥ χ'‖ ^ 2 ≤ 4 / L * (‖toLp 2 φ‖ * ‖toLp 2 χ'‖) ^ 2 := by gcongr
    _ = ‖toLp 2 φ‖ ^ 2 * (4 / L * ‖toLp 2 χ'‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

theorem violation_nonneg {H : Matrix (Config L) (Config L) ℂ} (hH : H.IsHermitian)
    {ψ : Config L → ℂ} (hψ : ‖toLp 2 ψ‖ = 1) (t : ℝ) : 0 ≤ violation H ψ t := by
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set χ := exp ((-t) • (Complex.I • H)) *ᵥ ψ with hχ
  have h1 : ∑ b, ‖χ b‖ ^ 2 = 1 := by
    have h2 : ‖toLp 2 χ‖ = 1 := by
      rw [hχ, norm_toLp_mulVec_of_mem_unitary (exp_smul_I_smul_mem_unitary hH (-t)), hψ]
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at h2
    exact h2
  rw [violation, ← hχ, sub_nonneg, one_div, inv_mul_le_iff₀ hL0, mul_one]
  calc _ ≤ ∑ b, (L : ℝ) * ‖χ b‖ ^ 2 := sum_le_sum fun b _ ↦
        mul_le_mul_of_nonneg_right (sum_gaussVal_le b) (sq_nonneg _)
    _ = L := by rw [← mul_sum, h1, mul_one]

theorem continuous_violation (H : Matrix (Config L) (Config L) ℂ) (ψ : Config L → ℂ) :
    Continuous (violation H ψ) := by
  have h1 : Continuous fun t : ℝ ↦ exp ((-t) • (Complex.I • H)) := by
    have h := (continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • H) t).continuousAt)
    exact h.comp continuous_neg
  unfold violation
  refine continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun b _ ↦
    continuous_const.mul (Continuous.pow (Continuous.norm ?_) 2)))
  exact (continuous_apply b).comp (h1.matrix_mulVec continuous_const)

variable {J h α₁ α₂ α₃ α₄ lam : ℝ}

/-- The ratio of the amplitudes of the hops to the right and to the left. -/
def hopRatio (J α₁ α₂ lam : ℝ) : ℝ := (J - lam * (α₁ - α₂) / 2) / (J + lam * (α₁ - α₂) / 2)

/-- **The assumptions on the parameters**: the error does not vanish, both hops have a nonzero
amplitude, and so has the coupling of second order. -/
structure IsResonant (J α₁ α₂ α₃ α₄ lam : ℝ) : Prop where
  lam_ne : lam ≠ 0
  right_ne : J - lam * (α₁ - α₂) / 2 ≠ 0
  left_ne : J + lam * (α₁ - α₂) / 2 ≠ 0
  coupling_ne : 44 * α₃ * (α₃ - α₄) * (J + lam * (α₁ - α₂) / 2) ≠
    5 * (α₁ + α₂) ^ 2 * (J - lam * (α₁ - α₂) / 2)

theorem IsResonant.hopRatio_ne (hp : IsResonant J α₁ α₂ α₃ α₄ lam) : hopRatio J α₁ α₂ lam ≠ 0 :=
  div_ne_zero hp.right_ne hp.left_ne

theorem IsResonant.hopRatio_eq (hp : IsResonant J α₁ α₂ α₃ α₄ lam) :
    J - lam * (α₁ - α₂) / 2 = hopRatio J α₁ α₂ lam * (J + lam * (α₁ - α₂) / 2) :=
  (div_mul_cancel₀ _ hp.left_ne).symm

theorem IsResonant.coupling_hopRatio_ne (hp : IsResonant J α₁ α₂ α₃ α₄ lam) :
    coupling α₁ α₂ α₃ α₄ (hopRatio J α₁ α₂ lam) ≠ 0 := fun h0 ↦ by
  refine hp.coupling_ne ?_
  rw [coupling] at h0
  have h1 := hp.hopRatio_eq
  linear_combination (J + lam * (α₁ - α₂) / 2) * h0 - 5 * (α₁ + α₂) ^ 2 * h1

/-- **The parameters are resonant for small errors**, if `J ≠ 0` and
`44 α₃ (α₃ - α₄) ≠ 5 (α₁ + α₂)²`. -/
theorem exists_isResonant (hJ : J ≠ 0) (hα : 44 * α₃ * (α₃ - α₄) ≠ 5 * (α₁ + α₂) ^ 2) :
    ∃ lam₀ > 0, ∀ lam : ℝ, lam ≠ 0 → |lam| < lam₀ → IsResonant J α₁ α₂ α₃ α₄ lam := by
  have h1 : ∀ᶠ lam in nhds (0 : ℝ), J - lam * (α₁ - α₂) / 2 ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simpa using hJ)
  have h2 : ∀ᶠ lam in nhds (0 : ℝ), J + lam * (α₁ - α₂) / 2 ≠ 0 :=
    ContinuousAt.eventually_ne (by fun_prop) (by simpa using hJ)
  have h3 : ∀ᶠ lam in nhds (0 : ℝ), 44 * α₃ * (α₃ - α₄) * (J + lam * (α₁ - α₂) / 2) -
      5 * (α₁ + α₂) ^ 2 * (J - lam * (α₁ - α₂) / 2) ≠ 0 := by
    refine ContinuousAt.eventually_ne (by fun_prop) ?_
    have h4 := mul_ne_zero (sub_ne_zero.mpr hα) hJ
    intro h5
    refine h4 ?_
    linear_combination h5
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.mp (h1.and (h2.and h3))
  refine ⟨ε, hε, fun lam hl hl' ↦ ?_⟩
  obtain ⟨k1, k2, k3⟩ := h (y := lam) (by simpa using hl')
  exact ⟨hl, k1, k2, sub_ne_zero.mp k3⟩

/-- The amplitude at the violated state does not tend to zero for `V → ∞`, at the times between
`s V / 2` and `s V`. -/
theorem exists_le_norm_amplitude (hL : 3 ≤ L) (hp : IsResonant J α₁ α₂ α₃ α₄ lam) {K : ℤ}
    (hK : ∃ b : Config L, violatedVec (hopRatio J α₁ α₂ lam) K b ≠ 0) :
    ∃ s a V₀ : ℝ, 0 < s ∧ 0 < a ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V → ∀ t ∈ Set.Icc (s * V / 2) (s * V),
      a ≤ ‖star (violatedVec (hopRatio J α₁ α₂ lam) K : Config L → ℂ) ⬝ᵥ
        exp ((-t) • (Complex.I • faulty L J h α₁ α₂ α₃ α₄ lam V)) *ᵥ
          dimerVec (hopRatio J α₁ α₂ lam) K‖ := by
  set r := hopRatio J α₁ α₂ lam
  have hr : r ≠ 0 := hp.hopRatio_ne
  have hd : ∀ χ : Config L → ℂ, (∀ c, χ c ≠ 0 → protectionVal c = 0) →
      diagonalReal protection *ᵥ χ = ((0 : ℝ) : ℂ) • χ := fun χ hχ ↦ by
    funext b
    rw [diagonalReal, mulVec_diagonal, Pi.smul_apply]
    by_cases hb : χ b = 0
    · simp [hb]
    · simp [protection, hχ b hb]
  have e3 : star (violatedVec r K : Config L → ℂ) ⬝ᵥ dimerVec r K = 0 := by
    refine sum_eq_zero fun b _ ↦ ?_
    by_cases hb : violatedVec r K b = 0
    · simp [hb]
    · rw [dimerVec_eq_zero (j := 0) (by rw [(gaussVal_violated hL hb).1]; decide), mul_zero]
  obtain ⟨C, hC, hb⟩ := exists_le_norm_transition (H₀ := blockPart L J h α₁ α₂ α₃ α₄ lam)
    (E := offPart L J h α₁ α₂ α₃ α₄ lam) (isHermitian_levelPart (isHermitian_total ..))
    (commute_levelPart _ _) (isHermitian_offPart ..) (levelPart_offPart ..)
    (blockPart_mulVec_dimerVec hL hr hp.hopRatio_eq K)
    (blockPart_mulVec_violatedVec hL hr hp.hopRatio_eq K) (hd _ protectionVal_of_dimer)
    (hd _ (protectionVal_of_violated hL)) e3
  rw [star_violatedVec_dotProduct_secondOrder hL hr] at hb
  set A := ‖((-(11 / 480 * lam ^ 2 * coupling α₁ α₂ α₃ α₄ r) : ℝ) : ℂ) *
    (star (violatedVec r K : Config L → ℂ) ⬝ᵥ violatedVec r K)‖ with hA
  have hA0 : 0 < A := by
    obtain ⟨b, hb⟩ := hK
    rw [hA, norm_pos_iff]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero (by norm_num) (pow_ne_zero 2 hp.lam_ne)) hp.coupling_hopRatio_ne))) ?_
    intro h0
    rw [dotProduct_comm, ← EuclideanSpace.inner_toLp_toLp, inner_self_eq_zero] at h0
    exact hb (congrFun (congrArg ofLp h0) b)
  generalize ‖toLp 2 ((offPart L J h α₁ α₂ α₃ α₄ lam * levelPrimitive protection
    (offPart L J h α₁ α₂ α₃ α₄ lam)) *ᵥ (violatedVec r K : Config L → ℂ))‖ *
      ‖toLp 2 ((offPart L J h α₁ α₂ α₃ α₄ lam * levelPrimitive protection
        (offPart L J h α₁ α₂ α₃ α₄ lam)) *ᵥ (dimerVec r K : Config L → ℂ))‖ = B at hb
  let s : ℝ := A / (4 * (|B| + 1))
  have hs : 0 < s := by positivity
  have hsK : s * |B| ≤ A / 4 := by
    simp only [s]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg B]
  refine ⟨s, s * A / 8, 1 + 8 * C * (1 + s) / (s * A), hs, by positivity,
    le_add_of_nonneg_right (by positivity), fun V hV t ht ↦ ?_⟩
  have hV1 : 1 ≤ V := le_trans (le_add_of_nonneg_right (by positivity)) hV
  have hV0 : 0 < V := one_pos.trans_le hV1
  have h1 := hb V hV1 t
  rw [← faulty_eq] at h1
  have ht0 : 0 ≤ t := le_trans (by positivity) ht.1
  rw [abs_of_nonneg ht0] at h1
  set x := t / V with hx
  have x1 : s / 2 ≤ x := by
    rw [hx, le_div_iff₀ hV0]
    linarith [ht.1]
  have x2 : x ≤ s := by
    rw [hx, div_le_iff₀ hV0]
    exact ht.2
  have x0 : 0 ≤ x := le_trans (by positivity) x1
  have h2 : x ^ 2 * B ≤ x * (A / 4) := by
    have h3 : x * B ≤ A / 4 := (mul_le_mul_of_nonneg_left (le_abs_self B) x0).trans
      ((mul_le_mul_of_nonneg_right x2 (abs_nonneg B)).trans hsK)
    calc x ^ 2 * B = x * (x * B) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 x0
  have h3 : C * (1 / V + t / V ^ 2) ≤ s * A / 8 := by
    have h4 : 8 * C * (1 + s) / (s * A) ≤ V := by linarith
    rw [div_le_iff₀ (by positivity)] at h4
    have h5 : 1 / V + t / V ^ 2 = (1 + x) / V := by
      rw [hx]
      field_simp
    rw [h5, ← mul_div_assoc, div_le_iff₀ hV0]
    nlinarith
  nlinarith

/-- **The protection fails at times of the order `V`, for a state in the target sector.** Let
`L ≥ 3`, let `N` be even with `2 ≤ N < L`, and let the parameters be resonant. There is a normalized
state `ψ` with `N` bosons and `G_j = 1` for all `j`, and there are constants `s, c > 0`, such that
for all large `V` the violation is at least `c` at all times between `s V / 2` and `s V`, and so its
mean over `[0, s V]` is at least `c / 2`. So the violation is not of the order `λ² / V²` for
indefinite times, however large `V` is. -/
theorem exists_le_violation (hL : 3 ≤ L) {N : ℕ} (hE : Even N) (h2 : 2 ≤ N) (hN : N < L)
    (hp : IsResonant J α₁ α₂ α₃ α₄ lam) :
    ∃ ψ : Config L → ℂ, ‖toLp 2 ψ‖ = 1 ∧
      (∀ b, ψ b ≠ 0 → (∀ j, gaussVal j b = 1) ∧ bosons b = N) ∧
      ∃ s c V₀ : ℝ, 0 < s ∧ 0 < c ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V →
        (∀ t ∈ Set.Icc (s * V / 2) (s * V), c ≤ violation (faulty L J h α₁ α₂ α₃ α₄ lam V) ψ t) ∧
          c / 2 ≤ meanViolation (faulty L J h α₁ α₂ α₃ α₄ lam V) ψ (s * V) := by
  set r := hopRatio J α₁ α₂ lam
  have hne := exists_violatedVec_ne_zero hL hN hE h2 hp.hopRatio_ne
  obtain ⟨s, a, V₀, hs, ha, hV₀, h1⟩ := exists_le_norm_amplitude (h := h) hL hp hne
  set φ := (violatedVec r (L - N) : Config L → ℂ)
  set D := (dimerVec r (L - N) : Config L → ℂ)
  obtain ⟨b₀, hb₀⟩ := hne
  have hφ : 0 < ‖toLp 2 φ‖ := norm_pos_iff.mpr fun h0 ↦ hb₀ (congrFun (congrArg ofLp h0) b₀)
  have hD : 0 < ‖toLp 2 D‖ := norm_pos_iff.mpr fun h0 ↦
    (violated_facts hL hb₀).2.2 (congrFun (congrArg ofLp h0) _)
  set M := ‖toLp 2 D‖
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hψ : ‖toLp 2 ((M⁻¹ : ℂ) • D)‖ = 1 := by
    rw [toLp_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD.le,
      inv_mul_cancel₀ hD.ne']
  refine ⟨(M⁻¹ : ℂ) • D, hψ, fun b hb ↦ ?_, s, 4 / L * (M⁻¹ * a) ^ 2 / ‖toLp 2 φ‖ ^ 2, V₀, hs,
    by positivity, hV₀, fun V hV ↦ ?_⟩
  · have hb' : dimerVec r (L - N) b ≠ 0 := fun h0 ↦ hb (by
      rw [Pi.smul_apply, show D b = 0 from h0, smul_zero])
    obtain ⟨d1, d2⟩ := isDimer_of_ne_zero hb'
    refine ⟨fun j ↦ (d1.1 j).1, ?_⟩
    have d3 := bosons_of_isDimer d1
    rw [d2, sub_sub_cancel] at d3
    exact_mod_cast d3
  have hH := isHermitian_faulty L J h α₁ α₂ α₃ α₄ lam V
  have h3 : ∀ t ∈ Set.Icc (s * V / 2) (s * V), 4 / L * (M⁻¹ * a) ^ 2 / ‖toLp 2 φ‖ ^ 2 ≤
      violation (faulty L J h α₁ α₂ α₃ α₄ lam V) ((M⁻¹ : ℂ) • D) t := fun t ht ↦ by
    have h4 := le_violation hL r (L - N) hH hψ t
    rw [mulVec_smul, dotProduct_smul, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hD.le] at h4
    rw [div_le_iff₀ (by positivity), mul_comm (violation _ _ _)]
    refine le_trans ?_ h4
    have := h1 V hV t ht
    gcongr
  exact ⟨h3, half_le_mean (continuous_violation _ _) (violation_nonneg hH hψ)
    (mul_pos hs (one_pos.trans_le (hV₀.trans hV))) h3⟩

/-- **Product states.** Under the assumptions of `exists_le_violation` there are constants
`s, c > 0` such that for all large `V` the mean of the violation over `[0, s V]` is at least `c` for
one of the product states with `N` bosons and `G_j = 1` for all `j`. -/
theorem exists_le_meanViolation_product (hL : 3 ≤ L) {N : ℕ} (hE : Even N) (h2 : 2 ≤ N)
    (hN : N < L) (hp : IsResonant J α₁ α₂ α₃ α₄ lam) :
    ∃ s c V₀ : ℝ, 0 < s ∧ 0 < c ∧ 1 ≤ V₀ ∧ ∀ V, V₀ ≤ V →
      ∃ b : Config L, (∀ j, gaussVal j b = 1) ∧ bosons b = N ∧
        c ≤ meanViolation (faulty L J h α₁ α₂ α₃ α₄ lam V) (Pi.single b 1) (s * V) := by
  set r := hopRatio J α₁ α₂ lam
  have hne := exists_violatedVec_ne_zero hL hN hE h2 hp.hopRatio_ne
  obtain ⟨s, a, V₀, hs, ha, hV₀, h1⟩ := exists_le_norm_amplitude (h := h) hL hp hne
  set φ := (violatedVec r (L - N) : Config L → ℂ)
  set D := (dimerVec r (L - N) : Config L → ℂ)
  obtain ⟨b₀, hb₀⟩ := hne
  have hφ : 0 < ‖toLp 2 φ‖ := norm_pos_iff.mpr fun h0 ↦ hb₀ (congrFun (congrArg ofLp h0) b₀)
  have hd₀ : D (flipFirst b₀) ≠ 0 := (violated_facts hL hb₀).2.2
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  let S : Finset (Config L) := univ.filter fun b ↦ D b ≠ 0
  have hS : S.Nonempty := ⟨flipFirst b₀, by simp [S, hd₀]⟩
  have hS0 : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  let R : ℝ := ∑ b ∈ S, ‖D b‖ ^ 2
  have hR : 0 < R := sum_pos (fun b hb ↦ by
    have := norm_pos_iff.mpr (mem_filter.mp hb).2
    positivity) hS
  have hn : ∀ c : Config L, ‖toLp 2 (Pi.single c 1 : Config L → ℂ)‖ = 1 := fun c ↦ by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, sum_eq_single c]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  set c := 4 / L * a ^ 2 / R / ‖toLp 2 φ‖ ^ 2 with hc
  have hc0 : 0 < c := by positivity
  refine ⟨s, c / 2 / S.card, V₀, hs, by positivity, hV₀, fun V hV ↦ ?_⟩
  have hH := isHermitian_faulty L J h α₁ α₂ α₃ α₄ lam V
  have hsV : 0 < s * V := mul_pos hs (one_pos.trans_le (hV₀.trans hV))
  set H := faulty L J h α₁ α₂ α₃ α₄ lam V
  have h3 : ∀ t ∈ Set.Icc (s * V / 2) (s * V),
      c ≤ ∑ b ∈ S, violation H (Pi.single b 1) t := fun t ht ↦ by
    have h4 := h1 V hV t ht
    set U := exp ((-t) • (Complex.I • H))
    let p : Config L → ℝ := fun b ↦ ‖star φ ⬝ᵥ U *ᵥ (Pi.single b 1 : Config L → ℂ)‖
    have e : D = ∑ b ∈ S, D b • (Pi.single b 1 : Config L → ℂ) := by
      funext x
      rw [Finset.sum_apply]
      by_cases hx : D x = 0
      · rw [hx, sum_eq_zero fun b hb ↦ ?_]
        have hxb : x ≠ b := fun e ↦ (mem_filter.mp hb).2 (e ▸ hx)
        simp [hxb]
      · rw [sum_eq_single x]
        · simp
        · intro b _ hb
          simp [hb.symm]
        · intro h0
          exact absurd (mem_filter.mpr ⟨mem_univ x, hx⟩) h0
    have h5 : a ≤ ∑ b ∈ S, ‖D b‖ * p b := by
      refine h4.trans ?_
      rw [e, mulVec_sum, dotProduct_sum]
      refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun b _ ↦ ?_))
      rw [mulVec_smul, dotProduct_smul, norm_smul, ← e]
    have h6 : a ^ 2 ≤ R * ∑ b ∈ S, p b ^ 2 :=
      (pow_le_pow_left₀ ha.le h5 2).trans (sum_mul_sq_le_sq_mul_sq _ _ _)
    have h7 : 4 / L * ∑ b ∈ S, p b ^ 2 ≤
        ‖toLp 2 φ‖ ^ 2 * ∑ b ∈ S, violation H (Pi.single b 1) t := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun b _ ↦ le_violation hL r (L - N) hH (hn b) t
    rw [hc, div_le_iff₀ (by positivity), div_le_iff₀ hR]
    calc 4 / L * a ^ 2 ≤ 4 / L * (R * ∑ b ∈ S, p b ^ 2) := by gcongr
      _ = R * (4 / L * ∑ b ∈ S, p b ^ 2) := by ring
      _ ≤ R * (‖toLp 2 φ‖ ^ 2 * ∑ b ∈ S, violation H (Pi.single b 1) t) := by gcongr
      _ = _ := by ring
  have h4 := half_le_mean (F := fun t ↦ ∑ b ∈ S, violation H (Pi.single b 1) t)
    (continuous_finsetSum _ fun b _ ↦ continuous_violation H _)
    (fun t ↦ sum_nonneg fun b _ ↦ violation_nonneg hH (hn _) t) hsV h3
  rw [intervalIntegral.integral_finsetSum fun b _ ↦
    (continuous_violation H _).intervalIntegrable _ _, mul_sum] at h4
  change _ ≤ ∑ b ∈ S, meanViolation H (Pi.single b 1) (s * V) at h4
  obtain ⟨b, hb, h5⟩ := exists_le_of_sum_le (f := fun _ ↦ c / 2 / S.card)
    (g := fun b ↦ meanViolation H (Pi.single b 1) (s * V)) hS (by
      rw [sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hS0.ne']
      exact h4)
  obtain ⟨d1, d2⟩ := isDimer_of_ne_zero (mem_filter.mp hb).2
  have d3 := bosons_of_isDimer d1
  rw [d2, sub_sub_cancel] at d3
  exact ⟨b, fun j ↦ (d1.1 j).1, by exact_mod_cast d3, h5⟩

end Z2Pseudogenerator

end LGT

end
