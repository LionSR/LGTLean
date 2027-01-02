/-
Copyright (c) 2027 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingEvenGap
import LGTLean.Examples.IsingFourierMoments

/-!
# Long-range order from two moments of the quantum Ising spin

For `2 b ≤ 5 a` on an even square torus of side at least `50000`, the
mean square of the magnetization per site in the ground state is at least
`1/3000`. Hence an odd level lies within `6000 b/L²` of the ground energy.

For the spin structure factor `X(k)`, the infrared bound reads
`a (ω(k) X(k))² ≤ b L² M`, where `M` is the full transverse magnetization.
We use the second spectral moment to eliminate `M` before summing over
the momenta. This is the upper-bound argument for Section 1 of
`docs/conjectures/z2_phase_diagram.md`.
-/

open Matrix Finset

noncomputable section

namespace LGT.Ising

open GroupElement Z2 SquareTorus FieldResponse

variable {L : ℕ} [NeZero L]

local notation "𝕂" => ZMod L × ZMod L
local notation "𝕍" => Fin 2 → ZMod L

/-- The flow of smallest norm with divergence a fixed nonconstant Fourier
mode. We only need its divergence and its norm. -/
private def modeFlow (k : 𝕂) (r : Bool) (e : (𝕍) × Fin 2) : ℝ :=
  coulombField (mode k r) ((Z2.vertexEquiv L).symm e.1, finTwoEquiv e.2) / symbol k

private theorem modeFlow_sq {k : 𝕂} (hk : k ≠ 0) (r : Bool) :
    symbol k * ∑ e, modeFlow k r e ^ 2 = ∑ x, spinMode k r x ^ 2 := by
  let e := (Z2.vertexEquiv L).prodCongr finTwoEquiv.symm
  rw [← Equiv.sum_comp e (fun x ↦ modeFlow k r x ^ 2),
    ← Equiv.sum_comp (Z2.vertexEquiv L) (fun x ↦ spinMode k r x ^ 2)]
  simp only [modeFlow, e, Equiv.prodCongr_apply, Prod.map_apply', spinMode,
    Equiv.apply_symm_apply, Equiv.symm_apply_apply, Prod.mk.eta, div_pow, ← sum_div,
    sum_coulombField_mode_sq]
  have h := symbol_ne_zero hk
  field_simp

private theorem gradSpin_modeFlow {k : 𝕂} (hk : k ≠ 0) (r : Bool) :
    gradSpin (modeFlow k r) = weightedSpin (spinMode k r) := by
  funext U
  let φ (x : 𝕂) := sgn (U (Z2.vertexEquiv L x))
  let e := (Z2.vertexEquiv L).prodCongr finTwoEquiv.symm
  have he : ∀ a : (𝕂) × Bool, modeFlow k r (e a) *
      (sgn (U (e a).1) - sgn (U ((e a).1 + Pi.single (e a).2 1))) =
        coulombField φ a * coulombField (mode k r) a / symbol k := by
    rintro ⟨x, b⟩
    have h := vertexEquiv_add x
    cases b <;> simp only [modeFlow, e, Equiv.prodCongr_apply, Prod.map_apply',
      Equiv.symm_apply_apply, show finTwoEquiv.symm false = 0 by rfl,
      show finTwoEquiv.symm true = 1 by rfl, show finTwoEquiv 0 = false by rfl,
      show finTwoEquiv 1 = true by rfl, h.1, h.2, coulombField, φ] <;> ring
  unfold gradSpin weightedSpin
  rw [← Equiv.sum_comp e, ← Equiv.sum_comp (Z2.vertexEquiv L)
    (fun p ↦ spinMode k r p * sgn (U p))]
  simp only [he, ← sum_div, sum_coulombField_mul, divergence_coulombField, neg_laplacian_mode,
    spinMode, Equiv.symm_apply_apply]
  rw [sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  have h := symbol_ne_zero hk
  unfold φ
  field_simp

variable {a b : ℝ} {i : (Fin 2 → ZMod L) → Multiplicative (ZMod 2)}

local notation "𝕄" => isHermitian_twistedMatrix (l := L) (fun _ ↦ 1) a b

private theorem firstMoment_nonneg (hb : 0 < b) (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i)
    (μ : (𝕍) → ℝ) : 0 ≤ ∑ p, μ p ^ 2 * transverseMean ((𝕄).eigenfunction i) p := by
  have ht := form_le_top (l := L) (a := a) (b := b) (Λ := (𝕄).eigenvalues i)
    ⟨⟨i, rfl⟩, by rintro _ ⟨j, rfl⟩; exact hi j⟩
    (fun U ↦ weightedSpin μ U * (𝕄).eigenfunction i U)
  apply nonneg_of_mul_nonneg_right _ (by positivity : 0 < 2 * b)
  rw [← energy_weightedSpin ((𝕄).mulVec_eigenfunction i)]
  exact sub_nonneg.mpr ht

/-- The momentum-dependent bound before eliminating the transverse magnetization.
It also holds at zero, with the left side equal to zero. -/
theorem infrared_spinIntensity (hl : Even L) (ha : 0 < a) (hb : 0 < b)
    (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) (k : 𝕂) :
    let v := (𝕄).eigenfunction i
    a * (frequency k * spinIntensity v k) ^ 2 ≤ b * (L : ℝ) ^ 2 * ∑ p, transverseMean v p := by
  intro v
  let X (r : Bool) := ∑ U, (weightedSpin (spinMode k r) U * v U) ^ 2
  let D (r : Bool) := ∑ p, spinMode k r p ^ 2 * transverseMean v p
  let S (r : Bool) := ∑ p, spinMode k r p ^ 2
  have hD : ∀ r, 0 ≤ D r := fun r ↦ firstMoment_nonneg hb hi _
  have hS : ∀ r, 0 ≤ S r := fun r ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have h : ∀ r, (a * frequency k * X r) ^ 2 ≤ S r * (a * b * D r) := by
    intro r
    by_cases hk : k = 0
    · rw [hk, frequency_zero, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (hS _) (mul_nonneg (by positivity) (hD _))
    have hu := infrared_weightedSpin hl ha hb hi _ _ (gradSpin_modeFlow hk r)
    change a * X r ^ 2 ≤ b * (∑ e, modeFlow k r e ^ 2) * D r at hu
    have h' := mul_le_mul_of_nonneg_left hu (mul_nonneg ha.le (symbol_nonneg k))
    change _ ≤ (∑ x, spinMode k r x ^ 2) * _
    rw [← modeFlow_sq hk, mul_pow, mul_pow, frequency_sq]
    linarith
  have hu := sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun r _ ↦ hS r)
    (fun r _ ↦ mul_nonneg (by positivity : 0 ≤ a * b) (hD r)) (fun r _ ↦ h r)
  have he : ∑ r, S r = (L : ℝ) ^ 2 := sum_spinMode_sq _
  have hd : ∑ r, D r = ∑ p, transverseMean v p := sum_mode_first_moment v k
  rw [← mul_sum, ← mul_sum, he, hd] at hu
  change a * (frequency k * ∑ r, X r) ^ 2 ≤ _
  apply le_of_mul_le_mul_left _ ha
  linarith only [hu]

/-- A positive lower bound for the mean square of the magnetization per
site in the ground state. See Section 1 of `docs/conjectures/z2_phase_diagram.md`. -/
theorem magnetization_sq_of_infrared (hl : Even L) (hL : 50000 ≤ L) (hb : 0 < b)
    (hba : 2 * b ≤ 5 * a) (hi : ∀ j, (𝕄).eigenvalues j ≤ (𝕄).eigenvalues i) :
    (L : ℝ) ^ 4 ≤ 3000 * ∑ U, (spinTotal U * (𝕄).eigenfunction i U) ^ 2 := by
  have ha : 0 < a := by linarith
  let v := (𝕄).eigenfunction i
  have hv := sum_eigenfunction_sq a b i
  have hX : ∀ k, 0 ≤ spinIntensity v k :=
    fun k ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY : ∀ k, 0 ≤ flipIntensity v k :=
    fun k ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [← spinIntensity_zero]
  exact zero_mode_lower_bound hl hL hb hba hX hY
    (sum_spinIntensity hv) (sum_flipIntensity hv) (transverseMean_sq_le v)
    (infrared_spinIntensity hl ha hb hi)

/-- An odd level lies within `6000 b/L²` of the ground energy in this range
of couplings. The estimate includes `2 b = 5 a`. -/
theorem oddGap_mul_sq_le (hl : Even L) (hL : 50000 ≤ L) (hb : 0 < b)
    (hba : 2 * b ≤ 5 * a) {m : ℝ} (hgap : HasOddGap L a b m) :
    m * (L : ℝ) ^ 2 ≤ 6000 * b := by
  rcases le_total m 0 with hm | hm
  · exact (mul_nonpos_of_nonpos_of_nonneg hm (sq_nonneg _)).trans (by positivity)
  obtain ⟨i, hi⟩ := Finite.exists_max (𝕄).eigenvalues
  let v := (𝕄).eigenfunction i
  have he := (twistedMatrix_top _ a hb hi).2
  have hodd := hgap _ ⟨⟨i, rfl⟩, by rintro _ ⟨j, rfl⟩; exact hi j⟩
    (fun U ↦ spinTotal U * v U) fun U ↦ by
      rw [spinTotal_flipAll, show v (flipAll U) = v U from he U, neg_mul]
  have hu := sum_rule a hb.le ((𝕄).mulVec_eigenfunction i) (sum_eigenfunction_sq a b i)
  have hd := mul_le_mul_of_nonneg_left (magnetization_sq_of_infrared hl hL hb hba hi) hm
  have hp : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  apply le_of_mul_le_mul_right _ (pow_pos hp 2)
  unfold v at hodd
  linarith only [hu, hodd, hd]

end LGT.Ising
