/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.CommutingCharges
import LGTLean.Net.Leakage.RotatedSimulation

/-!
# The decomposition of an operator into shifts of integer charges

Let `X` be a bounded operator on `ℓ²(κ, ℂ)`, and let `g_i`, `i ∈ I`, be finitely many integer
functions of the configurations, that `X` changes by at most `r`. Then `X` is the sum of
`(2 r + 1)^{|I|}` operators `X_c` of norm at most `‖X‖`, each of which changes every `g_i` by a
fixed number (`ManyBody.exists_shift_decomposition`). The norm of the parts does not depend on the
number of configurations, which is why the parts are defined as averages over rotations and not by
their matrix elements.

*Proof.* For one charge the part that changes `m` by `c` modulo `L` is the average
`L⁻¹ Σ_{n < L} e^{2πi n c / L} R⁻ⁿ X Rⁿ` over the powers of the rotation `R = e^{2πi m / L}`. The
charges `g_i` are written as the digits of one charge in the base `2 r + 1`.

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset LGT ProductFormula
open scoped lp

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- A sum of the powers of a root of unity of order `L`. -/
theorem sum_exp_two_pi_div_zpow_pow {L : ℕ} (hL : 0 < L) (z : ℤ) :
    ∑ n ∈ range L, (Complex.exp (2 * Real.pi * Complex.I / L) ^ z) ^ n =
      if (L : ℤ) ∣ z then (L : ℂ) else 0 := by
  have hζ := Complex.isPrimitiveRoot_exp L hL.ne'
  split_ifs with h
  · simp [(hζ.zpow_eq_one_iff_dvd z).2 h]
  · have h1 : Complex.exp (2 * Real.pi * Complex.I / L) ^ z - 1 ≠ 0 :=
      sub_ne_zero.2 fun h3 ↦ h ((hζ.zpow_eq_one_iff_dvd z).1 h3)
    have h2 := geom_sum_mul (Complex.exp (2 * Real.pi * Complex.I / L) ^ z) L
    rw [← zpow_natCast, zpow_comm, zpow_natCast, hζ.pow_eq_one, one_zpow, sub_self] at h2
    exact (mul_eq_zero.1 h2).resolve_right h1

/-- **The part of an operator that changes the charge `m` by `c` modulo `L`.** -/
def shiftPart (L : ℕ) (m : κ → ℤ) (X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (c : ℤ) :
    ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) :=
  (L : ℂ)⁻¹ • ∑ n ∈ range L, (Complex.exp (2 * Real.pi * Complex.I / L) ^ c) ^ n •
    conjIsometry (unitaryRotation (2 * Real.pi / L) m ^ n) X

theorem norm_shiftPart_le {L : ℕ} (hL : 0 < L) (m : κ → ℤ) (X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (c : ℤ) :
    ‖shiftPart L m X c‖ ≤ ‖X‖ := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I / L)‖ = 1 :=
    (Complex.isPrimitiveRoot_exp L hL.ne').norm'_eq_one hL.ne'
  rw [shiftPart, norm_smul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hL']
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ‖X‖ fun n _ ↦ ?_).trans_eq ?_)
  · rw [norm_smul, norm_pow, norm_zpow, h1, one_zpow, one_pow, one_mul,
      LinearIsometryEquiv.norm_map]
  · rw [card_range, nsmul_eq_mul]

theorem shiftPart_apply {L : ℕ} (hL : 0 < L) (m : κ → ℤ) (X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (c : ℤ)
    (j k : κ) : shiftPart L m X c (toL2 b (b k)) j =
      if (L : ℤ) ∣ m j - m k - c then X (toL2 b (b k)) j else 0 := by
  have hL' : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.ne'
  have h1 : shiftPart L m X c (toL2 b (b k)) j =
      (L : ℂ)⁻¹ * ((∑ n ∈ range L,
        (Complex.exp (2 * Real.pi * Complex.I / L) ^ (c + m k - m j)) ^ n) *
        X (toL2 b (b k)) j) := by
    rw [shiftPart, smul_apply, lp.coeFn_smul, Pi.smul_apply, _root_.sum_apply, lp.coeFn_sum,
      Finset.sum_apply, sum_mul, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun n _ ↦ ?_
    rw [smul_apply, lp.coeFn_smul, Pi.smul_apply, unitaryRotation_pow,
      conjIsometry_unitaryRotation_apply, ← Complex.exp_intCast_mul, ← Complex.exp_intCast_mul,
      ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul, smul_eq_mul, ← mul_assoc,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have h2 : (L : ℤ) ∣ c + m k - m j ↔ (L : ℤ) ∣ m j - m k - c := by
    rw [← dvd_neg]
    ring_nf
  rw [h1, sum_exp_two_pi_div_zpow_pow hL]
  simp only [h2]
  split_ifs with h
  · rw [← mul_assoc, inv_mul_cancel₀ hL', one_mul]
  · rw [zero_mul, mul_zero]

/-- **An operator is the sum of its parts.** -/
theorem sum_shiftPart {L : ℕ} (hL : 0 < L) (m : κ → ℤ) (X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) :
    ∑ c ∈ range L, shiftPart L m X c = X := by
  have hL' : (0 : ℤ) < L := Nat.cast_pos.2 hL
  refine ext_matrixElement (Finsupp.basisSingleOne (R := ℂ) (ι := κ)) fun j k ↦ ?_
  rw [_root_.sum_apply, lp.coeFn_sum, Finset.sum_apply]
  simp only [shiftPart_apply hL]
  have h0 := Int.emod_nonneg (m j - m k) hL'.ne'
  have h1 := Int.emod_lt_of_pos (m j - m k) hL'
  rw [sum_eq_single ((m j - m k) % L).toNat, ite_eq_left]
  · rw [Int.toNat_of_nonneg h0]
    exact Int.dvd_self_sub_emod
  · intro c hc hne
    refine ite_eq_right fun h ↦ hne ?_
    have h2 : (c : ℤ) < L := by exact_mod_cast mem_range.1 hc
    have h3 : (c : ℤ) % L = (m j - m k) % L := Int.modEq_iff_dvd.2 h
    rw [Int.emod_eq_of_lt (Int.natCast_nonneg c) h2] at h3
    omega
  · intro h
    exact (h (mem_range.2 (by omega))).elim

/-- An operator that commutes with `X` and preserves the charge commutes with the parts of `X`. -/
theorem commute_shiftPart {Q X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (h : Commute Q X) {m : κ → ℤ}
    (hQ : ∀ k j, Q (toL2 b (b k)) j ≠ 0 → m j = m k) (L : ℕ) (c : ℤ) :
    Commute Q (shiftPart L m X c) :=
  .smul_right (Commute.sum_right _ _ _ fun n _ ↦ .smul_right (by
    rw [unitaryRotation_pow, conjIsometry_apply, ← Unitary.coe_star, star_unitaryRotation]
    exact ((commute_unitaryRotation _ hQ).symm.mul_right h).mul_right
      (commute_unitaryRotation _ hQ).symm) _) _

/-- **The decomposition of an operator into shifts of integer charges.** If the bounded operator `X`
changes each of the finitely many integer charges `g_i` by at most `r`, it is the sum of
`(2 r + 1)^{|I|}` operators with norm at most `‖X‖`, with matrix elements among those of `X`, each
of which changes every `g_i` by a fixed number. Operators that commute with `X` and preserve the
charges commute with the parts. -/
theorem exists_shift_decomposition {I : Type*} [Fintype I] {g : I → κ → ℤ} {r : ℕ}
    {X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hX : ∀ i k j, X (toL2 b (b k)) j ≠ 0 → |g i j - g i k| ≤ r) :
    ∃ Y : Fin ((2 * r + 1) ^ Fintype.card I) → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), X = ∑ c, Y c ∧
      ∀ c, ‖Y c‖ ≤ ‖X‖ ∧
        (∀ k j, Y c (toL2 b (b k)) j ≠ 0 → X (toL2 b (b k)) j ≠ 0) ∧
        (∀ Q, Commute Q X → (∀ i k j, Q (toL2 b (b k)) j ≠ 0 → g i j = g i k) →
          Commute Q (Y c)) ∧
        ∃ d : I → ℤ, (∀ i, |d i| ≤ r) ∧
          ∀ k j, Y c (toL2 b (b k)) j ≠ 0 → ∀ i, g i j = g i k + d i := by
  classical
  set L := (2 * r + 1) ^ Fintype.card I with hLdef
  have hL : 0 < L := by positivity
  let e := Fintype.equivFin I
  let m : κ → ℤ := fun k ↦ ∑ i, ((2 * r + 1 : ℕ) : ℤ) ^ (e i : ℕ) * g i k
  refine ⟨fun c ↦ shiftPart L m X (c : ℕ), ?_, fun c ↦ ⟨norm_shiftPart_le hL _ _ _,
    fun k j h ↦ ?_, fun Q hQ hg ↦ commute_shiftPart hQ (b := b) (fun k j h ↦
      sum_congr rfl fun i _ ↦ by rw [hg i k j h]) _ _, ?_⟩⟩
  · rw [Fin.sum_univ_eq_sum_range (fun c ↦ shiftPart L m X (c : ℤ)) L, sum_shiftPart hL]
  · rw [shiftPart_apply hL] at h
    exact (ite_ne_right_iff.1 h).2
  · by_cases hc : ∃ k j, shiftPart L m X (c : ℕ) (toL2 b (b k)) j ≠ 0
    · obtain ⟨k₀, j₀, h₀⟩ := hc
      rw [shiftPart_apply hL] at h₀
      obtain ⟨hd₀, hx₀⟩ := ite_ne_right_iff.1 h₀
      refine ⟨fun i ↦ g i j₀ - g i k₀, fun i ↦ hX i k₀ j₀ hx₀, fun k j h i ↦ ?_⟩
      rw [shiftPart_apply hL] at h
      obtain ⟨hd, hx⟩ := ite_ne_right_iff.1 h
      have h1 : (((2 * r + 1 : ℕ) : ℤ)) ^ Fintype.card I ∣ ∑ i, ((2 * r + 1 : ℕ) : ℤ) ^ (e i : ℕ) *
          ((g i j - g i k) - (g i j₀ - g i k₀)) := by
        have h2 := dvd_sub hd hd₀
        have h3 : m j - m k - (c : ℕ) - (m j₀ - m k₀ - (c : ℕ)) =
            ∑ i, ((2 * r + 1 : ℕ) : ℤ) ^ (e i : ℕ) *
              ((g i j - g i k) - (g i j₀ - g i k₀)) := by
          simp only [m, mul_sub, sum_sub_distrib]
          ring
        rw [h3, hLdef] at h2
        exact_mod_cast h2
      have h2 := LGT.eq_zero_of_dvd_sum_pow_mul (fun i ↦ (e i : ℕ)) univ
        (fun i _ i' _ h ↦ e.injective (Fin.ext h)) (fun i _ ↦ (e i).isLt)
        (fun i ↦ (g i j - g i k) - (g i j₀ - g i k₀)) (fun i _ ↦ ?_) h1 i (mem_univ i)
      · simp only at h2 ⊢
        lia
      · have h3 := abs_le.1 (hX i k j hx)
        have h4 := abs_le.1 (hX i k₀ j₀ hx₀)
        rw [abs_lt]
        push_cast
        constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
    · push Not at hc
      exact ⟨0, fun i ↦ by simp, fun k j h ↦ (h (hc k j)).elim⟩

end ManyBody

end
