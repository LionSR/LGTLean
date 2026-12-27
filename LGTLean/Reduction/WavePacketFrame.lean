/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BlochFrame
import LGTLean.Reduction.BlochMatrixLimit
import LGTLean.Reduction.WavePacket

/-!
# Wave packets of several vectors for each point

Let `g_{(x, q)}` be vectors for the points `x` of a torus and `q` in a finite set, and let the
operator `H` have the matrix `N(χ)` in the plane waves `∑_x χ(x) g_{(x, q)}`. Let `v` be a vector
that is nearly an eigenvector of `N(χ)` with the eigenvalue `z` for the characters `χ` close to the
momentum `k₀`. Then the wave packet `∑_x φ(x) ∑_q v_q g_{(x, q)}` with a plane wave `φ` of momentum
`k₀` on a box with `N^D` points is nearly an eigenvector of `H`: the square norm of its image under
`H - z` is at most `B (ε N^D + 2 D C N^{D - 1})`, with constants that do not depend on the torus
(`LGT.norm_packet_frame_sq_le`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset ManyBody Matrix
open scoped InnerProductSpace

noncomputable section

namespace LGT

variable {D L : ℕ} [NeZero L] {Q : Type*} [Fintype Q] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {Φ g y : (Fin D → ZMod L) × Q → H}

/-- **The norm of the image of a wave packet.** -/
theorem norm_packet_frame_sq_le (hΦ : Orthonormal ℂ Φ) {c c' : (Fin D → ZMod L) → Matrix Q Q ℂ}
    (hg : ∀ x q', g (x, q') = ∑ z, ∑ q, c z q q' • Φ (z + x, q))
    (hy : ∀ x q', y (x, q') = ∑ z, ∑ q, c' z q q' • Φ (z + x, q)) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ (χ : AddChar (Fin D → ZMod L) ℂ) (u : Q → ℂ), ‖∑ q, u q • ∑ x, χ x • g (x, q)‖ ^ 2 ≤
      B * (Fintype.card (Fin D → ZMod L) * ∑ q, ‖u q‖ ^ 2)) (w : Fin D → ZMod L) (v : Q → ℂ)
    {z : ℂ} {k₀ : Fin D → ℝ} {ε C : ℝ} (hC : 0 ≤ C)
    (he : ∀ χ : AddChar (Fin D → ZMod L) ℂ, ∃ N : Matrix Q Q ℂ,
      (∀ q', ∑ x, χ x • y (x, q') = ∑ q, N q q' • ∑ x, χ x • g (x, q)) ∧
      ∑ q, ‖(N *ᵥ v) q - z * v q‖ ^ 2 ≤ ε + C * ∑ μ,
        ‖χ (Pi.single μ 1) - Complex.exp (Complex.I * k₀ μ)‖ ^ 2) {N : ℕ} (hN : N < L) :
    ‖∑ x, boxPacket N (fun μ ↦ Complex.exp (Complex.I * k₀ μ)) x •
      ∑ q, v q • (y (x + w, q) - z • g (x + w, q))‖ ^ 2 ≤
        B * (ε * N ^ D + C * (D * (2 * N ^ (D - 1)))) := by
  classical
  have hω : ∀ μ, ‖Complex.exp (Complex.I * k₀ μ)‖ = 1 := fun μ ↦ by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  set f : (Fin D → ZMod L) → H := fun x ↦ ∑ q, v q • (y (x + w, q) - z • g (x + w, q)) with hf
  have hinv : ∀ u x x', ⟪f (x + u), f (x' + u)⟫_ℂ = ⟪f x, f x'⟫_ℂ := fun u x x' ↦ by
    simp only [hf, sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_sub_left,
      inner_sub_right, add_right_comm _ u w, inner_expansion_shift hΦ hg hg,
      inner_expansion_shift hΦ hg hy, inner_expansion_shift hΦ hy hg,
      inner_expansion_shift hΦ hy hy]
  have hplane : ∀ (χ : AddChar (Fin D → ZMod L) ℂ) (N : Matrix Q Q ℂ),
      (∀ q', ∑ x, χ x • y (x, q') = ∑ q, N q q' • ∑ x, χ x • g (x, q)) →
      ∑ x, χ x • f x = χ (-w) • ∑ q, ((N *ᵥ v) q - z * v q) • ∑ x, χ x • g (x, q) := by
    intro χ N hN
    have h1 : ∑ x, χ x • f x = χ (-w) • ∑ x, χ x • ∑ q, v q • (y (x, q) - z • g (x, q)) := by
      rw [← Equiv.sum_comp (Equiv.addRight w) fun x ↦
        χ x • ∑ q, v q • (y (x, q) - z • g (x, q)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Equiv.coe_addRight, smul_smul, ← AddChar.map_add_eq_mul, neg_add_eq_sub,
        add_sub_cancel_right]
    have h2 : ∑ x, χ x • ∑ q, v q • (y (x, q) - z • g (x, q)) =
        ∑ q, v q • (∑ x, χ x • y (x, q) - z • ∑ x, χ x • g (x, q)) := by
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [smul_sub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      module
    rw [h1, h2]
    congr 1
    simp_rw [hN, smul_sub, sub_smul, Finset.sum_sub_distrib, Finset.smul_sum (r := v _)]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      simp_rw [smul_smul]
      rw [← Finset.sum_smul]
      congr 1
      exact Finset.sum_congr rfl fun q' _ ↦ mul_comm _ _
    · exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul, mul_comm]
  have h1 := norm_wavePacket_sq_le (g := f) hinv (ε := B * ε) (C := B * C)
    (v := fun μ : Fin D ↦ Pi.single μ 1) (ω := fun μ ↦ Complex.exp (Complex.I * k₀ μ))
    (fun χ ↦ by
      obtain ⟨N, hN1, hN2⟩ := he χ
      rw [hplane χ N hN1, norm_smul, AddChar.norm_apply, one_mul]
      refine (hB χ _).trans ?_
      have h2 := mul_le_mul_of_nonneg_left hN2
        (mul_nonneg hB0 (Nat.cast_nonneg (α := ℝ) (Fintype.card (Fin D → ZMod L))))
      refine (le_of_eq ?_).trans (h2.trans (le_of_eq ?_)) <;> ring)
    (boxPacket N fun μ ↦ Complex.exp (Complex.I * k₀ μ))
  refine h1.trans ?_
  rw [sum_norm_boxPacket_sq hN.le hω, mul_add, mul_assoc, mul_assoc]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC) hB0)
  refine (Finset.sum_le_sum fun μ _ ↦ sum_norm_boxPacket_sub_sq_le hN hω μ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The constants of a wave packet**: an energy resolution `ε` and a side length `N`. -/
theorem exists_packet_constants (D : ℕ) {κ B : ℝ} (hκ : 0 < κ) (hB : 0 < B) : ∃ ε > 0,
    ∀ C : ℝ, 0 ≤ C → ∃ N : ℕ, 0 < N ∧
      B * (ε * N ^ D + C * (D * (2 * N ^ (D - 1)))) ≤ κ ^ 2 * N ^ D := by
  refine ⟨κ ^ 2 / (2 * B), by positivity, fun C hC ↦
    ⟨⌈4 * B * D * C / κ ^ 2⌉₊ + 1, Nat.succ_pos _, ?_⟩⟩
  set N : ℕ := ⌈4 * B * D * C / κ ^ 2⌉₊ + 1 with hN
  have h1 : 4 * B * D * C / κ ^ 2 ≤ N := by
    refine (Nat.le_ceil _).trans ?_
    rw [hN]
    push_cast
    linarith
  rw [div_le_iff₀ (by positivity)] at h1
  have h2 : B * (κ ^ 2 / (2 * B) * N ^ D) = κ ^ 2 * N ^ D / 2 := by
    field_simp
  rw [mul_add, h2]
  rcases D with _ | D
  · have : (0 : ℝ) < κ ^ 2 := by positivity
    simp only [Nat.cast_zero, zero_mul, mul_zero, pow_zero, mul_one, add_zero]
    linarith
  · rw [Nat.add_sub_cancel, pow_succ (N : ℝ) D]
    have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (Nat.cast_nonneg (α := ℝ) N) D)
    linarith

/-- An eigenvector with the square norm one, for a point of the spectrum of a matrix. -/
theorem exists_unit_eigenvector [DecidableEq Q] {M : Matrix Q Q ℂ} {z : ℂ}
    (hz : z ∈ spectrum ℂ M) : ∃ v : Q → ℂ, ∑ q, ‖v q‖ ^ 2 = 1 ∧ M *ᵥ v = z • v := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hz
  obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hz
  rw [sub_mulVec, sub_eq_zero, Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec] at hv0
  have h1 : 0 < ∑ q, ‖v q‖ ^ 2 := by
    obtain ⟨q, hq⟩ := Function.ne_iff.1 hv
    exact Finset.sum_pos' (fun q _ ↦ sq_nonneg _) ⟨q, Finset.mem_univ q, by
      have := norm_pos_iff.2 hq
      positivity⟩
  set r : ℝ := (Real.sqrt (∑ q, ‖v q‖ ^ 2))⁻¹ with hr
  refine ⟨(r : ℂ) • v, ?_, by rw [mulVec_smul, ← hv0, smul_comm]⟩
  simp_rw [Pi.smul_apply, norm_smul, mul_pow, ← Finset.mul_sum, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  rw [hr, inv_pow, Real.sq_sqrt h1.le, inv_mul_cancel₀ h1.ne']

end LGT

end
