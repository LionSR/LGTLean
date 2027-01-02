/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Winding.ManyPowers
import LGTLean.Net.Winding.Spectrum

/-!
# Counting on the full torus

A two-dimensional mode changes by at most 2/L² on each flip. With a
square of side n the product test thus costs a constant times 1/n² and
the power test a constant times M³/L². No relation between n and M
apart from the momentum separation is needed.
-/

open Filter Finset
open scoped BigOperators

noncomputable section

namespace LGT.Winding

variable {N K : ℕ} [NeZero N] [NeZero K] {Ω ι : Type*} [Fintype Ω] [Fintype ι]
  {ψ : EuclideanSpace ℂ Ω} {U : Ω → Ω} {τ : ι → Ω → Ω}
  {H : Module.End ℂ (EuclideanSpace ℂ Ω)} {T S : Equiv.Perm Ω}
  {B : ZMod N → ZMod K → Ω → ℂ} {b r d E n e₁ u : ℝ} {L M : ℕ}

/-- A finite family of orthonormal, even excitations from a plane
of translated observables. The error bounds on the variation, the
first difference and the two-dimensional modes are those of squares. -/
theorem exists_tower_plane
    (A : IsFlipHamiltonian H ψ U τ b E)
    (P : ∀ k, TwistedOrbit ψ T U (fun j ↦ B j k) τ L r (4 / n ^ 2) e₁ (2 / n) d)
    (hS : ∀ x, ψ (S x) = ψ x) (h₂ : ∀ j k x, B j k (S x) = B j (k + 1) x)
    (hvar : ∀ x, ∑ a, (𝔼 j, 𝔼 k, ‖B j k (τ a x) - B j k x‖) ^ 2 ≤ 4 / (L : ℝ) ^ 2)
    (hb : 0 < b) (hr : 0 < r) (hd : 0 < d) (hn : 0 < n) (hL : 0 < L)
    (hM : 0 < M) (hs : (M : ℝ) ≤ d * n / 2)
    (hprod : 32 * b * r / (d ^ 2 * n ^ 2) ≤ u)
    (hpow : 64 * b * r * (M : ℝ) ^ 3 / (d ^ 2 * (L : ℝ) ^ 2) ≤ u) :
    ∃ (m : ℕ) (v : Fin m → EuclideanSpace ℂ Ω) (e : Fin m → ℝ),
      (M : ℝ) / 4 ≤ m + 1 ∧ Orthonormal ℂ v ∧
      ∀ i, (∀ x, v i (U x) = v i x) ∧ E < e i ∧
        e i ≤ E + u ∧ H (v i) = (e i : ℂ) • v i := by
  have hu : 0 < u := lt_of_lt_of_le (by positivity) hprod
  have hstep : (d * n / 4 * (2 / n)) ^ 2 ≤ d ^ 2 / 4 := by field_simp; norm_num
  have hsep (t : ℕ) (_ : t ∣ L) (_ : Odd (L / t)) (h : 2 * (d * n / 4) < t) : M ≤ t := by
    exact_mod_cast (show (M : ℝ) ≤ t by linarith only [hs, h])
  have hprod' : b * (r * (4 * (4 / n ^ 2))) ≤ u * d ^ 2 / 2 := by
    field_simp at hprod ⊢
    linarith only [hprod]
  have hpow' : b * (2 * r * (4 / (L : ℝ) ^ 2) * (2 * (M : ℝ)) ^ 2) ≤
      u * (d ^ 2 / (M : ℝ)) / 2 := by
    field_simp at hpow ⊢
    linarith only [hpow]
  refine A.exists_excitations (P 0).unit fun m v W ↦ ?_
  rcases TwistedOrbit.count_plane P hvar W hS h₂ hd.le hu hb.le hr.le (by positivity)
    (by positivity : 0 ≤ d ^ 2 / (M : ℝ)) hL (by positivity : 0 ≤ d * n / 4)
    hstep hsep hprod' hpow' with h | h
  · rw [Fintype.card_fin, ← mul_div_assoc, le_div_iff₀ (by positivity)] at h
    apply (mul_le_mul_iff_right₀ (show 0 < d ^ 2 by positivity)).mp
    linarith only [h]
  rw [Fintype.card_fin] at h
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- **Tower estimate from a square by the two differences.** Every
M ≤ R is admissible. One may take R comparable with the side n of the
square. The window then has size proportional to M²/L² + 1/n². -/
theorem exists_tower_many {R : ℕ} [NeZero L]
    {B : ZMod (2 * L) → ZMod (2 * L) → Ω → ℂ}
    (A : IsFlipHamiltonian H ψ U τ b E)
    (P : ∀ k, TwistedOrbit ψ T U (fun j ↦ B j k) τ L r (4 / n ^ 2) e₁ (2 / n) d)
    (hS : ∀ x, ψ (S x) = ψ x) (h₂ : ∀ j k x, B j k (S x) = B j (k + 1) x)
    (hs : ∀ j k x, ‖B j (k + 1) x - B j k x‖ ≤ 2 / n)
    (hvar : ∀ x, ∑ a, (𝔼 j, 𝔼 k, ‖B j k (τ a x) - B j k x‖) ^ 2 ≤ 4 / (L : ℝ) ^ 2)
    (hb : 0 < b) (hr : 0 < r) (hd : 0 < d) (hn : 0 < n)
    (hM : M ≤ R) (hR : 0 < R) (hL : R ≤ 2 * L) (hsep : (R : ℝ) ^ 2 ≤ d * n ^ 2 / 64)
    (he : 256 * b * r / d * ((M : ℝ) ^ 2 / (L : ℝ) ^ 2 + 64 / (R : ℝ) ^ 2) ≤ u) :
    ∃ (m : ℕ) (v : Fin m → EuclideanSpace ℂ Ω) (e : Fin m → ℝ),
      (M : ℝ) / 28 ≤ m + 1 ∧ Orthonormal ℂ v ∧
      ∀ i, (∀ x, v i (U x) = v i x) ∧ E < e i ∧
        e i ≤ E + u ∧ H (v i) = (e i : ℂ) • v i := by
  let c := 4 * ((M : ℝ) ^ 2 + (4 * ((2 * L : ℕ) : ℝ) / R) ^ 2) / d
  have hc : 0 ≤ c := by unfold c; positivity
  have hu : 0 < u := lt_of_lt_of_le (by positivity) he
  have hcut : 2 * (2 * (R : ℝ) * (2 / n)) ^ 2 ≤ d / 2 := by
    field_simp
    linarith only [hsep]
  have he' : b * (2 * r * (4 / (L : ℝ) ^ 2) * (2 : ℝ) ^ 2) * c ≤ u / 2 := by
    refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right he (by norm_num : (0 : ℝ) ≤ 2))
    have hL' := NeZero.pos L
    unfold c
    push_cast
    field_simp
    ring
  refine A.exists_excitations (P 0).unit fun m v W ↦ ?_
  have h := TwistedOrbit.count_many_powers P hvar W hS h₂ hs hu hb.le hr.le (by positivity)
    hM hR hL hcut hc (by unfold c; rw [div_mul_cancel₀ _ hd.ne']) he'
  rw [Fintype.card_fin] at h
  linarith

end LGT.Winding
