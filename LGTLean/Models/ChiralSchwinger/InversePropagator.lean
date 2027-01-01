/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.ChiralSchwinger.InterpolatedKernel

/-!
# The chiral Schwinger model with interpolated gauge fields: Lemma 1 of the source for `a > 1`

C. Gattringer, arXiv:hep-lat/9604002v1, writes the effective action in the fields `φ₁(n) = A₂(n +
e₁) - A₂(n)` and `φ₂(n) = A₁(n + e₂) - A₁(n)`. Its kernel is the matrix `Ĉ⁻¹(q)` of (4.7), and
`D(q)` is the determinant of this matrix. Lemma 1 of the source: the real part of `D(q)` is
positive for `a ≥ 2` and `g > 0`. This file states the result for the matrix as the source writes
it:

* `LGT.ChiralSchwinger.re_det_inversePropagator_pos`: `Re D(q) > 0` for every `a > 1`.

The matrix is defined for `q₁, q₂ ∉ 2πℤ`. The kernel for the gauge field `A`, defined for all `q ∉
(2πℤ)²`, is in `LGTLean/Models/ChiralSchwinger/InterpolatedKernel.lean`; the two are related by
`LGT.ChiralSchwinger.kernel_eq_inversePropagator`, and their determinants by the factor `(2 - 2cos
q₁)(2 - 2cos q₂)`.
-/

open ComplexConjugate Matrix

noncomputable section

namespace LGT

namespace ChiralSchwinger

/-- The common factor of the sums in (4.7). -/
def zoneWeight (r : ℝ × ℝ) : ℂ :=
  1 / (r.1 ^ 4 * r.2 ^ 4 * (r.1 ^ 2 + r.2 ^ 2))

/-- The brackets of (4.7). -/
def zoneBracket (a : ℝ) (r : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a + 1) * r.2 ^ 2 * (r.1 ^ 2 + r.2 ^ 2) - 2 * r.2 ^ 4 + Complex.I * 2 * r.1 * r.2 ^ 3,
      -2 * r.1 ^ 2 * r.2 ^ 2 + Complex.I * (r.1 ^ 3 * r.2 - r.1 * r.2 ^ 3);
      -2 * r.1 ^ 2 * r.2 ^ 2 + Complex.I * (r.1 ^ 3 * r.2 - r.1 * r.2 ^ 3),
      (a + 1) * r.1 ^ 2 * (r.1 ^ 2 + r.2 ^ 2) - 2 * r.1 ^ 4 - Complex.I * 2 * r.1 ^ 3 * r.2]

/-- **The matrix `Ĉ⁻¹(q)`**, with a coefficient `κ` in front of the gauge action; the source has
`κ = 1`. Source: (4.7). -/
def inversePropagator (κ g a : ℝ) (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun μ ν ↦ κ * !![1, -1; -1, 1] μ ν +
    g ^ 2 * ((2 - 2 * Real.cos q.1) * (2 - 2 * Real.cos q.2) : ℝ) *
      ∑' k : ℤ × ℤ, zoneWeight (zone q.1 k.1, zone q.2 k.2) *
        zoneBracket a (zone q.1 k.1, zone q.2 k.2) μ ν

theorem two_sub_two_cos (q : ℝ) : 2 - 2 * Real.cos q = halfSine q ^ 2 := by
  rw [halfSine, show q = 2 * (q / 2) by ring, Real.cos_two_mul',
    show 2 * (q / 2) / 2 = q / 2 by ring]
  linarith [Real.sin_sq_add_cos_sq (q / 2)]

variable {q : ℝ × ℝ}

/-- The kernel for `A` from the kernel for `φ`: `φ₁ = (e^{iq₁} - 1) A₂`, `φ₂ = (e^{iq₂} - 1) A₁`.
Source: (4.4). -/
theorem kernel_eq_inversePropagator (h₁ : halfSine q.1 ≠ 0) (h₂ : halfSine q.2 ≠ 0) (κ g a : ℝ) :
    kernel κ g a q =
      !![(halfSine q.2 : ℂ) ^ 2 * inversePropagator κ g a q 1 1,
          edgePhase q.1 * halfSine q.1 * conj (edgePhase q.2 * halfSine q.2) *
            inversePropagator κ g a q 0 1;
          conj (edgePhase q.1 * halfSine q.1) * (edgePhase q.2 * halfSine q.2) *
            inversePropagator κ g a q 0 1,
          (halfSine q.1 : ℂ) ^ 2 * inversePropagator κ g a q 0 0] := by
  have p1 := edgePhase_mul_conj q.1
  have p2 := edgePhase_mul_conj q.2
  have hm₁ : ∀ k : ℤ × ℤ, (shape q.1 k.1 : ℂ) = halfSine q.1 / zone q.1 k.1 := fun k ↦ by
    have h := shape_mul_zone q.1 k.1
    have h0 : zone q.1 k.1 ≠ 0 := fun h0 ↦ h₁ (by rw [← h, h0, mul_zero])
    rw [← h]
    push_cast
    rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 h0)]
  have hm₂ : ∀ k : ℤ × ℤ, (shape q.2 k.2 : ℂ) = halfSine q.2 / zone q.2 k.2 := fun k ↦ by
    have h := shape_mul_zone q.2 k.2
    have h0 : zone q.2 k.2 ≠ 0 := fun h0 ↦ h₂ (by rw [← h, h0, mul_zero])
    rw [← h]
    push_cast
    rw [mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 h0)]
  have hz₁ : ∀ k : ℤ × ℤ, (zone q.1 k.1 : ℂ) ≠ 0 := fun k ↦ Complex.ofReal_ne_zero.2 fun h0 ↦
    h₁ (by rw [← shape_mul_zone q.1 k.1, h0, mul_zero])
  have hz₂ : ∀ k : ℤ × ℤ, (zone q.2 k.2 : ℂ) ≠ 0 := fun k ↦ Complex.ofReal_ne_zero.2 fun h0 ↦
    h₂ (by rw [← shape_mul_zone q.2 k.2, h0, mul_zero])
  have hz : ∀ k : ℤ × ℤ, ((zone q.1 k.1 : ℂ) ^ 2 + (zone q.2 k.2 : ℂ) ^ 2) ≠ 0 := fun k ↦ by
    have := (zoneSq_pos (Or.inl h₁) k).ne'
    rw [zoneSq] at this
    exact_mod_cast this
  have hterm : ∀ (μ ν : Fin 2) (c : ℂ) (μ' ν' : Fin 2),
      (∀ k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) μ ν =
        c * (zoneWeight (zone q.1 k.1, zone q.2 k.2) *
          zoneBracket a (zone q.1 k.1, zone q.2 k.2) μ' ν')) →
      ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) μ ν =
        c * ∑' k : ℤ × ℤ, zoneWeight (zone q.1 k.1, zone q.2 k.2) *
          zoneBracket a (zone q.1 k.1, zone q.2 k.2) μ' ν' := fun μ ν c μ' ν' h ↦ by
    rw [tsum_congr h, tsum_mul_left]
  have t00 := hterm 0 0 ((halfSine q.2 : ℂ) ^ 2 * (halfSine q.1 ^ 2 * halfSine q.2 ^ 2)) 1 1
    fun k ↦ by
      simp only [fermionKernel, zoneWeight, zoneBracket, weight, norm_edge_zone_sq, of_apply,
        cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
      push_cast
      rw [hm₁, hm₂]
      have := hz k
      have := hz₁ k
      have := hz₂ k
      field_simp
  have t11 := hterm 1 1 ((halfSine q.1 : ℂ) ^ 2 * (halfSine q.1 ^ 2 * halfSine q.2 ^ 2)) 0 0
    fun k ↦ by
      simp only [fermionKernel, zoneWeight, zoneBracket, weight, norm_edge_zone_sq, of_apply,
        cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
      push_cast
      rw [hm₁, hm₂]
      have := hz k
      have := hz₁ k
      have := hz₂ k
      field_simp
  have t01 := hterm 0 1 (edgePhase q.1 * halfSine q.1 * (conj (edgePhase q.2) * halfSine q.2) *
    (halfSine q.1 ^ 2 * halfSine q.2 ^ 2)) 0 1 fun k ↦ by
      simp only [fermionKernel, zoneWeight, zoneBracket, weight, norm_edge_zone_sq, of_apply,
        cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
      rw [edge_zone, edge_zone, map_mul, Complex.conj_ofReal]
      push_cast
      rw [hm₁, hm₂]
      have := hz k
      have := hz₁ k
      have := hz₂ k
      field_simp
  have t10 := hterm 1 0 (conj (edgePhase q.1) * halfSine q.1 * (edgePhase q.2 * halfSine q.2) *
    (halfSine q.1 ^ 2 * halfSine q.2 ^ 2)) 0 1 fun k ↦ by
      simp only [fermionKernel, zoneWeight, zoneBracket, weight, norm_edge_zone_sq, of_apply,
        cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
      rw [edge_zone, edge_zone, map_mul, Complex.conj_ofReal]
      push_cast
      rw [hm₁, hm₂]
      have := hz k
      have := hz₁ k
      have := hz₂ k
      field_simp
  ext μ ν
  fin_cases μ <;> fin_cases ν
  · change κ * (conj (curl q 0) * curl q 0) + g ^ 2 *
      ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) 0 0 =
        (halfSine q.2 : ℂ) ^ 2 * inversePropagator κ g a q 1 1
    rw [t00, inversePropagator, of_apply, two_sub_two_cos, two_sub_two_cos]
    simp only [curl, cons_val_zero, cons_val_one, exp_sub_one_eq, map_neg, map_mul,
      Complex.conj_ofReal, of_apply, cons_val', cons_val_fin_one]
    push_cast
    linear_combination (κ * (halfSine q.2 : ℂ) ^ 2) * p2
  · change κ * (conj (curl q 0) * curl q 1) + g ^ 2 *
      ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) 0 1 =
        edgePhase q.1 * halfSine q.1 * conj (edgePhase q.2 * halfSine q.2) *
          inversePropagator κ g a q 0 1
    rw [t01, inversePropagator, of_apply, two_sub_two_cos, two_sub_two_cos]
    simp only [curl, cons_val_zero, cons_val_one, exp_sub_one_eq, map_neg, map_mul,
      Complex.conj_ofReal, of_apply, cons_val', cons_val_fin_one]
    push_cast
    ring
  · change κ * (conj (curl q 1) * curl q 0) + g ^ 2 *
      ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) 1 0 =
        conj (edgePhase q.1 * halfSine q.1) * (edgePhase q.2 * halfSine q.2) *
          inversePropagator κ g a q 0 1
    rw [t10, inversePropagator, of_apply, two_sub_two_cos, two_sub_two_cos]
    simp only [curl, cons_val_zero, cons_val_one, exp_sub_one_eq, map_mul,
      Complex.conj_ofReal, of_apply, cons_val', cons_val_fin_one]
    push_cast
    ring
  · change κ * (conj (curl q 1) * curl q 1) + g ^ 2 *
      ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) 1 1 =
        (halfSine q.1 : ℂ) ^ 2 * inversePropagator κ g a q 0 0
    rw [t11, inversePropagator, of_apply, two_sub_two_cos, two_sub_two_cos]
    simp only [curl, cons_val_zero, cons_val_one, exp_sub_one_eq, map_mul,
      Complex.conj_ofReal, of_apply, cons_val', cons_val_fin_one]
    push_cast
    linear_combination (κ * (halfSine q.1 : ℂ) ^ 2) * p1

/-- The two determinants differ by the factor `(2 - 2cos q₁)(2 - 2cos q₂)`. -/
theorem det_kernel_eq_inversePropagator (h₁ : halfSine q.1 ≠ 0) (h₂ : halfSine q.2 ≠ 0)
    (κ g a : ℝ) : (kernel κ g a q).det =
      (((2 - 2 * Real.cos q.1) * (2 - 2 * Real.cos q.2) : ℝ) : ℂ) *
        (inversePropagator κ g a q).det := by
  have hs : inversePropagator κ g a q 1 0 = inversePropagator κ g a q 0 1 := rfl
  rw [kernel_eq_inversePropagator h₁ h₂, det_fin_two_of, det_fin_two, hs, two_sub_two_cos,
    two_sub_two_cos]
  simp only [map_mul, Complex.conj_ofReal]
  push_cast
  linear_combination (-(halfSine q.1 : ℂ) ^ 2 * halfSine q.2 ^ 2 *
    inversePropagator κ g a q 0 1 ^ 2) * (edgePhase_mul_conj q.1 *
      (edgePhase q.2 * conj (edgePhase q.2)) + edgePhase_mul_conj q.2)

/-- **Lemma 1 of the source for every `a > 1`**: the real part of `D(q) = det Ĉ⁻¹(q)` is positive
for `g ≠ 0` and `q₁, q₂ ∉ 2πℤ`. The source has `a ≥ 2`, arXiv:hep-lat/9604002v1, Lemma 1 of the
appendix, and leaves `1 < a < 2` open (after (4.9)). With `κ = 1` this is the matrix of the
source; with `κ = 0` its determinant is the term `g⁴ a² D₂(q)` of (4.9). -/
theorem re_det_inversePropagator_pos (h₁ : ∀ n : ℤ, q.1 ≠ 2 * Real.pi * n)
    (h₂ : ∀ n : ℤ, q.2 ≠ 2 * Real.pi * n) {κ g a : ℝ} (hκ : 0 ≤ κ) (hg : g ≠ 0) (ha : 1 < a) :
    0 < (inversePropagator κ g a q).det.re := by
  have hs : ∀ x : ℝ, (∀ n : ℤ, x ≠ 2 * Real.pi * n) → halfSine x ≠ 0 := fun x hx h ↦ by
    obtain ⟨n, hn⟩ := (halfSine_eq_zero_iff x).1 h
    refine hx (-n) ?_
    rw [zone] at hn
    push_cast
    linarith
  have h := re_det_kernel_pos (Or.inl (hs _ h₁)) hκ hg ha
  rw [det_kernel_eq_inversePropagator (hs _ h₁) (hs _ h₂), Complex.re_ofReal_mul] at h
  refine pos_of_mul_pos_right h ?_
  rw [two_sub_two_cos, two_sub_two_cos]
  positivity

end ChiralSchwinger

end LGT

end
