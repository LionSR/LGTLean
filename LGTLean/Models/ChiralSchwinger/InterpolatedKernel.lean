/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The chiral Schwinger model with interpolated gauge fields: the kernel of the effective action

C. Gattringer, arXiv:hep-lat/9604002v1, puts the gauge field of the chiral Schwinger model on the
lattice `ℤ²`, interpolates it to the plane, and takes the continuum determinant of the fermions,
with its regularization parameter `a` of Jackiw and Rajaraman. The effective action with the
noncompact gauge action is quadratic in the gauge field. Its kernel at the momentum `q` is a
complex matrix of size two, a sum over all momenta `q + 2πk`, `k ∈ ℤ²`.

The source proves (Lemma 1 of the appendix) that the real part of the determinant of the kernel is
positive for `a ≥ 2`, so that the propagator exists. In the continuum this holds for `a > 1`, and
the source says "We were not able to extend the proof given in the Appendix to values `a > 1`".
This file proves it for every `a > 1` and shows that the range cannot be larger:

* `LGT.ChiralSchwinger.re_det_kernel_pos`: for `a > 1`, `g ≠ 0` and `q ∉ (2πℤ)²` the real part of
  the determinant is positive;
* `LGT.ChiralSchwinger.re_det_kernel_pos_iff`: it is positive for all `g > 0` and all such `q` if
  and only if `a > 1`;
* `LGT.ChiralSchwinger.det_kernel_one_eq_zero`: at `a = 1` the kernel is singular on the line `q₁
  = π`.

## Proof

Up to a unitary diagonal matrix the entries are linear combinations of five real sums `A, B, u, X,
Y` (`LGT.ChiralSchwinger.latticeSums`). With `m_μ = 2 sin(q_μ/2)`, `t = κ + 2g²u` and `b = a - 1`,

  `Re det = g² b t (m₁² A + m₂² B) + g⁴ b² A B + g⁴ (m₁² X + m₂² Y)²`,

where `κ` is the coefficient of the gauge action. In the source the last square is replaced by a
part of it, which leaves the term `(a - 1)² - 1`.
-/

open ComplexConjugate Matrix

noncomputable section

namespace LGT

namespace ChiralSchwinger

/-! ### The kernel -/

/-- The momentum `r = q + 2πk`. Source: (4.8). -/
def zone (q : ℝ) (k : ℤ) : ℝ :=
  q + 2 * Real.pi * k

/-- The function `(e^{ix} - 1)/x` of the interpolation, with its limit `i` at `x = 0`; see
`LGT.ChiralSchwinger.edge_eq`. -/
def edge (x : ℝ) : ℂ :=
  Complex.I * Complex.exp (Complex.I * (x / 2 : ℝ)) * Real.sinc (x / 2)

/-- The factor `(2 - 2cos p₁)/p₁² · (2 - 2cos p₂)/p₂² · 1/p²` of (2.11). -/
def weight (r : ℝ × ℝ) : ℂ :=
  (‖edge r.1‖ ^ 2 * ‖edge r.2‖ ^ 2 / (r.1 ^ 2 + r.2 ^ 2) : ℝ)

/-- **The kernel of the fermion determinant** for the interpolated gauge field, in one Brillouin
zone. Source: (2.11), (2.12). -/
def fermionKernel (a : ℝ) (r : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![weight r * ((a + 1) * (r.1 ^ 2 + r.2 ^ 2) - 2 * r.1 ^ 2 - 2 * Complex.I * r.1 * r.2) *
        (‖edge r.2‖ ^ 2 : ℝ),
      weight r * (-2 * r.1 * r.2 + Complex.I * (r.1 ^ 2 - r.2 ^ 2)) *
        (edge r.1 * conj (edge r.2));
      weight r * (-2 * r.1 * r.2 + Complex.I * (r.1 ^ 2 - r.2 ^ 2)) *
        (conj (edge r.1) * edge r.2),
      weight r * ((a + 1) * (r.1 ^ 2 + r.2 ^ 2) - 2 * r.2 ^ 2 + 2 * Complex.I * r.1 * r.2) *
        (‖edge r.1‖ ^ 2 : ℝ)]

/-- The coefficients of the field strength, `F₁₂(q) = ∑_μ v_μ(q) A_μ(q)`. Source: (2.2). -/
def curl (q : ℝ × ℝ) : Fin 2 → ℂ :=
  ![-(Complex.exp (Complex.I * q.2) - 1), Complex.exp (Complex.I * q.1) - 1]

/-- **The kernel of the effective action** `½ ∫ A_μ(-q) K_{μν}(q) A_ν(q)` for the noncompact gauge
action with coefficient `κ`: `κ = 1` is the action of the source, `κ = 0` the fermion determinant
alone. Source: (2.1), (2.11), (2.16). -/
def kernel (κ g a : ℝ) (q : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  of fun μ ν ↦ κ * (conj (curl q μ) * curl q ν) +
    g ^ 2 * ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) μ ν

/-! ### The functions of the interpolation -/

/-- `m = 2 sin(q/2)`. -/
def halfSine (q : ℝ) : ℝ :=
  2 * Real.sin (q / 2)

/-- `s_k = 2 sin(q/2) / (q + 2πk)`, with the limit where the denominator vanishes. -/
def shape (q : ℝ) (k : ℤ) : ℝ :=
  (-1) ^ k * Real.sinc (zone q k / 2)

/-- The phase `i e^{iq/2}`. -/
def edgePhase (q : ℝ) : ℂ :=
  Complex.I * Complex.exp (Complex.I * (q / 2 : ℝ))

theorem edgePhase_mul_conj (q : ℝ) : edgePhase q * conj (edgePhase q) = 1 := by
  rw [edgePhase, map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have h : Complex.exp (Complex.I * (q / 2 : ℝ)) * Complex.exp (-Complex.I * (q / 2 : ℝ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  linear_combination -Complex.I ^ 2 * h - Complex.I_sq

theorem exp_sub_one_eq (q : ℝ) :
    Complex.exp (Complex.I * q) - 1 = edgePhase q * halfSine q := by
  have h1 : Complex.exp (Complex.I * q) =
      Complex.exp (Complex.I * (q / 2 : ℝ)) * Complex.exp (Complex.I * (q / 2 : ℝ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have h2 : Complex.exp (Complex.I * (q / 2 : ℝ)) =
      (Real.cos (q / 2) : ℂ) + Real.sin (q / 2) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    push_cast
    rfl
  have h3 : (Real.sin (q / 2) : ℂ) ^ 2 + (Real.cos (q / 2) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq (q / 2)
  rw [h1, edgePhase, halfSine, h2]
  push_cast at h3 ⊢
  linear_combination h3 - (Complex.sin (q / 2) ^ 2) * Complex.I_sq

theorem edge_eq {x : ℝ} (hx : x ≠ 0) : edge x = (Complex.exp (Complex.I * x) - 1) / x := by
  have hx' : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx
  rw [exp_sub_one_eq, edge, Real.sinc_of_ne_zero (by positivity), edgePhase, halfSine]
  push_cast
  field_simp

theorem shape_mul_zone (q : ℝ) (k : ℤ) : shape q k * zone q k = halfSine q := by
  have h1 : Real.sinc (zone q k / 2) * zone q k = 2 * Real.sin (zone q k / 2) := by
    by_cases h : zone q k = 0
    · simp [h]
    · rw [Real.sinc_of_ne_zero (by positivity)]
      field_simp
  have h2 : Real.sin (zone q k / 2) = (-1) ^ k * Real.sin (q / 2) := by
    rw [zone, show (q + 2 * Real.pi * k) / 2 = q / 2 + k * Real.pi by ring, Real.sin_add_int_mul_pi]
  have h3 : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by
    rw [← mul_zpow]
    simp
  rw [shape, mul_assoc, h1, h2, halfSine]
  linear_combination (2 * Real.sin (q / 2)) * h3

theorem edge_zone (q : ℝ) (k : ℤ) : edge (zone q k) = edgePhase q * shape q k := by
  have h : Complex.exp (Complex.I * (zone q k / 2 : ℝ)) =
      Complex.exp (Complex.I * (q / 2 : ℝ)) * (-1) ^ k := by
    rw [zone, show Complex.I * (((q + 2 * Real.pi * k) / 2 : ℝ) : ℂ) =
      Complex.I * (q / 2 : ℝ) + k * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_add,
      Complex.exp_intCast_mul, Complex.exp_pi_mul_I]
  rw [edge, h, edgePhase, shape]
  push_cast
  ring

theorem norm_edge_zone_sq (q : ℝ) (k : ℤ) : ‖edge (zone q k)‖ ^ 2 = shape q k ^ 2 := by
  have h : ‖edgePhase q‖ = 1 := by
    have h1 := edgePhase_mul_conj q
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
    have h2 : ‖edgePhase q‖ ^ 2 = 1 := by exact_mod_cast h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  rw [edge_zone, norm_mul, h, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem shape_sq_le_one (q : ℝ) (k : ℤ) : shape q k ^ 2 ≤ 1 := by
  have h : |shape q k| ≤ 1 := by
    rw [shape, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow, one_mul]
    exact Real.abs_sinc_le_one _
  exact (sq_le_one_iff_abs_le_one _).2 h

theorem exists_shape_ne_zero (q : ℝ) : ∃ k, shape q k ≠ 0 := by
  by_cases h : halfSine q = 0
  · have h1 : Real.sin (q / 2) = 0 := by
      rw [halfSine] at h
      linarith
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h1
    refine ⟨-n, ?_⟩
    have h2 : zone q (-n) = 0 := by
      rw [zone]
      push_cast
      linarith
    rw [shape, h2, zero_div, Real.sinc_zero, mul_one]
    exact zpow_ne_zero _ (by norm_num)
  · refine ⟨0, fun h0 ↦ h ?_⟩
    rw [← shape_mul_zone q 0, h0, zero_mul]

/-- `q` is not a multiple of `2π`. -/
theorem halfSine_eq_zero_iff (q : ℝ) : halfSine q = 0 ↔ ∃ n : ℤ, zone q n = 0 := by
  constructor
  · intro h
    by_contra! h0
    obtain ⟨k, hk⟩ := exists_shape_ne_zero q
    exact mul_ne_zero hk (h0 k) ((shape_mul_zone q k).trans h)
  · rintro ⟨n, hn⟩
    rw [← shape_mul_zone q n, hn, mul_zero]

/-! ### Summability -/

/-- The bound `1/(1 + k²)`. -/
private def decay (k : ℤ) : ℝ :=
  1 / (1 + (k : ℝ) ^ 2)

private theorem decay_pos (k : ℤ) : 0 < decay k := by
  rw [decay]
  positivity

private theorem summable_decay : Summable decay := by
  refine Summable.of_norm_bounded_eventually
    (Real.summable_one_div_int_pow.2 (one_lt_two : 1 < 2)) ?_
  have : ({0} : Set ℤ)ᶜ ∈ Filter.cofinite := (Set.finite_singleton 0).compl_mem_cofinite
  filter_upwards [this] with k hk
  have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  rw [Real.norm_of_nonneg (decay_pos k).le, decay]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private theorem summable_decay_mul (c : ℝ) :
    Summable fun k : ℤ × ℤ ↦ c * (decay k.1 * decay k.2) :=
  (summable_decay.mul_of_nonneg summable_decay (fun k ↦ (decay_pos k).le)
    fun k ↦ (decay_pos k).le).mul_left c

private theorem one_add_sq_le (q : ℝ) (k : ℤ) : 1 + (k : ℝ) ^ 2 ≤ zone q k ^ 2 + (q ^ 2 + 1) := by
  have h1 : 2 * Real.pi * k = zone q k - q := by rw [zone]; ring
  have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have h3 : 2 * (k : ℝ) ^ 2 ≤ (2 * Real.pi * k) ^ 2 := by
    have : 2 ≤ (2 * Real.pi) ^ 2 := by nlinarith
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  rw [h1] at h3
  nlinarith [sq_nonneg (zone q k + q)]

private theorem shape_sq_le (q : ℝ) (k : ℤ) :
    shape q k ^ 2 ≤ (halfSine q ^ 2 + (q ^ 2 + 1)) * decay k := by
  rw [decay, mul_one_div, le_div_iff₀ (by positivity), ← shape_mul_zone q k]
  have h1 := mul_le_mul_of_nonneg_left (one_add_sq_le q k) (sq_nonneg (shape q k))
  have h2 := mul_le_mul_of_nonneg_right (shape_sq_le_one q k) (show 0 ≤ q ^ 2 + 1 by positivity)
  nlinarith

/-- The two half sines do not vanish together. -/
def IsRegular (q : ℝ × ℝ) : Prop :=
  halfSine q.1 ≠ 0 ∨ halfSine q.2 ≠ 0

theorem isRegular_iff (q : ℝ × ℝ) :
    IsRegular q ↔ ∀ k : ℤ × ℤ, (q.1 + 2 * Real.pi * k.1, q.2 + 2 * Real.pi * k.2) ≠ (0, 0) := by
  rw [IsRegular, ← not_and_or, halfSine_eq_zero_iff, halfSine_eq_zero_iff]
  constructor
  · rintro h k hk
    exact h ⟨⟨k.1, congrArg Prod.fst hk⟩, k.2, congrArg Prod.snd hk⟩
  · rintro h ⟨⟨n, hn⟩, m, hm⟩
    exact h (n, m) (Prod.ext hn hm)

variable {q : ℝ × ℝ}

/-- `r² = r₁² + r₂²` for `r = q + 2πk`. -/
def zoneSq (q : ℝ × ℝ) (k : ℤ × ℤ) : ℝ :=
  zone q.1 k.1 ^ 2 + zone q.2 k.2 ^ 2

private def gapSq (q : ℝ × ℝ) : ℝ :=
  halfSine q.1 ^ 2 + halfSine q.2 ^ 2

private theorem gapSq_pos (hq : IsRegular q) : 0 < gapSq q := by
  rcases hq with h | h <;> rw [gapSq] <;> positivity

private theorem gapSq_le (q : ℝ × ℝ) (k : ℤ × ℤ) : gapSq q ≤ zoneSq q k := by
  have h : ∀ (x : ℝ) (n : ℤ), halfSine x ^ 2 ≤ zone x n ^ 2 := fun x n ↦ by
    rw [← shape_mul_zone x n, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (shape_sq_le_one x n)
  exact add_le_add (h _ _) (h _ _)

theorem zoneSq_pos (hq : IsRegular q) (k : ℤ × ℤ) : 0 < zoneSq q k :=
  (gapSq_pos hq).trans_le (gapSq_le q k)

private theorem inv_zoneSq_le (hq : IsRegular q) (k : ℤ × ℤ) {x : ℝ} {n : ℤ}
    (hx : zone x n ^ 2 ≤ zoneSq q k) :
    1 / zoneSq q k ≤ (1 + (x ^ 2 + 1) / gapSq q) * decay n := by
  have h0 := zoneSq_pos hq k
  have h1 := gapSq_pos hq
  rw [decay, mul_one_div, div_le_div_iff₀ h0 (by positivity), one_mul]
  have h2 : x ^ 2 + 1 ≤ (x ^ 2 + 1) / gapSq q * zoneSq q k := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    exact mul_le_mul_of_nonneg_left (gapSq_le q k) (by positivity)
  linarith [one_add_sq_le x n]

/-- The five real sums over the Brillouin zones, with `s_μ = m_μ / r_μ`: the terms of
`A = ∑ s₁² s₂⁴`, `B = ∑ s₁⁴ s₂²`, `u = ∑ s₁² s₂² / r²`, `X = ∑ s₁ s₂³ / r²`, `Y = ∑ s₁³ s₂ / r²`. -/
def latticeSums (q : ℝ × ℝ) (i : Fin 5) (k : ℤ × ℤ) : ℝ :=
  ![shape q.1 k.1 ^ 2 * shape q.2 k.2 ^ 4, shape q.1 k.1 ^ 4 * shape q.2 k.2 ^ 2,
    shape q.1 k.1 ^ 2 * shape q.2 k.2 ^ 2 / zoneSq q k,
    shape q.1 k.1 * shape q.2 k.2 ^ 3 / zoneSq q k,
    shape q.1 k.1 ^ 3 * shape q.2 k.2 / zoneSq q k] i

theorem summable_latticeSums (hq : IsRegular q) (i : Fin 5) : Summable (latticeSums q i) := by
  set c₁ := halfSine q.1 ^ 2 + (q.1 ^ 2 + 1) with hc₁
  set c₂ := halfSine q.2 ^ 2 + (q.2 ^ 2 + 1) with hc₂
  have hs₁ : ∀ k : ℤ × ℤ, shape q.1 k.1 ^ 2 ≤ c₁ * decay k.1 := fun k ↦ shape_sq_le _ _
  have hs₂ : ∀ k : ℤ × ℤ, shape q.2 k.2 ^ 2 ≤ c₂ * decay k.2 := fun k ↦ shape_sq_le _ _
  have hp : ∀ k : ℤ × ℤ, shape q.1 k.1 ^ 2 * shape q.2 k.2 ^ 2 ≤
      c₁ * c₂ * (decay k.1 * decay k.2) := fun k ↦
    (mul_le_mul (hs₁ k) (hs₂ k) (sq_nonneg _) ((sq_nonneg _).trans (hs₁ k))).trans_eq (by ring)
  have h1 : ∀ k : ℤ × ℤ, shape q.1 k.1 ^ 2 ≤ 1 := fun k ↦ shape_sq_le_one _ _
  have h2 : ∀ k : ℤ × ℤ, shape q.2 k.2 ^ 2 ≤ 1 := fun k ↦ shape_sq_le_one _ _
  have hz := zoneSq_pos hq
  have hd₁ := fun k : ℤ × ℤ ↦ inv_zoneSq_le hq k (x := q.1) (n := k.1)
    (le_add_of_nonneg_right (sq_nonneg _))
  have hd₂ := fun k : ℤ × ℤ ↦ inv_zoneSq_le hq k (x := q.2) (n := k.2)
    (le_add_of_nonneg_left (sq_nonneg _))
  set d₁ := 1 + (q.1 ^ 2 + 1) / gapSq q
  set d₂ := 1 + (q.2 ^ 2 + 1) / gapSq q
  fin_cases i
  · refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (summable_decay_mul (c₁ * c₂))
    · simp only [latticeSums, Fin.zero_eta, cons_val_zero]
      positivity
    · refine le_trans ?_ (hp k)
      simp only [latticeSums, Fin.zero_eta, cons_val_zero]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (shape q.1 k.1)) (sq_nonneg (shape q.2 k.2)))
        (sub_nonneg.2 (h2 k))]
  · refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_) (summable_decay_mul (c₁ * c₂))
    · simp only [latticeSums, Fin.mk_one, cons_val_one, cons_val_zero]
      positivity
    · refine le_trans ?_ (hp k)
      simp only [latticeSums, Fin.mk_one, cons_val_one, cons_val_zero]
      nlinarith [mul_nonneg (mul_nonneg (sq_nonneg (shape q.1 k.1)) (sq_nonneg (shape q.2 k.2)))
        (sub_nonneg.2 (h1 k))]
  · refine Summable.of_nonneg_of_le (fun k ↦ ?_) (fun k ↦ ?_)
      (summable_decay_mul (c₁ * c₂ / gapSq q))
    · have := hz k
      change 0 ≤ shape q.1 k.1 ^ 2 * shape q.2 k.2 ^ 2 / zoneSq q k
      positivity
    · change shape q.1 k.1 ^ 2 * shape q.2 k.2 ^ 2 / zoneSq q k ≤ _
      refine (div_le_div₀ ((by positivity : (0 : ℝ) ≤ _).trans (hp k)) (hp k) (gapSq_pos hq)
        (gapSq_le q k)).trans_eq (by ring)
  · refine Summable.of_norm_bounded (summable_decay_mul (c₂ * d₁)) fun k ↦ ?_
    change ‖shape q.1 k.1 * shape q.2 k.2 ^ 3 / zoneSq q k‖ ≤ _
    have e : ‖shape q.1 k.1 * shape q.2 k.2 ^ 3 / zoneSq q k‖ =
        (|shape q.1 k.1| * |shape q.2 k.2|) * (shape q.2 k.2 ^ 2 * (1 / zoneSq q k)) := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos (hz k), ← sq_abs (shape q.2 k.2)]
      ring
    have h3 : |shape q.1 k.1| * |shape q.2 k.2| ≤ 1 :=
      (mul_le_mul ((sq_le_one_iff_abs_le_one _).1 (h1 k)) ((sq_le_one_iff_abs_le_one _).1 (h2 k))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h4 : 0 ≤ 1 / zoneSq q k := one_div_nonneg.2 (hz k).le
    rw [e]
    calc _ ≤ 1 * (shape q.2 k.2 ^ 2 * (1 / zoneSq q k)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ 1 * (c₂ * decay k.2 * (d₁ * decay k.1)) := by
          gcongr
          · exact (sq_nonneg _).trans (hs₂ k)
          · exact hs₂ k
          · exact hd₁ k
      _ = _ := by ring
  · refine Summable.of_norm_bounded (summable_decay_mul (c₁ * d₂)) fun k ↦ ?_
    change ‖shape q.1 k.1 ^ 3 * shape q.2 k.2 / zoneSq q k‖ ≤ _
    have e : ‖shape q.1 k.1 ^ 3 * shape q.2 k.2 / zoneSq q k‖ =
        (|shape q.1 k.1| * |shape q.2 k.2|) * (shape q.1 k.1 ^ 2 * (1 / zoneSq q k)) := by
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_of_pos (hz k), ← sq_abs (shape q.1 k.1)]
      ring
    have h3 : |shape q.1 k.1| * |shape q.2 k.2| ≤ 1 :=
      (mul_le_mul ((sq_le_one_iff_abs_le_one _).1 (h1 k)) ((sq_le_one_iff_abs_le_one _).1 (h2 k))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have h4 : 0 ≤ 1 / zoneSq q k := one_div_nonneg.2 (hz k).le
    rw [e]
    calc _ ≤ 1 * (shape q.1 k.1 ^ 2 * (1 / zoneSq q k)) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ 1 * (c₁ * decay k.1 * (d₂ * decay k.2)) := by
          gcongr
          · exact (sq_nonneg _).trans (hs₁ k)
          · exact hs₁ k
          · exact hd₂ k
      _ = _ := by ring

/-- The value of the sum `LGT.ChiralSchwinger.latticeSums`. -/
def latticeSum (q : ℝ × ℝ) (i : Fin 5) : ℝ :=
  ∑' k, latticeSums q i k

theorem latticeSum_zero_pos (hq : IsRegular q) : 0 < latticeSum q 0 := by
  obtain ⟨k, hk⟩ := exists_shape_ne_zero q.1
  obtain ⟨l, hl⟩ := exists_shape_ne_zero q.2
  refine (summable_latticeSums hq 0).tsum_pos (fun k ↦ ?_) (k, l) ?_
  · change 0 ≤ shape q.1 k.1 ^ 2 * shape q.2 k.2 ^ 4
    positivity
  · change 0 < shape q.1 k ^ 2 * shape q.2 l ^ 4
    positivity

theorem latticeSum_one_pos (hq : IsRegular q) : 0 < latticeSum q 1 := by
  obtain ⟨k, hk⟩ := exists_shape_ne_zero q.1
  obtain ⟨l, hl⟩ := exists_shape_ne_zero q.2
  refine (summable_latticeSums hq 1).tsum_pos (fun k ↦ ?_) (k, l) ?_
  · change 0 ≤ shape q.1 k.1 ^ 4 * shape q.2 k.2 ^ 2
    positivity
  · change 0 < shape q.1 k ^ 4 * shape q.2 l ^ 2
    positivity

theorem latticeSum_two_nonneg (q : ℝ × ℝ) : 0 ≤ latticeSum q 2 :=
  tsum_nonneg fun k ↦ by
    change 0 ≤ shape q.1 k.1 ^ 2 * shape q.2 k.2 ^ 2 / zoneSq q k
    rw [zoneSq]
    positivity

/-! ### The entries of the kernel -/

private theorem hasSum_latticeSums (hq : IsRegular q) (i : Fin 5) :
    HasSum (fun k ↦ (latticeSums q i k : ℂ)) (latticeSum q i) :=
  Complex.hasSum_ofReal.2 (summable_latticeSums hq i).hasSum

/-- The entries of the kernel in terms of the five real sums. -/
theorem kernel_eq (hq : IsRegular q) (κ g a : ℝ) :
    kernel κ g a q =
      !![κ * halfSine q.2 ^ 2 + g ^ 2 * ((a - 1) * latticeSum q 0 +
            2 * halfSine q.2 ^ 2 * latticeSum q 2 -
              2 * Complex.I * halfSine q.1 * halfSine q.2 * latticeSum q 3),
          (edgePhase q.1 * conj (edgePhase q.2)) * (-(κ * halfSine q.1 * halfSine q.2) +
            g ^ 2 * (-2 * halfSine q.1 * halfSine q.2 * latticeSum q 2 +
              Complex.I * (halfSine q.1 ^ 2 * latticeSum q 3 - halfSine q.2 ^ 2 * latticeSum q 4)));
          (conj (edgePhase q.1) * edgePhase q.2) * (-(κ * halfSine q.1 * halfSine q.2) +
            g ^ 2 * (-2 * halfSine q.1 * halfSine q.2 * latticeSum q 2 +
              Complex.I * (halfSine q.1 ^ 2 * latticeSum q 3 - halfSine q.2 ^ 2 * latticeSum q 4))),
          κ * halfSine q.1 ^ 2 + g ^ 2 * ((a - 1) * latticeSum q 1 +
            2 * halfSine q.1 ^ 2 * latticeSum q 2 +
              2 * Complex.I * halfSine q.1 * halfSine q.2 * latticeSum q 4)] := by
  have hs := hasSum_latticeSums hq
  have p1 := edgePhase_mul_conj q.1
  have p2 := edgePhase_mul_conj q.2
  have hm₁ : ∀ k : ℤ × ℤ, (halfSine q.1 : ℂ) = shape q.1 k.1 * zone q.1 k.1 := fun k ↦ by
    exact_mod_cast (shape_mul_zone q.1 k.1).symm
  have hm₂ : ∀ k : ℤ × ℤ, (halfSine q.2 : ℂ) = shape q.2 k.2 * zone q.2 k.2 := fun k ↦ by
    exact_mod_cast (shape_mul_zone q.2 k.2).symm
  have hz : ∀ k : ℤ × ℤ, ((zone q.1 k.1 : ℂ) ^ 2 + (zone q.2 k.2 : ℂ) ^ 2) ≠ 0 := fun k ↦ by
    have := (zoneSq_pos hq k).ne'
    rw [zoneSq] at this
    exact_mod_cast this
  have l0 : ∀ k, (latticeSums q 0 k : ℂ) = shape q.1 k.1 ^ 2 * shape q.2 k.2 ^ 4 := fun k ↦ by
    simp [latticeSums]
  have l1 : ∀ k, (latticeSums q 1 k : ℂ) = shape q.1 k.1 ^ 4 * shape q.2 k.2 ^ 2 := fun k ↦ by
    simp [latticeSums]
  have l2 : ∀ k, (latticeSums q 2 k : ℂ) = shape q.1 k.1 ^ 2 * shape q.2 k.2 ^ 2 /
      ((zone q.1 k.1 : ℂ) ^ 2 + (zone q.2 k.2 : ℂ) ^ 2) := fun k ↦ by
    simp [latticeSums, zoneSq]
  have l3 : ∀ k, (latticeSums q 3 k : ℂ) = shape q.1 k.1 * shape q.2 k.2 ^ 3 /
      ((zone q.1 k.1 : ℂ) ^ 2 + (zone q.2 k.2 : ℂ) ^ 2) := fun k ↦ by
    simp [latticeSums, zoneSq]
  have l4 : ∀ k, (latticeSums q 4 k : ℂ) = shape q.1 k.1 ^ 3 * shape q.2 k.2 /
      ((zone q.1 k.1 : ℂ) ^ 2 + (zone q.2 k.2 : ℂ) ^ 2) := fun k ↦ by
    simp [latticeSums, zoneSq]
  have hw : ∀ k : ℤ × ℤ, weight (zone q.1 k.1, zone q.2 k.2) =
      shape q.1 k.1 ^ 2 * shape q.2 k.2 ^ 2 /
        ((zone q.1 k.1 : ℂ) ^ 2 + (zone q.2 k.2 : ℂ) ^ 2) := fun k ↦ by
    rw [weight, norm_edge_zone_sq, norm_edge_zone_sq]
    push_cast
    rfl
  have e00 := (((hs 0).mul_left ((a : ℂ) - 1)).add
    ((hs 2).mul_left (2 * (halfSine q.2 : ℂ) ^ 2))).sub
      ((hs 3).mul_left (2 * Complex.I * halfSine q.1 * halfSine q.2))
  have e11 := (((hs 1).mul_left ((a : ℂ) - 1)).add
    ((hs 2).mul_left (2 * (halfSine q.1 : ℂ) ^ 2))).add
      ((hs 4).mul_left (2 * Complex.I * halfSine q.1 * halfSine q.2))
  have e01 := (((hs 2).mul_left (-2 * (halfSine q.1 : ℂ) * halfSine q.2)).add
    ((((hs 3).mul_left ((halfSine q.1 : ℂ) ^ 2)).sub
      ((hs 4).mul_left ((halfSine q.2 : ℂ) ^ 2))).mul_left Complex.I))
  have t00 : ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) 0 0 =
      (a - 1) * latticeSum q 0 +
      2 * halfSine q.2 ^ 2 * latticeSum q 2 -
        2 * Complex.I * halfSine q.1 * halfSine q.2 * latticeSum q 3 := by
    refine (tsum_congr fun k ↦ ?_).trans e00.tsum_eq
    simp only [fermionKernel, of_apply, cons_val_zero, cons_val', cons_val_fin_one]
    rw [hw, norm_edge_zone_sq, l0, l2, l3, hm₁ k, hm₂ k]
    have := hz k
    push_cast
    field_simp
    ring
  have t11 : ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) 1 1 =
      (a - 1) * latticeSum q 1 +
      2 * halfSine q.1 ^ 2 * latticeSum q 2 +
        2 * Complex.I * halfSine q.1 * halfSine q.2 * latticeSum q 4 := by
    refine (tsum_congr fun k ↦ ?_).trans e11.tsum_eq
    simp only [fermionKernel, of_apply, cons_val_one, cons_val', cons_val_fin_one]
    rw [hw, norm_edge_zone_sq, l1, l2, l4, hm₁ k, hm₂ k]
    have := hz k
    push_cast
    field_simp
    ring
  have t01 : ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) 0 1 =
      edgePhase q.1 * conj (edgePhase q.2) *
      (-2 * halfSine q.1 * halfSine q.2 * latticeSum q 2 +
        Complex.I * (halfSine q.1 ^ 2 * latticeSum q 3 - halfSine q.2 ^ 2 * latticeSum q 4)) := by
    refine (tsum_congr fun k ↦ ?_).trans
      (e01.mul_left (edgePhase q.1 * conj (edgePhase q.2))).tsum_eq
    simp only [fermionKernel, of_apply, cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
    rw [hw, edge_zone, edge_zone, map_mul, Complex.conj_ofReal, l2, l3, l4, hm₁ k, hm₂ k]
    have := hz k
    field_simp
  have t10 : ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) 1 0 =
      conj (edgePhase q.1) * edgePhase q.2 *
      (-2 * halfSine q.1 * halfSine q.2 * latticeSum q 2 +
        Complex.I * (halfSine q.1 ^ 2 * latticeSum q 3 - halfSine q.2 ^ 2 * latticeSum q 4)) := by
    refine (tsum_congr fun k ↦ ?_).trans
      (e01.mul_left (conj (edgePhase q.1) * edgePhase q.2)).tsum_eq
    simp only [fermionKernel, of_apply, cons_val_zero, cons_val_one, cons_val', cons_val_fin_one]
    rw [hw, edge_zone, edge_zone, map_mul, Complex.conj_ofReal, l2, l3, l4, hm₁ k, hm₂ k]
    have := hz k
    field_simp
  ext μ ν
  fin_cases μ <;> fin_cases ν
  · change κ * (conj (curl q 0) * curl q 0) + g ^ 2 *
      ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) 0 0 = _
    rw [t00]
    simp only [curl, cons_val_zero, exp_sub_one_eq, map_neg, map_mul, Complex.conj_ofReal,
      of_apply, cons_val', cons_val_fin_one, Fin.zero_eta]
    linear_combination (κ * (halfSine q.2 : ℂ) ^ 2) * p2
  · change κ * (conj (curl q 0) * curl q 1) + g ^ 2 *
      ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) 0 1 = _
    rw [t01]
    simp only [curl, cons_val_zero, cons_val_one, exp_sub_one_eq, map_neg, map_mul,
      Complex.conj_ofReal, of_apply, cons_val', cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
    ring
  · change κ * (conj (curl q 1) * curl q 0) + g ^ 2 *
      ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) 1 0 = _
    rw [t10]
    simp only [curl, cons_val_zero, cons_val_one, exp_sub_one_eq, map_mul,
      Complex.conj_ofReal, of_apply, cons_val', cons_val_fin_one, Fin.zero_eta, Fin.mk_one]
    ring
  · change κ * (conj (curl q 1) * curl q 1) + g ^ 2 *
      ∑' k : ℤ × ℤ, fermionKernel a (zone q.1 k.1, zone q.2 k.2) 1 1 = _
    rw [t11]
    simp only [curl, cons_val_one, exp_sub_one_eq, map_mul, Complex.conj_ofReal,
      of_apply, cons_val', cons_val_fin_one, Fin.mk_one]
    linear_combination (κ * (halfSine q.1 : ℂ) ^ 2) * p1

/-! ### The determinant -/

/-- **The determinant of the kernel**, with `b = a - 1` and `t = κ + 2 g² u`. -/
theorem det_kernel (hq : IsRegular q) (κ g a : ℝ) :
    (kernel κ g a q).det =
      ((g ^ 2 * (a - 1) * (κ + 2 * g ^ 2 * latticeSum q 2) *
          (halfSine q.1 ^ 2 * latticeSum q 0 + halfSine q.2 ^ 2 * latticeSum q 1) +
        g ^ 4 * (a - 1) ^ 2 * (latticeSum q 0 * latticeSum q 1) +
        g ^ 4 * (halfSine q.1 ^ 2 * latticeSum q 3 +
          halfSine q.2 ^ 2 * latticeSum q 4) ^ 2 : ℝ) : ℂ) +
      ((2 * g ^ 4 * (a - 1) * (halfSine q.1 * halfSine q.2) *
        (latticeSum q 0 * latticeSum q 4 - latticeSum q 1 * latticeSum q 3) : ℝ) : ℂ) *
          Complex.I := by
  rw [kernel_eq hq, det_fin_two_of]
  have h : ∀ z : ℂ, edgePhase q.1 * conj (edgePhase q.2) * z *
      (conj (edgePhase q.1) * edgePhase q.2 * z) = z * z := fun z ↦ by
    linear_combination (z * z * (edgePhase q.2 * conj (edgePhase q.2))) * edgePhase_mul_conj q.1 +
      z * z * edgePhase_mul_conj q.2
  rw [h]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem re_det_kernel (hq : IsRegular q) (κ g a : ℝ) :
    (kernel κ g a q).det.re =
      g ^ 2 * (a - 1) * (κ + 2 * g ^ 2 * latticeSum q 2) *
          (halfSine q.1 ^ 2 * latticeSum q 0 + halfSine q.2 ^ 2 * latticeSum q 1) +
        g ^ 4 * (a - 1) ^ 2 * (latticeSum q 0 * latticeSum q 1) +
        g ^ 4 * (halfSine q.1 ^ 2 * latticeSum q 3 + halfSine q.2 ^ 2 * latticeSum q 4) ^ 2 := by
  rw [det_kernel hq, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re,
    mul_zero, add_zero]

/-- **The real part of the determinant of the kernel is positive for every `a > 1`.** The source
proves it for `a ≥ 2`, arXiv:hep-lat/9604002v1, Lemma 1 of the appendix. For `κ = 1` this is the
effective action with the noncompact gauge action, for `κ = 0` the fermion determinant alone. -/
theorem re_det_kernel_pos (hq : IsRegular q) {κ g a : ℝ} (hκ : 0 ≤ κ) (hg : g ≠ 0) (ha : 1 < a) :
    0 < (kernel κ g a q).det.re := by
  have hA := latticeSum_zero_pos hq
  have hB := latticeSum_one_pos hq
  have hu := latticeSum_two_nonneg q
  have hb : 0 < a - 1 := sub_pos.2 ha
  rw [re_det_kernel hq]
  positivity

/-- For `a > 1` the kernel is invertible: the propagator of the gauge field exists. -/
theorem isUnit_kernel (hq : IsRegular q) {κ g a : ℝ} (hκ : 0 ≤ κ) (hg : g ≠ 0) (ha : 1 < a) :
    IsUnit (kernel κ g a q) := by
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have := re_det_kernel_pos hq hκ hg ha
  rw [h] at this
  simp at this

/-! ### The range of the parameter -/

/-- On the line `q₁ = π` the last square in the determinant vanishes, by the reflection
`r₁ ↦ -r₁`. -/
theorem latticeSum_pi (q₂ : ℝ) :
    halfSine Real.pi ^ 2 * latticeSum (Real.pi, q₂) 3 +
      halfSine q₂ ^ 2 * latticeSum (Real.pi, q₂) 4 = 0 := by
  have hq : IsRegular (Real.pi, q₂) := Or.inl (by simp [halfSine])
  have h1 := ((summable_latticeSums hq 3).hasSum.mul_left (halfSine Real.pi ^ 2)).add
    ((summable_latticeSums hq 4).hasSum.mul_left (halfSine q₂ ^ 2))
  have h2 : ∀ k : ℤ × ℤ, halfSine Real.pi ^ 2 * latticeSums (Real.pi, q₂) 3 k +
      halfSine q₂ ^ 2 * latticeSums (Real.pi, q₂) 4 k =
        shape Real.pi k.1 ^ 3 * shape q₂ k.2 ^ 3 := fun k ↦ by
    have hz := (zoneSq_pos hq k).ne'
    change _ * (shape Real.pi k.1 * shape q₂ k.2 ^ 3 / zoneSq (Real.pi, q₂) k) +
      _ * (shape Real.pi k.1 ^ 3 * shape q₂ k.2 / zoneSq (Real.pi, q₂) k) = _
    rw [← shape_mul_zone Real.pi k.1, ← shape_mul_zone q₂ k.2]
    field_simp
    rw [zoneSq]
  have h3 : ∀ k : ℤ, shape Real.pi (-1 - k) = -shape Real.pi k := fun k ↦ by
    have e1 : zone Real.pi (-1 - k) = -zone Real.pi k := by
      rw [zone, zone]
      push_cast
      ring
    have h4 := shape_mul_zone Real.pi (-1 - k)
    rw [← shape_mul_zone Real.pi k, e1] at h4
    have h5 : zone Real.pi k ≠ 0 := fun h ↦ by
      have := (halfSine_eq_zero_iff Real.pi).2 ⟨k, h⟩
      simp [halfSine] at this
    exact mul_right_cancel₀ h5 (by linarith)
  let ν : ℤ × ℤ ≃ ℤ × ℤ := (Equiv.subLeft (-1 : ℤ)).prodCongr (Equiv.refl ℤ)
  have h6 : latticeSum (Real.pi, q₂) 3 = ∑' k, latticeSums (Real.pi, q₂) 3 k := rfl
  have h7 : latticeSum (Real.pi, q₂) 4 = ∑' k, latticeSums (Real.pi, q₂) 4 k := rfl
  rw [h6, h7, ← h1.tsum_eq, tsum_congr h2]
  have h8 := Equiv.tsum_eq ν fun k : ℤ × ℤ ↦ shape Real.pi k.1 ^ 3 * shape q₂ k.2 ^ 3
  have h9 : ∀ k : ℤ × ℤ, shape Real.pi (ν k).1 ^ 3 * shape q₂ (ν k).2 ^ 3 =
      -(shape Real.pi k.1 ^ 3 * shape q₂ k.2 ^ 3) := fun k ↦ by
    change shape Real.pi (-1 - k.1) ^ 3 * shape q₂ k.2 ^ 3 = _
    rw [h3]
    ring
  rw [tsum_congr h9, tsum_neg] at h8
  linarith

theorem isRegular_pi (q₂ : ℝ) : IsRegular (Real.pi, q₂) :=
  Or.inl (by simp [halfSine])

/-- **At `a = 1` the kernel is singular on the line `q₁ = π`**, for every coupling. -/
theorem det_kernel_one_eq_zero (κ g q₂ : ℝ) : (kernel κ g 1 (Real.pi, q₂)).det = 0 := by
  rw [det_kernel (isRegular_pi q₂)]
  simp [latticeSum_pi q₂]

/-- For `a < 1` the real part of the determinant is negative at `q = (π, π)` and some coupling. -/
theorem exists_re_det_kernel_neg {κ a : ℝ} (hκ : 0 < κ) (ha : a < 1) :
    ∃ g : ℝ, 0 < g ∧ (kernel κ g a (Real.pi, Real.pi)).det.re < 0 := by
  have hq := isRegular_pi Real.pi
  have hA := latticeSum_zero_pos hq
  have hB := latticeSum_one_pos hq
  have hu := latticeSum_two_nonneg (Real.pi, Real.pi)
  have hz := latticeSum_pi Real.pi
  have hm : halfSine Real.pi = 2 := by simp [halfSine]
  have hf := fun g ↦ re_det_kernel hq κ g a
  simp only [hz] at hf
  simp only [hm] at hf
  set A := latticeSum (Real.pi, Real.pi) 0
  set B := latticeSum (Real.pi, Real.pi) 1
  set u := latticeSum (Real.pi, Real.pi) 2
  have hb : 0 < 1 - a := sub_pos.2 ha
  have hs : 0 < 4 * κ / ((1 - a) * A) := by positivity
  refine ⟨√(4 * κ / ((1 - a) * A)), Real.sqrt_pos.2 hs, ?_⟩
  rw [hf, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hs.le]
  have hsA : 4 * κ / ((1 - a) * A) * ((1 - a) * A) = 4 * κ := div_mul_cancel₀ _ (by positivity)
  generalize 4 * κ / ((1 - a) * A) = s at hs hsA
  have e : s * (a - 1) * (κ + 2 * s * u) * (2 ^ 2 * A + 2 ^ 2 * B) +
      s ^ 2 * (a - 1) ^ 2 * (A * B) + s ^ 2 * 0 ^ 2 =
      -(s * (1 - a) * (4 * κ * A + 2 * s * u * (4 * A + 4 * B))) := by
    linear_combination (s * (1 - a) * B) * hsA
  rw [e]
  exact neg_neg_of_pos (by positivity)

/-- **The range of the regularization parameter**: the real part of the determinant of the kernel of
the effective action is positive for all couplings `g > 0` and all momenta `q ∉ (2πℤ)²` if and only
if `a > 1`, as in the continuum. -/
theorem re_det_kernel_pos_iff (a : ℝ) :
    (∀ g : ℝ, 0 < g → ∀ q, IsRegular q → 0 < (kernel 1 g a q).det.re) ↔ 1 < a := by
  refine ⟨fun h ↦ ?_, fun ha g hg q hq ↦ re_det_kernel_pos hq zero_le_one hg.ne' ha⟩
  by_contra! ha
  rcases ha.lt_or_eq with h1 | h1
  · obtain ⟨g, hg, hneg⟩ := exists_re_det_kernel_neg one_pos h1
    exact (h g hg _ (isRegular_pi _)).not_gt hneg
  · have := h 1 one_pos _ (isRegular_pi 0)
    rw [h1, det_kernel_one_eq_zero] at this
    simp at this

end ChiralSchwinger

end LGT

end
