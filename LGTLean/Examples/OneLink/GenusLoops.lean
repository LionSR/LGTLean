/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.GenusForm

/-!
# The genus expansions of `⟨Tr U³⟩` and of `⟨Tr U Tr U²⟩_c` in the gapped phase

With `T = ⟨Tr U⟩`, `h = 1/x`, `ξ = N/x` the loop equations of the one-plaquette integral of `U(N)`
give, exactly at finite `N`,

* `⟨Tr U²⟩ = N - 2 ξ T`,
* `⟨(Tr U)²⟩_c = 1 - α_N² - 2 h T`,
* `⟨Tr U³⟩ = T - 2 ξ ⟨Tr U²⟩ - 2 h ⟨(Tr U)²⟩`,
* `⟨Tr U Tr U²⟩_c = -2 h ⟨Tr U²⟩ - 2 ξ ⟨(Tr U)²⟩_c`;

with `(x T)' = x (1 - α_N²)` the first and third are the relations for `W_2` and `W_3` in
arXiv:1707.09625, Section 2.1 (Eq. (2.7) and the one after it).  Inserting `T = Y / (2 h)`
(`LGT.OneLink.Genus.wilsonSer`), one gets `⟨Tr U³⟩ = Y₃ / (2 h)` with `Y₃` the series `cubicSer`,
and `⟨Tr U Tr U²⟩_c = -2 ξ V` with `V` the series `pairSer`.

* `cubic_form` : the ansatz of arXiv:1707.09625, Eq. (3.47), for `⟨Tr U³⟩ / N`;
* `pair_form` : the ansatz of Eq. (3.57) for `⟨Tr U Tr U²⟩_c`;
* `cubic_zero`, `pair_zero` : their planar terms.

As in `LGTLean.Examples.OneLink.GenusForm` these are statements about the formal series.  The loop
equations enter through the definitions of the two series.  They are proved for the integral in
`LGTLean.Examples.OneLink.PlaquetteLoops`, and the expansions of the averages themselves in
`LGTLean.Examples.OneLink.LoopAsymptotics`.
-/

open scoped LaurentPolynomial Polynomial

namespace LGT.OneLink.Genus

open LaurentPolynomial (T)

open PowerSeries (coeff X)

variable {f : Ser}

/-- `Y₃` with `⟨Tr U³⟩ = Y₃ / (2 h)`. -/
noncomputable def cubicSer (f : Ser) : Ser :=
  (1 - wilsonSer f) * (wilsonSer f - 4 * (1 - y) ^ 2) - 4 * X ^ 2 * (1 - f ^ 2 - wilsonSer f)

/-- `V` with `⟨Tr U Tr U²⟩_c = -2 ξ V`. -/
noncomputable def pairSer (f : Ser) : Ser := 2 - f ^ 2 - 2 * wilsonSer f

theorem bd_one : Bd 0 0 0 1 := fun m ↦ by
  rw [PowerSeries.coeff_one]
  split_ifs with h
  · subst h; rw [← LaurentPolynomial.T_zero]; exact T_mem_lau (by simp) (by simp) (by simp)
  · exact Submodule.zero_mem _

theorem IsGenusSolution.bd_one_sub (hf : IsGenusSolution f) : Bd 4 4 0 (1 - wilsonSer f) := by
  have e : 1 - wilsonSer f = y * y - X * half * (X * half) -
      (wilsonSer f - (1 - y ^ 2 + (X * half) ^ 2)) := by ring
  rw [e]
  exact (((bd_y.mul bd_y).mono (by norm_num) (by norm_num) (by norm_num)).sub
    ((bd_X_half.mul bd_X_half).mono (by norm_num) (by norm_num) (by norm_num))).sub
      (hf.bd_wilson.mono (by norm_num) (by norm_num) (by norm_num))

theorem IsGenusSolution.bd_cubic (hf : IsGenusSolution f) : Bd 4 8 0 (cubicSer f) := by
  have h1 := hf.bd_one_sub
  have hy : Bd 0 2 0 (1 - y) := (bd_one.mono (by norm_num) (by norm_num) (by norm_num)).sub
    (bd_y.mono (by norm_num) (by norm_num) (by norm_num))
  have hy2 : Bd 0 4 0 (2 * (1 - y) * (2 * (1 - y))) := by
    rw [two_mul]
    exact ((hy.add hy).mul (hy.add hy)).mono (by norm_num) (by norm_num) (by norm_num)
  have hX : Bd 4 4 0 (2 * (X * half) * (2 * (X * half))) := by
    rw [two_mul]
    exact ((bd_X_half.add bd_X_half).mul (bd_X_half.add bd_X_half)).mono (by norm_num)
      (by norm_num) (by norm_num)
  have hq : Bd 0 4 0 (1 - wilsonSer f - f * f) :=
    (h1.mono (by norm_num) (by norm_num) (by norm_num)).sub
      ((hf.bd.mul hf.bd).mono (by norm_num) (by norm_num) (by norm_num))
  have e : cubicSer f = (1 - wilsonSer f) * (1 - (1 - wilsonSer f) - 2 * (1 - y) * (2 * (1 - y))) -
      (2 * (X * half) * (2 * (X * half)) * (1 - wilsonSer f - f * f) +
        2 * (X * half) * (2 * (X * half)) * (1 - wilsonSer f - f * f) +
        (2 * (X * half) * (2 * (X * half)) * (1 - wilsonSer f - f * f) +
        2 * (X * half) * (2 * (X * half)) * (1 - wilsonSer f - f * f))) := by
    rw [cubicSer]
    linear_combination 4 * X ^ 2 * (1 - f ^ 2 - wilsonSer f) * (1 + 2 * half) * two_mul_half
  have hZ := (hX.mul hq).mono (lo' := 4) (hi' := 8) (e' := 0) (by norm_num) (by norm_num)
    (by norm_num)
  rw [e]
  refine Bd.sub ((h1.mul (((bd_one.mono (lo' := 0) (hi' := 4) (e' := 0) ?_ ?_ ?_).sub
    (h1.mono ?_ ?_ ?_)).sub hy2)).mono ?_ ?_ ?_) ((hZ.add hZ).add (hZ.add hZ)) <;> norm_num

theorem IsGenusSolution.bd_pair (hf : IsGenusSolution f) : Bd 2 4 0 (pairSer f) := by
  have h1 := hf.bd_one_sub.mono (lo' := 2) (hi' := 4) (e' := 0) (by norm_num) (by norm_num)
    (by norm_num)
  have e : pairSer f = (1 - wilsonSer f) + (1 - wilsonSer f) - f * f := by rw [pairSer]; ring
  rw [e]
  exact (h1.add h1).sub ((hf.bd.mul hf.bd).mono (by norm_num) (by norm_num) (by norm_num))

/-- At `ξ = 0` the solution satisfies `α² = 1` to all orders. -/
theorem IsGenusSolution.map_sq (hf : IsGenusSolution f) :
    PowerSeries.map (ev 1) f ^ 2 = 1 := by
  let φ : Ser →+* PowerSeries ℝ := PowerSeries.map (ev 1)
  have hy : φ y = 1 := by
    rw [y, PowerSeries.map_C, ev_T]; simp
  have hE := congrArg φ hf.eq
  rw [painleve] at hE
  simp only [map_sub, map_mul, map_add, map_pow, map_one, map_ofNat, map_zero, hy] at hE
  rw [sub_self, mul_zero, zero_mul, sub_zero] at hE
  refine (sub_eq_zero.1 ((mul_eq_zero.1 hE).resolve_right fun h ↦ ?_)).symm
  have h2 := congrArg (coeff 0) h
  rw [map_add, PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_shiftHom, coeff_shiftHom,
    map_zero] at h2
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, taylor_zero, hf.init, ev_T] at h2
  norm_num at h2

theorem IsGenusSolution.map_wilson (hf : IsGenusSolution f) :
    PowerSeries.map (ev 1) (wilsonSer f) = 0 := by
  ext m
  rw [PowerSeries.coeff_map, hf.ev_one, map_zero]

/-- **The ansatz of arXiv:1707.09625, Eq. (3.47)**: for `p ≥ 1` the coefficient of `N^{-2p}` in the
formal expansion of `⟨Tr U³⟩ / N` is `P(g) / ((g - 1)^{3p-2} g³)` with a polynomial `P` of degree at
most `p + 1`. -/
theorem cubic_form (hf : IsGenusSolution f) {p : ℕ} (hp : 1 ≤ p) :
    ∃ P : ℝ[X], P.natDegree ≤ p + 1 ∧ ∀ g (hg : 1 < g),
      traceCoeff (cubicSer f) (2 * p) g hg = P.eval g / ((g - 1) ^ (3 * p - 2) * g ^ 3) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have h0 : ev 1 (coeff (2 * (n + 1)) (cubicSer f)) = 0 := by
    have h : PowerSeries.map (ev 1) (cubicSer f) = 0 := by
      have hy : PowerSeries.map (ev 1) y = 1 := by rw [y, PowerSeries.map_C, ev_T]; simp
      rw [cubicSer]
      simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, hf.map_wilson, hf.map_sq, hy]
      ring
    rw [← PowerSeries.coeff_map, h, map_zero]
  obtain ⟨P, hP, hP'⟩ := exists_form (b := 3 * n + 1) (n := n + 2) (hf.bd_cubic _)
    (by push_cast; omega) (by push_cast; omega) h0
  refine ⟨Polynomial.C (1 / 2) * P, (Polynomial.natDegree_C_mul_le _ _).trans hP, fun g hg ↦ ?_⟩
  have hg0 : 0 < g := by linarith
  have hg1 : 0 < g - 1 := by linarith
  have e2 : (1 / g) ^ (((2 * (n + 1) : ℕ) : ℤ) - 1) = (1 / g) ^ (2 * n + 1) := by
    rw [show ((2 * (n + 1) : ℕ) : ℤ) - 1 = ((2 * n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  rw [traceCoeff, hP', e2, Polynomial.eval_mul, Polynomial.eval_C,
    show 3 * (n + 1) - 2 = 3 * n + 1 by omega, div_pow, div_pow, one_pow]
  field_simp
  ring

/-- The coefficient of `N^{-m}` in `-2 ξ V`, `V = ∑ V_m h^m`, at coupling `g = 1/ξ`. -/
noncomputable def pairCoeff (f : Ser) (m : ℕ) (g : ℝ) (hg : 1 < g) : ℝ :=
  -2 * (1 / g) ^ (m + 1) * ev (sUnit g hg) (coeff m (pairSer f))

/-- **The ansatz of arXiv:1707.09625, Eq. (3.57)**: for `p ≥ 1` the coefficient of `N^{-2p}` in the
formal expansion of `⟨Tr U Tr U²⟩_c` is `P(g) / ((g - 1)^{3p-1} g³)` with a polynomial `P` of degree
at most `p`. -/
theorem pair_form (hf : IsGenusSolution f) {p : ℕ} (hp : 1 ≤ p) :
    ∃ P : ℝ[X], P.natDegree ≤ p ∧ ∀ g (hg : 1 < g),
      pairCoeff f (2 * p) g hg = P.eval g / ((g - 1) ^ (3 * p - 1) * g ^ 3) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp
  have h0 : ev 1 (coeff (2 * (n + 1)) (pairSer f)) = 0 := by
    have h : PowerSeries.map (ev 1) (pairSer f) = 1 := by
      rw [pairSer]
      simp only [map_sub, map_mul, map_pow, map_ofNat, hf.map_wilson, hf.map_sq]
      ring
    rw [← PowerSeries.coeff_map, h, PowerSeries.coeff_one, ite_eq_right (by omega)]
  obtain ⟨P, hP, hP'⟩ := exists_form (b := 3 * n + 2) (n := n + 1) (hf.bd_pair _)
    (by push_cast; omega) (by push_cast; omega) h0
  refine ⟨Polynomial.C (-2) * P, (Polynomial.natDegree_C_mul_le _ _).trans hP, fun g hg ↦ ?_⟩
  have hg0 : 0 < g := by linarith
  have hg1 : 0 < g - 1 := by linarith
  rw [pairCoeff, hP', Polynomial.eval_mul, Polynomial.eval_C,
    show 3 * (n + 1) - 1 = 3 * n + 2 by omega, div_pow, div_pow, one_pow]
  field_simp
  ring

private theorem coeff_zero_wilson (hf : IsGenusSolution f) :
    PowerSeries.constantCoeff (wilsonSer f) = 1 - T 2 ^ 2 := by
  have h1 := lau_eq_zero (by norm_num) (hf.bd_wilson 0)
  have h2 : coeff 0 (1 - y ^ 2 + (X * half) ^ 2 : Ser) = 1 - T 2 ^ 2 := by
    simp [y, half]
  rw [map_sub, sub_eq_zero, h2] at h1
  rw [← h1, PowerSeries.coeff_zero_eq_constantCoeff]

private theorem ev_sUnit (g : ℝ) (hg : 1 < g) : ev (sUnit g hg) (T 2) = 1 - 1 / g := by
  have hs : 0 < 1 - 1 / g := sub_pos.2 ((div_lt_one (by linarith)).2 hg)
  rw [ev_T, sUnit, Units.val_mk0, zpow_ofNat, Real.sq_sqrt hs.le]

/-- The planar term `(g - 1)² (2 g - 5) / (2 g³)` of `⟨Tr U³⟩ / N`. -/
theorem cubic_zero (hf : IsGenusSolution f) (g : ℝ) (hg : 1 < g) :
    traceCoeff (cubicSer f) 0 g hg = (g - 1) ^ 2 * (2 * g - 5) / (2 * g ^ 3) := by
  have hg0 : 0 < g := by linarith
  have h : coeff 0 (cubicSer f) = (1 - (1 - T 2 ^ 2)) * (1 - T 2 ^ 2 - 4 * (1 - T 2) ^ 2) := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff, cubicSer]
    have h4 : PowerSeries.constantCoeff (4 : Ser) = 4 := map_ofNat _ 4
    simp [coeff_zero_wilson hf, y, h4]
  rw [traceCoeff, h]
  simp only [map_sub, map_mul, map_pow, map_one, map_ofNat, ev_sUnit]
  simp only [Nat.cast_zero, zero_sub, zpow_neg_one, one_div, inv_inv]
  field_simp
  ring

/-- The planar term `-2 (g - 1)(g - 2) / g³` of `⟨Tr U Tr U²⟩_c`. -/
theorem pair_zero (hf : IsGenusSolution f) (g : ℝ) (hg : 1 < g) :
    pairCoeff f 0 g hg = -2 * (g - 1) * (g - 2) / g ^ 3 := by
  have hg0 : 0 < g := by linarith
  have hT : (T 1 : Lau) ^ 2 = T 2 := by rw [LaurentPolynomial.T_pow]; norm_num
  have h : coeff 0 (pairSer f) = 2 - T 2 - 2 * (1 - T 2 ^ 2) := by
    have h0 := hf.init
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at h0 ⊢
    rw [pairSer]
    have h2 : PowerSeries.constantCoeff (2 : Ser) = 2 := map_ofNat _ 2
    simp [coeff_zero_wilson hf, h0, hT, h2]
  rw [pairCoeff, h]
  simp only [zero_add, pow_one, map_sub, map_mul, map_pow, map_one, map_ofNat, ev_sUnit]
  field_simp
  ring

end LGT.OneLink.Genus
