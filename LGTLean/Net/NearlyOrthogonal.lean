/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.MinMax
import Mathlib.Algebra.Order.Chebyshev

/-!
# Sums of nearly orthogonal projections

Let `Q` and `P i`, `i ∈ s`, be symmetric projections with `‖P i (Q x)‖² ≤ ‖x‖² / q`. Then

`b ‖Q x‖² + c Σ_i ‖P i x‖² ≤ (max b (c |s|) + √(b c |s| / q)) ‖x‖²`

(`LGT.sum_projection_le`). For `q → ∞` this is the bound for orthogonal ranges. The `P i` need not
commute with each other. For two positive operators this is a case of the inequality
`‖A + B‖ ≤ max ‖A‖ ‖B‖ + ‖A^{1/2} B^{1/2}‖`; the proof here is direct.

`LGT.exists_lowest`: a symmetric operator on an invariant subspace of finite dimension has a lowest
energy, and it is the minimum of the quadratic form.

For the mean densities of the excitations of such projections: `LGT.norm_sq_add_norm_sq_le` for a
pair, `LGT.le_chain` for the least energy of a chain of four kinds of projections where neighbours
are nearly orthogonal, and `LGT.chain_regimes`, `LGT.pair_regimes` for the densities in a state of
low energy.

The file mentions no gauge theory; it belongs in QICLean.
-/

open Finset
open scoped InnerProductSpace

namespace LGT

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The norm of a projection as an inner product. -/
theorem inner_projection_self {P : H →ₗ[ℂ] H} (hP : P.IsSymmetric) (hP2 : ∀ x, P (P x) = P x)
    (x : H) : ⟪x, P x⟫_ℂ = ((‖P x‖ ^ 2 : ℝ) : ℂ) := by
  rw [← hP2 x, ← hP x (P x), inner_self_eq_norm_sq_to_K, hP2]
  norm_cast

/-- **Sums of nearly orthogonal projections.** See the module docstring. -/
theorem sum_projection_le {Q : H →ₗ[ℂ] H} {P : ι → H →ₗ[ℂ] H} {s : Finset ι}
    (hQ : Q.IsSymmetric) (hQ2 : ∀ x, Q (Q x) = Q x) (hP : ∀ i ∈ s, (P i).IsSymmetric)
    (hP2 : ∀ i ∈ s, ∀ x, P i (P i x) = P i x) {b c q : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hq : 0 < q)
    (hPQ : ∀ i ∈ s, ∀ x, ‖P i (Q x)‖ ^ 2 ≤ ‖x‖ ^ 2 / q) (x : H) :
    b * ‖Q x‖ ^ 2 + c * ∑ i ∈ s, ‖P i x‖ ^ 2 ≤
      (max b (c * #s) + √(b * c * #s / q)) * ‖x‖ ^ 2 := by
  set u := Q x with hu
  set v : H := ∑ i ∈ s, P i x with hv
  set A := ‖u‖ ^ 2 with hA
  set B := ∑ i ∈ s, ‖P i x‖ ^ 2 with hB
  set M := max b (c * #s) + √(b * c * #s / q) with hM
  set N := b * A + c * B with hN
  have hA0 : 0 ≤ A := sq_nonneg _
  have hB0 : 0 ≤ B := sum_nonneg fun i _ ↦ sq_nonneg _
  have hM0 : 0 ≤ M := add_nonneg (hb.trans (le_max_left _ _)) (Real.sqrt_nonneg _)
  have hN0 : 0 ≤ N := by positivity
  -- the vector `y = b Q x + c Σ P i x` has the inner product `N` with `x`
  set y : H := (b : ℂ) • u + (c : ℂ) • v with hy
  have hxy : ⟪x, y⟫_ℂ = (N : ℂ) := by
    rw [hy, inner_add_right, inner_smul_right, inner_smul_right, hu, inner_projection_self hQ hQ2,
      hv, inner_sum, sum_congr rfl fun i hi ↦ inner_projection_self (hP i hi) (hP2 i hi) x, hN, hA,
      hB]
    push_cast
    rfl
  have h1 : N ≤ ‖x‖ * ‖y‖ := by
    have h2 := norm_inner_le_norm (𝕜 := ℂ) x y
    rwa [hxy, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hN0] at h2
  -- the norm of `y`
  have hsum : (∑ i ∈ s, ‖P i x‖) ^ 2 ≤ #s * B := sq_sum_le_card_mul_sum_sq
  have hv2 : ‖v‖ ^ 2 ≤ #s * B :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hsum
  have hcross : ‖⟪u, v⟫_ℂ‖ ≤ √(A * (#s * B) / q) := by
    have h2 : ‖⟪u, v⟫_ℂ‖ ≤ √(A / q) * ∑ i ∈ s, ‖P i x‖ := by
      rw [hv, inner_sum, mul_sum]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i hi ↦ ?_)
      rw [← hP2 i hi x, ← hP i hi u (P i x), hP2 i hi]
      refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      refine Real.le_sqrt_of_sq_le ?_
      have h3 := hPQ i hi u
      rwa [hu, hQ2] at h3
    refine h2.trans (Real.le_sqrt_of_sq_le ?_)
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    calc A / q * (∑ i ∈ s, ‖P i x‖) ^ 2 ≤ A / q * (#s * B) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = _ := by ring
  have hy2 : ‖y‖ ^ 2 ≤ M * N := by
    have h2 : ‖y‖ ^ 2 = b ^ 2 * A + 2 * (b * c * (⟪u, v⟫_ℂ).re) + c ^ 2 * ‖v‖ ^ 2 := by
      rw [hy, norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, norm_smul, norm_smul,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hb, Real.norm_of_nonneg hc,
        Complex.conj_ofReal]
      have h3 : RCLike.re ((b : ℂ) * ((c : ℂ) * ⟪u, v⟫_ℂ)) = b * c * (⟪u, v⟫_ℂ).re := by
        rw [← mul_assoc, ← Complex.ofReal_mul]
        exact Complex.re_ofReal_mul _ _
      rw [h3]
      ring
    have h3 : (⟪u, v⟫_ℂ).re ≤ √(A * (#s * B) / q) :=
      ((Complex.abs_re_le_norm _).trans hcross |> (le_abs_self _).trans)
    -- `2 b c √(A |s| B / q) ≤ √(b c |s| / q) (b A + c B)`
    have h4 : 2 * (b * c * √(A * (#s * B) / q)) ≤ √(b * c * #s / q) * N := by
      have h5 : b * c * √(A * (#s * B) / q) = √(b * c * #s / q) * (√(b * A) * √(c * B)) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
          ← Real.sqrt_sq (show 0 ≤ b * c by positivity), ← Real.sqrt_mul (by positivity),
          Real.sqrt_sq (by positivity)]
        congr 1
        ring
      have h6 : 2 * (√(b * A) * √(c * B)) ≤ N := by
        have h7 := sq_nonneg (√(b * A) - √(c * B))
        rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h7
        rw [hN]
        linarith
      rw [h5]
      calc _ = √(b * c * #s / q) * (2 * (√(b * A) * √(c * B))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg _)
    have h5 : b ^ 2 * A ≤ max b (c * #s) * (b * A) := by
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h6 : c ^ 2 * ‖v‖ ^ 2 ≤ max b (c * #s) * (c * B) :=
      calc c ^ 2 * ‖v‖ ^ 2 ≤ c ^ 2 * (#s * B) := mul_le_mul_of_nonneg_left hv2 (sq_nonneg _)
        _ = c * #s * (c * B) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have h7 : b * c * (⟪u, v⟫_ℂ).re ≤ b * c * √(A * (#s * B) / q) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    calc ‖y‖ ^ 2 ≤ max b (c * #s) * (b * A) + √(b * c * #s / q) * N +
          max b (c * #s) * (c * B) := by rw [h2]; linarith
      _ = M * N := by rw [hM, hN]; ring
  -- together
  rcases hN0.eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_right ?_ h0
    calc N * N ≤ (‖x‖ * ‖y‖) * (‖x‖ * ‖y‖) := mul_le_mul h1 h1 hN0 (hN0.trans h1)
      _ = ‖x‖ ^ 2 * ‖y‖ ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 * (M * N) := mul_le_mul_of_nonneg_left hy2 (sq_nonneg _)
      _ = M * ‖x‖ ^ 2 * N := by ring

open Feshbach in
/-- **The lowest energy on an invariant subspace** is an eigenvalue, and the minimum of the
quadratic form. -/
theorem exists_lowest [FiniteDimensional ℂ H] {T : H →ₗ[ℂ] H} (hT : T.IsSymmetric)
    {W : Submodule ℂ H} (hW : ∀ x ∈ W, T x ∈ W) (hW0 : W ≠ ⊥) :
    ∃ (E₀ : ℝ) (φ : H), φ ∈ W ∧ φ ≠ 0 ∧ T φ = (E₀ : ℂ) • φ ∧
      ∀ x ∈ W, E₀ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW0
  have hpos : 0 < Module.finrank ℂ W := Module.finrank_pos
  have hS := hT.restrict_invariant hW
  obtain ⟨φ, hφ⟩ := (hasEigenvalue_level hS hpos).exists_hasEigenvector
  refine ⟨level (T.restrict hW) 0, φ, φ.property, fun h ↦ hφ.2 (Subtype.ext h),
    congrArg Subtype.val hφ.apply_eq_smul, fun x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  set y : W := ⟨x, hx⟩ with hy
  have hy0 : y ≠ 0 := fun h ↦ hx0 (congrArg Subtype.val h)
  have hn : 0 < ‖y‖ ^ 2 := by positivity
  have h1 : level (T.restrict hW) 0 ≤ RCLike.re ⟪y, T.restrict hW y⟫_ℂ / ‖y‖ ^ 2 := by
    refine level_le (b := -‖LinearMap.toContinuousLinearMap (T.restrict hW)‖) (fun z ↦ ?_)
      (W := Submodule.span ℂ {y}) (by rw [finrank_span_singleton hy0]; exact one_pos)
      fun z hz ↦ ?_
    · have := (abs_le.1 (abs_re_inner_apply_le
        ((LinearMap.toContinuousLinearMap (T.restrict hW)).le_opNorm z))).1
      rwa [neg_mul]
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hz
      rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, RCLike.conj_mul, norm_smul,
        mul_pow]
      have h2 : RCLike.re (((‖t‖ : ℂ) ^ 2) * ⟪y, T.restrict hW y⟫_ℂ) =
          ‖t‖ ^ 2 * RCLike.re ⟪y, T.restrict hW y⟫_ℂ := by
        rw [← Complex.ofReal_pow]
        exact Complex.re_ofReal_mul _ _
      refine le_of_eq (h2.trans ?_)
      field_simp
  exact (le_div_iff₀ hn).1 h1

/-! ### Densities -/

/-- **Two nearly orthogonal projections**: `‖Q x‖² + ‖P x‖² ≤ (1 + 1/√q) ‖x‖²`. -/
theorem norm_sq_add_norm_sq_le {Q P : H →ₗ[ℂ] H} (hQ : Q.IsSymmetric) (hQ2 : ∀ x, Q (Q x) = Q x) (hP : P.IsSymmetric)
    (hP2 : ∀ x, P (P x) = P x) {q : ℝ} (hq : 0 < q) (hPQ : ∀ x, ‖P (Q x)‖ ^ 2 ≤ ‖x‖ ^ 2 / q)
    (x : H) : ‖Q x‖ ^ 2 + ‖P x‖ ^ 2 ≤ (1 + 1 / √q) * ‖x‖ ^ 2 := by
  have h1 := sum_projection_le (P := fun _ : Unit ↦ P) (s := univ) hQ hQ2 (fun _ _ ↦ hP)
    (fun _ _ ↦ hP2) zero_le_one zero_le_one hq (fun _ _ ↦ hPQ) x
  simpa using h1

/-- The least value of the energy of a chain: `x + y ≥ t`, `x + w ≥ t`, `z + w ≥ t` imply
`A x + B y + C z + D w ≥ t min (A + D) (min (B + D) (A + C))`. -/
theorem le_chain {A B C D x y z w t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w) (h1 : t ≤ x + y) (h2 : t ≤ x + w)
    (h3 : t ≤ z + w) :
    t * min (A + D) (min (B + D) (A + C)) ≤ A * x + B * y + (C * z + D * w) := by
  -- the weights of the three conditions
  have h4 : min (A + D) (min (B + D) (A + C)) =
      min A B + min C D + min (A - min A B) (D - min C D) := by
    simp only [min_def]
    split_ifs <;> linarith
  set l := min A B with hl
  set r := min C D with hr
  set c := min (A - l) (D - r) with hc
  have l1 : l ≤ A := min_le_left _ _
  have l2 : l ≤ B := min_le_right _ _
  have r1 : r ≤ C := min_le_left _ _
  have r2 : r ≤ D := min_le_right _ _
  have c1 : c ≤ A - l := min_le_left _ _
  have c2 : c ≤ D - r := min_le_right _ _
  have l0 : 0 ≤ l := le_min hA hB
  have r0 : 0 ≤ r := le_min hC hD
  have c0 : 0 ≤ c := le_min (sub_nonneg.2 l1) (sub_nonneg.2 r2)
  rw [h4]
  nlinarith [mul_le_mul_of_nonneg_left h1 l0, mul_le_mul_of_nonneg_left h2 c0,
    mul_le_mul_of_nonneg_left h3 r0, mul_nonneg hx (by linarith : 0 ≤ A - l - c),
    mul_nonneg hy (by linarith : 0 ≤ B - l), mul_nonneg hz (by linarith : 0 ≤ C - r),
    mul_nonneg hw (by linarith : 0 ≤ D - r - c)]

/-- **Three regimes of a chain**: if the energy is at most the least value `m` for `t = 1`, then away
from the boundaries of the regimes two of the four densities are at most `ε = c m / s`, and the two
others at least `1 - c - ε`. -/
theorem chain_regimes {A B C D x y z w c s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (x0 : 0 ≤ x) (y0 : 0 ≤ y) (z0 : 0 ≤ z) (w0 : 0 ≤ w) (h1 : 1 - c ≤ x + y) (h2 : 1 - c ≤ x + w)
    (h3 : 1 - c ≤ z + w) (hs : 0 < s)
    (h4 : A * x + B * y + (C * z + D * w) ≤ min (A + D) (min (B + D) (A + C))) :
    let ε := c * min (A + D) (min (B + D) (A + C)) / s
    (A + s ≤ B → D + s ≤ C → y + z ≤ ε ∧ 1 - c - ε ≤ x ∧ 1 - c - ε ≤ w) ∧
    (B + s ≤ A → B + D + 2 * s ≤ A + C → s ≤ C →
      x + z ≤ ε ∧ 1 - c - ε ≤ y ∧ 1 - c - ε ≤ w) ∧
    (C + s ≤ D → C + A + 2 * s ≤ D + B → s ≤ B →
      y + w ≤ ε ∧ 1 - c - ε ≤ x ∧ 1 - c - ε ≤ z) := by
  intro ε
  set m := min (A + D) (min (B + D) (A + C)) with hm
  have hε : ∀ u, u * s ≤ c * m → u ≤ ε := fun u hu ↦ (le_div_iff₀ hs).2 hu
  refine ⟨fun r1 r2 ↦ ?_, fun r1 r2 r3 ↦ ?_, fun r1 r2 r3 ↦ ?_⟩
  · have hm1 : m = A + D := by
      rw [hm, min_eq_left (le_min (by linarith) (by linarith))]
    have h5 : y + z ≤ ε := hε _ (by
      nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ A),
        mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ D),
        mul_le_mul_of_nonneg_right r1 y0, mul_le_mul_of_nonneg_right r2 z0])
    exact ⟨h5, by linarith, by linarith⟩
  · have hm1 : m = B + D := by
      rw [hm, min_eq_left (by linarith : B + D ≤ A + C),
        min_eq_right (by linarith)]
    have h5 : x + z ≤ ε := hε _ (by
      -- the weight of the condition on `x + w`
      obtain ⟨l, l0, l1, l2, l3⟩ : ∃ l, 0 ≤ l ∧ l ≤ D ∧ B + l + s ≤ A ∧
          D - l + s ≤ C := by
        rcases le_total (D + s) C with h6 | h6
        · exact ⟨0, le_rfl, by linarith, by linarith, by linarith⟩
        · exact ⟨D + s - C, by linarith, by linarith, by linarith, by linarith⟩
      nlinarith [mul_le_mul_of_nonneg_left h1 hB, mul_le_mul_of_nonneg_left h2 l0,
        mul_le_mul_of_nonneg_left h3 (by linarith : 0 ≤ D - l),
        mul_le_mul_of_nonneg_right l2 x0, mul_le_mul_of_nonneg_right l3 z0])
    exact ⟨h5, by linarith, by linarith⟩
  · have hm1 : m = A + C := by
      rw [hm, min_eq_right (by linarith : A + C ≤ B + D),
        min_eq_right (by linarith)]
    have h5 : y + w ≤ ε := hε _ (by
      obtain ⟨l, l0, l1, l2, l3⟩ : ∃ l, 0 ≤ l ∧ l ≤ A ∧ C + l + s ≤ D ∧
          A - l + s ≤ B := by
        rcases le_total (A + s) B with h6 | h6
        · exact ⟨0, le_rfl, by linarith, by linarith, by linarith⟩
        · exact ⟨A + s - B, by linarith, by linarith, by linarith, by linarith⟩
      nlinarith [mul_le_mul_of_nonneg_left h3 hC, mul_le_mul_of_nonneg_left h2 l0,
        mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ A - l),
        mul_le_mul_of_nonneg_right l2 w0, mul_le_mul_of_nonneg_right l3 y0])
    exact ⟨h5, by linarith, by linarith⟩

/-- **Two regimes**: `x + y ≥ 1 - c` and an energy `A x + B y ≤ min A B`. -/
theorem pair_regimes {A B x y c s : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (h1 : 1 - c ≤ x + y) (hs : 0 < s) (h4 : A * x + B * y ≤ min A B) :
    (A + s ≤ B → y ≤ c * A / s ∧ 1 - c - c * A / s ≤ x) ∧
      (B + s ≤ A → x ≤ c * B / s ∧ 1 - c - c * B / s ≤ y) := by
  refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
  · rw [min_eq_left (by linarith)] at h4
    have h5 : y ≤ c * A / s := (le_div_iff₀ hs).2 (by
      nlinarith [mul_le_mul_of_nonneg_left h1 hA, mul_le_mul_of_nonneg_right r y0])
    exact ⟨h5, by linarith⟩
  · rw [min_eq_right (by linarith)] at h4
    have h5 : x ≤ c * B / s := (le_div_iff₀ hs).2 (by
      nlinarith [mul_le_mul_of_nonneg_left h1 hB, mul_le_mul_of_nonneg_right r x0])
    exact ⟨h5, by linarith⟩

end LGT
