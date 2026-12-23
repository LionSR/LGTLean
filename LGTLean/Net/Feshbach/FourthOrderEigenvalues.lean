/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Feshbach.FourthOrder
import LGTLean.Net.Feshbach.SecondOrderEigenvalues

/-!
# The fourth-order effective Hamiltonian: sorted eigenvalues

The results of `LGTLean.Net.Feshbach.FourthOrder`, which hold in every dimension for the min–max
levels, in terms of the eigenvalues of finite-dimensional operators, for a perturbation whose
third order `P V R V R V P` vanishes. With `n = dim E`, `m = dim K` and eigenvalues sorted
decreasingly, as in Mathlib, the `(n - m + j)`-th eigenvalue of `H₀ + D + V` is compared with the
`j`-th eigenvalue of `D + B + C - ½ (A B + B A)` on `K`.

The two terms of fifth order `P V R² V R V P` and `P V R V R V R V R V P` vanish as well when a
parity commuting with `H₀` and anticommuting with `V` is `+1` on `K`; the error is then
`32 v⁶ / Δ⁵ + 16 d v⁴ / Δ⁴ + 4 c v / Δ²`, with `‖V‖ ≤ v`, `‖D‖ ≤ d` and `‖[D, V]‖ ≤ c`. Without
them it is `14 v⁵ / Δ⁴ + 16 d v⁴ / Δ⁴ + 4 c v / Δ²`.

This file states no gauge theory, and belongs in QICLean. For the sources see
`LGTLean.Net.Feshbach.FourthOrder`.

## Main results

* `LGT.Feshbach.abs_level_sub_level_fourthOrder_add_le_of_fifth` — the levels, in every dimension,
  for a perturbation of odd parity.
* `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_fourthOrder_add_le`,
  `LGT.Feshbach.exists_hasEigenvalue_fourthOrder_add_of_fifth`,
  `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le_of_fifth` — the low eigenvalues
  with multiplicity, with and without `D`, for a perturbation of odd parity.
* `LGT.Feshbach.exists_hasEigenvalue_fourthOrder_add`,
  `LGT.Feshbach.exists_hasEigenvalue_fourthOrderOn`,
  `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le` — without the fifth-order
  hypotheses.
* `LGT.Feshbach.exists_hasEigenvalue_of_hasEigenvalue_fourthOrder_add`,
  `LGT.Feshbach.exists_hasEigenvalue_of_hasEigenvalue_fourthOrderOn` — the converses.
-/

namespace LGT

namespace Feshbach

open Module.End

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}

/-- **The commutator bound from the norms**: `‖D V x - V D x‖ ≤ 2 d v ‖x‖`. -/
theorem norm_commutator_apply_le {D V : E →ₗ[ℂ] E} {d v : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (x : E) :
    ‖D (V x) - V (D x)‖ ≤ 2 * d * v * ‖x‖ := by
  linarith [norm_sub_le (D (V x)) (V (D x)),
    (hd (V x)).trans (mul_le_mul_of_nonneg_left (hv x) hd0),
    (hv (D x)).trans (mul_le_mul_of_nonneg_left (hd x) hv0)]

variable {H₀ D V R : E →ₗ[ℂ] E} {Δ v d c : ℝ} (hH₀ : H₀.IsSymmetric)
  (hK : ∀ x ∈ K, H₀ x = 0) (hΔ : 0 < Δ)
  (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
  (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖)

section Diagonal

variable [K.HasOrthogonalProjection] (hD : D.IsSymmetric) (hDH : ∀ x, D (H₀ x) = H₀ (D x))
  (hd0 : 0 ≤ d)
  (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (hc : ∀ x, ‖D (V x) - V (D x)‖ ≤ c * ‖x‖) (hvd : 4 * (v + d) ≤ Δ)
  (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
  (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
  (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0)
  {T : K →ₗ[ℂ] K} (hT : T.IsSymmetric) (hTφ : ∀ φ : K, (T φ : E) = fourthOrder K V R φ + D φ)
include hH₀ hK hΔ hgap hV hv0 hv hD hDH hd0 hd hc hvd hR h1 h3 hTφ

/-- The comparison of the levels, with the two terms of fifth order in the error. -/
private theorem abs_level_sub_level_le_of_third {ε₃ ε₅ : ℝ} (hε₃0 : 0 ≤ ε₃)
    (hε₃ : ∀ x ∈ K, ‖K.starProjection (V (R (R (V (R (V x))))))‖ ≤ ε₃ * ‖x‖) (hε₅0 : 0 ≤ ε₅)
    (hε₅ : ∀ x ∈ K, ‖K.starProjection (V (R (V (R (V (R (V (R (V x)))))))))‖ ≤ ε₅ * ‖x‖) {k : ℕ}
    (hk : ∃ W : Submodule ℂ K, k < Module.finrank ℂ W) :
    |level (H₀ + D + V) k - level T k| ≤ 32 * v ^ 6 / Δ ^ 5 + 16 * d * v ^ 4 / Δ ^ 4 +
      4 * c * v / Δ ^ 2 + 4 * ε₃ * v ^ 2 / Δ + 2 * ε₅ := by
  obtain ⟨W, hW⟩ := hk
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (Nat.zero_lt_of_lt hW)
  obtain ⟨⟨x, hxW⟩, hx⟩ := exists_ne (0 : W)
  have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hc x))
    (norm_pos_iff.mpr fun h ↦ hx (Subtype.ext (Subtype.ext h)))
  have h3' : ∀ x ∈ K, thirdOrder K V R x = 0 := fun x hx ↦ by
    rw [thirdOrder_apply, K.starProjection_eq_self_iff.mpr hx, h3 x hx]
  have h := abs_level_sub_level_fourthOrder_add_le (T := T) hH₀ hK hΔ hgap hR hD hDH hd0 hd hV hv0
    hv hvd h1 hc0 hc le_rfl (fun x hx ↦ by rw [h3' x hx, norm_zero, zero_mul]) hε₃0 hε₃ hε₅0 hε₅
    (fun φ ↦ by rw [hTφ, h3' φ φ.property, add_zero, add_comm]) ⟨W, hW⟩
  rwa [mul_zero, zero_mul, zero_div, add_zero] at h

/-- **The low spectrum at fourth order, for a perturbation of odd parity, in every dimension**: if
the terms of orders one, three and five vanish on `K`, the levels of `H₀ + D + V` below the
dimension of `K` are those of `T = H_eff + D` up to
`32 v⁶ / Δ⁵ + 16 d v⁴ / Δ⁴ + 4 c v / Δ²`. -/
theorem abs_level_sub_level_fourthOrder_add_le_of_fifth
    (h3R : ∀ x ∈ K, K.starProjection (V (R (R (V (R (V x)))))) = 0)
    (h5 : ∀ x ∈ K, K.starProjection (V (R (V (R (V (R (V (R (V x))))))))) = 0) {k : ℕ}
    (hk : ∃ W : Submodule ℂ K, k < Module.finrank ℂ W) :
    |level (H₀ + D + V) k - level T k| ≤
      32 * v ^ 6 / Δ ^ 5 + 16 * d * v ^ 4 / Δ ^ 4 + 4 * c * v / Δ ^ 2 := by
  simpa using abs_level_sub_level_le_of_third hH₀ hK hΔ hgap hV hv0 hv hD hDH hd0 hd hc hvd hR h1
    h3 hTφ le_rfl (fun x hx ↦ by simp [h3R x hx]) le_rfl (fun x hx ↦ by simp [h5 x hx]) hk

/-- The comparison of the levels, with the terms of fifth order bounded by the norm of `V`. -/
private theorem abs_level_sub_level_le_of_norm {k : ℕ}
    (hk : ∃ W : Submodule ℂ K, k < Module.finrank ℂ W) :
    |level (H₀ + D + V) k - level T k| ≤
      (14 * v ^ 5 + 16 * d * v ^ 4) / Δ ^ 4 + 4 * c * v / Δ ^ 2 := by
  obtain ⟨-, h3R, h5⟩ := norm_odd_terms_le (K := K) hv0 hv hΔ (norm_resolvent_apply_le hΔ hgap hR)
  refine (abs_level_sub_level_le_of_third hH₀ hK hΔ hgap hV hv0 hv hD hDH hd0 hd hc hvd hR h1 h3
    hTφ (by positivity) h3R (by positivity) h5 hk).trans ?_
  have h6 : 32 * v ^ 6 / Δ ^ 5 ≤ 8 * v ^ 5 / Δ ^ 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc 32 * v ^ 6 * Δ ^ 4 = 8 * v ^ 5 * Δ ^ 4 * (4 * v) := by ring
      _ ≤ 8 * v ^ 5 * Δ ^ 4 * Δ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = _ := by ring
  have e2 : 4 * (v ^ 3 / Δ ^ 3) * v ^ 2 / Δ = 4 * v ^ 5 / Δ ^ 4 := by field_simp
  have e3 : (14 * v ^ 5 + 16 * d * v ^ 4) / Δ ^ 4 = 8 * v ^ 5 / Δ ^ 4 + 4 * v ^ 5 / Δ ^ 4 +
    2 * (v ^ 5 / Δ ^ 4) + 16 * d * v ^ 4 / Δ ^ 4 := by ring
  rw [e2, e3]
  linarith

variable [FiniteDimensional ℂ E]

include hT in
/-- **The low eigenvalues of `H₀ + D + V` are those of `H_eff + D`, with multiplicity, at fourth
order.** Let `H₀` vanish on `K` and be at least `Δ > 0` on `Kᗮ`; let `‖V‖ ≤ v`, `D` commute with
`H₀`, `‖D‖ ≤ d`, `‖[D, V]‖ ≤ c` and `4 (v + d) ≤ Δ`; let the orders one and three and the two
terms of fifth order vanish on `K`, as they do under a parity. With `T = H_eff + D` on `K`, the
`(n - m + j)`-th eigenvalue of `H₀ + D + V` is within
`32 v⁶ / Δ⁵ + 16 d v⁴ / Δ⁴ + 4 c v / Δ²` of the `j`-th eigenvalue of `T`. -/
theorem abs_eigenvalues_sub_eigenvalues_fourthOrder_add_le
    (h3R : ∀ x ∈ K, K.starProjection (V (R (R (V (R (V x)))))) = 0)
    (h5 : ∀ x ∈ K, K.starProjection (V (R (V (R (V (R (V (R (V x))))))))) = 0)
    {n m : ℕ} (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n}
    {j : Fin m} (hij : (i : ℕ) = n - m + j) :
    |((hH₀.add hD).add hV).eigenvalues hn i - hT.eigenvalues hm j| ≤
      32 * v ^ 6 / Δ ^ 5 + 16 * d * v ^ 4 / Δ ^ 4 + 4 * c * v / Δ ^ 2 := by
  have := j.isLt
  rw [eigenvalues_eq_level hT hm le_rfl (i := j) (j := j) (by omega),
    eigenvalues_eq_level _ hn (hm ▸ hn ▸ K.finrank_le) hij]
  exact abs_level_sub_level_fourthOrder_add_le_of_fifth hH₀ hK hΔ hgap hV hv0 hv hD hDH hd0 hd
    hc hvd hR h1 h3 hTφ
    h3R h5 (exists_lt_finrank (by omega))

omit hv0 hDH hd0 hc hR h3 hTφ in
/-- An eigenvalue in the window is one of the lowest `dim K` levels. -/
private theorem exists_level_eq_of_window {e : ℝ} (he : 2 * |e| ≤ Δ)
    (hψ : HasEigenvalue (H₀ + D + V) e) :
    ∃ k < Module.finrank ℂ K, level (H₀ + D + V) k = e := by
  obtain ⟨k, hk, rfl⟩ := exists_level_eq ((hH₀.add hD).add hV) hψ
  exact ⟨k, (two_mul_abs_level_le_iff hH₀ hK hΔ hgap hd hv hvd h1 (exists_lt_finrank hk)).mp he,
    rfl⟩

include hT in
/-- **Eigenvalues of `H₀ + D + V` near `0` are close to the spectrum of `H_eff + D` on `K`**,
without hypotheses on the fifth order: every eigenvalue `e` with `2 |e| ≤ Δ` is within
`(14 v⁵ + 16 d v⁴) / Δ⁴ + 4 c v / Δ²` of an eigenvalue of `T = H_eff + D`. -/
theorem exists_hasEigenvalue_fourthOrder_add {e : ℝ} (he : 2 * |e| ≤ Δ)
    (hψ : HasEigenvalue (H₀ + D + V) e) :
    ∃ μ : ℝ, HasEigenvalue T μ ∧
      |e - μ| ≤ (14 * v ^ 5 + 16 * d * v ^ 4) / Δ ^ 4 + 4 * c * v / Δ ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := exists_level_eq_of_window hH₀ hK hΔ hgap hV hv hD hd hvd h1 he hψ
  exact ⟨_, hasEigenvalue_level hT hk, abs_level_sub_level_le_of_norm hH₀ hK hΔ hgap hV hv0 hv hD
    hDH hd0 hd hc hvd hR h1 h3 hTφ (exists_lt_finrank hk)⟩

include hT in
/-- **Eigenvalues of `H₀ + D + V` near `0`, for a perturbation of odd parity**: every eigenvalue
`e` with `2 |e| ≤ Δ` is within `32 v⁶ / Δ⁵ + 16 d v⁴ / Δ⁴ + 4 c v / Δ²` of an eigenvalue of
`T = H_eff + D`. -/
theorem exists_hasEigenvalue_fourthOrder_add_of_fifth
    (h3R : ∀ x ∈ K, K.starProjection (V (R (R (V (R (V x)))))) = 0)
    (h5 : ∀ x ∈ K, K.starProjection (V (R (V (R (V (R (V (R (V x))))))))) = 0) {e : ℝ}
    (he : 2 * |e| ≤ Δ) (hψ : HasEigenvalue (H₀ + D + V) e) :
    ∃ μ : ℝ, HasEigenvalue T μ ∧
      |e - μ| ≤ 32 * v ^ 6 / Δ ^ 5 + 16 * d * v ^ 4 / Δ ^ 4 + 4 * c * v / Δ ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := exists_level_eq_of_window hH₀ hK hΔ hgap hV hv hD hd hvd h1 he hψ
  exact ⟨_, hasEigenvalue_level hT hk, abs_level_sub_level_fourthOrder_add_le_of_fifth hH₀ hK
    hΔ hgap hV hv0 hv hD hDH hd0 hd hc hvd hR h1 h3 hTφ h3R h5 (exists_lt_finrank hk)⟩

omit hv0 hDH hd0 hc hR h3 hTφ in
/-- The lowest `dim K` levels are eigenvalues in the window. -/
private theorem hasEigenvalue_level_window {k : ℕ} (hk : k < Module.finrank ℂ K) :
    HasEigenvalue (H₀ + D + V) (level (H₀ + D + V) k) ∧ 2 * |level (H₀ + D + V) k| ≤ Δ := by
  have hkE := hk.trans_le K.finrank_le
  exact ⟨hasEigenvalue_level ((hH₀.add hD).add hV) hkE,
    (two_mul_abs_level_le_iff hH₀ hK hΔ hgap hd hv hvd h1 (exists_lt_finrank hkE)).mpr hk⟩

include hT in
/-- **Every eigenvalue of `H_eff + D` is close to one of `H₀ + D + V` in the window**, without
hypotheses on the fifth order: the converse of `LGT.Feshbach.exists_hasEigenvalue_fourthOrder_add`,
with the same error. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_fourthOrder_add {μ : ℝ} (hμ : HasEigenvalue T μ) :
    ∃ e : ℝ, HasEigenvalue (H₀ + D + V) e ∧ 2 * |e| ≤ Δ ∧
      |e - μ| ≤ (14 * v ^ 5 + 16 * d * v ^ 4) / Δ ^ 4 + 4 * c * v / Δ ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := exists_level_eq hT hμ
  obtain ⟨h, h'⟩ := hasEigenvalue_level_window hH₀ hK hΔ hgap hV hv hD hd hvd h1 hk
  exact ⟨_, h, h', abs_level_sub_level_le_of_norm hH₀ hK hΔ hgap hV hv0 hv hD
    hDH hd0 hd hc hvd hR h1 h3 hTφ (exists_lt_finrank hk)⟩

include hT in
/-- **Every eigenvalue of `H_eff + D` is close to one of `H₀ + D + V` in the window, for a
perturbation of odd parity**: the converse of
`LGT.Feshbach.exists_hasEigenvalue_fourthOrder_add_of_fifth`, with the same error. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_fourthOrder_add_of_fifth
    (h3R : ∀ x ∈ K, K.starProjection (V (R (R (V (R (V x)))))) = 0)
    (h5 : ∀ x ∈ K, K.starProjection (V (R (V (R (V (R (V (R (V x))))))))) = 0) {μ : ℝ}
    (hμ : HasEigenvalue T μ) :
    ∃ e : ℝ, HasEigenvalue (H₀ + D + V) e ∧ 2 * |e| ≤ Δ ∧
      |e - μ| ≤ 32 * v ^ 6 / Δ ^ 5 + 16 * d * v ^ 4 / Δ ^ 4 + 4 * c * v / Δ ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := exists_level_eq hT hμ
  obtain ⟨h, h'⟩ := hasEigenvalue_level_window hH₀ hK hΔ hgap hV hv hD hd hvd h1 hk
  exact ⟨_, h, h', abs_level_sub_level_fourthOrder_add_le_of_fifth hH₀ hK hΔ hgap hV hv0 hv hD
    hDH hd0 hd hc hvd hR h1 h3 hTφ h3R h5 (exists_lt_finrank hk)⟩

end Diagonal

/-! ### No block-diagonal term -/

variable [FiniteDimensional ℂ E] (hv4 : 4 * v ≤ Δ)
  (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
  (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
  (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0)
include hK hΔ hgap hv0 hv hv4 h1 h3

/-- **The low eigenvalues of `H₀ + V` are those of `H_eff`, with multiplicity, at fourth order**:
with `P V P = 0`, `P V R V R V P = 0` and `4 v ≤ Δ`, the `(n - m + j)`-th eigenvalue of `H₀ + V`
is within `14 v⁵ / Δ⁴` of the `j`-th eigenvalue of `H_eff` on `K`. By
`LGT.Feshbach.two_mul_abs_eigenvalues_le_iff`, these are exactly the eigenvalues in the window
`2 |λ| ≤ Δ`. -/
theorem abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le {n m : ℕ}
    (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = n - m + j) :
    |(hH₀.add hV).eigenvalues hn i - (isSymmetric_fourthOrderOn hH₀ hV hR).eigenvalues hm j| ≤
      14 * v ^ 5 / Δ ^ 4 := by
  have := j.isLt
  rw [eigenvalues_eq_level _ hm le_rfl (i := j) (j := j) (by omega),
    eigenvalues_eq_level _ hn (hm ▸ hn ▸ K.finrank_le) hij]
  simpa using abs_level_sub_level_le_of_norm (D := 0) (d := 0) (c := 0) hH₀ hK hΔ hgap hV
    hv0 hv LinearMap.IsSymmetric.zero (by simp) le_rfl (by simp) (by simp) (by simpa using hv4) hR
    h1 h3
    (T := fourthOrderOn K V R) (fun _ ↦ (add_zero _).symm) (k := m - 1 - j)
    (exists_lt_finrank (by omega))

/-- **The fourth-order comparison with error `32 v⁶ / Δ⁵`**, for a perturbation of odd parity: if
moreover `P V R² V R V P = 0` and `P V R V R V R V R V P = 0`, the `(n - m + j)`-th eigenvalue of
`H₀ + V` is within `32 v⁶ / Δ⁵` of the `j`-th eigenvalue of `H_eff` on `K`. -/
theorem abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le_of_fifth
    (h3R : ∀ x ∈ K, K.starProjection (V (R (R (V (R (V x)))))) = 0)
    (h5 : ∀ x ∈ K, K.starProjection (V (R (V (R (V (R (V (R (V x))))))))) = 0) {n m : ℕ}
    (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = n - m + j) :
    |(hH₀.add hV).eigenvalues hn i - (isSymmetric_fourthOrderOn hH₀ hV hR).eigenvalues hm j| ≤
      32 * v ^ 6 / Δ ^ 5 := by
  have := j.isLt
  rw [eigenvalues_eq_level _ hm le_rfl (i := j) (j := j) (by omega),
    eigenvalues_eq_level _ hn (hm ▸ hn ▸ K.finrank_le) hij]
  simpa using abs_level_sub_level_fourthOrder_add_le_of_fifth (D := 0) (d := 0) (c := 0) hH₀ hK
    hΔ hgap hV hv0 hv LinearMap.IsSymmetric.zero (by simp) le_rfl (by simp) (by simp)
    (by simpa using hv4) hR h1 h3
    (T := fourthOrderOn K V R) (fun _ ↦ (add_zero _).symm) h3R h5 (k := m - 1 - j)
    (exists_lt_finrank (by omega))

include hH₀ hV hR

/-- **Eigenvalues of `H₀ + V` near `0` are within `14 v⁵ / Δ⁴` of the spectrum of the
fourth-order effective Hamiltonian**, for `P V P = 0`, `P V R V R V P = 0` and `4 v ≤ Δ`. -/
theorem exists_hasEigenvalue_fourthOrderOn {e : ℝ} (he : 2 * |e| ≤ Δ)
    (hψ : HasEigenvalue (H₀ + V) e) :
    ∃ μ : ℝ, HasEigenvalue (fourthOrderOn K V R) μ ∧ |e - μ| ≤ 14 * v ^ 5 / Δ ^ 4 := by
  simpa using exists_hasEigenvalue_fourthOrder_add (D := 0) (d := 0) (c := 0) hH₀ hK hΔ hgap hV
    hv0 hv LinearMap.IsSymmetric.zero (by simp) le_rfl (by simp) (by simp) (by simpa using hv4) hR
    h1 h3
    (T := fourthOrderOn K V R) (isSymmetric_fourthOrderOn hH₀ hV hR)
    (fun _ ↦ (add_zero _).symm) he (by simpa using hψ)

/-- **Every eigenvalue of the fourth-order effective Hamiltonian is within `14 v⁵ / Δ⁴` of one of
`H₀ + V` in the window**: the converse of `LGT.Feshbach.exists_hasEigenvalue_fourthOrderOn`. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_fourthOrderOn {μ : ℝ}
    (hμ : HasEigenvalue (fourthOrderOn K V R) μ) :
    ∃ e : ℝ, HasEigenvalue (H₀ + V) e ∧ 2 * |e| ≤ Δ ∧ |e - μ| ≤ 14 * v ^ 5 / Δ ^ 4 := by
  simpa using exists_hasEigenvalue_of_hasEigenvalue_fourthOrder_add (D := 0) (d := 0) (c := 0)
    hH₀ hK hΔ hgap hV hv0 hv LinearMap.IsSymmetric.zero (by simp) le_rfl (by simp) (by simp)
    (by simpa using hv4) hR h1 h3
    (T := fourthOrderOn K V R) (isSymmetric_fourthOrderOn hH₀ hV hR)
    (fun _ ↦ (add_zero _).symm) hμ

end Feshbach

end LGT
