/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Feshbach.SecondOrder

/-!
# The second-order effective Hamiltonian: sorted eigenvalues

The results of `LGTLean.Net.Feshbach.SecondOrder`, which hold in every dimension for the min–max
levels, in terms of the eigenvalues of finite-dimensional operators. With `n = dim E`,
`m = dim K` and eigenvalues sorted decreasingly, as in Mathlib, the `(n - m + j)`-th eigenvalue
of `H₀ + D + V` is compared with the `j`-th eigenvalue of the effective Hamiltonian on `K`: the
`m` lowest eigenvalues of `H₀ + D + V`, in order and with multiplicity. The case `D = 0`, where
no term commutes past the penalty, is stated separately, with the error `2 v³ / Δ²`.

This file states no gauge theory, and belongs in QICLean. For the sources see
`LGTLean.Net.Feshbach.SecondOrder`.

## Main results

* `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_add_le`,
  `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_effectiveOn_le` — the low eigenvalues with
  multiplicity, with and without `D`.
* `LGT.Feshbach.two_mul_abs_eigenvalues_add_le_iff`, `LGT.Feshbach.card_two_mul_abs_eigenvalues_le`
  — exactly `dim K` eigenvalues lie in the window `2 |λ| ≤ Δ`.
* `LGT.Feshbach.exists_hasEigenvalue_effectiveOn` and its converse and versions with `D` — the two
  spectra as sets.
-/

namespace LGT

namespace Feshbach

open Module.End

open scoped InnerProductSpace

/-- There are `m` indices `i ≥ n - m` among `n`. -/
theorem card_filter_sub_le {m n : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ n - m ≤ (i : ℕ)).card = m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    omega
  · rw [show (Finset.univ.filter fun i : Fin n ↦ n - m ≤ (i : ℕ)) =
      Finset.Ici ⟨n - m, by omega⟩ from by ext i; simp [Fin.le_def], Fin.card_Ici]
    simp only
    omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}

section EigenvectorBound

variable [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E} {Δ v : ℝ}

/-- **An eigenvector gives an approximate eigenvector of `H_eff`, third order.** For `D = 0`,
`4 v ≤ Δ` and an eigenvalue `z` with `2 ‖z‖ ≤ Δ`, `‖z φ - H_eff φ‖ ≤ 4 v³ / Δ² ‖φ‖` for
`φ = P ψ ≠ 0`. -/
theorem norm_smul_sub_effective_le_cube (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    (hΔ : 0 < Δ) (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {z : ℂ} (hz : 2 * ‖z‖ ≤ Δ) {ψ : E}
    (hψ0 : ψ ≠ 0) (hψ : (H₀ + V) ψ = z • ψ) :
    K.starProjection ψ ≠ 0 ∧
      ‖z • K.starProjection ψ - effective K V R (K.starProjection ψ)‖ ≤
        4 * v ^ 3 / Δ ^ 2 * ‖K.starProjection ψ‖ := by
  obtain ⟨hφ0, h⟩ := norm_smul_sub_effective_add_le (D := 0) hH₀ hK hgap (by simp) (by simp)
    le_rfl (by simp) hv0 hv hR hψ0 (by simpa using hψ) (by linarith)
  refine ⟨hφ0, ?_⟩
  simp only [add_zero, sub_zero] at h
  set φ := K.starProjection ψ
  have hφ : φ ∈ K := K.starProjection_apply_mem ψ
  have hφ1 : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
  -- the eigenvalue is at most `v`
  have h1 : ‖effective K V R φ‖ ≤ v ^ 2 / Δ * ‖φ‖ := by
    rw [effective_apply, norm_neg, K.starProjection_eq_self_iff.mpr hφ, div_mul_eq_mul_div,
      le_div_iff₀ hΔ]
    calc _ ≤ v * ‖R (V φ)‖ * Δ :=
          mul_le_mul_of_nonneg_right ((K.norm_starProjection_apply_le _).trans (hv _)) hΔ.le
      _ = v * (Δ * ‖R (V φ)‖) := by ring
      _ ≤ v * (v * ‖φ‖) := mul_le_mul_of_nonneg_left (mul_norm_resolvent_le hgap hR hv hφ) hv0
      _ = _ := by ring
  have h2 : v ^ 2 * (‖z‖ + v) / (Δ * (Δ - ‖z‖ - v)) ≤ 3 * v ^ 2 / Δ := by
    rw [div_le_div_iff₀ (by nlinarith) hΔ]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg v) hΔ.le)
      (by linarith : 0 ≤ 3 * Δ - 4 * ‖z‖ - 4 * v)]
  have h3 : ‖z‖ * ‖φ‖ ≤ v * ‖φ‖ := by
    rw [← norm_smul]
    have h4 := norm_le_insert' (z • φ) (effective K V R φ)
    have h5 : 4 * v ^ 2 / Δ ≤ v := by
      rw [div_le_iff₀ hΔ]
      nlinarith
    calc _ ≤ v ^ 2 / Δ * ‖φ‖ + 3 * v ^ 2 / Δ * ‖φ‖ :=
          h4.trans (add_le_add h1 (h.trans (mul_le_mul_of_nonneg_right h2 hφ1.le)))
      _ = 4 * v ^ 2 / Δ * ‖φ‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 hφ1.le
  have h6 := le_of_mul_le_mul_right h3 hφ1
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hφ1.le)
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  have h7 : ‖z‖ + v ≤ 2 * v := by linarith
  have h8 : Δ ≤ 2 * (Δ - ‖z‖ - v) := by linarith
  calc v ^ 2 * (‖z‖ + v) * Δ ^ 2 ≤ v ^ 2 * (2 * v) * Δ ^ 2 := by gcongr
    _ = 2 * v ^ 3 * Δ * Δ := by ring
    _ ≤ 2 * v ^ 3 * Δ * (2 * (Δ - ‖z‖ - v)) := mul_le_mul_of_nonneg_left h8 (by positivity)
    _ = _ := by ring

end EigenvectorBound

variable [FiniteDimensional ℂ E] {H₀ D V R : E →ₗ[ℂ] E} {Δ v : ℝ} (hH₀ : H₀.IsSymmetric)

section Window

variable (hK : ∀ x ∈ K, H₀ x = 0) (hΔ : 0 < Δ)
  (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric)
  (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) {n m : ℕ}

include hgap hv in
/-- **The eigenvalues above the low block**, with `D ≥ 0`: for `i < n - m`, the `i`-th eigenvalue
of `H₀ + D + V` is at least `Δ - v`. -/
theorem sub_le_eigenvalues_add (hD : D.IsSymmetric) (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ)
    (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n}
    (hi : (i : ℕ) < n - m) : Δ - v ≤ ((hH₀.add hD).add hV).eigenvalues hn i := by
  rw [← level_eq_eigenvalues]
  exact le_level_of_finrank_le (K := K) (by omega) (exists_lt_finrank (by omega))
    fun x hx ↦ sub_mul_sq_le_re_inner hgap (fun x _ ↦ hD0 x) hv hx

include hgap hv in
/-- **The eigenvalues above the low block**: for `i < n - m`, the `i`-th eigenvalue of `H₀ + V`
is at least `Δ - v`. -/
theorem sub_le_eigenvalues (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m)
    {i : Fin n} (hi : (i : ℕ) < n - m) : Δ - v ≤ (hH₀.add hV).eigenvalues hn i := by
  rw [← level_eq_eigenvalues]
  exact le_level_of_finrank_le (K := K) (by omega) (exists_lt_finrank (by omega)) fun x hx ↦ by
    simpa using sub_mul_sq_le_re_inner (D := 0) hgap (by simp) hv hx

include hK hΔ hgap hv

/-- **Exactly `m` eigenvalues of `H₀ + D + V` lie in the window `2 |λ| ≤ Δ`**, with `‖D‖ ≤ d`,
`4 (v + d) ≤ Δ` and `P V P = 0`: the `i`-th eigenvalue is in the window if and only if
`i ≥ n - m`. -/
theorem two_mul_abs_eigenvalues_add_le_iff {d : ℝ} (hD : D.IsSymmetric)
    (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (hvd : 4 * (v + d) ≤ Δ)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0) (hn : Module.finrank ℂ E = n)
    (hm : Module.finrank ℂ K = m) (i : Fin n) :
    2 * |((hH₀.add hD).add hV).eigenvalues hn i| ≤ Δ ↔ n - m ≤ i := by
  have := i.isLt
  have := hm ▸ hn ▸ K.finrank_le
  rw [← level_eq_eigenvalues, two_mul_abs_level_le_iff hH₀ hK hΔ hgap hd hv hvd h1
    (exists_lt_finrank (by omega)), hm]
  omega

variable (hv4 : 4 * v ≤ Δ) (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x)
include hv4 hR

/-- **Exactly `m` eigenvalues of `H₀ + V` lie in the window `2 |λ| ≤ Δ`**: the `i`-th eigenvalue
is in the window if and only if `i ≥ n - m`. -/
theorem two_mul_abs_eigenvalues_le_iff (hn : Module.finrank ℂ E = n)
    (hm : Module.finrank ℂ K = m) (i : Fin n) :
    2 * |(hH₀.add hV).eigenvalues hn i| ≤ Δ ↔ n - m ≤ i := by
  have h := two_mul_abs_eigenvalues_add_le_iff (D := 0) hH₀ hK hΔ hgap hV hv
    LinearMap.IsSymmetric.zero (d := 0) (by simp) (by simpa using hv4) (fun x hx ↦ by
      rw [← (hR x hx).2]
      exact K.starProjection_apply_eq_zero_iff.mpr (apply_mem_orthogonal hH₀ hK (hR x hx).1))
    hn hm i
  rw [← level_eq_eigenvalues] at h ⊢
  simpa only [add_zero] using h

/-- **The number of eigenvalues of `H₀ + V` in the window `2 |λ| ≤ Δ` is `dim K`**, counted with
multiplicity. -/
theorem card_two_mul_abs_eigenvalues_le (hn : Module.finrank ℂ E = n) :
    (Finset.univ.filter fun i ↦ 2 * |(hH₀.add hV).eigenvalues hn i| ≤ Δ).card =
      Module.finrank ℂ K := by
  have hmn : Module.finrank ℂ K ≤ n := hn ▸ K.finrank_le
  simp only [two_mul_abs_eigenvalues_le_iff hH₀ hK hΔ hgap hV hv hv4 hR hn rfl]
  exact card_filter_sub_le hmn

end Window

section Comparison

variable (hK : ∀ x ∈ K, H₀ x = 0) (hΔ : 0 < Δ)
  (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)

section Diagonal

variable (hD : D.IsSymmetric) (hDK : ∀ x ∈ K, D x ∈ K) (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ)
  (hV : V.IsSymmetric) (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
  (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
  (hDR : ∀ φ ∈ K, RCLike.re ⟪R (V φ), D (R (V φ))⟫_ℂ ≤
    a * RCLike.re ⟪φ, D φ⟫_ℂ + b * ‖φ‖ ^ 2)
  {T : K →ₗ[ℂ] K} (hT : T.IsSymmetric) (hTφ : ∀ φ : K, (T φ : E) = effective K V R φ + D φ)

include hH₀ hK hΔ hgap hD hDK hD0 hV hv0 hv hv4 hR ha hb hDR hT hTφ

/-- **The low eigenvalues of `H₀ + D + V`, with multiplicity**: if `T` acts on `K` as
`-P V R V P + D` and its `j`-th eigenvalue `μ` satisfies `2 (μ + v) ≤ Δ`, the `(n - m + j)`-th
eigenvalue of `H₀ + D + V` is within `2 v³ / Δ² + (2 v² / Δ² + a) (μ + v² / Δ) + b` of `μ`. -/
theorem abs_eigenvalues_sub_eigenvalues_add_le {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (hm : Module.finrank ℂ K = m) {i : Fin n} {j : Fin m} (hij : (i : ℕ) = n - m + j)
    (hμΔ : 2 * (hT.eigenvalues hm j + v) ≤ Δ) :
    |((hH₀.add hD).add hV).eigenvalues hn i - hT.eigenvalues hm j| ≤
      2 * v ^ 3 / Δ ^ 2 + (2 * v ^ 2 / Δ ^ 2 + a) * (hT.eigenvalues hm j + v ^ 2 / Δ) + b := by
  have := j.isLt
  rw [eigenvalues_eq_level hT hm le_rfl (i := j) (j := j) (by omega)] at hμΔ ⊢
  rw [eigenvalues_eq_level _ hn (hm ▸ hn ▸ K.finrank_le) hij]
  exact abs_level_sub_level_le hH₀ hK hgap hD hDK hV hR hTφ hΔ hD0 hv0 hv hv4 ha hb hDR
    (exists_lt_finrank (by omega)) hμΔ

/-- **Every eigenvalue `μ` of the effective Hamiltonian with `2 (μ + v) ≤ Δ` is close to one of
`H₀ + D + V`.** -/
theorem exists_hasEigenvalue_of_hasEigenvalue_add {μ : ℝ} (hμ : HasEigenvalue T μ)
    (hμΔ : 2 * (μ + v) ≤ Δ) :
    ∃ e : ℝ, HasEigenvalue (H₀ + D + V) e ∧
      |e - μ| ≤ 2 * v ^ 3 / Δ ^ 2 + (2 * v ^ 2 / Δ ^ 2 + a) * (μ + v ^ 2 / Δ) + b := by
  obtain ⟨k, hk, rfl⟩ := exists_level_eq hT hμ
  exact ⟨_, hasEigenvalue_level ((hH₀.add hD).add hV) (hk.trans_le K.finrank_le),
    abs_level_sub_level_le hH₀ hK hgap hD hDK hV hR hTφ hΔ hD0 hv0 hv hv4 ha hb hDR
      (exists_lt_finrank hk) hμΔ⟩

/-- **Every low eigenvalue of `H₀ + D + V` is close to one of the effective Hamiltonian**: an
eigenvalue `e < Δ / 2 - v - v² / Δ` of `H₀ + D + V` is within
`2 v³ / Δ² + (2 v² / Δ² + a) (μ + v² / Δ) + b` of an eigenvalue `μ` of `T` with
`2 (μ + v) ≤ Δ`. -/
theorem exists_hasEigenvalue_add_of_hasEigenvalue {e : ℝ} (he : HasEigenvalue (H₀ + D + V) e)
    (heΔ : e < Δ / 2 - v - v ^ 2 / Δ) :
    ∃ μ : ℝ, HasEigenvalue T μ ∧ 2 * (μ + v) ≤ Δ ∧
      |e - μ| ≤ 2 * v ^ 3 / Δ ^ 2 + (2 * v ^ 2 / Δ ^ 2 + a) * (μ + v ^ 2 / Δ) + b := by
  obtain ⟨k, hk, rfl⟩ := exists_level_eq ((hH₀.add hD).add hV) he
  have hu : 0 ≤ v ^ 2 / Δ := by positivity
  have hkK : k < Module.finrank ℂ K := by
    by_contra! h
    have := le_level_of_finrank_le h (exists_lt_finrank hk)
      fun x hx ↦ sub_mul_sq_le_re_inner hgap (fun x _ ↦ hD0 x) hv hx
    linarith
  have hl : -v ≤ level (H₀ + D + V) k := by
    refine le_level_of_forall (exists_lt_finrank hk) fun x ↦ ?_
    simp only [LinearMap.add_apply, inner_add_right, map_add]
    linarith [re_inner_nonneg_of_gap hH₀ hK hΔ.le hgap x, hD0 x,
      (abs_le.mp (abs_re_inner_apply_le (hv x))).1]
  have h1 := level_le_add_of_level hH₀ hK hgap hD hDK hV hR hTφ hΔ (fun x _ ↦ hD0 x) hv
    (neg_div_mul_sq_le_re_inner hH₀ hgap hV hR hTφ hΔ hv0 hv hD0) (exists_lt_finrank hk)
    (by linarith) (by linarith)
  have h2 : 2 * (level (H₀ + D + V) k + v) * v ^ 2 / Δ ^ 2 ≤ v ^ 2 / Δ := by
    rw [div_le_div_iff₀ (by positivity) hΔ]
    nlinarith [mul_nonneg (mul_nonneg (sq_nonneg v) hΔ.le)
      (by linarith : 0 ≤ Δ - 2 * (level (H₀ + D + V) k + v))]
  have hμΔ : 2 * (level T k + v) ≤ Δ := by linarith
  exact ⟨_, hasEigenvalue_level hT hkK, hμΔ, abs_level_sub_level_le hH₀ hK hgap hD hDK hV hR hTφ
    hΔ hD0 hv0 hv hv4 ha hb hDR (exists_lt_finrank hkK) hμΔ⟩

end Diagonal

/-! ### No block-diagonal term -/

variable (hV : V.IsSymmetric) (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
  (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x)
include hH₀ hK hΔ hgap hV hv0 hv hv4 hR

omit [FiniteDimensional ℂ E] in
/-- **The levels of `H₀ + V` are those of `-P V R V P` up to `2 v³ / Δ²`**, in any dimension. -/
theorem abs_level_sub_level_effectiveOn_le [K.HasOrthogonalProjection] {k : ℕ}
    (hk : ∃ W : Submodule ℂ K, k < Module.finrank ℂ W) :
    |level (H₀ + V) k - level (effectiveOn K V R) k| ≤ 2 * v ^ 3 / Δ ^ 2 := by
  have hT : ∀ φ : K, (effectiveOn K V R φ : E) = effective K V R φ + (0 : E →ₗ[ℂ] E) φ :=
    fun φ ↦ (add_zero _).symm
  have hB := fun φ : K ↦ re_inner_effective_mem_Icc hH₀ hgap hV hR hΔ hv0 hv φ.property
  have hβ := fun φ : K ↦ (hB φ).1
  have hμ0 : level (effectiveOn K V R) k ≤ 0 := by
    obtain ⟨W, hW⟩ := hk
    exact level_le (b := -(v ^ 2 / Δ)) hβ hW fun φ _ ↦ by rw [zero_mul]; exact (hB φ).2
  have hμ := le_level_of_forall (T := effectiveOn K V R) hk hβ
  have huv : v ^ 2 / Δ ≤ v := by
    rw [div_le_iff₀ hΔ]
    nlinarith
  have hβ' : ∀ x, -v * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (H₀ + 0 + V) x⟫_ℂ := fun x ↦ by
    simp only [LinearMap.add_apply, add_zero, inner_add_right, map_add]
    linarith [re_inner_nonneg_of_gap hH₀ hK hΔ.le hgap x,
      (abs_le.mp (abs_re_inner_apply_le (hv x))).1]
  have h1 := level_le_level_add hH₀ hK hgap LinearMap.IsSymmetric.zero (by simp) hV hR hT hΔ hv0
    hv hv4 le_rfl le_rfl (by simp) hβ' hk hμ
  have hl := le_level_of_forall (exists_lt_finrank_of_submodule hk) hβ'
  rw [zero_mul, add_zero, add_zero] at h1
  rw [add_zero] at h1 hl
  have h0 : 0 ≤ 2 * v ^ 3 / Δ ^ 2 := by positivity
  have h2 : level (effectiveOn K V R) k ≤ level (H₀ + V) k + 2 * v ^ 3 / Δ ^ 2 := by
    rcases le_or_gt 0 (level (H₀ + V) k) with h | h
    · linarith
    · have h3 := level_le_add_of_level hH₀ hK hgap LinearMap.IsSymmetric.zero (by simp) hV hR hT hΔ
        (by simp) hv hβ (exists_lt_finrank_of_submodule hk) (by rw [add_zero]; linarith)
        (by rw [add_zero]; linarith)
      rw [add_zero] at h3
      refine h3.trans (add_le_add_right ?_ _)
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg Δ)
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h.le (sq_nonneg v)]
  rw [abs_le]
  constructor <;> linarith

/-- **The low eigenvalues of `H₀ + V` are those of the second-order effective Hamiltonian, with
multiplicity**: the `(n - m + j)`-th eigenvalue of `H₀ + V` is within `2 v³ / Δ²` of the `j`-th
eigenvalue of `-P V R V P` on `K`. -/
theorem abs_eigenvalues_sub_eigenvalues_effectiveOn_le {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (hm : Module.finrank ℂ K = m) {i : Fin n} {j : Fin m} (hij : (i : ℕ) = n - m + j) :
    |(hH₀.add hV).eigenvalues hn i -
        (isSymmetric_effectiveOn hH₀ hV fun x hx ↦ (hR x hx).2).eigenvalues hm j| ≤
      2 * v ^ 3 / Δ ^ 2 := by
  have := j.isLt
  rw [eigenvalues_eq_level _ hm le_rfl (i := j) (j := j) (by omega),
    eigenvalues_eq_level _ hn (hm ▸ hn ▸ K.finrank_le) hij]
  exact abs_level_sub_level_effectiveOn_le hH₀ hK hΔ hgap hV hv0 hv hv4 hR
    (exists_lt_finrank (by omega))

/-- **Every eigenvalue of `H₀ + V` in the window is close to one of `H_eff`**: an eigenvalue `e`
with `2 |e| ≤ Δ` is within `2 v³ / Δ²` of an eigenvalue of `-P V R V P` on `K`. -/
theorem exists_hasEigenvalue_effectiveOn {e : ℝ} (he : 2 * |e| ≤ Δ)
    (hψ : HasEigenvalue (H₀ + V) e) :
    ∃ μ : ℝ, HasEigenvalue (effectiveOn K V R) μ ∧ |e - μ| ≤ 2 * v ^ 3 / Δ ^ 2 := by
  obtain ⟨k, hk, rfl⟩ := exists_level_eq (hH₀.add hV) hψ
  have hkK : k < Module.finrank ℂ K := by
    by_contra! h
    have h1 : Δ - v ≤ level (H₀ + V) k := le_level_of_finrank_le h (exists_lt_finrank hk)
      fun x hx ↦ by simpa using sub_mul_sq_le_re_inner (D := 0) hgap (by simp) hv hx
    linarith [le_abs_self (level (H₀ + V) k)]
  exact ⟨_, hasEigenvalue_level (isSymmetric_effectiveOn hH₀ hV fun x hx ↦ (hR x hx).2) hkK,
    abs_level_sub_level_effectiveOn_le hH₀ hK hΔ hgap hV hv0 hv hv4 hR (exists_lt_finrank hkK)⟩

/-- **Every eigenvalue of `H_eff` is close to one of `H₀ + V` in the window.** -/
theorem exists_hasEigenvalue_of_hasEigenvalue_effectiveOn {μ : ℝ}
    (hμ : HasEigenvalue (effectiveOn K V R) μ) :
    ∃ e : ℝ, HasEigenvalue (H₀ + V) e ∧ 2 * |e| ≤ Δ ∧ |e - μ| ≤ 2 * v ^ 3 / Δ ^ 2 := by
  obtain ⟨k, hk, rfl⟩ :=
    exists_level_eq (isSymmetric_effectiveOn hH₀ hV fun x hx ↦ (hR x hx).2) hμ
  have h1 : ∀ x ∈ K, K.starProjection (V x) = 0 := fun x hx ↦ by
    rw [← (hR x hx).2]
    exact K.starProjection_apply_eq_zero_iff.mpr (apply_mem_orthogonal hH₀ hK (hR x hx).1)
  have h2 := (two_mul_abs_level_le_iff (D := 0) (d := 0) hH₀ hK hΔ hgap (by simp) hv
    (by simpa using hv4) h1 (exists_lt_finrank (hk.trans_le K.finrank_le))).mpr hk
  rw [add_zero] at h2
  exact ⟨_, hasEigenvalue_level (hH₀.add hV) (hk.trans_le K.finrank_le), h2,
    abs_level_sub_level_effectiveOn_le hH₀ hK hΔ hgap hV hv0 hv hv4 hR (exists_lt_finrank hk)⟩

end Comparison

end Feshbach

end LGT
