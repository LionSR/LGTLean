/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Feshbach.Resolvent
import LGTLean.Net.MinMax

/-!
# The Feshbach–Schur effective Hamiltonian to second order

Let `H = H₀ + D + V` be a sum of symmetric operators on a complex inner product space of any
dimension, where `H₀` vanishes on `K` and `H₀ ≥ Δ > 0` on `Kᗮ`, `D` preserves `K` and is
nonnegative on `Kᗮ`, and `‖V x‖ ≤ v ‖x‖`. The operator `D` is not assumed bounded or small, and
need not commute with `H₀`: in the applications it is the electric energy, which the penalty `H₀`
leaves in place. A part `P V P` of the coupling is absorbed in `D`. Let `R` invert `H₀` on `V K`,
with values in `Kᗮ`. The effective Hamiltonian is

  `T = -P V R V P + D` on `K`.

The comparison is one of quadratic forms, by completing the square: with `y = R V φ` and `θ ∈ Kᗮ`,

  `⟨φ + θ, H (φ + θ)⟩ = ⟨φ, T φ⟩ + ⟨θ + y, H₀ (θ + y)⟩ + ⟨θ, (V + D) θ⟩`.

* With `θ = -y` every low vector of `T` gives a low vector of `H`
  (`LGT.Feshbach.level_le_level_add`); this needs a bound of the energy of `y` in `D`,
  `⟨y, D y⟩ ≤ a ⟨φ, D φ⟩ + b ‖φ‖²`.
* Minimizing over `θ`, the projection to `K` of a low vector of `H` is a low vector of `T`
  (`LGT.Feshbach.level_le_add_of_level`); here `D ≥ 0` on `Kᗮ` is dropped.

Hence the min–max levels of `H` and `T` agree, index by index, up to
`2 v³ / Δ² + (2 v² / Δ² + a) (μ + v² / Δ) + b` (`LGT.Feshbach.abs_level_sub_level_le`), and up to
`2 v³ / Δ²` for `D = 0`. In finite dimension the levels are the sorted eigenvalues, and this is a
statement about the spectra with multiplicities, in both directions.

This file states no gauge theory, and belongs in QICLean.

Source: the effective Hamiltonian is that of the second order of degenerate perturbation theory,
used by E. Zohar, J. I. Cirac and B. Reznik, arXiv:1503.02312, lines 1749–1760. The argument is
the Feshbach–Schur (Schur complement) one, not the Schrieffer–Wolff transformation; to second
order both give the same operator, S. Bravyi, D. P. DiVincenzo and D. Loss, arXiv:1105.0675,
`longSWpaper_v5.tex`, `H1` at line 1003 with `P V P = 0`, and their comparison with the
self-energy method, lines 232–305. The bounds are not taken from either paper.
-/

namespace LGT

namespace Feshbach

open Module.End Submodule

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}

section Definitions

variable [K.HasOrthogonalProjection]

/-- **The second-order effective Hamiltonian** `H_eff = -P V R V P`, with `P` the orthogonal
projection onto `K` and `R` the reduced resolvent of `H₀` on `Kᗮ`. Source: arXiv:1503.02312,
lines 1757–1760; arXiv:1105.0675, line 1003. -/
noncomputable def effective (K : Submodule ℂ E) [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) :
    E →ₗ[ℂ] E :=
  -((K.starProjection : E →ₗ[ℂ] E) ∘ₗ V ∘ₗ R ∘ₗ V ∘ₗ (K.starProjection : E →ₗ[ℂ] E))

theorem effective_apply (V R : E →ₗ[ℂ] E) (x : E) :
    effective K V R x = -K.starProjection (V (R (V (K.starProjection x)))) :=
  rfl

/-- With the scalar resolvent `R = a • 1`, `H_eff = -a P V² P`. -/
theorem effective_smul_one_apply (V : E →ₗ[ℂ] E) (a : ℂ) (x : E) :
    effective K V (a • 1) x = -(a • K.starProjection (V (V (K.starProjection x)))) := by
  rw [effective_apply, LinearMap.smul_apply, one_apply_eq_self, map_smul, map_smul]

theorem effective_apply_mem (V R : E →ₗ[ℂ] E) (x : E) : effective K V R x ∈ K :=
  K.neg_mem (K.starProjection_apply_mem _)

/-- `H_eff` restricted to `K`. -/
noncomputable def effectiveOn (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (V R : E →ₗ[ℂ] E) : K →ₗ[ℂ] K :=
  (effective K V R).restrict fun x _ ↦ effective_apply_mem V R x

theorem coe_effectiveOn_apply (V R : E →ₗ[ℂ] E) (φ : K) :
    ((effectiveOn K V R φ : K) : E) = effective K V R φ :=
  rfl

/-- **`H_eff` is symmetric** when `H₀` and `V` are and `R` inverts `H₀` on `V K`. -/
theorem isSymmetric_effective {H₀ V R : E →ₗ[ℂ] E} (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x ∈ K, H₀ (R (V x)) = V x) : (effective K V R).IsSymmetric := by
  intro x y
  have hP := K.inner_starProjection_left_eq_right
  have hx := hR _ (K.starProjection_apply_mem x)
  have hy := hR _ (K.starProjection_apply_mem y)
  simp only [effective_apply, inner_neg_left, inner_neg_right]
  congr 1
  calc ⟪K.starProjection (V (R (V (K.starProjection x)))), y⟫_ℂ
      = ⟪R (V (K.starProjection x)), V (K.starProjection y)⟫_ℂ := by rw [hP, hV]
    _ = ⟪H₀ (R (V (K.starProjection x))), R (V (K.starProjection y))⟫_ℂ := by rw [hH₀, hy]
    _ = ⟪x, K.starProjection (V (R (V (K.starProjection y))))⟫_ℂ := by rw [hx, hV, hP]

theorem isSymmetric_effectiveOn {H₀ V R : E →ₗ[ℂ] E} (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x ∈ K, H₀ (R (V x)) = V x) : (effectiveOn K V R).IsSymmetric :=
  (isSymmetric_effective hH₀ hV hR).restrict_invariant _

variable {V : E →ₗ[ℂ] E}

/-- **`-a P V² P` on `K` is symmetric** for symmetric `V` and real `a`. -/
theorem isSymmetric_effectiveOn_smul_one (hV : V.IsSymmetric) {a : ℂ}
    (ha : starRingEnd ℂ a = a) : (effectiveOn K V (a • 1)).IsSymmetric := by
  intro x y
  have hx : K.starProjection (x : E) = x := starProjection_eq_self_iff.mpr x.property
  have hy : K.starProjection (y : E) = y := starProjection_eq_self_iff.mpr y.property
  rw [coe_inner, coe_inner, coe_effectiveOn_apply, coe_effectiveOn_apply,
    effective_smul_one_apply, effective_smul_one_apply, hx, hy, inner_neg_left,
    inner_neg_right, inner_smul_left, inner_smul_right, ha,
    K.inner_starProjection_left_eq_right, hy, hV, ← K.inner_starProjection_left_eq_right, hx,
    hV]

/-- **The norm of `-a P V² P`** on `K` is at most `‖a‖ v²` when `‖V x‖ ≤ v ‖x‖`. -/
theorem norm_effectiveOn_smul_one_le {v : ℝ} (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖)
    (a : ℂ) (φ : K) : ‖effectiveOn K V (a • 1) φ‖ ≤ ‖a‖ * v ^ 2 * ‖φ‖ := by
  have hφ : K.starProjection (φ : E) = φ := starProjection_eq_self_iff.mpr φ.property
  rw [← Submodule.norm_coe, coe_effectiveOn_apply, effective_smul_one_apply, hφ, norm_neg,
    norm_smul, ← Submodule.norm_coe φ]
  calc ‖a‖ * ‖K.starProjection (V (V φ))‖ ≤ ‖a‖ * (v * (v * ‖(φ : E)‖)) :=
        mul_le_mul_of_nonneg_left ((K.norm_starProjection_apply_le _).trans
          ((hv _).trans (mul_le_mul_of_nonneg_left (hv _) hv0))) (norm_nonneg a)
    _ = ‖a‖ * v ^ 2 * ‖(φ : E)‖ := by ring

end Definitions

variable [K.HasOrthogonalProjection] {H₀ D V R : E →ₗ[ℂ] E} {Δ v : ℝ}

/-- **An eigenvector gives an approximate eigenvector of the effective Hamiltonian.** Let
`(H₀ + D + V) ψ = z ψ` with `ψ ≠ 0`, where `D` preserves `K` and `Kᗮ`, `‖D x‖ ≤ d ‖x‖` and
`‖z‖ + v + d < Δ`. Then `φ = P ψ ≠ 0` and `φ` satisfies `z φ = (H_eff + D) φ` up to
`v² (‖z‖ + v + d) / (Δ (Δ - ‖z‖ - v - d)) ‖φ‖`. No operator but `H₀` needs to be symmetric. -/
theorem norm_smul_sub_effective_add_le (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hDK : ∀ x ∈ K, D x ∈ K)
    (hDK' : ∀ x ∈ Kᗮ, D x ∈ Kᗮ) {d : ℝ} (hd0 : 0 ≤ d) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {z : ℂ}
    {ψ : E} (hψ0 : ψ ≠ 0) (hψ : (H₀ + D + V) ψ = z • ψ) (hlt : ‖z‖ + v + d < Δ) :
    K.starProjection ψ ≠ 0 ∧
      ‖z • K.starProjection ψ - (effective K V R + D) (K.starProjection ψ)‖ ≤
        v ^ 2 * (‖z‖ + v + d) / (Δ * (Δ - ‖z‖ - v - d)) * ‖K.starProjection ψ‖ := by
  have hz := norm_nonneg z
  have hΔ : 0 < Δ := by linarith
  have hδ : 0 < Δ - ‖z‖ - v - d := by linarith
  set φ := K.starProjection ψ
  set θ := ψ - φ
  have hφ : φ ∈ K := K.starProjection_apply_mem ψ
  have hθ : θ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal ψ
  have hPφ : K.starProjection φ = φ := starProjection_eq_self_iff.mpr hφ
  have hP0 : ∀ {x}, x ∈ Kᗮ → K.starProjection x = 0 :=
    fun hx ↦ (K.starProjection_apply_eq_zero_iff).mpr hx
  have hVφ : V φ ∈ Kᗮ := by
    rw [← (hR φ hφ).2]
    exact apply_mem_orthogonal hH₀ hK (hR φ hφ).1
  have hsplit : H₀ θ + D φ + D θ + V φ + V θ = z • φ + z • θ := by
    have h1 := hψ
    rw [← add_sub_cancel φ ψ] at h1
    simp only [LinearMap.add_apply, map_add, hK φ hφ, zero_add, smul_add] at h1
    rw [← h1]
    abel
  have hP := congrArg K.starProjection hsplit
  simp only [map_add, map_smul, hPφ, hP0 hθ, hP0 (hDK' θ hθ), hP0 hVφ, smul_zero, add_zero,
    hP0 (apply_mem_orthogonal hH₀ hK hθ), starProjection_eq_self_iff.mpr (hDK φ hφ),
    zero_add] at hP
  -- the error of the amplitude `-R V φ`
  have ht : Δ * ‖θ + R (V φ)‖ ≤ (‖z‖ + v + d) * ‖θ‖ := by
    refine (mul_norm_le_norm_apply hgap (Kᗮ.add_mem hθ (hR φ hφ).1)).trans ?_
    have e : H₀ (θ + R (V φ)) = z • θ - D θ - (V θ - K.starProjection (V θ)) := by
      rw [map_add, (hR φ hφ).2, eq_sub_of_add_eq' hP]
      linear_combination (norm := module) hsplit
    rw [e]
    have h1 := norm_sub_le (z • θ - D θ) (V θ - K.starProjection (V θ))
    have h2 := norm_sub_le (z • θ) (D θ)
    rw [norm_smul] at h2
    linarith [hd θ, (norm_sub_starProjection_le (K := K) (V θ)).trans (hv θ)]
  have hy : Δ * ‖R (V φ)‖ ≤ v * ‖φ‖ := by
    have h1 := mul_norm_le_norm_apply hgap (hR φ hφ).1
    rw [(hR φ hφ).2] at h1
    exact h1.trans (hv φ)
  have hθb : (Δ - ‖z‖ - v - d) * ‖θ‖ ≤ v * ‖φ‖ := by
    have h1 : ‖θ‖ ≤ ‖θ + R (V φ)‖ + ‖R (V φ)‖ := by
      have := norm_sub_le (θ + R (V φ)) (R (V φ))
      rwa [add_sub_cancel_right] at this
    linarith [mul_le_mul_of_nonneg_left h1 hΔ.le]
  refine ⟨fun h0 ↦ hψ0 ?_, ?_⟩
  · have h1 : θ = 0 := norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right (by simpa [h0] using hθb) hδ) (norm_nonneg _))
    rw [← add_sub_cancel φ ψ]
    change φ + θ = 0
    rw [h1, h0, add_zero]
  · have e : z • φ - (effective K V R + D) φ = K.starProjection (V (θ + R (V φ))) := by
      rw [LinearMap.add_apply, effective_apply, hPφ, map_add, map_add, ← hP]
      abel
    rw [e, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hΔ hδ)]
    have h1 := (K.norm_starProjection_apply_le (V (θ + R (V φ)))).trans (hv _)
    calc _ ≤ v * ‖θ + R (V φ)‖ * (Δ * (Δ - ‖z‖ - v - d)) :=
          mul_le_mul_of_nonneg_right h1 (mul_pos hΔ hδ).le
      _ = v * (Δ - ‖z‖ - v - d) * (Δ * ‖θ + R (V φ)‖) := by ring
      _ ≤ v * (Δ - ‖z‖ - v - d) * ((‖z‖ + v + d) * ‖θ‖) :=
          mul_le_mul_of_nonneg_left ht (mul_nonneg hv0 hδ.le)
      _ = v * (‖z‖ + v + d) * ((Δ - ‖z‖ - v - d) * ‖θ‖) := by ring
      _ ≤ v * (‖z‖ + v + d) * (v * ‖φ‖) := mul_le_mul_of_nonneg_left hθb (by positivity)
      _ = _ := by ring

/-! ### The spectrum in the window of the low-energy space -/

section Window

variable {k : ℕ} {d : ℝ}

omit [K.HasOrthogonalProjection] in
/-- `Re ⟨x, (H₀ + D + V) x⟩ ≥ (Δ - v) ‖x‖²` on `Kᗮ` when `D ≥ 0` there. -/
theorem sub_mul_sq_le_re_inner (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
    (hD0 : ∀ x ∈ Kᗮ, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) {x : E}
    (hx : x ∈ Kᗮ) : (Δ - v) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (H₀ + D + V) x⟫_ℂ := by
  have h1 := (abs_le.mp (abs_re_inner_apply_le (hv x))).1
  rw [LinearMap.add_apply, LinearMap.add_apply, inner_add_right, inner_add_right, map_add, map_add]
  linarith [hgap x hx, hD0 x hx]

/-- `H₀ ≥ 0` on the whole space. -/
theorem re_inner_nonneg_of_gap (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) (hΔ : 0 ≤ Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (x : E) :
    0 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ := by
  have hθ := K.sub_starProjection_mem_orthogonal x
  have h1 : H₀ x = H₀ (x - K.starProjection x) := by
    rw [map_sub, hK _ (K.starProjection_apply_mem x), sub_zero]
  have h2 : ⟪x, H₀ x⟫_ℂ = ⟪x - K.starProjection x, H₀ (x - K.starProjection x)⟫_ℂ := by
    rw [← h1, inner_sub_left, ← hH₀ (K.starProjection x), hK _ (K.starProjection_apply_mem x),
      inner_zero_left, sub_zero]
  rw [h2]
  exact (mul_nonneg hΔ (sq_nonneg _)).trans (hgap _ hθ)

/-- **The window of the low levels.** Let `‖D x‖ ≤ d ‖x‖`, `4 (v + d) ≤ Δ`, `P V P = 0` and `K`
finite-dimensional. Then the levels of `H₀ + D + V` in `[-Δ/2, Δ/2]` are those with index below
`dim K`. -/
theorem two_mul_abs_level_le_iff [FiniteDimensional ℂ K] (hH₀ : H₀.IsSymmetric)
    (hK : ∀ x ∈ K, H₀ x = 0) (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hvd : 4 * (v + d) ≤ Δ)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (hk : ∃ W : Submodule ℂ E, k < Module.finrank ℂ W) :
    2 * |level (H₀ + D + V) k| ≤ Δ ↔ k < Module.finrank ℂ K := by
  have hDV : ∀ x, |RCLike.re ⟪x, D x⟫_ℂ| ≤ d * ‖x‖ ^ 2 ∧ |RCLike.re ⟪x, V x⟫_ℂ| ≤ v * ‖x‖ ^ 2 :=
    fun x ↦ ⟨abs_re_inner_apply_le (hd x), abs_re_inner_apply_le (hv x)⟩
  have hform : ∀ x, RCLike.re ⟪x, (H₀ + D + V) x⟫_ℂ =
      RCLike.re ⟪x, H₀ x⟫_ℂ + RCLike.re ⟪x, D x⟫_ℂ + RCLike.re ⟪x, V x⟫_ℂ := fun x ↦ by
    simp only [LinearMap.add_apply, inner_add_right, map_add]
  have hb : ∀ x, -(v + d) * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (H₀ + D + V) x⟫_ℂ := fun x ↦ by
    rw [hform]
    linarith [re_inner_nonneg_of_gap hH₀ hK hΔ.le hgap x, (abs_le.mp (hDV x).1).1,
      (abs_le.mp (hDV x).2).1]
  constructor
  · intro h
    by_contra! hkK
    have h2 : Δ - (v + d) ≤ level (H₀ + D + V) k := by
      refine le_level_of_finrank_le hkK hk fun x hx ↦ ?_
      rw [hform]
      linarith [hgap x hx, (abs_le.mp (hDV x).1).1, (abs_le.mp (hDV x).2).1]
    linarith [le_abs_self (level (H₀ + D + V) k)]
  · intro hkK
    have h2 := le_level_of_forall hk hb
    have h3 : level (H₀ + D + V) k ≤ d := by
      refine level_le_of_forall_mem hb (exists_lt_finrank hkK) fun x hx ↦ ?_
      have h4 : ⟪x, V x⟫_ℂ = 0 := by
        rw [← K.starProjection_eq_self_iff.mpr hx, K.inner_starProjection_left_eq_right,
          K.starProjection_eq_self_iff.mpr hx, h1 x hx, inner_zero_right]
      rw [hform, hK x hx, inner_zero_right, map_zero, zero_add, h4, map_zero, add_zero]
      exact (abs_le.mp (hDV x).1).2
    have hv0 : 0 ≤ v := by
      obtain ⟨W, hW⟩ := hk
      have : Nontrivial W := Module.nontrivial_of_finrank_pos (R := ℂ) (Nat.zero_lt_of_lt hW)
      obtain ⟨x, hx⟩ := exists_ne (0 : W)
      exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hv x))
        (norm_pos_iff.mpr fun h ↦ hx (Subtype.ext h))
    rw [← le_div_iff₀' two_pos, abs_le]
    constructor <;> linarith

end Window

/-! ### Comparison of the spectra -/

section Comparison

variable {k : ℕ} {T : K →ₗ[ℂ] K} (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
  (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hD : D.IsSymmetric)
  (hDK : ∀ x ∈ K, D x ∈ K) (hV : V.IsSymmetric)
  (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x)
  (hT : ∀ φ : K, (T φ : E) = effective K V R φ + D φ)

include hH₀ hV hR in
/-- `⟨φ, H_eff φ⟩ = -⟨R V φ, H₀ R V φ⟩` for `φ ∈ K`: the second-order energy is minus the energy
of the first-order amplitude. -/
theorem inner_effective_eq {φ : E} (hφ : φ ∈ K) :
    ⟪φ, effective K V R φ⟫_ℂ = -⟪R (V φ), H₀ (R (V φ))⟫_ℂ := by
  rw [effective_apply, starProjection_eq_self_iff.mpr hφ, inner_neg_right,
    ← K.inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr hφ, ← hV,
    ← hH₀, (hR φ hφ).2]

include hH₀ hK hD hDK hV hR in
/-- **The completed square.** For `φ ∈ K` and `θ ∈ Kᗮ`, with `y = R V φ`,
`⟨φ + θ, (H₀ + D + V) (φ + θ)⟩ = ⟨φ, (H_eff + D) φ⟩ + ⟨θ + y, H₀ (θ + y)⟩ + ⟨θ, V θ⟩ + ⟨θ, D θ⟩`:
the Schur complement of the block of `Kᗮ`, in terms of quadratic forms. -/
theorem inner_add_add_apply_eq {φ θ : E} (hφ : φ ∈ K) (hθ : θ ∈ Kᗮ) :
    ⟪φ + θ, (H₀ + D + V) (φ + θ)⟫_ℂ = ⟪φ, effective K V R φ + D φ⟫_ℂ +
      ⟪θ + R (V φ), H₀ (θ + R (V φ))⟫_ℂ + ⟪θ, V θ⟫_ℂ + ⟪θ, D θ⟫_ℂ := by
  have he := inner_effective_eq hH₀ hV hR hφ
  have hy := (hR φ hφ).2
  generalize R (V φ) = y at he hy ⊢
  have h0 : ∀ y, ⟪φ, H₀ y⟫_ℂ = 0 := fun y ↦ by rw [← hH₀, hK φ hφ, inner_zero_left]
  have h1 : ⟪φ, V θ⟫_ℂ = ⟪y, H₀ θ⟫_ℂ := by rw [← hV, ← hy, hH₀]
  have h2 : ⟪φ, D θ⟫_ℂ = 0 := by rw [← hD]; exact inner_right_of_mem_orthogonal (hDK φ hφ) hθ
  have h3 : ⟪θ, D φ⟫_ℂ = 0 := inner_left_of_mem_orthogonal (hDK φ hφ) hθ
  simp only [LinearMap.add_apply, map_add, inner_add_left, inner_add_right, hK φ hφ,
    inner_zero_right, h0, h1, h2, h3, he, ← hy]
  ring

omit [K.HasOrthogonalProjection] in
include hgap hR in
/-- `Δ ‖R V φ‖ ≤ v ‖φ‖`. -/
theorem mul_norm_resolvent_le (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) {φ : E} (hφ : φ ∈ K) :
    Δ * ‖R (V φ)‖ ≤ v * ‖φ‖ := by
  have h := mul_norm_le_norm_apply hgap (hR φ hφ).1
  rw [(hR φ hφ).2] at h
  exact h.trans (hv φ)

include hH₀ hgap hV hR in
/-- **`H_eff` is negative and bounded by `v² / Δ`**: `-(v² / Δ) ‖φ‖² ≤ ⟨φ, H_eff φ⟩ ≤ 0`. -/
theorem re_inner_effective_mem_Icc (hΔ : 0 < Δ) (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖)
    {φ : E} (hφ : φ ∈ K) :
    RCLike.re ⟪φ, effective K V R φ⟫_ℂ ∈ Set.Icc (-(v ^ 2 / Δ) * ‖φ‖ ^ 2) 0 := by
  have hy := mul_norm_resolvent_le hgap hR hv hφ
  have hle : RCLike.re ⟪φ, effective K V R φ⟫_ℂ = -RCLike.re ⟪R (V φ), H₀ (R (V φ))⟫_ℂ := by
    rw [inner_effective_eq hH₀ hV hR hφ, map_neg]
  rw [Set.mem_Icc, hle]
  refine ⟨?_, neg_nonpos.mpr ((mul_nonneg hΔ.le (sq_nonneg _)).trans (hgap _ (hR φ hφ).1))⟩
  rw [neg_mul, neg_le_neg_iff, (hR φ hφ).2, div_mul_eq_mul_div, le_div_iff₀ hΔ]
  calc RCLike.re ⟪R (V φ), V φ⟫_ℂ * Δ ≤ ‖R (V φ)‖ * (v * ‖φ‖) * Δ :=
        mul_le_mul_of_nonneg_right ((re_inner_le_norm (𝕜 := ℂ) _ _).trans
          (mul_le_mul_of_nonneg_left (hv φ) (norm_nonneg _))) hΔ.le
    _ = Δ * ‖R (V φ)‖ * (v * ‖φ‖) := by ring
    _ ≤ v * ‖φ‖ * (v * ‖φ‖) := mul_le_mul_of_nonneg_right hy (by positivity)
    _ = _ := by ring

include hH₀ hgap hV hR hT in
/-- The effective Hamiltonian is at least `-v² / Δ` when `D ≥ 0`. -/
theorem neg_div_mul_sq_le_re_inner (hΔ : 0 < Δ) (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖)
    (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ) (φ : K) :
    -(v ^ 2 / Δ) * ‖φ‖ ^ 2 ≤ RCLike.re ⟪φ, T φ⟫_ℂ := by
  rw [coe_inner, hT, inner_add_right, map_add, ← norm_coe]
  linarith [(re_inner_effective_mem_Icc hH₀ hgap hV hR hΔ hv0 hv φ.property).1, hD0 φ]

include hH₀ hK hgap hD hDK hV hR hT

/-- **Upper bound for the levels.** Let `⟨R V φ, D R V φ⟩ ≤ a ⟨φ, D φ⟩ + b ‖φ‖²` on `K`. If the
`k`-th level `μ` of `T = H_eff + D` is at least `-v² / Δ` (as when `D ≥ 0`), the `k`-th level of
`H₀ + D + V` is at most `μ + 2 v³ / Δ² + a (μ + v² / Δ) + b`. -/
theorem level_le_level_add (hΔ : 0 < Δ) (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖)
    (hv4 : 4 * v ≤ Δ) {a b β : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hDR : ∀ φ ∈ K, RCLike.re ⟪R (V φ), D (R (V φ))⟫_ℂ ≤
      a * RCLike.re ⟪φ, D φ⟫_ℂ + b * ‖φ‖ ^ 2)
    (hβ : ∀ x, β * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (H₀ + D + V) x⟫_ℂ)
    (hk : ∃ W : Submodule ℂ K, k < Module.finrank ℂ W) (hμ : -(v ^ 2 / Δ) ≤ level T k) :
    level (H₀ + D + V) k ≤
      level T k + (2 * v ^ 3 / Δ ^ 2 + a * (level T k + v ^ 2 / Δ) + b) := by
  refine le_of_eventually_nhdsGT (f := fun c ↦ c + (2 * v ^ 3 / Δ ^ 2 + a * (c + v ^ 2 / Δ) + b))
    (by fun_prop) (eventually_nhdsWithin_of_forall fun c (hc : level T k < c) ↦ ?_)
  refine level_le_of_map hβ hk hc (K.subtype - R ∘ₗ V ∘ₗ K.subtype) fun φ hφ0 hφ ↦ ?_
  change ((φ : E) - R (V φ)) ≠ 0 ∧ RCLike.re ⟪(φ : E) - R (V φ), (H₀ + D + V) (φ - R (V φ))⟫_ℂ ≤
    _ * ‖(φ : E) - R (V φ)‖ ^ 2
  have hy := (hR φ φ.property).1
  have hnorm : ‖(φ : E) - R (V φ)‖ ^ 2 = ‖(φ : E)‖ ^ 2 + ‖R (V φ)‖ ^ 2 := by
    rw [sub_eq_add_neg, ManyBody.norm_add_sq_of_mem_of_mem_orthogonal φ.property
      (Kᗮ.neg_mem hy), norm_neg]
  have hφ1 : 0 < ‖(φ : E)‖ ^ 2 := by
    rw [norm_coe]
    positivity
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · rw [h0, norm_zero] at hnorm
    nlinarith [sq_nonneg ‖R (V φ)‖]
  have hid := inner_add_add_apply_eq hH₀ hK hD hDK hV hR φ.property (Kᗮ.neg_mem hy)
  simp only [neg_add_cancel, map_zero, inner_zero_left, add_zero, inner_neg_left, map_neg,
    inner_neg_right, neg_neg, ← sub_eq_add_neg] at hid
  rw [hid, map_add, map_add, hnorm]
  rw [coe_inner, hT, ← norm_coe] at hφ
  have hB := (re_inner_effective_mem_Icc hH₀ hgap hV hR hΔ hv0 hv φ.property).1
  have hsplit : RCLike.re ⟪(φ : E), effective K V R φ + D φ⟫_ℂ =
      RCLike.re ⟪(φ : E), effective K V R φ⟫_ℂ + RCLike.re ⟪(φ : E), D φ⟫_ℂ := by
    rw [inner_add_right, map_add]
  have hVy := (abs_le.mp (abs_re_inner_apply_le (hv (R (V φ))))).2
  have hDy := hDR φ φ.property
  have hy2 : ‖R (V φ)‖ ^ 2 ≤ v ^ 2 / Δ ^ 2 * ‖(φ : E)‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← mul_pow, ← mul_pow, mul_comm _ Δ]
    exact pow_le_pow_left₀ (by positivity) (mul_norm_resolvent_le hgap hR hv φ.property) 2
  set s := ‖(φ : E)‖ ^ 2
  set t := ‖R (V φ)‖ ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have hu : v ^ 2 / Δ ≤ v := by
    rw [div_le_iff₀ hΔ]
    nlinarith
  have hc0 : 0 ≤ c + v ^ 2 / Δ := by linarith
  have h1 : a * RCLike.re ⟪(φ : E), D φ⟫_ℂ ≤ a * ((c + v ^ 2 / Δ) * s) :=
    mul_le_mul_of_nonneg_left (by linarith) ha
  have h2 : 2 * v * t ≤ 2 * v ^ 3 / Δ ^ 2 * s :=
    (mul_le_mul_of_nonneg_left hy2 (by positivity)).trans_eq (by ring)
  have h3 : 0 ≤ (2 * v ^ 3 / Δ ^ 2 + a * (c + v ^ 2 / Δ) + b) * t := by positivity
  have h4 : 0 ≤ (c + v) * t := mul_nonneg (by linarith) ht0
  linarith

/-- **Lower bound for the levels.** Let `D ≥ 0` on `Kᗮ`. If the `k`-th level `λ` of `H₀ + D + V`
satisfies `-v ≤ λ` and `2 (λ + v) < Δ`, the `k`-th level of `T = H_eff + D` is at most
`λ + 2 (λ + v) v² / Δ²`. -/
theorem level_le_add_of_level (hΔ : 0 < Δ) (hD0 : ∀ x ∈ Kᗮ, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) {β : ℝ} (hβ : ∀ φ : K, β * ‖φ‖ ^ 2 ≤ RCLike.re ⟪φ, T φ⟫_ℂ)
    (hk : ∃ W : Submodule ℂ E, k < Module.finrank ℂ W) (hl : 0 ≤ level (H₀ + D + V) k + v)
    (hl' : 2 * (level (H₀ + D + V) k + v) < Δ) :
    level T k ≤ level (H₀ + D + V) k + 2 * (level (H₀ + D + V) k + v) * v ^ 2 / Δ ^ 2 := by
  refine le_of_eventually_nhdsGT (f := fun c ↦ c + 2 * (c + v) * v ^ 2 / Δ ^ 2) (by fun_prop) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (show level (H₀ + D + V) k < Δ / 2 - v by linarith))] with c hc hc'
  have hc1 : level (H₀ + D + V) k < c := hc
  have hc2 : c < Δ / 2 - v := hc'
  have hc0 : 0 ≤ c + v := by linarith
  refine level_le_of_map hβ hk hc1 (K.orthogonalProjectionOnto : E →ₗ[ℂ] K) fun x hx0 hx ↦ ?_
  set φ : K := K.orthogonalProjectionOnto x
  have hθ : x - φ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
  refine ⟨fun h0 ↦ ?_, ?_⟩
  · change φ = 0 at h0
    rw [h0, ZeroMemClass.coe_zero, sub_zero] at hθ
    have h1 := (sub_mul_sq_le_re_inner hgap hD0 hv hθ).trans hx
    have h2 : 0 < ‖x‖ ^ 2 := by positivity
    nlinarith
  change RCLike.re ⟪φ, T φ⟫_ℂ ≤ _ * ‖φ‖ ^ 2
  have hy := (hR φ φ.property).1
  have hid := inner_add_add_apply_eq hH₀ hK hD hDK hV hR φ.property hθ
  have hnorm : ‖x‖ ^ 2 = ‖(φ : E)‖ ^ 2 + ‖x - φ‖ ^ 2 := by
    rw [← ManyBody.norm_add_sq_of_mem_of_mem_orthogonal φ.property hθ, add_sub_cancel]
  rw [add_sub_cancel] at hid
  rw [hid, map_add, map_add, map_add, hnorm] at hx
  rw [coe_inner, hT, ← norm_coe]
  have h1 := hgap _ (Kᗮ.add_mem hθ hy)
  have h2 := (abs_le.mp (abs_re_inner_apply_le (hv (x - φ)))).1
  have h3 := hD0 _ hθ
  have h4 := mul_norm_resolvent_le hgap hR hv φ.property
  have h5 : ‖x - φ‖ ≤ ‖x - φ + R (V φ)‖ + ‖R (V φ)‖ := by
    have := norm_sub_le (x - φ + R (V φ)) (R (V φ))
    rwa [add_sub_cancel_right] at this
  have h6 : ‖R (V φ)‖ ^ 2 ≤ v ^ 2 / Δ ^ 2 * ‖(φ : E)‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), ← mul_pow, ← mul_pow, mul_comm _ Δ]
    exact pow_le_pow_left₀ (by positivity) h4 2
  set s := ‖x - φ + R (V φ)‖
  set t := ‖R (V φ)‖
  set u := ‖x - (φ : E)‖
  have h7 : (c + v) * u ^ 2 ≤ (c + v) * (2 * s ^ 2 + 2 * t ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hc0
    nlinarith [sq_nonneg (s - t), norm_nonneg (x - (φ : E))]
  have h8 : 2 * (c + v) * s ^ 2 ≤ Δ * s ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg s)
  have h9 : 2 * (c + v) * t ^ 2 ≤ 2 * (c + v) * v ^ 2 / Δ ^ 2 * ‖(φ : E)‖ ^ 2 :=
    (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq (by ring)
  linarith

/-- **The low spectrum of `H₀ + D + V` is that of the effective Hamiltonian, with multiplicity.**
Let `D ≥ 0`, `4 v ≤ Δ`, `⟨R V φ, D R V φ⟩ ≤ a ⟨φ, D φ⟩ + b ‖φ‖²` on `K`, and let `μ` be the
`k`-th level of `T = -P V R V P + D` on `K`. If `2 (μ + v) ≤ Δ`, the `k`-th level of `H₀ + D + V`
is within `2 v³ / Δ² + (2 v² / Δ² + a) (μ + v² / Δ) + b` of `μ`. -/
theorem abs_level_sub_level_le (hΔ : 0 < Δ) (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hDR : ∀ φ ∈ K, RCLike.re ⟪R (V φ), D (R (V φ))⟫_ℂ ≤
      a * RCLike.re ⟪φ, D φ⟫_ℂ + b * ‖φ‖ ^ 2)
    (hk : ∃ W : Submodule ℂ K, k < Module.finrank ℂ W) (hμ : 2 * (level T k + v) ≤ Δ) :
    |level (H₀ + D + V) k - level T k| ≤
      2 * v ^ 3 / Δ ^ 2 + (2 * v ^ 2 / Δ ^ 2 + a) * (level T k + v ^ 2 / Δ) + b := by
  have hβ : ∀ x, -v * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, (H₀ + D + V) x⟫_ℂ := fun x ↦ by
    simp only [LinearMap.add_apply, inner_add_right, map_add]
    linarith [re_inner_nonneg_of_gap hH₀ hK hΔ.le hgap x, hD0 x,
      (abs_le.mp (abs_re_inner_apply_le (hv x))).1]
  have hβ' := neg_div_mul_sq_le_re_inner hH₀ hgap hV hR hT hΔ hv0 hv hD0
  have hk' := exists_lt_finrank_of_submodule hk
  have hμ0 := le_level_of_forall hk hβ'
  have hl := le_level_of_forall hk' hβ
  have h1 := level_le_level_add hH₀ hK hgap hD hDK hV hR hT hΔ hv0 hv hv4 ha hb hDR hβ hk hμ0
  have huv : v ^ 2 / Δ ≤ v := by
    rw [div_le_iff₀ hΔ]
    nlinarith
  have h2 : level T k ≤ level (H₀ + D + V) k + 2 * (level T k + v) * v ^ 2 / Δ ^ 2 := by
    rcases le_or_gt (level T k) (level (H₀ + D + V) k) with h | h
    · have : 0 ≤ level T k + v := by linarith
      exact h.trans (le_add_of_nonneg_right (by positivity))
    · refine (level_le_add_of_level hH₀ hK hgap hD hDK hV hR hT hΔ (fun x _ ↦ hD0 x) hv hβ' hk'
        (by linarith) (by linarith)).trans ?_
      gcongr
  have h3 : 0 ≤ 2 * v ^ 2 / Δ ^ 2 * (level T k + v ^ 2 / Δ) :=
    mul_nonneg (by positivity) (by linarith)
  have h4 : 0 ≤ a * (level T k + v ^ 2 / Δ) := mul_nonneg ha (by linarith)
  have h5 : 2 * (level T k + v) * v ^ 2 / Δ ^ 2 =
      2 * v ^ 3 / Δ ^ 2 + 2 * v ^ 2 / Δ ^ 2 * level T k := by ring
  have h6 : 0 ≤ 2 * v ^ 2 / Δ ^ 2 * (v ^ 2 / Δ) := by positivity
  rw [abs_le]
  constructor <;> linarith

end Comparison

end Feshbach

end LGT
