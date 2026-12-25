/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.CoarseHeight

/-!
# Energies and symmetries of a ground state with a gap on a subspace

Let `Ω` be a normalized eigenvector of `H = d + T` in a subspace `K`, with a gap `Δ` on `K`
(`LGT.FluxTail.IsGappedGroundStateOn`), where `d` is a function, which may be unbounded, and `T` is
bounded and self-adjoint. For a gauge theory `K` is the space of the gauge-invariant functions. Let
the restrictions of `Ω` to finite sets that exhaust the configurations lie in `K`.

* The energy of `Ω` is the least energy of the finitely supported functions in `K`
  (`LGT.FluxTail.IsGappedGroundStateOn.le_energyForm`), and the mean of `d` is finite
  (`LGT.FluxTail.IsGappedGroundStateOn.hasSum_diag`).
* **`Ω` is invariant up to a phase under every symmetry of `H` that preserves `K`**
  (`LGT.FluxTail.IsGappedGroundStateOn.exists_map_eq_smul`).

*Proof of the second statement.* If `U` is a symmetry, the restrictions of `Ω` to large finite sets
have energies near `E₀`, and so have their images under `U`. The gap gives
`E₀ + Δ (1 - |⟨Ω, U Ω⟩|²) ≤ E₀`, so `U Ω` is parallel to `Ω`.

The statements mention no gauge theory; the file moves to QICLean with `LGT.FluxTail`.
-/

open Filter ManyBody LGT.LocalCutoff
open scoped lp InnerProductSpace Topology ComplexConjugate

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {d : X → ℝ} {T U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)} {K : Submodule ℂ ℓ²(X, ℂ)}
  {Ω y : ℓ²(X, ℂ)} {E₀ Δ : ℝ}

/-- `d Ω = E₀ Ω - T Ω` is square-summable, and the mean of `d` in `Ω` is `E₀ - ⟨Ω, T Ω⟩`. -/
theorem IsGappedGroundStateOn.hasSum_diag (h : IsGappedGroundStateOn K d T Ω E₀ Δ) :
    HasSum (fun x ↦ d x * ‖Ω x‖ ^ 2) (E₀ - (⟪Ω, T Ω⟫_ℂ).re) := by
  have h1 := Complex.hasSum_re (lp.hasSum_inner Ω ((E₀ : ℂ) • Ω - T Ω))
  have h2 : (⟪Ω, (E₀ : ℂ) • Ω - T Ω⟫_ℂ).re = E₀ - (⟪Ω, T Ω⟫_ℂ).re := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h.norm_eq_one]
    simp
  rw [h2] at h1
  refine h1.congr_fun fun x ↦ ?_
  have h3 : ((E₀ : ℂ) • Ω - T Ω) x = d x * Ω x := by
    change (E₀ : ℂ) * Ω x - T Ω x = _
    linear_combination -h.eigen x
  rw [h3, RCLike.inner_apply, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow,
    ← Complex.ofReal_mul, Complex.ofReal_re]

section Exhaustion

variable (h : IsGappedGroundStateOn K d T Ω E₀ Δ) {B : ℕ → Set X} (hB : ∀ M, (B M).Finite)
  (hmono : Monotone B) (hex : ∀ x, ∃ M, x ∈ B M)

include h hB hmono hex

/-- The energies of the restrictions of `Ω` to large finite sets tend to `E₀`. -/
theorem IsGappedGroundStateOn.tendsto_energyForm_cut :
    Tendsto (fun M ↦ energyForm d T (cut (B M) Ω)) atTop (𝓝 E₀) := by
  have hlim : Tendsto (fun M ↦ cut (B M) Ω) atTop (𝓝 Ω) := tendsto_cut_of_monotone hB hmono hex Ω
  set ρ : ℓ²(X, ℂ) := (E₀ : ℂ) • Ω - T Ω with hρ
  have h1 (M) : ∑' x, d x * ‖cut (B M) Ω x‖ ^ 2 = (⟪cut (B M) Ω, ρ⟫_ℂ).re := by
    rw [lp.inner_eq_tsum, Complex.re_tsum (lp.summable_inner _ _)]
    refine tsum_congr fun x ↦ ?_
    by_cases hx : x ∈ B M
    · have h3 : ρ x = d x * Ω x := by
        change (E₀ : ℂ) * Ω x - T Ω x = _
        linear_combination -h.eigen x
      rw [cut_apply_of_mem hx, h3, RCLike.inner_apply, mul_assoc, Complex.mul_conj',
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    · rw [cut_apply_of_notMem hx]
      simp
  have h2 : Tendsto (fun M ↦ (⟪cut (B M) Ω, ρ⟫_ℂ).re + (⟪cut (B M) Ω, T (cut (B M) Ω)⟫_ℂ).re) atTop
      (𝓝 ((⟪Ω, ρ⟫_ℂ).re + (⟪Ω, T Ω⟫_ℂ).re)) :=
    ((Complex.continuous_re.tendsto _).comp (hlim.inner tendsto_const_nhds)).add
      ((Complex.continuous_re.tendsto _).comp (hlim.inner ((T.continuous.tendsto _).comp hlim)))
  have h3 : (⟪Ω, ρ⟫_ℂ).re + (⟪Ω, T Ω⟫_ℂ).re = E₀ := by
    rw [hρ, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h.norm_eq_one]
    simp
  rw [h3] at h2
  exact h2.congr fun M ↦ by rw [energyForm, h1]

variable (hT : IsSelfAdjoint T) (hBK : ∀ M, cut (B M) Ω ∈ K)

include hT hBK

/-- **The energy of the ground state is the least energy** of the finitely supported functions in
the subspace. -/
theorem IsGappedGroundStateOn.le_energyForm (hΔ : 0 ≤ Δ) (hyK : y ∈ K)
    (hy : (Function.support y).Finite) : E₀ * ‖y‖ ^ 2 ≤ energyForm d T y := by
  have h1 := h.gap_sub hT hB hmono hex hBK hyK hy
  have h2 : ‖⟪Ω, y⟫_ℂ‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans ?_) 2
    rw [h.norm_eq_one, one_mul]
  linarith [mul_nonneg hΔ (sub_nonneg.2 h2)]

/-- **The ground state is invariant up to a phase** under every isometry that preserves the
subspace, the finitely supported functions and their energies. -/
theorem IsGappedGroundStateOn.exists_map_eq_smul (hΔ : 0 < Δ) (hU : ∀ ψ, ‖U ψ‖ = ‖ψ‖)
    (hUK : ∀ ψ ∈ K, U ψ ∈ K)
    (hUs : ∀ y : ℓ²(X, ℂ), (Function.support y).Finite → (Function.support (U y)).Finite)
    (hUe : ∀ y : ℓ²(X, ℂ), (Function.support y).Finite →
      energyForm d T (U y) = energyForm d T y) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ U Ω = c • Ω := by
  have hlim : Tendsto (fun M ↦ cut (B M) Ω) atTop (𝓝 Ω) := tendsto_cut_of_monotone hB hmono hex Ω
  have hlimU := (U.continuous.tendsto _).comp hlim
  have hfin (M) : (Function.support (cut (B M) Ω)).Finite :=
    (hB M).subset fun x hx ↦ by_contra fun h0 ↦ hx (cut_apply_of_notMem h0 _)
  have h1 (M) := h.gap_sub hT hB hmono hex hBK (hUK _ (hBK M)) (hUs _ (hfin M))
  simp only [hUe _ (hfin _)] at h1
  have h2 := le_of_tendsto_of_tendsto' (((hlimU.norm.pow 2).const_mul E₀).add
    (((hlimU.norm.pow 2).sub ((tendsto_const_nhds.inner (𝕜 := ℂ) hlimU).norm.pow 2)).const_mul Δ))
    (h.tendsto_energyForm_cut hB hmono hex) h1
  rw [hU, h.norm_eq_one, one_pow, mul_one] at h2
  set c := ⟪Ω, U Ω⟫_ℂ with hc
  have h3 : 1 ≤ ‖c‖ ^ 2 := by
    by_contra hcon
    linarith [mul_pos hΔ (sub_pos.2 (not_le.1 hcon))]
  have h4 : ‖c‖ ≤ 1 := (norm_inner_le_norm _ _).trans (by rw [hU, h.norm_eq_one, one_mul])
  have h5 : ‖c‖ = 1 := le_antisymm h4 (by nlinarith [norm_nonneg c])
  refine ⟨c, h5, sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_))⟩
  have h6 := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (U Ω - c • Ω)
  have h7 : ⟪U Ω, Ω⟫_ℂ = conj c := (inner_conj_symm _ _).symm
  rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, h7, ← hc, inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K, hU, h.norm_eq_one, Complex.mul_conj', h5] at h6
  have h8 : ((‖U Ω - c • Ω‖ ^ 2 : ℝ) : ℂ) = 0 := by
    push_cast
    refine h6.symm.trans ?_
    norm_num
  exact_mod_cast h8

end Exhaustion

end FluxTail

end LGT

end
