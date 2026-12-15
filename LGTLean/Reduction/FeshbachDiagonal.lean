/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FeshbachConverse

/-!
# Second-order perturbation theory with a block-diagonal term that is not small

In the setting of `LGT.Feshbach` (a symmetric `H₀` with kernel `K`, the gap `H₀ ≥ Δ` on `Kᗮ`,
a symmetric `V` with `‖V‖ ≤ v` and `4 v ≤ Δ`, and `R` inverting `H₀` on `V K` with values in
`Kᗮ`), add a symmetric operator `D` that maps `K` into `K` (so it commutes with the orthogonal
projection `P` onto `K`, and with the block structure of `H₀`) and is positive semidefinite,
`⟨x, D x⟩ ≥ 0`. No smallness of `D` is assumed: positivity keeps the gap `H₀ + D ≥ Δ` on `Kᗮ`.
The effective Hamiltonian of `H = H₀ + D + V` on `K` is

  `T = P D P - P V R V P`,

the first-order term `P D P` plus the second-order term of `V` with the resolvent of `H₀` alone.
The error of this replacement of `(H₀ + D - z)⁻¹` by `R` is controlled by a relative bound,
`⟨R V φ, D R V φ⟩ ≤ a ⟨φ, D φ⟩ + b ‖φ‖²` for `φ ∈ K`: the excitations `R V φ` cost at most `a`
times the energy of `φ` in `D`, plus `b`. On a finite-dimensional space of dimension `n` with
`dim K = m`, sorting the eigenvalues decreasingly, `λ_i` for `H` and `μ_j` for `T`:

* `λ_{n-m+j} ≤ μ_j + 2 v³ / Δ² + a (μ_j + v² / Δ) + b` for every `j`;
* `λ_{n-m+j} ≥ μ_j - 2 (μ_j + v) v² / Δ²` when `2 (μ_j + v) ≤ Δ`;
* `λ_i ≥ Δ - v` for `i < n - m`;
* `μ_j ≥ -v² / Δ`.

Hence the low eigenvalues of `H`, those below `Δ / 2 - v - v² / Δ`, are those of `T`, index by
index and with multiplicity, up to an error of order `v² / Δ²` times the energy `μ_j + v² / Δ`
plus `b`. The error depends on `D` only through the relative bound, not through `‖D‖`; for the
electric energy of a lattice gauge theory, `b` is of order `g v² / Δ²` with `g` the electric
coupling.

The proof is variational, as in `LGT.FeshbachConverse`. For `φ ∈ K`, `ξ = R V φ` and `χ ∈ Kᗮ`,
completing the square gives
`⟨φ + χ, H (φ + χ)⟩ = ⟨φ, T φ⟩ + ⟨χ + ξ, H₀ (χ + ξ)⟩ + ⟨χ, V χ⟩ + ⟨χ, D χ⟩`
(`D` has no matrix elements between `K` and `Kᗮ`). The trial space `W ⊕ Kᗮ` bounds the
eigenvalues of `H` from below, dropping `⟨χ, D χ⟩ ≥ 0`; the trial space `(1 - R V) W` bounds them
from above, where `⟨ξ, D ξ⟩` is the term controlled by the relative bound.

This file states no gauge theory, and belongs in QICLean (`QICLean/Spectral/Perturbation/`).
It is stated here while its interface is settled against its one application, the electric
energy of the Gauss-law penalty proposal in `LGTLean.Examples.PenaltyPlaquetteElectric`, and
moves with the next QICLean pin, together with `LGT.Feshbach`.

Source: the effective Hamiltonian of the ground sector of a Gauss-law penalty, Zohar, Cirac and
Reznik, arXiv:1503.02312, lines 1749–1760 (`eq:HG`, the penalty is "the largest energy scale in
the system"), lines 1809–1811 (the electric energy from local scattering, part of the atomic
Hamiltonian) and lines 1815–1834 (second-order processes); the Schrieffer–Wolff effective
Hamiltonian with a block-diagonal unperturbed part, Bravyi, DiVincenzo and Loss,
Ann. Phys. 326 (2011) 2793, arXiv:1105.0675.

## Main results

* `LGT.Feshbach.inner_add_add_apply_eq` — the completed square with the block-diagonal term.
* `LGT.Feshbach.neg_sq_le_mul_eigenvalues_add` — `μ_j ≥ -v² / Δ`.
* `LGT.Feshbach.eigenvalues_le_eigenvalues_add` — the upper bound on `λ_{n-m+j}`.
* `LGT.Feshbach.le_eigenvalues_of_le_eigenvalues_add` — the lower bound on `λ_{n-m+j}`.
* `LGT.Feshbach.sub_le_eigenvalues_add` — `λ_i ≥ Δ - v` for `i < n - m`.
* `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_add_le` — both directions, with multiplicity.
* `LGT.Feshbach.exists_hasEigenvalue_add_of_hasEigenvalue`,
  `LGT.Feshbach.exists_hasEigenvalue_of_hasEigenvalue_add` — every low eigenvalue of `H` is
  close to one of `T`, and every eigenvalue of `T` in the window is close to one of `H`.
-/

namespace LGT

namespace Feshbach

open Module.End Submodule

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}
  {H₀ D V R : E →ₗ[ℂ] E}

/-- A symmetric operator mapping `K` into `K` has no matrix elements between `K` and `Kᗮ`. -/
theorem inner_apply_eq_zero_of_mem_orthogonal (hD : D.IsSymmetric) (hDK : ∀ x ∈ K, D x ∈ K)
    {φ χ : E} (hφ : φ ∈ K) (hχ : χ ∈ Kᗮ) : ⟪φ, D χ⟫_ℂ = 0 ∧ ⟪χ, D φ⟫_ℂ = 0 := by
  constructor
  · rw [← hD]
    exact inner_right_of_mem_orthogonal (hDK φ hφ) hχ
  · exact inner_left_of_mem_orthogonal (hDK φ hφ) hχ

/-- **The completed square with a block-diagonal term.** For `φ ∈ K = ker H₀`, `χ ∈ Kᗮ`,
symmetric `H₀`, `V` and `D` with `D K ⊆ K`, and `R` with `H₀ R V φ = V φ`,
`⟨φ + χ, (H₀ + D + V)(φ + χ)⟩ = ⟨φ, (H_eff + D) φ⟩ + ⟨χ + R V φ, H₀ (χ + R V φ)⟩ + ⟨χ, V χ⟩
+ ⟨χ, D χ⟩`, with `H_eff = -P V R V P`. Bravyi–DiVincenzo–Loss, arXiv:1105.0675; source of the
effective Hamiltonian: arXiv:1503.02312, lines 1749–1760. -/
theorem inner_add_add_apply_eq [K.HasOrthogonalProjection] (hH₀ : H₀.IsSymmetric)
    (hD : D.IsSymmetric) (hDK : ∀ x ∈ K, D x ∈ K) (hV : V.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    (hR : ∀ x ∈ K, H₀ (R (V x)) = V x) {φ χ : E} (hφ : φ ∈ K) (hχ : χ ∈ Kᗮ) :
    ⟪φ + χ, (H₀ + D + V) (φ + χ)⟫_ℂ = ⟪φ, effective K V R φ + D φ⟫_ℂ +
      ⟪χ + R (V φ), H₀ (χ + R (V φ))⟫_ℂ + ⟪χ, V χ⟫_ℂ + ⟪χ, D χ⟫_ℂ := by
  have h := inner_add_apply_eq hH₀ hV hK hR hφ χ
  obtain ⟨h1, h2⟩ := inner_apply_eq_zero_of_mem_orthogonal hD hDK hφ hχ
  have hsplit : (H₀ + D + V) (φ + χ) = (H₀ + V) (φ + χ) + (D φ + D χ) := by
    simp only [LinearMap.add_apply, map_add]
    abel
  rw [hsplit, inner_add_right, h]
  simp only [inner_add_left, inner_add_right, h1, h2]
  ring

/-- **The effective Hamiltonian with a positive block-diagonal term is bounded below by
`-v² / Δ`**: for `φ ∈ K`, `-v² ‖φ‖² ≤ Δ ⟨φ, (H_eff + D) φ⟩`. -/
theorem neg_sq_le_mul_re_inner_effective_add [K.HasOrthogonalProjection] (hH₀ : H₀.IsSymmetric)
    (hV : V.IsSymmetric) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x)
    (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ) {φ : E} (hφ : φ ∈ K) :
    -(v ^ 2 * ‖φ‖ ^ 2) ≤ Δ * RCLike.re ⟪φ, effective K V R φ + D φ⟫_ℂ := by
  have h := (re_inner_effective_mem_Icc hH₀ hV hΔ hgap hv0 hv hR hφ).1
  rw [inner_add_right, map_add, mul_add]
  nlinarith [mul_nonneg hΔ.le (hD0 φ)]

variable [FiniteDimensional ℂ E]

/-- **The eigenvalues of `H_eff + D` on `K` are at least `-v² / Δ`**, in the form
`-v² ≤ Δ μ_j`, for any symmetric `T` on `K` acting as `H_eff + D`. -/
theorem neg_sq_le_mul_eigenvalues_add (hH₀ : H₀.IsSymmetric) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x)
    (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ) {T : K →ₗ[ℂ] K} (hT : T.IsSymmetric)
    (hTφ : ∀ φ : K, (T φ : E) = effective K V R φ + D φ) {m : ℕ}
    (hm : Module.finrank ℂ K = m) (j : Fin m) : -v ^ 2 ≤ Δ * hT.eigenvalues hm j := by
  set f := hT.eigenvectorBasis hm j
  have hq := re_inner_eigenvectorBasis hT hm j
  rw [coe_inner, hTφ] at hq
  have hf : ‖(f : E)‖ = 1 := by rw [norm_coe]; exact (hT.eigenvectorBasis hm).norm_eq_one j
  have h := neg_sq_le_mul_re_inner_effective_add hH₀ hV hΔ hgap hv0 hv hR hD0 f.property
  rw [hq, hf] at h
  linarith

/-- `2 v ‖ξ‖² ≤ (2 v³ / Δ²) ‖φ‖²` when `Δ ‖ξ‖ ≤ v ‖φ‖`. -/
private theorem two_mul_sq_le {Δ v s t : ℝ} (hΔ : 0 < Δ) (hv0 : 0 ≤ v) (hs : 0 ≤ s)
    (h : Δ * s ≤ v * t) : 2 * v * s ^ 2 ≤ 2 * v ^ 3 / Δ ^ 2 * t ^ 2 := by
  have h2 : (Δ * s) ^ 2 ≤ (v * t) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * v)]

/-- **The upper bound**: under the hypotheses of the Feshbach–Schur bound, with `D` symmetric,
positive semidefinite, `D K ⊆ K`, and the relative bound
`⟨R V φ, D R V φ⟩ ≤ a ⟨φ, D φ⟩ + b ‖φ‖²` on `K` (`a, b ≥ 0`), let `T` act on `K` as
`H_eff + D`. Sorting decreasingly, the `(n - m + j)`-th eigenvalue of `H₀ + D + V` is at most
`μ_j + 2 v³ / Δ² + a (μ_j + v² / Δ) + b`, with `μ_j` the `j`-th eigenvalue of `T`. The trial
space is `(1 - R V) W`, `W` spanned by the eigenvectors of `T` with eigenvalues at most `μ_j`.
Source: arXiv:1503.02312, lines 1749–1760 and 1809–1834; Bravyi–DiVincenzo–Loss,
arXiv:1105.0675. -/
theorem eigenvalues_le_eigenvalues_add (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    {Δ v a b : ℝ} (hΔ : 0 < Δ) (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
    (hD : D.IsSymmetric) (hDK : ∀ x ∈ K, D x ∈ K) (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ)
    (hV : V.IsSymmetric) (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hDR : ∀ φ ∈ K, RCLike.re ⟪R (V φ), D (R (V φ))⟫_ℂ ≤
      a * RCLike.re ⟪φ, D φ⟫_ℂ + b * ‖φ‖ ^ 2)
    {T : K →ₗ[ℂ] K} (hT : T.IsSymmetric) (hTφ : ∀ φ : K, (T φ : E) = effective K V R φ + D φ)
    {n m : ℕ} (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n}
    {j : Fin m} (hij : (i : ℕ) = n - m + j) :
    ((hH₀.add hD).add hV).eigenvalues hn i ≤ hT.eigenvalues hm j +
      (2 * v ^ 3 / Δ ^ 2 + a * (hT.eigenvalues hm j + v ^ 2 / Δ) + b) := by
  set μ := hT.eigenvalues hm j
  set u := v ^ 2 / Δ
  set C := 2 * v ^ 3 / Δ ^ 2
  have hR' : ∀ x ∈ K, H₀ (R (V x)) = V x := fun x hx ↦ (hR x hx).2
  have hmn : m ≤ n := hm ▸ hn ▸ K.finrank_le
  have huΔ : u * Δ = v ^ 2 := div_mul_cancel₀ _ hΔ.ne'
  have hC0 : 0 ≤ C := by positivity
  have hμu : 0 ≤ μ + u := by
    have := neg_sq_le_mul_eigenvalues_add hH₀ hΔ hgap hV hv0 hv hR hD0 hT hTφ hm j
    nlinarith
  have huv : u ≤ v := by
    rw [div_le_iff₀ hΔ]
    nlinarith
  set W := span ℂ (hT.eigenvectorBasis hm '' Set.Ici j)
  set L : K →ₗ[ℂ] E := K.subtype - R ∘ₗ V ∘ₗ K.subtype
  have hLapp : ∀ φ : K, L φ = (φ : E) - R (V φ) := fun _ ↦ rfl
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro φ hφ
    rw [hLapp, sub_eq_zero] at hφ
    have h0 : ⟪(φ : E), (φ : E)⟫_ℂ = 0 := by
      nth_rewrite 2 [hφ]
      exact inner_right_of_mem_orthogonal φ.property (hR φ φ.property).1
    exact Subtype.ext (inner_self_eq_zero.mp h0)
  have hdim : Module.finrank ℂ (W.map L) = m - j := by
    rw [← (equivMapOfInjective L hLinj W).finrank_eq]
    exact finrank_span_eigenvectorBasis_Ici hT hm j
  refine ((hH₀.add hD).add hV).eigenvalue_le_of_trial_subspace hn (W.map L) _ ?_ i
    (by rw [hdim]; omega)
  rintro _ ⟨φ, hφW, rfl⟩
  have hξK : R (V φ) ∈ Kᗮ := (hR φ φ.property).1
  have hid := inner_add_add_apply_eq hH₀ hD hDK hV hK hR' φ.property (neg_mem hξK)
  rw [neg_add_cancel, map_zero, inner_zero_left, add_zero, inner_neg_left, map_neg,
    inner_neg_right, neg_neg, inner_neg_left, map_neg, inner_neg_right, neg_neg,
    ← sub_eq_add_neg, ← hLapp] at hid
  have hW := re_inner_apply_le_of_mem_span_Ici hT hm j hφW
  rw [coe_inner, hTφ, ← norm_coe] at hW
  have hnorm : ‖L φ‖ ^ 2 = ‖(φ : E)‖ ^ 2 + ‖R (V φ)‖ ^ 2 := by
    rw [hLapp, norm_sub_sq (𝕜 := ℂ), inner_right_of_mem_orthogonal φ.property hξK]
    simp
  have hξφ := mul_norm_resolvent_le hgap hv hR φ.property
  have hDφ := hDR φ φ.property
  have heff := (re_inner_effective_mem_Icc hH₀ hV hΔ hgap hv0 hv hR φ.property).1
  have hsplit : RCLike.re ⟪(φ : E), effective K V R φ + D φ⟫_ℂ =
      RCLike.re ⟪(φ : E), effective K V R φ⟫_ℂ + RCLike.re ⟪(φ : E), D φ⟫_ℂ := by
    rw [inner_add_right, map_add]
  change RCLike.re ⟪L φ, ((H₀ + D) + V) (L φ)⟫_ℂ ≤ _ * ‖L φ‖ ^ 2
  rw [hid, map_add, map_add, hnorm]
  generalize R (V φ) = ξ at hξφ hDφ ⊢
  have hVξ : RCLike.re ⟪ξ, V ξ⟫_ℂ ≤ v * ‖ξ‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (hv ξ) (norm_nonneg ξ)
    nlinarith [re_inner_le_norm (𝕜 := ℂ) ξ (V ξ)]
  have h2 := two_mul_sq_le hΔ hv0 (norm_nonneg _) hξφ
  set P := ‖(φ : E)‖ ^ 2
  set X := ‖ξ‖ ^ 2
  have hP : 0 ≤ P := sq_nonneg _
  have hX : 0 ≤ X := sq_nonneg _
  -- `Δ ⟨φ, D φ⟩ ≤ Δ (μ + u) ‖φ‖²`
  have hd : RCLike.re ⟪(φ : E), D φ⟫_ℂ ≤ (μ + u) * P := by
    have h3 : Δ * RCLike.re ⟪(φ : E), D φ⟫_ℂ ≤ Δ * ((μ + u) * P) := by
      have : Δ * (u * P) = v ^ 2 * P := by rw [← huΔ]; ring
      nlinarith
    exact le_of_mul_le_mul_left h3 hΔ
  have hdD := mul_le_mul_of_nonneg_left hd ha
  have hm1 := mul_nonneg (mul_nonneg ha hμu) hX
  have hm2 := mul_nonneg hb hX
  have hm3 := mul_nonneg hC0 hX
  have hm4 : -μ * X ≤ v * X := mul_le_mul_of_nonneg_right (by linarith) hX
  nlinarith

/-- **The lower bound**: under the hypotheses of the Feshbach–Schur bound, with `D` symmetric,
positive semidefinite and `D K ⊆ K`, let `T` act on `K` as `H_eff + D`. If `μ ≤ μ_j`,
`0 ≤ μ + v` and `2 (μ + v) ≤ Δ`, then the `(n - m + j)`-th eigenvalue of `H₀ + D + V` (sorted
decreasingly) is at least `μ - 2 (μ + v) v² / Δ²`. No relative bound on `D` is needed: the
trial space is `W ⊕ Kᗮ`, and the term `⟨χ, D χ⟩ ≥ 0` is dropped. Source: arXiv:1503.02312,
lines 1749–1760 and 1809–1834; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem le_eigenvalues_of_le_eigenvalues_add (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    {Δ v : ℝ} (hΔ : 0 < Δ) (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
    (hD : D.IsSymmetric) (hDK : ∀ x ∈ K, D x ∈ K) (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ)
    (hV : V.IsSymmetric) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖)
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x)
    {T : K →ₗ[ℂ] K} (hT : T.IsSymmetric) (hTφ : ∀ φ : K, (T φ : E) = effective K V R φ + D φ)
    {n m : ℕ} (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n}
    {j : Fin m} (hij : (i : ℕ) = n - m + j) {μ : ℝ} (hμj : μ ≤ hT.eigenvalues hm j)
    (hμ0 : 0 ≤ μ + v) (hμΔ : 2 * (μ + v) ≤ Δ) :
    μ - 2 * (μ + v) * v ^ 2 / Δ ^ 2 ≤ ((hH₀.add hD).add hV).eigenvalues hn i := by
  set c := 2 * (μ + v) * v ^ 2 / Δ ^ 2
  have hR' : ∀ x ∈ K, H₀ (R (V x)) = V x := fun x hx ↦ (hR x hx).2
  have hmn : m ≤ n := hm ▸ hn ▸ K.finrank_le
  have hcΔ : c * Δ ^ 2 = 2 * (μ + v) * v ^ 2 := div_mul_cancel₀ _ (by positivity)
  have hc0 : 0 ≤ c := by positivity
  set W := (span ℂ (hT.eigenvectorBasis hm '' Set.Iic j)).map K.subtype
  have hdimW : Module.finrank ℂ W = j + 1 := by
    rw [← (equivMapOfInjective K.subtype K.injective_subtype _).finrank_eq]
    exact finrank_span_eigenvectorBasis_Iic hT hm j
  have hdisj : W ⊓ Kᗮ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    obtain ⟨⟨y, -, rfl⟩, hy⟩ := hx
    exact (mem_bot ℂ).mpr (inner_self_eq_zero.mp (inner_right_of_mem_orthogonal y.property hy))
  have hdim : Module.finrank ℂ ↥(W ⊔ Kᗮ) = j + 1 + (n - m) := by
    have h1 := finrank_sup_add_finrank_inf_eq W Kᗮ
    have h2 := K.finrank_add_finrank_orthogonal
    rw [hdisj, finrank_bot, hdimW] at h1
    omega
  refine le_eigenvalues_of_trial_subspace ((hH₀.add hD).add hV) hn (W ⊔ Kᗮ) _ ?_ i
    (by rw [hdim]; omega)
  intro x hx
  obtain ⟨y, ⟨φ, hφW, rfl⟩, χ, hχ, rfl⟩ := mem_sup.mp hx
  have hid := inner_add_add_apply_eq hH₀ hD hDK hV hK hR' φ.property hχ
  change (μ - c) * ‖(φ : E) + χ‖ ^ 2 ≤
    RCLike.re ⟪(φ : E) + χ, ((H₀ + D) + V) ((φ : E) + χ)⟫_ℂ
  rw [hid, map_add, map_add, map_add]
  have hη : Δ * ‖χ + R (V φ)‖ ^ 2 ≤ RCLike.re ⟪χ + R (V φ), H₀ (χ + R (V φ))⟫_ℂ :=
    hgap _ (add_mem hχ (hR φ φ.property).1)
  have hξφ := mul_norm_resolvent_le hgap hv hR φ.property
  generalize R (V φ) = ξ at hξφ hη ⊢
  have hW := le_re_inner_apply_of_mem_span_Iic hT hm j hφW
  rw [coe_inner, hTφ, ← norm_coe] at hW
  have hVχ : -(v * ‖χ‖ ^ 2) ≤ RCLike.re ⟪χ, V χ⟫_ℂ := by
    have := abs_le.mp ((RCLike.abs_re_le_norm _).trans
      ((norm_inner_le_norm (𝕜 := ℂ) χ (V χ)).trans
        (mul_le_mul_of_nonneg_left (hv χ) (norm_nonneg χ))))
    nlinarith
  have hnorm : ‖(φ : E) + χ‖ ^ 2 = ‖(φ : E)‖ ^ 2 + ‖χ‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_right_of_mem_orthogonal φ.property hχ]
    simp
  have hχη : ‖χ‖ ≤ ‖χ + ξ‖ + ‖ξ‖ := by
    simpa using norm_sub_le (χ + ξ) ξ
  have hsq : ‖χ‖ ^ 2 ≤ 2 * ‖χ + ξ‖ ^ 2 + 2 * ‖ξ‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hχη 2
    nlinarith [sq_nonneg (‖χ + ξ‖ - ‖ξ‖)]
  have hDχ := hD0 χ
  rw [hnorm]
  set P := ‖(φ : E)‖ ^ 2
  set X := ‖ξ‖ ^ 2
  set Y := ‖χ + ξ‖ ^ 2
  set Z := ‖χ‖ ^ 2
  have hP : 0 ≤ P := sq_nonneg _
  have hY : 0 ≤ Y := sq_nonneg _
  have hZ : 0 ≤ Z := sq_nonneg _
  have hq : μ * P ≤ RCLike.re ⟪(φ : E), effective K V R φ + D φ⟫_ℂ :=
    (mul_le_mul_of_nonneg_right hμj hP).trans hW
  -- `2 (μ + v) ‖ξ‖² ≤ c ‖φ‖²`
  have hXc : 2 * (μ + v) * X ≤ c * P := by
    have h2 : (Δ * ‖ξ‖) ^ 2 ≤ (v * ‖(φ : E)‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hξφ 2
    have h3 : 2 * (μ + v) * X * Δ ^ 2 ≤ c * P * Δ ^ 2 := by
      have : c * P * Δ ^ 2 = 2 * (μ + v) * (v ^ 2 * P) := by rw [mul_right_comm, hcΔ]; ring
      rw [this]
      have h4 : X * Δ ^ 2 ≤ v ^ 2 * P := by
        simp only [X, P]
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2 * (μ + v))]
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hm1 := mul_le_mul_of_nonneg_left hsq hμ0
  have hm2 := mul_nonneg hc0 hZ
  have hm3 : 2 * (μ + v) * Y ≤ Δ * Y := mul_le_mul_of_nonneg_right hμΔ hY
  nlinarith

/-- **The eigenvalues of `H` above the low block are at least `Δ - v`**: with `D` positive
semidefinite on `Kᗮ`, the `i`-th eigenvalue of `H₀ + D + V` (sorted decreasingly) is at least
`Δ - v` for `i < n - m`. Source: arXiv:1503.02312, lines 1749–1760 (transitions out of the
ground sector cost the penalty energy). -/
theorem sub_le_eigenvalues_add (hH₀ : H₀.IsSymmetric) {Δ v : ℝ}
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hD : D.IsSymmetric)
    (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ) (hV : V.IsSymmetric) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖)
    {n m : ℕ} (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n}
    (hi : (i : ℕ) < n - m) : Δ - v ≤ ((hH₀.add hD).add hV).eigenvalues hn i := by
  refine sub_le_eigenvalues (hH₀.add hD) (fun x hx ↦ ?_) hV hv hn hm hi
  rw [LinearMap.add_apply, inner_add_right, map_add]
  linarith [hgap x hx, hD0 x]

/-- **The low eigenvalues of `H₀ + D + V` are those of `H_eff + D`, with multiplicities.**
Under the hypotheses of `LGT.Feshbach.eigenvalues_le_eigenvalues_add`, if the `j`-th eigenvalue
`μ_j` of `T` (acting on `K` as `H_eff + D`, sorted decreasingly) satisfies `2 (μ_j + v) ≤ Δ`,
then the `(n - m + j)`-th eigenvalue of `H₀ + D + V` is within
`2 v³ / Δ² + (2 v² / Δ² + a) (μ_j + v² / Δ) + b` of it. Source: arXiv:1503.02312,
lines 1749–1760, 1809–1811 and 1815–1834; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_eigenvalues_sub_eigenvalues_add_le (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    {Δ v a b : ℝ} (hΔ : 0 < Δ) (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
    (hD : D.IsSymmetric) (hDK : ∀ x ∈ K, D x ∈ K) (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ)
    (hV : V.IsSymmetric) (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hDR : ∀ φ ∈ K, RCLike.re ⟪R (V φ), D (R (V φ))⟫_ℂ ≤
      a * RCLike.re ⟪φ, D φ⟫_ℂ + b * ‖φ‖ ^ 2)
    {T : K →ₗ[ℂ] K} (hT : T.IsSymmetric) (hTφ : ∀ φ : K, (T φ : E) = effective K V R φ + D φ)
    {n m : ℕ} (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n}
    {j : Fin m} (hij : (i : ℕ) = n - m + j) (hμΔ : 2 * (hT.eigenvalues hm j + v) ≤ Δ) :
    |((hH₀.add hD).add hV).eigenvalues hn i - hT.eigenvalues hm j| ≤
      2 * v ^ 3 / Δ ^ 2 + (2 * v ^ 2 / Δ ^ 2 + a) * (hT.eigenvalues hm j + v ^ 2 / Δ) + b := by
  set μ := hT.eigenvalues hm j
  have hμ := neg_sq_le_mul_eigenvalues_add hH₀ hΔ hgap hV hv0 hv hR hD0 hT hTφ hm j
  have huΔ : v ^ 2 / Δ * Δ = v ^ 2 := div_mul_cancel₀ _ hΔ.ne'
  have hμu : 0 ≤ μ + v ^ 2 / Δ := by nlinarith
  have huv : v ^ 2 / Δ ≤ v := by
    rw [div_le_iff₀ hΔ]
    nlinarith
  have hup := eigenvalues_le_eigenvalues_add hH₀ hK hΔ hgap hD hDK hD0 hV hv0 hv hv4 hR ha hb hDR
    hT hTφ hn hm hij
  have hlow := le_eigenvalues_of_le_eigenvalues_add hH₀ hK hΔ hgap hD hDK hD0 hV hv hR hT hTφ hn
    hm hij le_rfl (by linarith) hμΔ
  have hk : 0 ≤ 2 * v ^ 2 / Δ ^ 2 := by positivity
  have e1 : 2 * (μ + v) * v ^ 2 / Δ ^ 2 = 2 * v ^ 3 / Δ ^ 2 + 2 * v ^ 2 / Δ ^ 2 * μ := by ring
  have e2 : 2 * v ^ 2 / Δ ^ 2 * μ ≤ 2 * v ^ 2 / Δ ^ 2 * (μ + v ^ 2 / Δ) := by
    nlinarith [mul_nonneg hk (div_nonneg (sq_nonneg v) hΔ.le)]
  have e3 := mul_nonneg hk hμu
  have e4 := mul_nonneg ha hμu
  rw [abs_sub_le_iff]
  constructor <;> nlinarith

/-- **Every eigenvalue of `H_eff + D` in the window is close to one of `H₀ + D + V`**: under the
hypotheses of `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_add_le`, every eigenvalue `μ` of
`T` with `2 (μ + v) ≤ Δ` lies within `2 v³ / Δ² + (2 v² / Δ² + a) (μ + v² / Δ) + b` of an
eigenvalue of `H₀ + D + V`. Source: arXiv:1503.02312, lines 1749–1760 and 1809–1834. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_add (hH₀ : H₀.IsSymmetric)
    (hK : ∀ x ∈ K, H₀ x = 0) {Δ v a b : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hD : D.IsSymmetric)
    (hDK : ∀ x ∈ K, D x ∈ K) (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ) (hV : V.IsSymmetric)
    (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hDR : ∀ φ ∈ K, RCLike.re ⟪R (V φ), D (R (V φ))⟫_ℂ ≤
      a * RCLike.re ⟪φ, D φ⟫_ℂ + b * ‖φ‖ ^ 2)
    {T : K →ₗ[ℂ] K} (hT : T.IsSymmetric) (hTφ : ∀ φ : K, (T φ : E) = effective K V R φ + D φ)
    {μ : ℝ} (hμ : HasEigenvalue T μ) (hμΔ : 2 * (μ + v) ≤ Δ) :
    ∃ e : ℝ, HasEigenvalue (H₀ + D + V) e ∧
      |e - μ| ≤ 2 * v ^ 3 / Δ ^ 2 + (2 * v ^ 2 / Δ ^ 2 + a) * (μ + v ^ 2 / Δ) + b := by
  obtain ⟨j, hj⟩ := hT.exists_eigenvalues_eq rfl hμ
  have hj' : hT.eigenvalues rfl j = μ := RCLike.ofReal_injective hj
  have hmn : Module.finrank ℂ K ≤ Module.finrank ℂ E := K.finrank_le
  set i : Fin (Module.finrank ℂ E) := ⟨Module.finrank ℂ E - Module.finrank ℂ K + j, by omega⟩
  refine ⟨((hH₀.add hD).add hV).eigenvalues rfl i,
    ((hH₀.add hD).add hV).hasEigenvalue_eigenvalues rfl i, ?_⟩
  have h := abs_eigenvalues_sub_eigenvalues_add_le hH₀ hK hΔ hgap hD hDK hD0 hV hv0 hv hv4 hR
    ha hb hDR hT hTφ rfl rfl (i := i) (j := j) rfl (by rwa [hj'])
  rwa [hj'] at h

/-- **Every low eigenvalue of `H₀ + D + V` is close to one of `H_eff + D`**: under the
hypotheses of `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_add_le`, every eigenvalue `e` of
`H₀ + D + V` with `e < Δ / 2 - v - v² / Δ` lies within
`2 v³ / Δ² + (2 v² / Δ² + a) (μ + v² / Δ) + b` of an eigenvalue `μ` of `T` with
`2 (μ + v) ≤ Δ`. Source: arXiv:1503.02312, lines 1749–1760 and 1809–1834;
Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_add_of_hasEigenvalue (hH₀ : H₀.IsSymmetric)
    (hK : ∀ x ∈ K, H₀ x = 0) {Δ v a b : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hD : D.IsSymmetric)
    (hDK : ∀ x ∈ K, D x ∈ K) (hD0 : ∀ x, 0 ≤ RCLike.re ⟪x, D x⟫_ℂ) (hV : V.IsSymmetric)
    (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hDR : ∀ φ ∈ K, RCLike.re ⟪R (V φ), D (R (V φ))⟫_ℂ ≤
      a * RCLike.re ⟪φ, D φ⟫_ℂ + b * ‖φ‖ ^ 2)
    {T : K →ₗ[ℂ] K} (hT : T.IsSymmetric) (hTφ : ∀ φ : K, (T φ : E) = effective K V R φ + D φ)
    {e : ℝ} (he : HasEigenvalue (H₀ + D + V) e) (heΔ : e < Δ / 2 - v - v ^ 2 / Δ) :
    ∃ μ : ℝ, HasEigenvalue T μ ∧ 2 * (μ + v) ≤ Δ ∧
      |e - μ| ≤ 2 * v ^ 3 / Δ ^ 2 + (2 * v ^ 2 / Δ ^ 2 + a) * (μ + v ^ 2 / Δ) + b := by
  set hH := (hH₀.add hD).add hV
  obtain ⟨i, hi⟩ := hH.exists_eigenvalues_eq rfl he
  have hi' : hH.eigenvalues rfl i = e := RCLike.ofReal_injective hi
  have hmn : Module.finrank ℂ K ≤ Module.finrank ℂ E := K.finrank_le
  have hu0 : 0 ≤ v ^ 2 / Δ := by positivity
  have hnm : Module.finrank ℂ E - Module.finrank ℂ K ≤ i := by
    by_contra hlt
    have := sub_le_eigenvalues_add hH₀ hgap hD hD0 hV hv rfl rfl (not_le.mp hlt)
    rw [hi'] at this
    linarith
  set j : Fin (Module.finrank ℂ K) := ⟨i - (Module.finrank ℂ E - Module.finrank ℂ K), by omega⟩
  have hij : (i : ℕ) = Module.finrank ℂ E - Module.finrank ℂ K + j := by simp only [j]; omega
  have hμΔ : 2 * (hT.eigenvalues rfl j + v) ≤ Δ := by
    by_contra hlt
    have h := le_eigenvalues_of_le_eigenvalues_add hH₀ hK hΔ hgap hD hDK hD0 hV hv hR hT hTφ rfl
      rfl hij (μ := Δ / 2 - v) (by linarith) (by linarith) (by linarith)
    rw [hi'] at h
    have : 2 * (Δ / 2 - v + v) * v ^ 2 / Δ ^ 2 = v ^ 2 / Δ := by
      field_simp
      ring
    linarith
  refine ⟨hT.eigenvalues rfl j, hT.hasEigenvalue_eigenvalues rfl j, hμΔ, ?_⟩
  have h := abs_eigenvalues_sub_eigenvalues_add_le hH₀ hK hΔ hgap hD hDK hD0 hV hv0 hv hv4 hR
    ha hb hDR hT hTφ rfl rfl hij hμΔ
  rwa [hi'] at h

end Feshbach

end LGT
