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

The completed square and the two one-sided bounds are in `Reduction/FeshbachConverse.lean`
(`LGT.Feshbach.inner_add_add_apply_eq`, `LGT.Feshbach.eigenvalues_le_eigenvalues_add`,
`LGT.Feshbach.le_eigenvalues_of_le_eigenvalues_add`).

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
  {H₀ D V R : E →ₗ[ℂ] E} [FiniteDimensional ℂ E]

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
