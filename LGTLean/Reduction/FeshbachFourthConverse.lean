/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FeshbachConverse
import LGTLean.Reduction.FeshbachFourth

/-!
# Fourth-order perturbation theory: both directions, with multiplicities

In the setting of `LGT.FeshbachFourth` (a symmetric `H₀` with kernel `K`, the gap `H₀ ≥ Δ` on
`Kᗮ`, a symmetric `V` with `‖V‖ ≤ v` and `4 v ≤ Δ`, the reduced resolvent `R`, and the first and
third orders vanishing, `P V P = 0` and `P V R V R V P = 0`), on a finite-dimensional space of
dimension `n` with `dim K = m`, the eigenvalues of `H = H₀ + V` and of the fourth-order effective
Hamiltonian `H_eff = B + C - ½ (A B + B A)` on `K` (`LGT.Feshbach.fourthOrderOn`) are matched with
multiplicities. Sorting both decreasingly, `λ₀ ≥ ⋯ ≥ λ_{n-1}` for `H` and `μ₀ ≥ ⋯ ≥ μ_{m-1}` for
`H_eff`:

* `|λ_{n-m+j} - μ_j| ≤ 20 v⁵ / Δ⁴` for every `j < m`;
* if moreover the fifth-order words `P V R² V R V P` and `P V R V R V R V R V P` vanish on `K`
  (as all odd words do under a parity), `|λ_{n-m+j} - μ_j| ≤ 32 v⁶ / Δ⁵`.

By `LGT.Feshbach.two_mul_abs_eigenvalues_le_iff`, the `λ_{n-m+j}` are exactly the eigenvalues of
`H` in the window `2 |λ| ≤ Δ`, so these statements match the window of `H` with the spectrum of
`H_eff` index by index, in both directions.

The proof is variational (Courant–Fischer), as in `LGT.FeshbachConverse` one order further. For
`φ ∈ K` let `ξ = R V φ` and `ζ = R V ξ`. Completing the square twice gives, for `θ ∈ Kᗮ`,
`⟨x, H x⟩ = ⟨φ, (B + C) φ⟩ + ⟨θ, H₀ θ⟩ + ⟨ζ + θ, V (ζ + θ)⟩` with `x = φ - ξ + ζ + θ`
(`LGT.Feshbach.inner_add_apply_eq_fourth`), the second-order cross term `⟨ξ, V ξ⟩` dropping
out by `P V R V R V P = 0`. The normalization `‖x‖² = ‖φ‖² + ‖θ - ξ + ζ‖²` is corrected by the
dressing `φ = ψ - ½ A ψ` of `ψ ∈ K`: then `⟨φ, (B + C) φ⟩ = ⟨ψ, H_eff ψ⟩ + O(v w⁵) ‖ψ‖²` and
`‖φ‖² + ‖ξ‖² = ‖ψ‖² + O(w⁴) ‖ψ‖²`, `w = v / Δ`. The trial space `(1 - R V + R V R V)(1 - ½ A) W`
with `θ = 0` bounds the eigenvalues of `H` from above by those of `H_eff`; the trial space
`(1 - ½ A) W ⊕ Kᗮ` with the gap on `θ` bounds them from below. The remaining errors are the
words `⟨ζ, V ζ⟩` (order five), the cross term `λ ⟨ξ, ζ⟩` (order `1 + 3`), and terms of order six.

This file states no gauge theory, and belongs in QICLean (`QICLean/Spectral/Perturbation/`). It
is stated here while its interface is settled against its one application, the loop method of
`LGT.LoopMethodConverse`, and moves with the next QICLean pin, together with `LGT.Feshbach`.

Source: the plaquette interaction of the loop method as a fourth-order process, Zohar, Cirac
and Reznik, arXiv:1503.02312, lines 2367–2379 ("these interactions are obtained as fourth-order
processes … the perturbative series … contains only even orders"); the Schrieffer–Wolff
effective Hamiltonian and its error, Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793,
arXiv:1105.0675 (the low-energy spectrum of `H` and of the effective Hamiltonian of order `k`
agree with multiplicities up to `O(‖V‖^{k+1} / Δ^k)`).

## Main results

* `LGT.Feshbach.inner_add_apply_eq_fourth` — the completed square at fourth order.
* `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le` —
  `|λ_{n-m+j} - μ_j| ≤ 20 v⁵ / Δ⁴`.
* `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le_of_fifth` —
  `|λ_{n-m+j} - μ_j| ≤ 32 v⁶ / Δ⁵` when the fifth-order words vanish.
* `LGT.Feshbach.exists_hasEigenvalue_of_hasEigenvalue_fourthOrderOn` — every eigenvalue of
  `H_eff` is within `20 v⁵ / Δ⁴` of an eigenvalue of `H` in the window.
* `LGT.Feshbach.eigenvalues_eq_sub_mul_eigenvalues_rev` — the sorted eigenvalues of `c - b T`.
-/

namespace LGT

namespace Feshbach

open Module.End Submodule

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}
  [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E}

/-- **`A = P V R² V P` is symmetric** when `H₀` and `V` are and `R` is the reduced resolvent. -/
theorem isSymmetric_admixture (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) :
    (admixture K V R).IsSymmetric := fun x y ↦ by
  have hRs := isSymmetric_resolvent hH₀ hR
  have hP : ∀ a b, ⟪K.starProjection a, b⟫_ℂ = ⟪a, K.starProjection b⟫_ℂ :=
    K.inner_starProjection_left_eq_right
  simp only [admixture_apply]
  rw [hP, hV, hRs, hRs, hV, hP]

/-- `⟨R V φ, R V φ⟩ = ⟨φ, A φ⟩` for `φ ∈ K`: `A` is the norm of the first-order admixture. -/
theorem inner_resolvent_self_eq (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) {φ : E} (hφ : φ ∈ K) :
    ⟪R (V φ), R (V φ)⟫_ℂ = ⟪φ, admixture K V R φ⟫_ℂ := by
  have hRs := isSymmetric_resolvent hH₀ hR
  rw [hRs, admixture_apply, starProjection_eq_self_iff.mpr hφ,
    ← K.inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr hφ, ← hV]

/-- **The completed square at fourth order.** For `φ ∈ K = ker H₀`, `θ ∈ Kᗮ`, the reduced
resolvent `R`, `P V P = 0` and `P V R V R V P = 0`, with `ξ = R V φ` and `ζ = R V ξ`,
`⟨x, (H₀ + V) x⟩ = ⟨φ, (B + C) φ⟩ + ⟨θ, H₀ θ⟩ + ⟨ζ + θ, V (ζ + θ)⟩` for
`x = φ - ξ + ζ + θ`, with `B = -P V R V P` and `C = -P V R V R V R V P`. It refines
`LGT.Feshbach.inner_add_apply_eq` by completing the square a second time. Bravyi–DiVincenzo–Loss,
arXiv:1105.0675 (the Schrieffer–Wolff series to fourth order). -/
theorem inner_add_apply_eq_fourth (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hK : ∀ x ∈ K, H₀ x = 0) (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0) {φ θ : E} (hφ : φ ∈ K)
    (hθ : θ ∈ Kᗮ) :
    ⟪φ - R (V φ) + R (V (R (V φ))) + θ, (H₀ + V) (φ - R (V φ) + R (V (R (V φ))) + θ)⟫_ℂ =
      ⟪φ, effective K V R φ + connectedFourth K V R φ⟫_ℂ + ⟪θ, H₀ θ⟫_ℂ +
        ⟪R (V (R (V φ))) + θ, V (R (V (R (V φ))) + θ)⟫_ℂ := by
  have hRs := isSymmetric_resolvent hH₀ hR
  have hR' : ∀ x ∈ K, H₀ (R (V x)) = V x := fun x hx ↦ by rw [(hR _).2, h1 x hx, sub_zero]
  have hPφ : K.starProjection φ = φ := starProjection_eq_self_iff.mpr hφ
  have hφP : ∀ y, ⟪φ, K.starProjection y⟫_ℂ = ⟪φ, y⟫_ℂ := fun y ↦ by
    rw [← K.inner_starProjection_left_eq_right, hPφ]
  have step1 := inner_add_apply_eq hH₀ hV hK hR' hφ (-R (V φ) + R (V (R (V φ))) + θ)
  rw [show φ + (-R (V φ) + R (V (R (V φ))) + θ) = φ - R (V φ) + R (V (R (V φ))) + θ by abel,
    show -R (V φ) + R (V (R (V φ))) + θ + R (V φ) = R (V (R (V φ))) + θ by abel] at step1
  rw [step1]
  have fa : ⟪R (V φ), V (R (V φ))⟫_ℂ = 0 := by
    rw [hRs, hV, ← hφP (V (R (V (R (V φ))))), h3 φ hφ, inner_zero_right]
  have fH := (hR (V (R (V φ)))).2
  have fd : ⟪φ, connectedFourth K V R φ⟫_ℂ =
      -⟪R (V (R (V φ))), H₀ (R (V (R (V φ))))⟫_ℂ := by
    rw [connectedFourth_apply, hPφ, inner_neg_right, hφP, ← hV φ, ← hRs (V φ),
      ← hV (R (V φ)), ← hH₀, fH, inner_sub_left,
      inner_right_of_mem_orthogonal (K.starProjection_apply_mem _) (hR _).1, sub_zero]
  have hζK := (hR (V (R (V φ)))).1
  generalize R (V (R (V φ))) = ζ at fH fd hζK ⊢
  generalize R (V φ) = ξ at fa fH ⊢
  obtain ⟨η, rfl⟩ : ∃ η, θ = η - ζ := ⟨θ + ζ, by abel⟩
  have hη : η ∈ Kᗮ := by simpa using add_mem hθ hζK
  have fb : ⟪η, V ξ⟫_ℂ = ⟪η, H₀ ζ⟫_ℂ := by
    rw [fH, inner_sub_right, inner_left_of_mem_orthogonal (K.starProjection_apply_mem _) hη,
      sub_zero]
  have fc : ⟪ξ, V η⟫_ℂ = ⟪ζ, H₀ η⟫_ℂ := by
    rw [← hV, ← hH₀, fH, inner_sub_left,
      inner_right_of_mem_orthogonal (K.starProjection_apply_mem _) hη, sub_zero]
  rw [show -ξ + ζ + (η - ζ) = η - ξ by abel, show ζ + (η - ζ) = η by abel]
  simp only [inner_add_right, inner_sub_left, inner_sub_right, map_sub, fa, fb, fc, fd]
  ring

omit [K.HasOrthogonalProjection] in
private theorem norm_inner_le_of {x y : E} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖⟪x, y⟫_ℂ‖ ≤ a * b :=
  (norm_inner_le_norm x y).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

omit [InnerProductSpace ℂ E] in
private theorem norm_sub_sub_add_le (p q r s : E) : ‖p - q - r + s‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ + ‖s‖ :=
  (norm_add_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
    (add_le_add_left (norm_sub_le _ _) _)) _)

/-- **The dressing `φ = ψ - ½ A ψ`.** For `ψ ∈ K`, with `w = v r` and `‖R‖ ≤ r`, `4 w ≤ 1`:
`‖φ‖² ≤ 9/8 ‖ψ‖²`; the quadratic form of `B + C` at `φ` is that of `H_eff` at `ψ` up to
`2 v w⁵ ‖ψ‖²`; and `‖φ‖² + ‖R V φ‖² = ‖ψ‖² + O(w⁴ ‖ψ‖²)`. -/
private theorem dressing_estimates (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) {v r w : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r) (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hw : w = v * r)
    (hw4 : 4 * w ≤ 1) {ψ φ : E} (hψ : ψ ∈ K)
    (hφ : φ = ψ - (2⁻¹ : ℂ) • admixture K V R ψ) :
    ‖φ‖ ^ 2 ≤ 9 / 8 * ‖ψ‖ ^ 2 ∧
      |RCLike.re ⟪φ, effective K V R φ + connectedFourth K V R φ⟫_ℂ -
          RCLike.re ⟪ψ, fourthOrder K V R ψ⟫_ℂ| ≤ 2 * v * w ^ 5 * ‖ψ‖ ^ 2 ∧
      |‖φ‖ ^ 2 + ‖R (V φ)‖ ^ 2 - ‖ψ‖ ^ 2| ≤ w ^ 4 * ‖ψ‖ ^ 2 := by
  have hA := isSymmetric_admixture hH₀ hV hR
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hv0 hr
  have hBb : ∀ x, ‖effective K V R x‖ ≤ v * w * ‖x‖ := fun x ↦
    (norm_effective_apply_le hv0 hv hr hRb x).trans_eq (by rw [hw])
  have hAb : ∀ x, ‖admixture K V R x‖ ≤ w ^ 2 * ‖x‖ := fun x ↦
    (norm_admixture_apply_le hv0 hv hr hRb x).trans_eq (by rw [hw])
  have hCb : ∀ x, ‖connectedFourth K V R x‖ ≤ v * w ^ 3 * ‖x‖ := fun x ↦
    (norm_connectedFourth_apply_le hv0 hv hr hRb x).trans_eq (by rw [hw])
  have hφK : φ ∈ K := hφ ▸ K.sub_mem hψ (K.smul_mem _ (admixture_apply_mem V R ψ))
  have hξ := inner_resolvent_self_eq hH₀ hV hR hφK
  have hAψ : ⟪admixture K V R ψ, effective K V R ψ⟫_ℂ =
      ⟪ψ, admixture K V R (effective K V R ψ)⟫_ℂ := hA _ _
  have f1 : ⟪admixture K V R ψ, ψ⟫_ℂ = ⟪ψ, admixture K V R ψ⟫_ℂ := hA _ _
  have f2 : ⟪ψ, admixture K V R (admixture K V R ψ)⟫_ℂ =
      ⟪admixture K V R ψ, admixture K V R ψ⟫_ℂ := (hA _ _).symm
  have hc : (starRingEnd ℂ) (2⁻¹ : ℂ) = 2⁻¹ := by rw [map_inv₀, map_ofNat]
  have ha := hAb ψ
  set a := admixture K V R ψ with ha_def
  have hn : 0 ≤ ‖ψ‖ := norm_nonneg ψ
  have hw2 : w ^ 2 ≤ 1 / 16 := by nlinarith
  have h2n : ‖(2⁻¹ : ℂ)‖ = 1 / 2 := by norm_num
  have h4n : ‖(4⁻¹ : ℂ)‖ = 1 / 4 := by norm_num
  have h34n : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
  refine ⟨?_, ?_, ?_⟩
  · -- `‖φ‖ ≤ (1 + w² / 2) ‖ψ‖ ≤ 33/32 ‖ψ‖`
    have h1 : ‖φ‖ ≤ 33 / 32 * ‖ψ‖ := by
      rw [hφ]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, h2n]
      nlinarith
    nlinarith [norm_nonneg φ]
  · have key : ⟪φ, effective K V R φ + connectedFourth K V R φ⟫_ℂ -
        ⟪ψ, fourthOrder K V R ψ⟫_ℂ =
          (4⁻¹ : ℂ) * ⟪a, effective K V R a⟫_ℂ - 2⁻¹ * ⟪a, connectedFourth K V R ψ⟫_ℂ -
            2⁻¹ * ⟪ψ, connectedFourth K V R a⟫_ℂ + 4⁻¹ * ⟪a, connectedFourth K V R a⟫_ℂ := by
      rw [hφ, fourthOrder_apply]
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_add_right,
        inner_smul_left, inner_smul_right, hc]
      linear_combination (-(2⁻¹ : ℂ)) * hAψ
    rw [← map_sub, key]
    refine (RCLike.abs_re_le_norm _).trans ((norm_sub_sub_add_le _ _ _ _).trans ?_)
    simp only [norm_mul, h2n, h4n]
    have t1 : ‖⟪a, effective K V R a⟫_ℂ‖ ≤ (w ^ 2 * ‖ψ‖) * (v * w * (w ^ 2 * ‖ψ‖)) :=
      norm_inner_le_of ha ((hBb a).trans (mul_le_mul_of_nonneg_left ha (by positivity)))
    have t2 : ‖⟪a, connectedFourth K V R ψ⟫_ℂ‖ ≤ (w ^ 2 * ‖ψ‖) * (v * w ^ 3 * ‖ψ‖) :=
      norm_inner_le_of ha (hCb ψ)
    have t3 : ‖⟪ψ, connectedFourth K V R a⟫_ℂ‖ ≤ ‖ψ‖ * (v * w ^ 3 * (w ^ 2 * ‖ψ‖)) :=
      norm_inner_le_of le_rfl ((hCb a).trans (mul_le_mul_of_nonneg_left ha (by positivity)))
    have t4 : ‖⟪a, connectedFourth K V R a⟫_ℂ‖ ≤ (w ^ 2 * ‖ψ‖) * (v * w ^ 3 * (w ^ 2 * ‖ψ‖)) :=
      norm_inner_le_of ha ((hCb a).trans (mul_le_mul_of_nonneg_left ha (by positivity)))
    have t4' : (w ^ 2 * ‖ψ‖) * (v * w ^ 3 * (w ^ 2 * ‖ψ‖)) ≤ v * w ^ 5 * ‖ψ‖ ^ 2 := by
      have : v * w ^ 5 * ‖ψ‖ ^ 2 * w ^ 2 ≤ v * w ^ 5 * ‖ψ‖ ^ 2 :=
        mul_le_of_le_one_right (by positivity) (by linarith)
      linarith
    nlinarith
  · have key : ⟪φ, φ⟫_ℂ + ⟪φ, admixture K V R φ⟫_ℂ - ⟪ψ, ψ⟫_ℂ =
        -(3 / 4 : ℂ) * ⟪a, a⟫_ℂ + 4⁻¹ * ⟪a, admixture K V R a⟫_ℂ := by
      rw [hφ]
      simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, hc]
      linear_combination (-(2⁻¹ : ℂ)) * f1 + (-(2⁻¹ : ℂ)) * f2
    have hre : ‖φ‖ ^ 2 + ‖R (V φ)‖ ^ 2 - ‖ψ‖ ^ 2 =
        RCLike.re (⟪φ, φ⟫_ℂ + ⟪φ, admixture K V R φ⟫_ℂ - ⟪ψ, ψ⟫_ℂ) := by
      rw [← hξ, map_sub, map_add, inner_self_eq_norm_sq, inner_self_eq_norm_sq,
        inner_self_eq_norm_sq]
    rw [hre, key]
    refine (RCLike.abs_re_le_norm _).trans ((norm_add_le _ _).trans ?_)
    rw [norm_mul, norm_mul, norm_neg, h34n, h4n]
    have t1 : ‖⟪a, a⟫_ℂ‖ ≤ (w ^ 2 * ‖ψ‖) * (w ^ 2 * ‖ψ‖) := norm_inner_le_of ha ha
    have t2 : ‖⟪a, admixture K V R a⟫_ℂ‖ ≤ (w ^ 2 * ‖ψ‖) * (w ^ 2 * (w ^ 2 * ‖ψ‖)) :=
      norm_inner_le_of ha ((hAb a).trans (mul_le_mul_of_nonneg_left ha (by positivity)))
    have t2' : (w ^ 2 * ‖ψ‖) * (w ^ 2 * (w ^ 2 * ‖ψ‖)) ≤ w ^ 4 * ‖ψ‖ ^ 2 := by
      have : w ^ 4 * ‖ψ‖ ^ 2 * w ^ 2 ≤ w ^ 4 * ‖ψ‖ ^ 2 :=
        mul_le_of_le_one_right (by positivity) (by linarith)
      linarith
    nlinarith

/-- **The dressing changes the norm by little**: for `ψ ∈ K` and `φ = ψ - ½ A ψ`, with
`w = v r`, `‖R‖ ≤ r` and `4 w ≤ 1`, `‖φ‖² ≤ 9/8 ‖ψ‖²`. -/
theorem norm_sq_dressing_le (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) {v r w : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r) (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hw : w = v * r)
    (hw4 : 4 * w ≤ 1) {ψ φ : E} (hψ : ψ ∈ K)
    (hφ : φ = ψ - (2⁻¹ : ℂ) • admixture K V R ψ) : ‖φ‖ ^ 2 ≤ 9 / 8 * ‖ψ‖ ^ 2 :=
  (dressing_estimates hH₀ hV hR hv0 hv hr hRb hw hw4 hψ hφ).1

/-- **The dressing turns `B + C` into `H_eff`**: for `ψ ∈ K` and `φ = ψ - ½ A ψ`, with
`w = v r`, `‖R‖ ≤ r` and `4 w ≤ 1`, the quadratic form of `B + C` at `φ` is that of `H_eff` at
`ψ` up to `2 v w⁵ ‖ψ‖²`. Bravyi–DiVincenzo–Loss, arXiv:1105.0675 (fourth order). -/
theorem abs_re_inner_dressing_sub_le (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) {v r w : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r) (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hw : w = v * r)
    (hw4 : 4 * w ≤ 1) {ψ φ : E} (hψ : ψ ∈ K)
    (hφ : φ = ψ - (2⁻¹ : ℂ) • admixture K V R ψ) :
    |RCLike.re ⟪φ, effective K V R φ + connectedFourth K V R φ⟫_ℂ -
        RCLike.re ⟪ψ, fourthOrder K V R ψ⟫_ℂ| ≤ 2 * v * w ^ 5 * ‖ψ‖ ^ 2 :=
  (dressing_estimates hH₀ hV hR hv0 hv hr hRb hw hw4 hψ hφ).2.1

/-- `‖H_eff x‖ ≤ v w (1 + 2 w²) ‖x‖` with `w = v r`, `‖R‖ ≤ r`. -/
theorem norm_fourthOrder_apply_le {v r : ℝ} (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖)
    (hr : 0 ≤ r) (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (x : E) :
    ‖fourthOrder K V R x‖ ≤ v * (v * r) * (1 + 2 * (v * r) ^ 2) * ‖x‖ := by
  have hB := norm_effective_apply_le (K := K) hv0 hv hr hRb
  have hA := norm_admixture_apply_le (K := K) hv0 hv hr hRb
  have hC := norm_connectedFourth_apply_le (K := K) hv0 hv hr hRb
  have hw0 : 0 ≤ v * r := mul_nonneg hv0 hr
  have hn := norm_nonneg x
  have e1 := (hA (effective K V R x)).trans (mul_le_mul_of_nonneg_left (hB x) (by positivity))
  have e2 := (hB (admixture K V R x)).trans (mul_le_mul_of_nonneg_left (hA x) (by positivity))
  rw [fourthOrder_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, show ‖(2⁻¹ : ℂ)‖ = 1 / 2 by norm_num]
  have t := norm_add_le (admixture K V R (effective K V R x))
    (effective K V R (admixture K V R x))
  have t' := norm_add_le (effective K V R x) (connectedFourth K V R x)
  nlinarith [hB x, hC x]

/-- **The bracket of the variational comparison.** For `ψ ∈ K` and its dressing
`φ = ψ - ½ A ψ`, with `ξ = R V φ`, `ζ = R V ξ`, and a real `λ` with `|λ| ≤ 2 v w`,
`⟨φ, (B + C) φ⟩ - λ (‖φ‖² + ‖ξ - ζ‖²)` is `⟨ψ, H_eff ψ⟩ - λ ‖ψ‖²` up to
`(7 v w⁵ + 5 v w ε₃) ‖ψ‖²`, where `|⟨R V x, R V R V x⟩| ≤ ε₃ ‖x‖²` on `K`. -/
private theorem bracket_estimate (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) {v r w : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r) (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hw : w = v * r)
    (hw4 : 4 * w ≤ 1) {ε₃ : ℝ} (hε₃0 : 0 ≤ ε₃)
    (h3' : ∀ x ∈ K, ‖⟪R (V x), R (V (R (V x)))⟫_ℂ‖ ≤ ε₃ * ‖x‖ ^ 2) {ψ φ : E} (hψ : ψ ∈ K)
    (hφ : φ = ψ - (2⁻¹ : ℂ) • admixture K V R ψ) {l : ℝ} (hl : |l| ≤ 2 * v * w) :
    |RCLike.re ⟪φ, effective K V R φ + connectedFourth K V R φ⟫_ℂ -
        l * (‖φ‖ ^ 2 + ‖R (V φ) - R (V (R (V φ)))‖ ^ 2) -
        (RCLike.re ⟪ψ, fourthOrder K V R ψ⟫_ℂ - l * ‖ψ‖ ^ 2)| ≤
      (7 * v * w ^ 5 + 5 * v * w * ε₃) * ‖ψ‖ ^ 2 := by
  obtain ⟨d1, d2, d3⟩ := dressing_estimates hH₀ hV hR hv0 hv hr hRb hw hw4 hψ hφ
  have hφK : φ ∈ K := hφ ▸ K.sub_mem hψ (K.smul_mem _ (admixture_apply_mem V R ψ))
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hv0 hr
  have hc := (RCLike.abs_re_le_norm _).trans (h3' φ hφK)
  have hζ : ‖R (V (R (V φ)))‖ ≤ w ^ 2 * ‖φ‖ := by
    refine ((hRb _).trans (mul_le_mul_of_nonneg_left ((hv _).trans (mul_le_mul_of_nonneg_left
      ((hRb _).trans (mul_le_mul_of_nonneg_left (hv _) hr)) hv0)) hr)).trans_eq ?_
    rw [hw]
    ring
  have hζ2 : ‖R (V (R (V φ)))‖ ^ 2 ≤ w ^ 4 * ‖φ‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hζ 2
    linarith [show (w ^ 2 * ‖φ‖) ^ 2 = w ^ 4 * ‖φ‖ ^ 2 by ring]
  rw [norm_sub_sq (𝕜 := ℂ)]
  set X := RCLike.re ⟪φ, effective K V R φ + connectedFourth K V R φ⟫_ℂ -
    RCLike.re ⟪ψ, fourthOrder K V R ψ⟫_ℂ
  set Y := ‖φ‖ ^ 2 + ‖R (V φ)‖ ^ 2 - ‖ψ‖ ^ 2
  set c := RCLike.re ⟪R (V φ), R (V (R (V φ)))⟫_ℂ
  set z := ‖R (V (R (V φ)))‖ ^ 2
  set S := ‖ψ‖ ^ 2
  set s := ‖φ‖ ^ 2
  have hS : 0 ≤ S := sq_nonneg _
  have hs : 0 ≤ s := sq_nonneg _
  have hz : 0 ≤ z := sq_nonneg _
  have heq : RCLike.re ⟪φ, effective K V R φ + connectedFourth K V R φ⟫_ℂ -
      l * (s + (‖R (V φ)‖ ^ 2 - 2 * c + z)) - (RCLike.re ⟪ψ, fourthOrder K V R ψ⟫_ℂ - l * S) =
        X - l * (Y - 2 * c + z) := by
    simp only [X, Y]
    ring
  rw [heq]
  have hM : |Y - 2 * c + z| ≤ (w ^ 4 + 9 / 8 * (2 * ε₃ + w ^ 4)) * S := by
    have h1 : |Y - 2 * c + z| ≤ |Y| + 2 * |c| + z := by
      have := abs_add_le (Y - 2 * c) z
      have := abs_sub (Y) (2 * c)
      rw [abs_mul, abs_two, abs_of_nonneg hz] at *
      linarith
    have h2 : 2 * ε₃ * s + w ^ 4 * s ≤ 9 / 8 * (2 * ε₃ + w ^ 4) * S := by
      have := mul_le_mul_of_nonneg_left d1 (by positivity : 0 ≤ 2 * ε₃ + w ^ 4)
      linarith
    nlinarith
  have hlM : |l * (Y - 2 * c + z)| ≤ 2 * v * w * ((w ^ 4 + 9 / 8 * (2 * ε₃ + w ^ 4)) * S) := by
    rw [abs_mul]
    exact mul_le_mul hl hM (abs_nonneg _) (by positivity)
  have := abs_sub X (l * (Y - 2 * c + z))
  have e : 2 * v * w * ((w ^ 4 + 9 / 8 * (2 * ε₃ + w ^ 4)) * S) =
      (17 / 4 * v * w ^ 5 + 9 / 2 * v * w * ε₃) * S := by ring
  have h5 : 0 ≤ v * w ^ 5 * S := by positivity
  have h6 : 0 ≤ v * w * ε₃ * S := by positivity
  nlinarith

/-- **The upper variational estimate**: the trial vector `x = φ - R V φ + R V R V φ` built from
the dressing `φ = ψ - ½ A ψ` of `ψ ∈ K` has
`⟨x, H x⟩ - λ ‖x‖² ≤ ⟨ψ, H_eff ψ⟩ - λ ‖ψ‖² + (7 v w⁵ + 5 v w ε₃ + 2 ε₅) ‖ψ‖²`. -/
private theorem upper_pointwise (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    (hV : V.IsSymmetric) (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0) {v r w : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r) (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hw : w = v * r)
    (hw4 : 4 * w ≤ 1) {ε₃ ε₅ : ℝ} (hε₃0 : 0 ≤ ε₃) (hε₅0 : 0 ≤ ε₅)
    (h3' : ∀ x ∈ K, ‖⟪R (V x), R (V (R (V x)))⟫_ℂ‖ ≤ ε₃ * ‖x‖ ^ 2)
    (h5' : ∀ x ∈ K, |RCLike.re ⟪R (V (R (V x))), V (R (V (R (V x))))⟫_ℂ| ≤ ε₅ * ‖x‖ ^ 2)
    {ψ φ : E} (hψ : ψ ∈ K) (hφ : φ = ψ - (2⁻¹ : ℂ) • admixture K V R ψ) {l : ℝ}
    (hl : |l| ≤ 2 * v * w) :
    RCLike.re ⟪φ - R (V φ) + R (V (R (V φ))), (H₀ + V) (φ - R (V φ) + R (V (R (V φ))))⟫_ℂ -
        l * ‖φ - R (V φ) + R (V (R (V φ)))‖ ^ 2 ≤
      RCLike.re ⟪ψ, fourthOrder K V R ψ⟫_ℂ - l * ‖ψ‖ ^ 2 +
        (7 * v * w ^ 5 + 5 * v * w * ε₃ + 2 * ε₅) * ‖ψ‖ ^ 2 := by
  have hφK : φ ∈ K := hφ ▸ K.sub_mem hψ (K.smul_mem _ (admixture_apply_mem V R ψ))
  have hid := inner_add_apply_eq_fourth hH₀ hV hK hR h1 h3 hφK (zero_mem Kᗮ)
  simp only [add_zero, map_zero, inner_zero_left] at hid
  have hnorm : ‖φ - R (V φ) + R (V (R (V φ)))‖ ^ 2 =
      ‖φ‖ ^ 2 + ‖R (V φ) - R (V (R (V φ)))‖ ^ 2 := by
    rw [show φ - R (V φ) + R (V (R (V φ))) = φ - (R (V φ) - R (V (R (V φ)))) by abel,
      norm_sub_sq (𝕜 := ℂ), inner_right_of_mem_orthogonal hφK (sub_mem (hR _).1 (hR _).1)]
    simp
  have hb := abs_le.mp (bracket_estimate hH₀ hV hR hv0 hv hr hRb hw hw4 hε₃0 h3' hψ hφ hl)
  have d1 := (dressing_estimates hH₀ hV hR hv0 hv hr hRb hw hw4 hψ hφ).1
  have h5 := (abs_le.mp (h5' φ hφK)).2
  have h5'' := mul_le_mul_of_nonneg_left d1 hε₅0
  rw [hid, map_add, hnorm]
  nlinarith [sq_nonneg ‖ψ‖]

/-- **The lower variational estimate**: for `ψ ∈ K` with dressing `φ = ψ - ½ A ψ` and every
`θ ∈ Kᗮ`, the vector `x = φ - R V φ + R V R V φ + θ` has
`⟨x, H x⟩ - λ ‖x‖² ≥ ⟨ψ, H_eff ψ⟩ - λ ‖ψ‖² - (30 v w⁵ + 5 v w ε₃ + 2 ε₅) ‖ψ‖²`. -/
private theorem lower_pointwise (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    (hV : V.IsSymmetric) (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0) {Δ v r w : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hrΔ : r * Δ = 1) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ) (hr : 0 ≤ r) (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖)
    (hw : w = v * r) (hw4 : 4 * w ≤ 1) {ε₃ ε₅ : ℝ} (hε₃0 : 0 ≤ ε₃) (hε₅0 : 0 ≤ ε₅)
    (h3' : ∀ x ∈ K, ‖⟪R (V x), R (V (R (V x)))⟫_ℂ‖ ≤ ε₃ * ‖x‖ ^ 2)
    (h5' : ∀ x ∈ K, |RCLike.re ⟪R (V (R (V x))), V (R (V (R (V x))))⟫_ℂ| ≤ ε₅ * ‖x‖ ^ 2)
    {ψ φ θ : E} (hψ : ψ ∈ K) (hφ : φ = ψ - (2⁻¹ : ℂ) • admixture K V R ψ) (hθ : θ ∈ Kᗮ)
    {l : ℝ} (hl : |l| ≤ 2 * v * w) :
    RCLike.re ⟪ψ, fourthOrder K V R ψ⟫_ℂ - l * ‖ψ‖ ^ 2 -
        (30 * v * w ^ 5 + 5 * v * w * ε₃ + 2 * ε₅) * ‖ψ‖ ^ 2 ≤
      RCLike.re ⟪φ - R (V φ) + R (V (R (V φ))) + θ,
          (H₀ + V) (φ - R (V φ) + R (V (R (V φ))) + θ)⟫_ℂ -
        l * ‖φ - R (V φ) + R (V (R (V φ))) + θ‖ ^ 2 := by
  have hφK : φ ∈ K := hφ ▸ K.sub_mem hψ (K.smul_mem _ (admixture_apply_mem V R ψ))
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hv0 hr
  have hvw : v = w * Δ := by rw [hw, mul_assoc, hrΔ, mul_one]
  have hid := inner_add_apply_eq_fourth hH₀ hV hK hR h1 h3 hφK hθ
  have hb := abs_le.mp (bracket_estimate hH₀ hV hR hv0 hv hr hRb hw hw4 hε₃0 h3' hψ hφ hl)
  have d1 := (dressing_estimates hH₀ hV hR hv0 hv hr hRb hw hw4 hψ hφ).1
  have h5 := (abs_le.mp (h5' φ hφK)).1
  have h5'' := mul_le_mul_of_nonneg_left d1 hε₅0
  have hξ : ‖R (V φ)‖ ≤ w * ‖φ‖ :=
    ((hRb _).trans (mul_le_mul_of_nonneg_left (hv _) hr)).trans_eq (by rw [hw]; ring)
  have hζ : ‖R (V (R (V φ)))‖ ≤ w ^ 2 * ‖φ‖ :=
    ((hRb _).trans (mul_le_mul_of_nonneg_left ((hv _).trans (mul_le_mul_of_nonneg_left hξ hv0))
      hr)).trans_eq (by rw [hw]; ring)
  have hgθ := hgap θ hθ
  have hu : (R (V φ) - R (V (R (V φ)))) ∈ Kᗮ := sub_mem (hR _).1 (hR _).1
  have hnorm : ‖φ - R (V φ) + R (V (R (V φ))) + θ‖ ^ 2 =
      ‖φ‖ ^ 2 + (‖θ‖ ^ 2 - 2 * RCLike.re ⟪θ, R (V φ) - R (V (R (V φ)))⟫_ℂ +
        ‖R (V φ) - R (V (R (V φ)))‖ ^ 2) := by
    rw [show φ - R (V φ) + R (V (R (V φ))) + θ = φ + (θ - (R (V φ) - R (V (R (V φ))))) by
      abel, norm_add_sq (𝕜 := ℂ), inner_right_of_mem_orthogonal hφK (sub_mem hθ hu),
      norm_sub_sq (𝕜 := ℂ)]
    simp
  have hVsplit : RCLike.re ⟪R (V (R (V φ))) + θ, V (R (V (R (V φ))) + θ)⟫_ℂ =
      RCLike.re ⟪R (V (R (V φ))), V (R (V (R (V φ))))⟫_ℂ +
        (RCLike.re ⟪R (V (R (V φ))), V θ⟫_ℂ + RCLike.re ⟪θ, V (R (V (R (V φ))))⟫_ℂ) +
          RCLike.re ⟪θ, V θ⟫_ℂ := by
    rw [map_add, inner_add_left, inner_add_right, inner_add_right]
    simp only [map_add]
    ring
  rw [hid, map_add, map_add, hVsplit, hnorm]
  -- the remaining cross terms
  set t := ‖θ‖
  set p := ‖φ‖
  have ht : 0 ≤ t := norm_nonneg _
  have hp : 0 ≤ p := norm_nonneg _
  have c1 : |RCLike.re ⟪R (V (R (V φ))), V θ⟫_ℂ| ≤ (w ^ 2 * p) * (v * t) :=
    (RCLike.abs_re_le_norm _).trans (norm_inner_le_of hζ (hv θ))
  have c2 : |RCLike.re ⟪θ, V (R (V (R (V φ))))⟫_ℂ| ≤ t * (v * (w ^ 2 * p)) :=
    (RCLike.abs_re_le_norm _).trans (norm_inner_le_of le_rfl
      ((hv _).trans (mul_le_mul_of_nonneg_left hζ hv0)))
  have c3 : |RCLike.re ⟪θ, V θ⟫_ℂ| ≤ t * (v * t) :=
    (RCLike.abs_re_le_norm _).trans (norm_inner_le_of le_rfl (hv θ))
  have hun : ‖R (V φ) - R (V (R (V φ)))‖ ≤ w * p + w ^ 2 * p :=
    (norm_sub_le _ _).trans (add_le_add hξ hζ)
  have c4 : |RCLike.re ⟪θ, R (V φ) - R (V (R (V φ)))⟫_ℂ| ≤ t * (w * p + w ^ 2 * p) :=
    (RCLike.abs_re_le_norm _).trans (norm_inner_le_of le_rfl hun)
  have c5 : |l * (t ^ 2 - 2 * RCLike.re ⟪θ, R (V φ) - R (V (R (V φ)))⟫_ℂ)| ≤
      2 * v * w * (t ^ 2 + 2 * (t * (w * p + w ^ 2 * p))) := by
    rw [abs_mul]
    refine mul_le_mul hl ((abs_sub _ _).trans ?_) (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (sq_nonneg t), abs_mul, abs_two]
    linarith
  -- `(5/8) Δ t² - 7 v w² p t ≥ -20 v w⁵ p²`
  have hq : 0 ≤ Δ * ((5 / 8) * t ^ 2 - 7 * w ^ 3 * p * t + 20 * w ^ 6 * p ^ 2) := by
    refine mul_nonneg hΔ.le ?_
    rw [show (5 / 8) * t ^ 2 - 7 * w ^ 3 * p * t + 20 * w ^ 6 * p ^ 2 =
      5 / 8 * (t - 28 / 5 * w ^ 3 * p) ^ 2 + 2 / 5 * (w ^ 3 * p) ^ 2 by ring]
    positivity
  have hw1 : w ≤ 1 / 4 := by linarith
  have hcross : 2 * v * w * (2 * (t * (w * p + w ^ 2 * p))) ≤ 5 * v * w ^ 2 * p * t := by
    have h0 : 0 ≤ v * w ^ 2 * p * t := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith : 4 * (1 + w) ≤ 5) h0
    linarith [show 2 * v * w * (2 * (t * (w * p + w ^ 2 * p))) =
      v * w ^ 2 * p * t * (4 * (1 + w)) by ring]
  have hvt : v * t ^ 2 + 2 * v * w * t ^ 2 ≤ 3 / 8 * Δ * t ^ 2 := by
    have hww : w * w ≤ 1 / 4 * (1 / 4) := mul_le_mul hw1 hw1 hw0 (by norm_num)
    have h1' : w * Δ ≤ 1 / 4 * Δ := mul_le_mul_of_nonneg_right hw1 hΔ.le
    have h2' : w * w * Δ ≤ 1 / 4 * (1 / 4) * Δ := mul_le_mul_of_nonneg_right hww hΔ.le
    have h3' : w * Δ + 2 * (w * w * Δ) ≤ 3 / 8 * Δ := by linarith
    have := mul_le_mul_of_nonneg_right h3' (sq_nonneg t)
    rw [hvw]
    linarith [show (w * Δ + 2 * (w * w * Δ)) * t ^ 2 =
      w * Δ * t ^ 2 + 2 * (w * Δ) * w * t ^ 2 by ring]
  have hp2 : p ^ 2 ≤ 9 / 8 * ‖ψ‖ ^ 2 := d1
  have h20 : 20 * v * w ^ 5 * p ^ 2 ≤ 23 * v * w ^ 5 * ‖ψ‖ ^ 2 := by
    have h0 : 0 ≤ v * w ^ 5 := by positivity
    have := mul_le_mul_of_nonneg_left hp2 h0
    have h0' : 0 ≤ v * w ^ 5 * ‖ψ‖ ^ 2 := by positivity
    linarith
  have habs := (abs_le.mp c5).2
  have hc1 := (abs_le.mp c1).1
  have hc2 := (abs_le.mp c2).1
  have hc3 := (abs_le.mp c3).1
  have hb1 := hb.1
  have hεS : 0 ≤ ε₅ * ‖ψ‖ ^ 2 := by positivity
  have hexp : Δ * ((5 / 8) * t ^ 2 - 7 * w ^ 3 * p * t + 20 * w ^ 6 * p ^ 2) =
      5 / 8 * Δ * t ^ 2 - 7 * v * w ^ 2 * p * t + 20 * v * w ^ 5 * p ^ 2 := by
    rw [hvw]
    ring
  linarith

variable [FiniteDimensional ℂ E]

/-- The general comparison, with `ε₃` bounding the word `P V R² V R V P` and `ε₅` the word
`P V R V R V R V R V P` on `K`. -/
private theorem abs_eigenvalues_sub_le_aux (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    {Δ v : ℝ} (hΔ : 0 < Δ) (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
    (hV : V.IsSymmetric) (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0) {ε₃ ε₅ : ℝ} (hε₃0 : 0 ≤ ε₃)
    (hε₃ : ε₃ ≤ (v / Δ) ^ 3) (hε₅0 : 0 ≤ ε₅) (hε₅ : ε₅ ≤ v * (v / Δ) ^ 4)
    (h3' : ∀ x ∈ K, ‖⟪R (V x), R (V (R (V x)))⟫_ℂ‖ ≤ ε₃ * ‖x‖ ^ 2)
    (h5' : ∀ x ∈ K, |RCLike.re ⟪R (V (R (V x))), V (R (V (R (V x))))⟫_ℂ| ≤ ε₅ * ‖x‖ ^ 2)
    {n m : ℕ} (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n}
    {j : Fin m} (hij : (i : ℕ) = n - m + j) :
    |(hH₀.add hV).eigenvalues hn i - (isSymmetric_fourthOrderOn hH₀ hV hR h1).eigenvalues hm j| ≤
      32 * v * (v / Δ) ^ 5 + 8 * v * (v / Δ) * ε₃ + 2 * ε₅ := by
  set r := Δ⁻¹ with hrdef
  have hr : 0 ≤ r := inv_nonneg.mpr hΔ.le
  have hrΔ : r * Δ = 1 := inv_mul_cancel₀ hΔ.ne'
  have hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖ := norm_resolvent_apply_le hΔ hgap hR
  set w := v / Δ with hwdef
  have hw : w = v * r := div_eq_mul_inv v Δ
  have hw0 : 0 ≤ w := div_nonneg hv0 hΔ.le
  have hw4 : 4 * w ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hv4 hr
    rw [mul_comm Δ r, hrΔ] at this
    linarith
  have hw1 : w ≤ 1 / 4 := by linarith
  set hT := isSymmetric_fourthOrderOn hH₀ hV hR h1
  set μ := hT.eigenvalues hm j
  have hmn : m ≤ n := hm ▸ hn ▸ K.finrank_le
  -- `|μ| ≤ 9/8 v w`
  have hμ : |μ| ≤ 9 / 8 * v * w := by
    set f := hT.eigenvectorBasis hm j
    have hq := re_inner_eigenvectorBasis hT hm j
    have hf : ‖(f : E)‖ = 1 := by rw [norm_coe]; exact (hT.eigenvectorBasis hm).norm_eq_one j
    rw [coe_inner] at hq
    rw [show μ = _ from hq.symm]
    refine (RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [hf, one_mul]
    refine (norm_fourthOrder_apply_le (K := K) hv0 hv hr hRb (f : E)).trans ?_
    rw [← hw, hf, mul_one]
    have hw2 : w ^ 2 ≤ 1 / 16 := by
      have := pow_le_pow_left₀ hw0 hw1 2
      linarith [show (1 / 4 : ℝ) ^ 2 = 1 / 16 by norm_num]
    have : 0 ≤ v * w := mul_nonneg hv0 hw0
    nlinarith
  set ε := 32 * v * w ^ 5 + 8 * v * w * ε₃ + 2 * ε₅ with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε : ε ≤ 1 / 2 * v * w := by
    have h3w : w ^ 3 ≤ 1 / 64 := (pow_le_pow_left₀ hw0 hw1 3).trans_eq (by norm_num)
    have h4w : w ^ 4 ≤ 1 / 256 := (pow_le_pow_left₀ hw0 hw1 4).trans_eq (by norm_num)
    have hvw : 0 ≤ v * w := mul_nonneg hv0 hw0
    have e1 := mul_le_mul_of_nonneg_left h4w hvw
    have e2 := mul_le_mul_of_nonneg_left (hε₃.trans h3w) hvw
    have e3 := mul_le_mul_of_nonneg_left h3w hvw
    linarith [show v * w ^ 5 = v * w * w ^ 4 by ring, show v * w ^ 4 = v * w * w ^ 3 by ring]
  have hS : ∀ ψ : K, 0 ≤ ‖(ψ : E)‖ ^ 2 := fun _ ↦ sq_nonneg _
  -- the dressing `D ψ = ψ - ½ A ψ`
  set D : K →ₗ[ℂ] E := K.subtype - (2⁻¹ : ℂ) • (admixture K V R ∘ₗ K.subtype) with hD
  have hDapp : ∀ ψ : K, D ψ = (ψ : E) - (2⁻¹ : ℂ) • admixture K V R ψ := fun _ ↦ rfl
  have hDK : ∀ ψ : K, D ψ ∈ K := fun ψ ↦
    K.sub_mem ψ.property (K.smul_mem _ (admixture_apply_mem V R ψ))
  have hDinj : Function.Injective D := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro ψ hψ
    rw [hDapp, sub_eq_zero] at hψ
    have h := norm_admixture_apply_le (K := K) hv0 hv hr hRb ψ
    rw [← hw] at h
    have h' : ‖(ψ : E)‖ ≤ 1 / 2 * (w ^ 2 * ‖(ψ : E)‖) := by
      nth_rewrite 1 [hψ]
      rw [norm_smul, show ‖(2⁻¹ : ℂ)‖ = 1 / 2 by norm_num]
      exact mul_le_mul_of_nonneg_left h (by norm_num)
    have hw2 : w ^ 2 ≤ 1 / 16 := by nlinarith
    have h0 : ‖(ψ : E)‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (ψ : E)]) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.mp h0)
  rw [abs_sub_le_iff]
  constructor
  · -- upper bound: the trial space `(1 - R V + R V R V) D W`, `W` spanned by `f_j, …, f_{m-1}`
    set W := span ℂ (hT.eigenvectorBasis hm '' Set.Ici j)
    set L : K →ₗ[ℂ] E := (LinearMap.id - R ∘ₗ V + R ∘ₗ V ∘ₗ R ∘ₗ V) ∘ₗ D
    have hLapp : ∀ ψ : K, L ψ = D ψ - R (V (D ψ)) + R (V (R (V (D ψ)))) := fun _ ↦ rfl
    have hLinj : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro ψ hψ
      have hP := congrArg K.starProjection hψ
      have hP0 : ∀ x, K.starProjection (R x) = 0 := fun x ↦
        (K.starProjection_apply_eq_zero_iff).mpr (hR x).1
      rw [hLapp, map_add, map_sub, hP0, hP0, sub_zero, add_zero, map_zero,
        starProjection_eq_self_iff.mpr (hDK ψ)] at hP
      exact hDinj (hP.trans (map_zero D).symm)
    have hdim : Module.finrank ℂ (W.map L) = m - j := by
      rw [← (equivMapOfInjective L hLinj W).finrank_eq]
      exact finrank_span_eigenvectorBasis_Ici hT hm j
    have hl : |μ + ε| ≤ 2 * v * w := by
      have := abs_add_le μ ε
      rw [abs_of_nonneg hε0] at this
      linarith
    refine sub_le_iff_le_add'.mpr ((hH₀.add hV).eigenvalue_le_of_trial_subspace hn (W.map L)
      (μ + ε) ?_ i (by rw [hdim]; omega))
    rintro _ ⟨ψ, hψW, rfl⟩
    have hup := upper_pointwise hH₀ hK hV hR h1 h3 hv0 hv hr hRb hw hw4 hε₃0 hε₅0 h3' h5' ψ.property
      (hDapp ψ) hl
    have hWψ := re_inner_apply_le_of_mem_span_Ici hT hm j hψW
    rw [coe_inner, ← norm_coe] at hWψ
    change RCLike.re ⟪(ψ : E), fourthOrder K V R ψ⟫_ℂ ≤ μ * ‖(ψ : E)‖ ^ 2 at hWψ
    change RCLike.re ⟪L ψ, (H₀ + V) (L ψ)⟫_ℂ ≤ (μ + ε) * ‖L ψ‖ ^ 2
    rw [hLapp]
    have h7 : (7 * v * w ^ 5 + 5 * v * w * ε₃ + 2 * ε₅) * ‖(ψ : E)‖ ^ 2 ≤ ε * ‖(ψ : E)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by
        have : 0 ≤ v * w ^ 5 := by positivity
        have : 0 ≤ v * w * ε₃ := by positivity
        linarith) (hS ψ)
    linarith
  · -- lower bound: the trial space `D W ⊕ Kᗮ`, `W` spanned by `f_0, …, f_j`
    set W := (span ℂ (hT.eigenvectorBasis hm '' Set.Iic j)).map D
    have hdimW : Module.finrank ℂ W = j + 1 := by
      rw [← (equivMapOfInjective D hDinj _).finrank_eq]
      exact finrank_span_eigenvectorBasis_Iic hT hm j
    have hdisj : W ⊓ Kᗮ = ⊥ := by
      refine eq_bot_iff.mpr fun x hx ↦ ?_
      obtain ⟨⟨ψ, -, rfl⟩, hy⟩ := hx
      exact (mem_bot ℂ).mpr (inner_self_eq_zero.mp (inner_right_of_mem_orthogonal (hDK ψ) hy))
    have hdim : Module.finrank ℂ ↥(W ⊔ Kᗮ) = j + 1 + (n - m) := by
      have h1' := finrank_sup_add_finrank_inf_eq W Kᗮ
      have h2' := K.finrank_add_finrank_orthogonal
      rw [hdisj, finrank_bot, hdimW] at h1'
      omega
    have hl : |μ - ε| ≤ 2 * v * w := by
      have := abs_sub μ ε
      rw [abs_of_nonneg hε0] at this
      linarith
    have hlow := le_eigenvalues_of_trial_subspace (hH₀.add hV) hn (W ⊔ Kᗮ) (μ - ε) ?_ i
      (by rw [hdim]; omega)
    · linarith
    intro x hx
    obtain ⟨y, ⟨ψ, hψW, rfl⟩, χ, hχ, rfl⟩ := mem_sup.mp hx
    have hθ : χ + R (V (D ψ)) - R (V (R (V (D ψ)))) ∈ Kᗮ :=
      sub_mem (add_mem hχ (hR _).1) (hR _).1
    have hlo := lower_pointwise hH₀ hK hV hR h1 h3 hΔ hgap hrΔ hv0 hv hv4 hr hRb hw hw4 hε₃0
      hε₅0 h3' h5' ψ.property (hDapp ψ) hθ hl
    rw [show D ψ - R (V (D ψ)) + R (V (R (V (D ψ)))) +
      (χ + R (V (D ψ)) - R (V (R (V (D ψ))))) = D ψ + χ by abel] at hlo
    have hWψ := le_re_inner_apply_of_mem_span_Iic hT hm j hψW
    rw [coe_inner, ← norm_coe] at hWψ
    change μ * ‖(ψ : E)‖ ^ 2 ≤ RCLike.re ⟪(ψ : E), fourthOrder K V R ψ⟫_ℂ at hWψ
    change (μ - ε) * ‖D ψ + χ‖ ^ 2 ≤ RCLike.re ⟪D ψ + χ, (H₀ + V) (D ψ + χ)⟫_ℂ
    have h30 : (30 * v * w ^ 5 + 5 * v * w * ε₃ + 2 * ε₅) * ‖(ψ : E)‖ ^ 2 ≤
        ε * ‖(ψ : E)‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by
        have : 0 ≤ v * w ^ 5 := by positivity
        have : 0 ≤ v * w * ε₃ := by positivity
        linarith) (hS ψ)
    linarith

/-- **The low eigenvalues of `H = H₀ + V` are those of the fourth-order effective Hamiltonian,
with multiplicities.** On a finite-dimensional space of dimension `n`, let `H₀` be symmetric with
kernel `K` of dimension `m` and `H₀ ≥ Δ > 0` on `Kᗮ`, let `V` be symmetric with `‖V x‖ ≤ v ‖x‖`
and `4 v ≤ Δ`, let `R` be the reduced resolvent, and let the first and third orders vanish,
`P V P = 0` and `P V R V R V P = 0`. With both spectra sorted decreasingly, the
`(n - m + j)`-th eigenvalue of `H` is within `20 v⁵ / Δ⁴` of the `j`-th eigenvalue of
`H_eff = -P V R V P - P V R V R V R V P + ½ (P V R² V P · P V R V P + P V R V P · P V R² V P)`
on `K`. By `LGT.Feshbach.two_mul_abs_eigenvalues_le_iff`, these are exactly the eigenvalues of
`H` in the window `2 |λ| ≤ Δ`. Source: arXiv:1503.02312, lines 2367–2379 (the plaquette at
fourth order, the odd orders vanishing); Bravyi–DiVincenzo–Loss, arXiv:1105.0675 (the
Schrieffer–Wolff series to fourth order). -/
theorem abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le (hH₀ : H₀.IsSymmetric)
    (hK : ∀ x ∈ K, H₀ x = 0) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0) {n m : ℕ}
    (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = n - m + j) :
    |(hH₀.add hV).eigenvalues hn i - (isSymmetric_fourthOrderOn hH₀ hV hR h1).eigenvalues hm j| ≤
      20 * v ^ 5 / Δ ^ 4 := by
  have hRb : ∀ x, ‖R x‖ ≤ Δ⁻¹ * ‖x‖ := norm_resolvent_apply_le hΔ hgap hR
  have hw0 : 0 ≤ v / Δ := div_nonneg hv0 hΔ.le
  have hξ : ∀ x, ‖R (V x)‖ ≤ v / Δ * ‖x‖ := fun x ↦
    ((hRb _).trans (mul_le_mul_of_nonneg_left (hv _) (inv_nonneg.mpr hΔ.le))).trans_eq
      (by rw [div_eq_inv_mul]; ring)
  have hζ : ∀ x, ‖R (V (R (V x)))‖ ≤ (v / Δ) ^ 2 * ‖x‖ := fun x ↦
    ((hξ _).trans (mul_le_mul_of_nonneg_left (hξ x) hw0)).trans_eq (by ring)
  have h := abs_eigenvalues_sub_le_aux hH₀ hK hΔ hgap hV hv0 hv hv4 hR h1 h3 (by positivity)
    le_rfl (by positivity) le_rfl
    (fun x _ ↦ (norm_inner_le_of (hξ x) (hζ x)).trans_eq (by ring))
    (fun x _ ↦ (RCLike.abs_re_le_norm _).trans ((norm_inner_le_of (hζ x)
      ((hv _).trans (mul_le_mul_of_nonneg_left (hζ x) hv0))).trans_eq (by ring)))
    hn hm hij
  refine h.trans ?_
  have hw4 : v / Δ ≤ 1 / 4 := by rw [div_le_iff₀ hΔ]; linarith
  have e : 20 * v ^ 5 / Δ ^ 4 = 20 * v * (v / Δ) ^ 4 := by field_simp
  rw [e]
  have h4 : 0 ≤ v * (v / Δ) ^ 4 := by positivity
  have := mul_le_mul_of_nonneg_left hw4 h4
  nlinarith

/-- **The fourth-order comparison with error `O(v⁶ / Δ⁵)`.** Under the hypotheses of
`LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le`, if moreover the two words of
fifth order that enter the variational comparison vanish on `K`, `P V R² V R V P = 0` and
`P V R V R V R V R V P = 0` (as they do when a parity commuting with `H₀` and `R` and
anticommuting with `V` is `+1` on `K`, `LGT.ParityOrders`), then the `(n - m + j)`-th eigenvalue
of `H` is within `32 v⁶ / Δ⁵` of the `j`-th eigenvalue of `H_eff` on `K`. Source:
arXiv:1503.02312, lines 2373–2379 ("the perturbative series … contains only even orders");
Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le_of_fifth (hH₀ : H₀.IsSymmetric)
    (hK : ∀ x ∈ K, H₀ x = 0) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0)
    (h3R : ∀ x ∈ K, K.starProjection (V (R (R (V (R (V x)))))) = 0)
    (h5 : ∀ x ∈ K, K.starProjection (V (R (V (R (V (R (V (R (V x))))))))) = 0) {n m : ℕ}
    (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = n - m + j) :
    |(hH₀.add hV).eigenvalues hn i - (isSymmetric_fourthOrderOn hH₀ hV hR h1).eigenvalues hm j| ≤
      32 * v ^ 6 / Δ ^ 5 := by
  have hRs := isSymmetric_resolvent hH₀ hR
  have hφP : ∀ x ∈ K, ∀ y, ⟪x, K.starProjection y⟫_ℂ = ⟪x, y⟫_ℂ := fun x hx y ↦ by
    rw [← K.inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr hx]
  have h3' : ∀ x ∈ K, ‖⟪R (V x), R (V (R (V x)))⟫_ℂ‖ ≤ 0 * ‖x‖ ^ 2 := fun x hx ↦ by
    rw [hRs, hV, ← hφP x hx, h3R x hx, inner_zero_right, norm_zero, zero_mul]
  have h5' : ∀ x ∈ K, |RCLike.re ⟪R (V (R (V x))), V (R (V (R (V x))))⟫_ℂ| ≤ 0 * ‖x‖ ^ 2 :=
    fun x hx ↦ by
      rw [hRs, hV, hRs, hV, ← hφP x hx, h5 x hx, inner_zero_right, map_zero, abs_zero,
        zero_mul]
  have h := abs_eigenvalues_sub_le_aux hH₀ hK hΔ hgap hV hv0 hv hv4 hR h1 h3 le_rfl
    (by positivity) le_rfl (by positivity) h3' h5' hn hm hij
  refine h.trans_eq ?_
  field_simp
  ring

/-- **Every eigenvalue of the fourth-order effective Hamiltonian is close to one of `H` in the
window**: the converse of `LGT.Feshbach.exists_hasEigenvalue_fourthOrderOn`. Under the hypotheses
of `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le`, every eigenvalue `μ` of
`H_eff` on `K` lies within `20 v⁵ / Δ⁴` of an eigenvalue `e` of `H₀ + V` with `2 |e| ≤ Δ`.
Source: arXiv:1503.02312, lines 2367–2379; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_fourthOrderOn (hH₀ : H₀.IsSymmetric)
    (hK : ∀ x ∈ K, H₀ x = 0) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0) {μ : ℝ}
    (hμ : HasEigenvalue (fourthOrderOn K V R) μ) :
    ∃ e : ℝ, HasEigenvalue (H₀ + V) e ∧ 2 * |e| ≤ Δ ∧ |e - μ| ≤ 20 * v ^ 5 / Δ ^ 4 := by
  set hT := isSymmetric_fourthOrderOn hH₀ hV hR h1
  have hR' : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x := fun x hx ↦
    ⟨(hR _).1, by rw [(hR _).2, h1 x hx, sub_zero]⟩
  obtain ⟨j, hj⟩ := hT.exists_eigenvalues_eq rfl hμ
  have hmn : Module.finrank ℂ K ≤ Module.finrank ℂ E := K.finrank_le
  set i : Fin (Module.finrank ℂ E) := ⟨Module.finrank ℂ E - Module.finrank ℂ K + j, by omega⟩
  refine ⟨(hH₀.add hV).eigenvalues rfl i, (hH₀.add hV).hasEigenvalue_eigenvalues rfl i,
    (two_mul_abs_eigenvalues_le_iff hH₀ hK hΔ hgap hV hv0 hv hv4 hR' rfl rfl i).mpr
      (Nat.le_add_right _ _), ?_⟩
  have h := abs_eigenvalues_sub_eigenvalues_fourthOrderOn_le hH₀ hK hΔ hgap hV hv0 hv hv4 hR h1
    h3 rfl rfl (i := i) (j := j) rfl
  have hj' : hT.eigenvalues rfl j = μ := RCLike.ofReal_injective hj
  rwa [hj'] at h

omit [InnerProductSpace ℂ E] [K.HasOrthogonalProjection] [FiniteDimensional ℂ E] in
/-- **The sorted eigenvalues of `c - b T`**: if `S = c - b T` with `T` symmetric and `b ≥ 0`
real, the `k`-th eigenvalue of `S` (sorted decreasingly) is `c - b ν` with `ν` the
`(m - 1 - k)`-th eigenvalue of `T`. -/
theorem eigenvalues_eq_sub_mul_eigenvalues_rev {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {S T : F →ₗ[ℂ] F} (hS : S.IsSymmetric)
    (hT : T.IsSymmetric) {c b : ℝ} (hb : 0 ≤ b) (hST : S = (c : ℂ) • 1 - (b : ℂ) • T) {m : ℕ}
    (hm : Module.finrank ℂ F = m) (k : Fin m) :
    hS.eigenvalues hm k = c - b * hT.eigenvalues hm k.rev := by
  have hform : ∀ x, RCLike.re ⟪x, S x⟫_ℂ = c * ‖x‖ ^ 2 - b * RCLike.re ⟪x, T x⟫_ℂ := by
    intro x
    rw [hST, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      one_apply_eq_self, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, map_sub]
    simp only [RCLike.re_to_complex, Complex.re_ofReal_mul]
    norm_cast
  have hrev : ((k.rev : Fin m) : ℕ) = m - (k + 1) := Fin.val_rev k
  have hk := k.isLt
  apply le_antisymm
  · refine hS.eigenvalue_le_of_trial_subspace hm
      (span ℂ (hT.eigenvectorBasis hm '' Set.Iic k.rev)) _ (fun x hx ↦ ?_) k
      (by rw [finrank_span_eigenvectorBasis_Iic hT hm]; omega)
    have h := le_re_inner_apply_of_mem_span_Iic hT hm k.rev hx
    change RCLike.re ⟪x, S x⟫_ℂ ≤ _
    rw [hform]
    nlinarith [mul_le_mul_of_nonneg_left h hb]
  · refine le_eigenvalues_of_trial_subspace hS hm
      (span ℂ (hT.eigenvectorBasis hm '' Set.Ici k.rev)) _ (fun x hx ↦ ?_) k
      (by rw [finrank_span_eigenvectorBasis_Ici hT hm]; omega)
    have h := re_inner_apply_le_of_mem_span_Ici hT hm k.rev hx
    rw [hform]
    nlinarith [mul_le_mul_of_nonneg_left h hb]

end Feshbach

end LGT
