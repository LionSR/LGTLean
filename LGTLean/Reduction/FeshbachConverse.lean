/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Feshbach
import QICLean.Spectral.Eigenvalue.RitzSubspace

/-!
# Second-order perturbation theory: both directions, with multiplicities

In the setting of `LGT.Feshbach` (a symmetric `H₀` with kernel `K`, the gap `H₀ ≥ Δ` on `Kᗮ`,
a symmetric `V` with `‖V‖ ≤ v` and `4 v ≤ Δ`, and `R` inverting `H₀` on `V K` with values in
`Kᗮ`), on a finite-dimensional space of dimension `n` with `dim K = m`, the eigenvalues of
`H = H₀ + V` and of the second-order effective Hamiltonian `H_eff = -P V R V P` on `K` are
matched with multiplicities. Sorting both decreasingly, `λ₀ ≥ ⋯ ≥ λ_{n-1}` for `H` and
`μ₀ ≥ ⋯ ≥ μ_{m-1}` for `H_eff`:

* `|λ_{n-m+j} - μ_j| ≤ 2 v³ / Δ²` for every `j < m`;
* `λ_i ≥ Δ - v` for `i < n - m`;
* hence exactly `m` eigenvalues of `H`, counted with multiplicity, lie in the window
  `2 |λ| ≤ Δ`, and they are the `λ_{n-m+j}`.

The proof is variational (Courant–Fischer). For `φ ∈ K` let `ξ = R V φ`. Completing the square
gives, for every `χ`, the identity
`⟨φ + χ, H (φ + χ)⟩ = ⟨φ, H_eff φ⟩ + ⟨χ + ξ, H₀ (χ + ξ)⟩ + ⟨χ, V χ⟩`.
With `χ = -ξ` (the first-order Schrieffer–Wolff vector `φ - R V φ`) the middle term vanishes,
so the trial space `(1 - R V) W` for `W ⊆ K` bounds the eigenvalues of `H` from above by those of
`H_eff` up to `v ‖ξ‖² ≤ v³/Δ² ‖φ‖²`. With `χ ∈ Kᗮ` arbitrary, the gap bounds the middle term
from below, so the trial space `W ⊕ Kᗮ` bounds them from below. The upper min–max step is
`LinearMap.IsSymmetric.eigenvalue_le_of_trial_subspace` of QICLean; the lower one is
`LGT.Feshbach.le_eigenvalues_of_trial_subspace`.

This complements `LGT.Feshbach.exists_hasEigenvalue_effectiveOn` (every eigenvalue of `H` in the
window is within `8 v³ / Δ²` of one of `H_eff`) with the converse direction and the
multiplicities, and improves its constant to `2`.

This file states no gauge theory, and belongs in QICLean (`QICLean/Spectral/Perturbation/`).
It is stated here while its interface is settled against its one application, the Gauss-law
penalty of `LGT.GaussPenaltyBound`, and moves with the next QICLean pin, together with
`LGT.Feshbach`.

Source: the effective Hamiltonian of the ground sector of a Gauss-law penalty, Zohar, Cirac and
Reznik, arXiv:1503.02312, lines 1749–1760 (`eq:HG`) and 1815–1834; the second-order
Schrieffer–Wolff effective Hamiltonian and its error, Bravyi, DiVincenzo and Loss,
Ann. Phys. 326 (2011) 2793, arXiv:1105.0675 (the low-energy spectrum of `H` and of the
effective Hamiltonian agree with multiplicities up to `O(‖V‖³ / Δ²)`).

## Main results

* `LGT.Feshbach.le_eigenvalues_of_trial_subspace` — the lower min–max bound.
* `LGT.Feshbach.inner_add_apply_eq` — the completed square.
* `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_effectiveOn_le` — `|λ_{n-m+j} - μ_j| ≤ 2 v³/Δ²`.
* `LGT.Feshbach.sub_le_eigenvalues` — `λ_i ≥ Δ - v` for `i < n - m`.
* `LGT.Feshbach.two_mul_abs_eigenvalues_le_iff`, `LGT.Feshbach.card_two_mul_abs_eigenvalues_le`
  — exactly `m` eigenvalues of `H` lie in the window `2 |λ| ≤ Δ`.
* `LGT.Feshbach.exists_hasEigenvalue_of_hasEigenvalue_effectiveOn` — every eigenvalue of `H_eff`
  is within `2 v³ / Δ²` of an eigenvalue of `H` in the window.
-/

namespace LGT

namespace Feshbach

open Module.End Submodule

open scoped InnerProductSpace

section MinMax

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  {T : F →ₗ[ℂ] F} {n : ℕ}

omit [FiniteDimensional ℂ F] in
/-- The span of a subfamily of an orthonormal basis has the dimension of the subfamily. -/
theorem finrank_span_image (b : OrthonormalBasis (Fin n) ℂ F) (S : Set (Fin n)) :
    Module.finrank ℂ (span ℂ (b '' S)) = Nat.card S := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let : Fintype (b.toBasis '' S) := ((Set.toFinite S).image b.toBasis).fintype
  rw [← b.coe_toBasis, Nat.card_eq_fintype_card,
    finrank_span_set_eq_card (b.toBasis.linearIndepOn S).id_image]
  simpa only [Set.toFinset_card] using
    (Fintype.card_congr (Equiv.Set.image b.toBasis S b.toBasis.injective)).symm

/-- The span of the eigenvectors `b_j`, `j ≥ i`, of a symmetric operator has dimension `n - i`. -/
theorem finrank_span_eigenvectorBasis_Ici (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n)
    (i : Fin n) :
    Module.finrank ℂ (span ℂ (hT.eigenvectorBasis hn '' Set.Ici i)) = n - i := by
  rw [finrank_span_image]
  simp

/-- The span of the eigenvectors `b_j`, `j ≤ i`, of a symmetric operator has dimension `i + 1`. -/
theorem finrank_span_eigenvectorBasis_Iic (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n)
    (i : Fin n) :
    Module.finrank ℂ (span ℂ (hT.eigenvectorBasis hn '' Set.Iic i)) = i + 1 := by
  rw [finrank_span_image]
  simp

/-- On the span of the eigenvectors `b_j`, `j ≥ i` (eigenvalues sorted decreasingly), the
quadratic form is at most `λ_i ‖x‖²`. -/
theorem re_inner_apply_le_of_mem_span_Ici (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n)
    (i : Fin n) {x : F} (hx : x ∈ span ℂ (hT.eigenvectorBasis hn '' Set.Ici i)) :
    RCLike.re ⟪x, T x⟫_ℂ ≤ hT.eigenvalues hn i * ‖x‖ ^ 2 := by
  have hP : span ℂ (hT.eigenvectorBasis hn '' Set.Ici i) ≤
      spectralSpanLE (hT.eigenvectorBasis hn) (hT.eigenvalues hn) (hT.eigenvalues hn i) := by
    refine span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact subset_span ⟨j, hT.eigenvalues_antitone hn hj, rfl⟩
  exact re_inner_apply_le_of_mem_spectralSpanLE _ _ T (hT.apply_eigenvectorBasis hn) _ (hP hx)

/-- On the span of the eigenvectors `b_j`, `j ≤ i` (eigenvalues sorted decreasingly), the
quadratic form is at least `λ_i ‖x‖²`. -/
theorem le_re_inner_apply_of_mem_span_Iic (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n)
    (i : Fin n) {x : F} (hx : x ∈ span ℂ (hT.eigenvectorBasis hn '' Set.Iic i)) :
    hT.eigenvalues hn i * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ := by
  have hneg (j : Fin n) : (-T) (hT.eigenvectorBasis hn j) =
      ((-hT.eigenvalues hn j : ℝ) : ℂ) • hT.eigenvectorBasis hn j := by
    have h : T (hT.eigenvectorBasis hn j) =
        ((hT.eigenvalues hn j : ℝ) : ℂ) • hT.eigenvectorBasis hn j :=
      hT.apply_eigenvectorBasis hn j
    change -(T _) = _
    rw [h, Complex.ofReal_neg, neg_smul]
  have hP : span ℂ (hT.eigenvectorBasis hn '' Set.Iic i) ≤
      spectralSpanLE (hT.eigenvectorBasis hn) (fun j ↦ -hT.eigenvalues hn j)
        (-hT.eigenvalues hn i) := by
    refine span_le.mpr ?_
    rintro _ ⟨j, hj, rfl⟩
    exact subset_span ⟨j, neg_le_neg (hT.eigenvalues_antitone hn hj), rfl⟩
  have h := re_inner_apply_le_of_mem_spectralSpanLE _ _ (-T) hneg _ (hP hx)
  simp only [LinearMap.neg_apply, inner_neg_right, Complex.neg_re, neg_mul, neg_le_neg_iff] at h
  exact h

/-- The quadratic form at a sorted eigenvector is its eigenvalue. -/
theorem re_inner_eigenvectorBasis (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n)
    (i : Fin n) :
    RCLike.re ⟪hT.eigenvectorBasis hn i, T (hT.eigenvectorBasis hn i)⟫_ℂ =
      hT.eigenvalues hn i := by
  rw [hT.apply_eigenvectorBasis, inner_smul_right, inner_self_eq_norm_sq_to_K,
    (hT.eigenvectorBasis hn).norm_eq_one]
  simp

/-- **Courant–Fischer, lower bound**: if the quadratic form of a symmetric operator is at least
`e ‖x‖²` on a subspace of dimension `≥ i + 1`, then its `i`-th eigenvalue (sorted decreasingly)
is at least `e`. The mirror of `LinearMap.IsSymmetric.eigenvalue_le_of_trial_subspace`. -/
theorem le_eigenvalues_of_trial_subspace (hT : T.IsSymmetric) (hn : Module.finrank ℂ F = n)
    (W : Submodule ℂ F) (e : ℝ) (hW : ∀ x ∈ W, e * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, T x⟫_ℂ)
    (i : Fin n) (hi : (i : ℕ) + 1 ≤ Module.finrank ℂ W) : e ≤ hT.eigenvalues hn i := by
  set P := span ℂ (hT.eigenvectorBasis hn '' Set.Ici i)
  have hdimP : Module.finrank ℂ P = n - i := finrank_span_eigenvectorBasis_Ici hT hn i
  have hnd : ¬ Disjoint P W := by
    intro hd
    have := finrank_add_finrank_le_of_disjoint hd
    rw [hdimP, hn] at this
    omega
  have hbot : ⊥ < P ⊓ W :=
    bot_lt_iff_ne_bot.mpr fun h ↦ hnd (disjoint_iff.mpr h)
  obtain ⟨x, hx⟩ := nonzero_mem_of_bot_lt hbot
  have hxE : (x : F) ≠ 0 := fun h ↦ hx (Subtype.ext h)
  have h := (hW x x.property.2).trans (re_inner_apply_le_of_mem_span_Ici hT hn i x.property.1)
  exact le_of_mul_le_mul_right h (sq_pos_of_pos (norm_pos_iff.mpr hxE))

end MinMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}
  {H₀ V R : E →ₗ[ℂ] E}

/-- `⟨φ, H_eff φ⟩ = -⟨R V φ, H₀ R V φ⟩` for `φ ∈ K`: the second-order energy is minus the
energy of the first-order admixture `R V φ`. Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem inner_effective_eq [K.HasOrthogonalProjection] (hH₀ : H₀.IsSymmetric)
    (hV : V.IsSymmetric) (hR : ∀ x ∈ K, H₀ (R (V x)) = V x) {φ : E} (hφ : φ ∈ K) :
    ⟪φ, effective K V R φ⟫_ℂ = -⟪R (V φ), H₀ (R (V φ))⟫_ℂ := by
  rw [effective_apply, starProjection_eq_self_iff.mpr hφ, inner_neg_right,
    ← K.inner_starProjection_left_eq_right, starProjection_eq_self_iff.mpr hφ, ← hV]
  have hξ := hR φ hφ
  generalize R (V φ) = ξ at hξ ⊢
  rw [← hξ, hH₀]

/-- **The completed square.** For `φ ∈ K = ker H₀`, symmetric `H₀` and `V`, and `R` with
`H₀ R V φ = V φ`, every `χ` satisfies
`⟨φ + χ, (H₀ + V)(φ + χ)⟩ = ⟨φ, H_eff φ⟩ + ⟨χ + R V φ, H₀ (χ + R V φ)⟩ + ⟨χ, V χ⟩`.
This is the quadratic-form version of the Schur complement behind the second-order
Schrieffer–Wolff effective Hamiltonian, Bravyi–DiVincenzo–Loss, arXiv:1105.0675; source of the
effective Hamiltonian: arXiv:1503.02312, lines 1749–1760. -/
theorem inner_add_apply_eq [K.HasOrthogonalProjection] (hH₀ : H₀.IsSymmetric)
    (hV : V.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) (hR : ∀ x ∈ K, H₀ (R (V x)) = V x) {φ : E}
    (hφ : φ ∈ K) (χ : E) :
    ⟪φ + χ, (H₀ + V) (φ + χ)⟫_ℂ = ⟪φ, effective K V R φ⟫_ℂ +
      ⟪χ + R (V φ), H₀ (χ + R (V φ))⟫_ℂ + ⟪χ, V χ⟫_ℂ := by
  have he := inner_effective_eq hH₀ hV hR hφ
  have hξ := hR φ hφ
  generalize R (V φ) = ξ at he hξ ⊢
  have h0 : ∀ y, ⟪φ, H₀ y⟫_ℂ = 0 := fun y ↦ by rw [← hH₀, hK φ hφ, inner_zero_left]
  have hc : ⟪φ, V χ⟫_ℂ = ⟪ξ, H₀ χ⟫_ℂ := by rw [← hV, ← hξ, hH₀]
  simp only [LinearMap.add_apply, map_add, inner_add_left, inner_add_right, hK φ hφ,
    inner_zero_right, h0, hc, he, ← hξ]
  ring

/-- `Δ ‖R V φ‖ ≤ v ‖φ‖`: the reduced resolvent has norm `≤ 1 / Δ` on `V K`. -/
theorem mul_norm_resolvent_le {Δ v : ℝ} (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {φ : E}
    (hφ : φ ∈ K) : Δ * ‖R (V φ)‖ ≤ v * ‖φ‖ := by
  have h := mul_norm_le_norm_apply hgap (hR φ hφ).1
  rw [(hR φ hφ).2] at h
  exact h.trans (hv φ)

/-- **`H_eff` is negative and bounded by `v² / Δ`**: for `φ ∈ K`,
`-v² ‖φ‖² ≤ Δ ⟨φ, H_eff φ⟩ ≤ 0`. Source: arXiv:1503.02312, lines 1749–1760 (second-order
processes lower the energy of the ground sector); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem re_inner_effective_mem_Icc [K.HasOrthogonalProjection] (hH₀ : H₀.IsSymmetric)
    (hV : V.IsSymmetric) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {φ : E}
    (hφ : φ ∈ K) :
    -(v ^ 2 * ‖φ‖ ^ 2) ≤ Δ * RCLike.re ⟪φ, effective K V R φ⟫_ℂ ∧
      RCLike.re ⟪φ, effective K V R φ⟫_ℂ ≤ 0 := by
  have he := inner_effective_eq hH₀ hV (fun x hx ↦ (hR x hx).2) hφ
  have hg := hgap _ (hR φ hφ).1
  have hξ := mul_norm_resolvent_le hgap hv hR hφ
  have hRV := (hR φ hφ).2
  generalize R (V φ) = ξ at he hg hξ hRV
  have hle : RCLike.re ⟪φ, effective K V R φ⟫_ℂ = -RCLike.re ⟪ξ, V φ⟫_ℂ := by
    rw [he, hRV, map_neg]
  refine ⟨?_, ?_⟩
  · rw [hle]
    have h1 := re_inner_le_norm (𝕜 := ℂ) ξ (V φ)
    have h2 := hv φ
    have h3 : Δ * (‖ξ‖ * ‖V φ‖) ≤ v * ‖φ‖ * (v * ‖φ‖) :=
      calc Δ * (‖ξ‖ * ‖V φ‖) = Δ * ‖ξ‖ * ‖V φ‖ := by ring
        _ ≤ v * ‖φ‖ * (v * ‖φ‖) :=
          mul_le_mul hξ h2 (norm_nonneg _) (mul_nonneg hv0 (norm_nonneg _))
    nlinarith
  · rw [hle, ← hRV, neg_nonpos]
    exact (mul_nonneg hΔ.le (sq_nonneg _)).trans hg

/-- `(H_eff)|_K` applied to `φ` and coerced to `E` is `H_eff φ`. -/
theorem coe_effectiveOn_apply [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) (φ : K) :
    ((effectiveOn K V R φ : K) : E) = effective K V R φ :=
  rfl

variable [FiniteDimensional ℂ E]

/-- **The eigenvalues of `H_eff` on `K` lie in `[-v²/Δ, 0]`**, in the form
`-v² ≤ Δ μ_j ≤ 0`. Source: arXiv:1503.02312, lines 1749–1760; Bravyi–DiVincenzo–Loss,
arXiv:1105.0675. -/
theorem eigenvalues_effectiveOn_mem_Icc (hH₀ : H₀.IsSymmetric) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {m : ℕ}
    (hm : Module.finrank ℂ K = m) (j : Fin m) :
    -v ^ 2 ≤ Δ * (isSymmetric_effectiveOn hH₀ hV fun x hx ↦ (hR x hx).2).eigenvalues hm j ∧
      (isSymmetric_effectiveOn hH₀ hV fun x hx ↦ (hR x hx).2).eigenvalues hm j ≤ 0 := by
  set hT := isSymmetric_effectiveOn hH₀ hV fun x hx ↦ (hR x hx).2
  set f := hT.eigenvectorBasis hm j
  have hq := re_inner_eigenvectorBasis hT hm j
  rw [coe_inner, coe_effectiveOn_apply] at hq
  have hf : ‖(f : E)‖ = 1 := by rw [norm_coe]; exact (hT.eigenvectorBasis hm).norm_eq_one j
  have h := re_inner_effective_mem_Icc hH₀ hV hΔ hgap hv0 hv hR f.property
  rw [hq, hf] at h
  exact ⟨by linarith [h.1], h.2⟩

/-- **The low eigenvalues of `H = H₀ + V` are those of the second-order effective Hamiltonian,
with multiplicities.** On a finite-dimensional space of dimension `n`, let `H₀` be symmetric
with kernel `K` of dimension `m` and `H₀ ≥ Δ > 0` on `Kᗮ`, let `V` be symmetric with
`‖V x‖ ≤ v ‖x‖` and `4 v ≤ Δ`, and let `R` invert `H₀` on `V K` with values in `Kᗮ`. With
both spectra sorted decreasingly, the `(n - m + j)`-th eigenvalue of `H` is within
`2 v³ / Δ²` of the `j`-th eigenvalue of `H_eff = -P V R V P` on `K`.
Source: arXiv:1503.02312, lines 1749–1760 and 1815–1834; Bravyi–DiVincenzo–Loss,
arXiv:1105.0675. -/
theorem abs_eigenvalues_sub_eigenvalues_effectiveOn_le (hH₀ : H₀.IsSymmetric)
    (hK : ∀ x ∈ K, H₀ x = 0) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {n m : ℕ}
    (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) {i : Fin n} {j : Fin m}
    (hij : (i : ℕ) = n - m + j) :
    |(hH₀.add hV).eigenvalues hn i -
        (isSymmetric_effectiveOn hH₀ hV fun x hx ↦ (hR x hx).2).eigenvalues hm j| ≤
      2 * v ^ 3 / Δ ^ 2 := by
  set hT := isSymmetric_effectiveOn hH₀ hV fun x hx ↦ (hR x hx).2
  set μ := hT.eigenvalues hm j
  set C := 2 * v ^ 3 / Δ ^ 2
  have hR' : ∀ x ∈ K, H₀ (R (V x)) = V x := fun x hx ↦ (hR x hx).2
  have hmn : m ≤ n := hm ▸ hn ▸ K.finrank_le
  have hCΔ : C * Δ ^ 2 = 2 * v ^ 3 := div_mul_cancel₀ _ (by positivity)
  have hC0 : 0 ≤ C := by positivity
  obtain ⟨hμlow, hμ0⟩ := eigenvalues_effectiveOn_mem_Icc hH₀ hΔ hgap hV hv0 hv hR hm j
  -- `2 v ‖ξ‖² ≤ C ‖φ‖²` when `Δ ‖ξ‖ ≤ v ‖φ‖`
  have hkey : ∀ s a : ℝ, 0 ≤ s → 0 ≤ a → Δ * s ≤ v * a → 2 * v * s ^ 2 ≤ C * a ^ 2 := by
    intro s a hs ha h
    have h2 : (Δ * s) ^ 2 ≤ (v * a) ^ 2 := pow_le_pow_left₀ (by positivity) h 2
    have h3 : 2 * v * s ^ 2 * Δ ^ 2 ≤ C * a ^ 2 * Δ ^ 2 := by
      have : C * a ^ 2 * Δ ^ 2 = 2 * v ^ 3 * a ^ 2 := by rw [mul_right_comm, hCΔ]
      nlinarith
    exact le_of_mul_le_mul_right h3 (by positivity)
  rw [abs_sub_le_iff]
  constructor
  · -- upper bound: the trial space `(1 - R V) W`, `W` spanned by `f_j, …, f_{m-1}`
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
    refine sub_le_iff_le_add'.mpr ((hH₀.add hV).eigenvalue_le_of_trial_subspace hn (W.map L)
      (μ + C) ?_ i (by rw [hdim]; omega))
    rintro _ ⟨φ, hφW, rfl⟩
    have hid := inner_add_apply_eq hH₀ hV hK hR' φ.property (-R (V φ))
    rw [neg_add_cancel, map_zero, inner_zero_left, add_zero, inner_neg_left, map_neg,
      inner_neg_right, neg_neg, ← sub_eq_add_neg, ← hLapp] at hid
    have hW := re_inner_apply_le_of_mem_span_Ici hT hm j hφW
    rw [coe_inner, coe_effectiveOn_apply, ← norm_coe] at hW
    have hnorm : ‖L φ‖ ^ 2 = ‖(φ : E)‖ ^ 2 + ‖R (V φ)‖ ^ 2 := by
      rw [hLapp, norm_sub_sq (𝕜 := ℂ), inner_right_of_mem_orthogonal φ.property (hR φ φ.property).1]
      simp
    have hξφ := mul_norm_resolvent_le hgap hv hR φ.property
    change RCLike.re ⟪L φ, (H₀ + V) (L φ)⟫_ℂ ≤ (μ + C) * ‖L φ‖ ^ 2
    rw [hid, map_add, hnorm]
    generalize R (V φ) = ξ at hξφ ⊢
    have hVξ : RCLike.re ⟪ξ, V ξ⟫_ℂ ≤ v * ‖ξ‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left (hv ξ) (norm_nonneg ξ)
      nlinarith [re_inner_le_norm (𝕜 := ℂ) ξ (V ξ)]
    have h2 := hkey _ _ (norm_nonneg _) (norm_nonneg _) hξφ
    have hμv : -μ ≤ v := by nlinarith
    nlinarith [sq_nonneg ‖ξ‖, sq_nonneg ‖(φ : E)‖]
  · -- lower bound: the trial space `W ⊕ Kᗮ`, `W` spanned by `f_0, …, f_j`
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
    have hlow := le_eigenvalues_of_trial_subspace (hH₀.add hV) hn (W ⊔ Kᗮ) (μ - C) ?_ i
      (by rw [hdim]; omega)
    · linarith
    intro x hx
    obtain ⟨y, ⟨φ, hφW, rfl⟩, χ, hχ, rfl⟩ := mem_sup.mp hx
    have hid := inner_add_apply_eq hH₀ hV hK hR' φ.property χ
    change (μ - C) * ‖(φ : E) + χ‖ ^ 2 ≤ RCLike.re ⟪(φ : E) + χ, (H₀ + V) ((φ : E) + χ)⟫_ℂ
    rw [hid, map_add, map_add]
    have hη : Δ * ‖χ + R (V φ)‖ ^ 2 ≤ RCLike.re ⟪χ + R (V φ), H₀ (χ + R (V φ))⟫_ℂ :=
      hgap _ (add_mem hχ (hR φ φ.property).1)
    have hξφ := mul_norm_resolvent_le hgap hv hR φ.property
    generalize R (V φ) = ξ at hξφ hη ⊢
    have hW := le_re_inner_apply_of_mem_span_Iic hT hm j hφW
    rw [coe_inner, coe_effectiveOn_apply, ← norm_coe] at hW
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
    have h2 := hkey _ _ (norm_nonneg _) (norm_nonneg _) hξφ
    have hsq : ‖χ‖ ^ 2 ≤ 2 * ‖χ + ξ‖ ^ 2 + 2 * ‖ξ‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hχη 2
      nlinarith [sq_nonneg (‖χ + ξ‖ - ‖ξ‖)]
    rw [hnorm]
    nlinarith [sq_nonneg ‖χ‖, sq_nonneg ‖(φ : E)‖, sq_nonneg ‖χ + ξ‖]

/-- **The eigenvalues of `H` above the low block are at least `Δ - v`**: under the hypotheses of
`LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_effectiveOn_le` (only `‖V‖ ≤ v` and the gap are
needed), the `i`-th eigenvalue of `H₀ + V` (sorted decreasingly) is at least `Δ - v` for
`i < n - m`. Source: arXiv:1503.02312, lines 1749–1760 (transitions out of the ground sector
cost the penalty energy); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem sub_le_eigenvalues (hH₀ : H₀.IsSymmetric) {Δ v : ℝ}
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) {n m : ℕ} (hn : Module.finrank ℂ E = n)
    (hm : Module.finrank ℂ K = m) {i : Fin n} (hi : (i : ℕ) < n - m) :
    Δ - v ≤ (hH₀.add hV).eigenvalues hn i := by
  refine le_eigenvalues_of_trial_subspace (hH₀.add hV) hn Kᗮ (Δ - v) (fun χ hχ ↦ ?_) i ?_
  · rw [LinearMap.add_apply, inner_add_right, map_add]
    have h1 := hgap χ hχ
    have h2 := abs_le.mp ((RCLike.abs_re_le_norm _).trans
      ((norm_inner_le_norm (𝕜 := ℂ) χ (V χ)).trans
        (mul_le_mul_of_nonneg_left (hv χ) (norm_nonneg χ))))
    nlinarith
  · have := K.finrank_add_finrank_orthogonal
    omega

/-- **Exactly the last `m` eigenvalues of `H` lie in the window `2 |λ| ≤ Δ`**: under the
hypotheses of `LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_effectiveOn_le`, the `i`-th
eigenvalue of `H₀ + V` (sorted decreasingly) satisfies `2 |λ_i| ≤ Δ` if and only if
`i ≥ n - m`. Source: arXiv:1503.02312, lines 1749–1760; Bravyi–DiVincenzo–Loss,
arXiv:1105.0675. -/
theorem two_mul_abs_eigenvalues_le_iff (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    {Δ v : ℝ} (hΔ : 0 < Δ) (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
    (hV : V.IsSymmetric) (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {n m : ℕ}
    (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) (i : Fin n) :
    2 * |(hH₀.add hV).eigenvalues hn i| ≤ Δ ↔ n - m ≤ i := by
  constructor
  · intro h
    by_contra hlt
    have h1 := sub_le_eigenvalues hH₀ hgap hV hv hn hm (not_le.mp hlt)
    have h2 := le_abs_self ((hH₀.add hV).eigenvalues hn i)
    linarith
  · intro h
    have hmn : m ≤ n := hm ▸ hn ▸ K.finrank_le
    set j : Fin m := ⟨i - (n - m), by omega⟩
    have hij : (i : ℕ) = n - m + j := by simp only [j]; omega
    have h1 := abs_sub_le_iff.mp
      (abs_eigenvalues_sub_eigenvalues_effectiveOn_le hH₀ hK hΔ hgap hV hv0 hv hv4 hR hn hm hij)
    obtain ⟨h2, h3⟩ := eigenvalues_effectiveOn_mem_Icc hH₀ hΔ hgap hV hv0 hv hR hm j
    set lam := (hH₀.add hV).eigenvalues hn i
    set μ := (isSymmetric_effectiveOn hH₀ hV fun x hx ↦ (hR x hx).2).eigenvalues hm j
    have hC : 2 * v ^ 3 / Δ ^ 2 * Δ ^ 2 = 2 * v ^ 3 := div_mul_cancel₀ _ (by positivity)
    have hup : lam * Δ ^ 2 ≤ 2 * v ^ 3 := by nlinarith
    have hlo : -(Δ * v ^ 2) - 2 * v ^ 3 ≤ lam * Δ ^ 2 := by nlinarith
    have hv3 : 32 * v ^ 3 ≤ Δ ^ 3 := by
      have : (4 * v) ^ 3 ≤ Δ ^ 3 := pow_le_pow_left₀ (by positivity) hv4 3
      nlinarith
    have hv2 : 16 * (Δ * v ^ 2) ≤ Δ ^ 3 := by
      have : (4 * v) ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (by positivity) hv4 2
      nlinarith
    have hfin : 2 * |lam| * Δ ^ 2 ≤ Δ * Δ ^ 2 := by
      rcases abs_cases lam with ⟨hab, -⟩ | ⟨hab, -⟩ <;> rw [hab] <;> nlinarith
    exact le_of_mul_le_mul_right hfin (by positivity)

/-- **The number of eigenvalues of `H` in the window `2 |λ| ≤ Δ`, counted with multiplicity, is
`dim K`.** Source: arXiv:1503.02312, lines 1749–1760 (the low-energy sector of the penalty is
the gauge-invariant subspace); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem card_two_mul_abs_eigenvalues_le (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    {Δ v : ℝ} (hΔ : 0 < Δ) (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
    (hV : V.IsSymmetric) (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {n : ℕ}
    (hn : Module.finrank ℂ E = n) :
    (Finset.univ.filter fun i ↦ 2 * |(hH₀.add hV).eigenvalues hn i| ≤ Δ).card =
      Module.finrank ℂ K := by
  have hmn : Module.finrank ℂ K ≤ n := hn ▸ K.finrank_le
  rw [Finset.filter_congr fun i _ ↦
    two_mul_abs_eigenvalues_le_iff hH₀ hK hΔ hgap hV hv0 hv hv4 hR hn rfl i,
    ← Finset.card_map Fin.valEmbedding]
  have : (Finset.univ.filter fun i : Fin n ↦ n - Module.finrank ℂ K ≤ i).map Fin.valEmbedding =
      Finset.Ico (n - Module.finrank ℂ K) n := by
    ext x
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hi, i.isLt⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨x, h2⟩, h1, rfl⟩
  rw [this, Nat.card_Ico]
  omega

/-- **Every eigenvalue of the effective Hamiltonian is close to one of `H` in the window**: the
converse of `LGT.Feshbach.exists_hasEigenvalue_effectiveOn`. Under the hypotheses of
`LGT.Feshbach.abs_eigenvalues_sub_eigenvalues_effectiveOn_le`, every eigenvalue `μ` of `H_eff`
on `K` lies within `2 v³ / Δ²` of an eigenvalue `e` of `H₀ + V` with `2 |e| ≤ Δ`. Source:
arXiv:1503.02312, lines 1749–1760 and 1815–1834; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_of_hasEigenvalue_effectiveOn (hH₀ : H₀.IsSymmetric)
    (hK : ∀ x ∈ K, H₀ x = 0) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {μ : ℝ}
    (hμ : HasEigenvalue (effectiveOn K V R) μ) :
    ∃ e : ℝ, HasEigenvalue (H₀ + V) e ∧ 2 * |e| ≤ Δ ∧ |e - μ| ≤ 2 * v ^ 3 / Δ ^ 2 := by
  set hT := isSymmetric_effectiveOn hH₀ hV fun x hx ↦ (hR x hx).2
  obtain ⟨j, hj⟩ := hT.exists_eigenvalues_eq rfl hμ
  have hmn : Module.finrank ℂ K ≤ Module.finrank ℂ E := K.finrank_le
  set i : Fin (Module.finrank ℂ E) := ⟨Module.finrank ℂ E - Module.finrank ℂ K + j, by omega⟩
  refine ⟨(hH₀.add hV).eigenvalues rfl i, (hH₀.add hV).hasEigenvalue_eigenvalues rfl i,
    (two_mul_abs_eigenvalues_le_iff hH₀ hK hΔ hgap hV hv0 hv hv4 hR rfl rfl i).mpr
      (Nat.le_add_right _ _), ?_⟩
  have h := abs_eigenvalues_sub_eigenvalues_effectiveOn_le hH₀ hK hΔ hgap hV hv0 hv hv4 hR rfl
    rfl (i := i) (j := j) rfl
  have hj' : hT.eigenvalues rfl j = μ := RCLike.ofReal_injective hj
  rwa [hj'] at h

end Feshbach

end LGT
