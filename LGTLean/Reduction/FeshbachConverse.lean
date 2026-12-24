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

The two bounds are proved with a further term `D`, symmetric, positive semidefinite and mapping
`K` into `K` (`LGT.Feshbach.eigenvalues_le_eigenvalues_add`,
`LGT.Feshbach.le_eigenvalues_of_le_eigenvalues_add`, used in `Reduction/FeshbachDiagonal.lean`);
the statement above is the case `D = 0`.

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
* `LGT.Feshbach.eigenvalues_le_of_lift`, `LGT.Feshbach.le_eigenvalues_of_lift` — the two trial
  spaces built from the eigenvectors of an operator on `K`.
* `LGT.Feshbach.inner_add_apply_eq`, `LGT.Feshbach.inner_add_add_apply_eq` — the completed
  square, without and with a block-diagonal term.
* `LGT.Feshbach.neg_sq_le_mul_eigenvalues_add` — `μ_j ≥ -v² / Δ` with a block-diagonal term.
* `LGT.Feshbach.eigenvalues_le_eigenvalues_add`,
  `LGT.Feshbach.le_eigenvalues_of_le_eigenvalues_add` — the upper and the lower bound on
  `λ_{n-m+j}` with a block-diagonal term.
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
  have := Fintype.ofFinite S
  rw [Set.image_eq_range, Nat.card_eq_fintype_card]
  exact finrank_span_eq_card (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)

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
  {H₀ D V R : E →ₗ[ℂ] E}

/-! ### Trial spaces built from the eigenvectors of an operator on `K` -/

section Lift

variable [FiniteDimensional ℂ E] {H : E →ₗ[ℂ] E} {T : K →ₗ[ℂ] K} {L : K →ₗ[ℂ] E} {n m : ℕ}
  {i : Fin n} {j : Fin m}

/-- **The trial space `L W`**, with `W` spanned by the eigenvectors of `T` with eigenvalues at
most `μ_j`: if `L` is injective and `⟨φ, T φ⟩ ≤ μ_j ‖φ‖²` implies `⟨L φ, H L φ⟩ ≤ c ‖L φ‖²`, then
the `(n - m + j)`-th eigenvalue of `H` (sorted decreasingly) is at most `c`. -/
theorem eigenvalues_le_of_lift (hH : H.IsSymmetric) (hT : T.IsSymmetric)
    (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) (hij : (i : ℕ) = n - m + j)
    (hL : Function.Injective L) {c : ℝ}
    (h : ∀ φ : K, RCLike.re ⟪(φ : E), (T φ : E)⟫_ℂ ≤ hT.eigenvalues hm j * ‖(φ : E)‖ ^ 2 →
      RCLike.re ⟪L φ, H (L φ)⟫_ℂ ≤ c * ‖L φ‖ ^ 2) : hH.eigenvalues hn i ≤ c := by
  have hmn : m ≤ n := hm ▸ hn ▸ K.finrank_le
  refine hH.eigenvalue_le_of_trial_subspace hn
    ((span ℂ (hT.eigenvectorBasis hm '' Set.Ici j)).map L) c ?_ i ?_
  · rintro _ ⟨φ, hφ, rfl⟩
    exact h φ (re_inner_apply_le_of_mem_span_Ici hT hm j hφ)
  · rw [← (equivMapOfInjective L hL _).finrank_eq, finrank_span_eigenvectorBasis_Ici hT hm j]
    omega

/-- **The trial space `L W ⊕ Kᗮ`**, with `W` spanned by the eigenvectors of `T` with eigenvalues
at least `μ_j`: if `L : K → K` is injective and `μ_j ‖φ‖² ≤ ⟨φ, T φ⟩` implies
`c ‖L φ + χ‖² ≤ ⟨L φ + χ, H (L φ + χ)⟩` for every `χ ∈ Kᗮ`, then the `(n - m + j)`-th eigenvalue
of `H` (sorted decreasingly) is at least `c`. -/
theorem le_eigenvalues_of_lift (hH : H.IsSymmetric) (hT : T.IsSymmetric)
    (hn : Module.finrank ℂ E = n) (hm : Module.finrank ℂ K = m) (hij : (i : ℕ) = n - m + j)
    (hL : Function.Injective L) (hLK : ∀ φ, L φ ∈ K) {c : ℝ}
    (h : ∀ φ : K, hT.eigenvalues hm j * ‖(φ : E)‖ ^ 2 ≤ RCLike.re ⟪(φ : E), (T φ : E)⟫_ℂ →
      ∀ χ ∈ Kᗮ, c * ‖L φ + χ‖ ^ 2 ≤ RCLike.re ⟪L φ + χ, H (L φ + χ)⟫_ℂ) :
    c ≤ hH.eigenvalues hn i := by
  have hmn : m ≤ n := hm ▸ hn ▸ K.finrank_le
  set W := (span ℂ (hT.eigenvectorBasis hm '' Set.Iic j)).map L
  have hW : Module.finrank ℂ W = j + 1 := by
    rw [← (equivMapOfInjective L hL _).finrank_eq, finrank_span_eigenvectorBasis_Iic hT hm j]
  have hdisj : Disjoint W Kᗮ := by
    refine K.orthogonal_disjoint.mono_left ?_
    rintro _ ⟨φ, -, rfl⟩
    exact hLK φ
  refine le_eigenvalues_of_trial_subspace hH hn (W ⊔ Kᗮ) c ?_ i ?_
  · intro x hx
    obtain ⟨_, ⟨φ, hφ, rfl⟩, χ, hχ, rfl⟩ := mem_sup.mp hx
    exact h φ (le_re_inner_apply_of_mem_span_Iic hT hm j hφ) χ hχ
  · have h1 := finrank_sup_add_finrank_inf_eq W Kᗮ
    have h2 := K.finrank_add_finrank_orthogonal
    rw [hdisj.eq_bot, finrank_bot, hW] at h1
    omega

end Lift

/-- `|⟨x, V x⟩| ≤ v ‖x‖²` when `‖V x‖ ≤ v ‖x‖`. -/
theorem abs_re_inner_apply_le {v : ℝ} (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (x : E) :
    |RCLike.re ⟪x, V x⟫_ℂ| ≤ v * ‖x‖ ^ 2 :=
  ((RCLike.abs_re_le_norm _).trans ((norm_inner_le_norm x (V x)).trans
    (mul_le_mul_of_nonneg_left (hv x) (norm_nonneg x)))).trans_eq (by ring)

/-! ### The completed square -/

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

/-! ### Two bounds with a block-diagonal term -/

omit [FiniteDimensional ℂ E] in
/-- `‖R V φ‖² ≤ v² / Δ² ‖φ‖²` for `φ ∈ K`. -/
private theorem norm_resolvent_sq_le {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖)
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {φ : E} (hφ : φ ∈ K) :
    ‖R (V φ)‖ ^ 2 ≤ v ^ 2 / Δ ^ 2 * ‖φ‖ ^ 2 := by
  have h := pow_le_pow_left₀ (by positivity) (mul_norm_resolvent_le hgap hv hR hφ) 2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [mul_pow Δ ‖R (V φ)‖ 2, mul_pow v ‖φ‖ 2]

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
  have hμ := neg_sq_le_mul_eigenvalues_add hH₀ hΔ hgap hV hv0 hv hR hD0 hT hTφ hm j
  have hL : Function.Injective (K.subtype - R ∘ₗ V ∘ₗ K.subtype) := by
    refine (injective_iff_map_eq_zero _).mpr fun φ hφ ↦ ?_
    have h := congrArg (fun x ↦ ⟪(φ : E), x⟫_ℂ) (show (φ : E) - R (V φ) = 0 from hφ)
    simp only [inner_sub_right, inner_right_of_mem_orthogonal φ.2 (hR φ φ.2).1, sub_zero,
      inner_zero_right] at h
    exact Subtype.ext (inner_self_eq_zero.mp h)
  refine eigenvalues_le_of_lift _ hT hn hm hij hL fun φ hW ↦ ?_
  change RCLike.re ⟪(φ : E) - R (V φ), (H₀ + D + V) ((φ : E) - R (V φ))⟫_ℂ ≤
    _ * ‖(φ : E) - R (V φ)‖ ^ 2
  have hξK : R (V φ) ∈ Kᗮ := (hR φ φ.2).1
  have hid := inner_add_add_apply_eq hH₀ hD hDK hV hK (fun x hx ↦ (hR x hx).2) φ.2 (neg_mem hξK)
  simp only [neg_add_cancel, map_zero, inner_zero_left, add_zero, map_neg, inner_neg_neg,
    ← sub_eq_add_neg] at hid
  have hnorm : ‖(φ : E) - R (V φ)‖ ^ 2 = ‖(φ : E)‖ ^ 2 + ‖R (V φ)‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), inner_right_of_mem_orthogonal φ.2 hξK]
    simp
  have hX := norm_resolvent_sq_le hΔ hgap hv hR φ.2
  have hDφ := hDR φ φ.2
  have heff := (re_inner_effective_mem_Icc hH₀ hV hΔ hgap hv0 hv hR φ.2).1
  have hVξ := (abs_le.mp (abs_re_inner_apply_le hv (R (V φ)))).2
  rw [hTφ, inner_add_right, map_add] at hW
  rw [hid, hnorm, inner_add_right, map_add, map_add, map_add]
  set μ := hT.eigenvalues hm j
  set P := ‖(φ : E)‖ ^ 2
  set X := ‖R (V φ)‖ ^ 2
  have hP : 0 ≤ P := sq_nonneg _
  have hX0 : 0 ≤ X := sq_nonneg _
  -- the scalars: `u = v² / Δ ≤ v` and `μ + u ≥ 0`
  obtain ⟨u, hu⟩ : ∃ u, u = v ^ 2 / Δ := ⟨_, rfl⟩
  have huΔ : u * Δ = v ^ 2 := hu ▸ div_mul_cancel₀ _ hΔ.ne'
  have hμu : 0 ≤ μ + u := nonneg_of_mul_nonneg_left (b := Δ) (by linarith) hΔ
  have huv : u ≤ v := by rw [hu, div_le_iff₀ hΔ]; nlinarith only [hv0, hv4]
  have hd : RCLike.re ⟪(φ : E), D φ⟫_ℂ ≤ (μ + u) * P := by
    refine le_of_mul_le_mul_left ?_ hΔ
    nlinarith only [mul_le_mul_of_nonneg_left hW hΔ.le, heff, congrArg (· * P) huΔ]
  have hdD := mul_le_mul_of_nonneg_left hd ha
  have h2 := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 2 * v)
  have hC : 2 * v * (v ^ 2 / Δ ^ 2 * P) = 2 * v ^ 3 / Δ ^ 2 * P := by ring
  have hm : 0 ≤ (2 * v ^ 3 / Δ ^ 2 + a * (μ + u) + b + (μ + v)) * X :=
    mul_nonneg (by linarith [mul_nonneg ha hμu, (by positivity : 0 ≤ 2 * v ^ 3 / Δ ^ 2)]) hX0
  rw [← hu]
  linarith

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
  refine le_eigenvalues_of_lift _ hT hn hm hij K.injective_subtype (fun φ ↦ φ.2)
    fun φ hW χ hχ ↦ ?_
  change (μ - _) * ‖(φ : E) + χ‖ ^ 2 ≤ RCLike.re ⟪(φ : E) + χ, (H₀ + D + V) ((φ : E) + χ)⟫_ℂ
  have hη := hgap _ (add_mem hχ (hR φ φ.2).1)
  have hX := norm_resolvent_sq_le hΔ hgap hv hR φ.2
  have hVχ := (abs_le.mp (abs_re_inner_apply_le hv χ)).1
  have hnorm : ‖(φ : E) + χ‖ ^ 2 = ‖(φ : E)‖ ^ 2 + ‖χ‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), inner_right_of_mem_orthogonal φ.2 hχ]
    simp
  have hsq : ‖χ‖ ^ 2 ≤ 2 * ‖χ + R (V φ)‖ ^ 2 + 2 * ‖R (V φ)‖ ^ 2 := by
    have h : ‖χ‖ ≤ ‖χ + R (V φ)‖ + ‖R (V φ)‖ := by simpa using norm_sub_le (χ + R (V φ)) (R (V φ))
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (add_sq_le.trans_eq (by ring))
  have hDχ := hD0 χ
  rw [hTφ] at hW
  rw [inner_add_add_apply_eq hH₀ hD hDK hV hK (fun x hx ↦ (hR x hx).2) φ.2 hχ, hnorm, map_add,
    map_add, map_add]
  set Y := ‖χ + R (V φ)‖ ^ 2
  have hq := (mul_le_mul_of_nonneg_right hμj (sq_nonneg ‖(φ : E)‖)).trans hW
  have hC : 2 * (μ + v) * (v ^ 2 / Δ ^ 2 * ‖(φ : E)‖ ^ 2) =
      2 * (μ + v) * v ^ 2 / Δ ^ 2 * ‖(φ : E)‖ ^ 2 := by ring
  have h1 := mul_le_mul_of_nonneg_left hX (by positivity : 0 ≤ 2 * (μ + v))
  have h2 := mul_le_mul_of_nonneg_left hsq hμ0
  have h3 : 0 ≤ 2 * (μ + v) * v ^ 2 / Δ ^ 2 * ‖χ‖ ^ 2 := by positivity
  have h4 : 2 * (μ + v) * Y ≤ Δ * Y := mul_le_mul_of_nonneg_right hμΔ (sq_nonneg _)
  linarith

/-! ### The case `D = 0` -/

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
  obtain ⟨hμlow, hμ0⟩ := eigenvalues_effectiveOn_mem_Icc hH₀ hΔ hgap hV hv0 hv hR hm j
  have hTφ : ∀ φ : K, (effectiveOn K V R φ : E) =
      effective K V R φ + (0 : E →ₗ[ℂ] E) φ := fun φ ↦ (add_zero _).symm
  have hup := eigenvalues_le_eigenvalues_add (D := 0) (a := 0) (b := 0) hH₀ hK hΔ hgap
    LinearMap.IsSymmetric.zero (by simp) (by simp) hV hv0 hv hv4 hR le_rfl le_rfl (by simp) hT hTφ
    hn hm hij
  have hμv : 0 ≤ hT.eigenvalues hm j + v :=
    nonneg_of_mul_nonneg_right (a := Δ) (by nlinarith only [hμlow, hv0, hv4]) hΔ
  have hlow := le_eigenvalues_of_le_eigenvalues_add (D := 0) hH₀ hK hΔ hgap
    LinearMap.IsSymmetric.zero (by simp) (by simp) hV hv hR hT hTφ hn hm hij le_rfl hμv
    (by linarith)
  have hC : 2 * (hT.eigenvalues hm j + v) * v ^ 2 / Δ ^ 2 ≤ 2 * v ^ 3 / Δ ^ 2 :=
    div_le_div_of_nonneg_right
      (by nlinarith only [mul_nonneg (neg_nonneg.mpr hμ0) (sq_nonneg v)]) (by positivity)
  simp only [add_zero, zero_mul] at hup hlow
  rw [abs_sub_le_iff]
  constructor <;> linarith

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
    have h2 := (abs_le.mp (abs_re_inner_apply_le hv χ)).1
    linarith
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
