/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Second-order perturbation theory with an error bound

Let `H = H₀ + V` on a complex inner product space, let `K` be the kernel of the symmetric
operator `H₀` (the unperturbed low-energy space; an eigenvalue `E₀ ≠ 0` of `H₀` is reduced to
this case by replacing `H₀` with `H₀ - E₀` and the energy `z` with `z - E₀`), and let `H₀` have
the gap `H₀ ≥ Δ` on `Kᗮ`. Let `‖V x‖ ≤ v ‖x‖`, and let `R` invert `H₀` on `V K`, mapping it
into `Kᗮ` (the reduced resolvent `H₀⁻¹` there); this forces `P V P = 0`, where `P` is the
orthogonal projection onto `K`. The second-order effective Hamiltonian is `H_eff = -P V R V P`.

If `H ψ = z ψ` with `ψ ≠ 0` and `‖z‖ + v < Δ`, the argument of the Feshbach–Schur map (the
Schur complement of `H - z` on `Kᗮ`) shows that `φ = P ψ` is nonzero and is an approximate
eigenvector of `H_eff`: `‖z φ - H_eff φ‖ ≤ v² (‖z‖ + v) / (Δ (Δ - ‖z‖ - v)) ‖φ‖`. For
`4 v ≤ Δ` and `2 |z| ≤ Δ` this gives `‖z φ - H_eff φ‖ ≤ 8 v³ / Δ² ‖φ‖`; in finite dimension,
every eigenvalue `e` of a symmetric `H` with `2 |e| ≤ Δ` lies within `8 v³ / Δ²` of an
eigenvalue of `H_eff` on `K`. The converse direction (every eigenvalue of `H_eff` is close to
one of `H`, with multiplicities) is in `LGTLean.Reduction.FeshbachConverse`.

The proof does not invert `H - z` on `Kᗮ`. Writing `ψ = φ + χ` with `χ ∈ Kᗮ` and
`χ₀ = -R V φ`, the component of `H ψ = z ψ` along `Kᗮ`, paired with `η = χ - χ₀`, gives
`(Δ - ‖z‖ - v) ‖η‖ ≤ (‖z‖ + v) ‖χ₀‖`, and the component along `K` gives
`z φ - H_eff φ = P V η`. The gap gives `Δ ‖χ₀‖ ≤ ‖V φ‖`.

This file states no gauge theory, and belongs in QICLean (`QICLean/Spectral/Perturbation/`).
It is stated here while its interface is settled against its one application, the Gauss-law penalty
of `LGT.GaussPenaltyBound`, and moves with the next QICLean pin.

Source: the effective Hamiltonian of the ground sector of a Gauss-law penalty, Zohar, Cirac and
Reznik, arXiv:1503.02312, lines 1749–1760 (`eq:HG`) and 1815–1834; the second-order
Schrieffer–Wolff and Feshbach–Schur effective Hamiltonian, Bravyi, DiVincenzo and Loss,
Ann. Phys. 326 (2011) 2793, arXiv:1105.0675.

## Main definitions

* `LGT.Feshbach.effective` — `H_eff = -P V R V P`.
* `LGT.Feshbach.effectiveOn` — its restriction to `K`.

## Main results

* `LGT.Feshbach.mul_norm_le_norm_apply` — `Δ ‖x‖ ≤ ‖H₀ x‖` on `Kᗮ`.
* `LGT.Feshbach.sub_mul_norm_sub_le`, `LGT.Feshbach.norm_smul_sub_starProjection_le` — the
  components of the eigenvalue equation along `Kᗮ` and along `K`.
* `LGT.Feshbach.isSymmetric_effective`, `LGT.Feshbach.effective_smul_one_apply` — `H_eff` is
  symmetric, and equals `-a P V² P` for the scalar resolvent `R = a`.
* `LGT.Feshbach.norm_smul_sub_effective_le` — `P ψ ≠ 0` and the residual bound for an eigenvector.
* `LGT.Feshbach.norm_smul_sub_effective_le_cube` — the residual is at most `8 v³ / Δ² ‖P ψ‖`.
* `LGT.Feshbach.exists_hasEigenvalue_abs_sub_le` — an approximate eigenvalue of a symmetric
  operator is close to an eigenvalue.
* `LGT.Feshbach.exists_hasEigenvalue_effectiveOn` — every eigenvalue of `H` with `2 |e| ≤ Δ` is
  within `8 v³ / Δ²` of an eigenvalue of `H_eff` on `K`.
-/

namespace LGT

namespace Feshbach

open Module.End

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}

/-- **The gap bounds the inverse**: if `H₀ ≥ Δ` on `Kᗮ`, then `Δ ‖x‖ ≤ ‖H₀ x‖` for `x ∈ Kᗮ`.
Bravyi–DiVincenzo–Loss, arXiv:1105.0675 (the reduced resolvent has norm `≤ 1 / Δ`). -/
theorem mul_norm_le_norm_apply {H₀ : E →ₗ[ℂ] E} {Δ : ℝ}
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) {x : E} (hx : x ∈ Kᗮ) :
    Δ * ‖x‖ ≤ ‖H₀ x‖ := by
  have h := (hgap x hx).trans (re_inner_le_norm x (H₀ x))
  rcases (norm_nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · rw [sq, ← mul_assoc, mul_comm Δ, mul_assoc] at h
    exact le_of_mul_le_mul_left h hpos

/-- The eigenvalue equation `(H₀ + V)(φ + χ) = z (φ + χ)` with `H₀ φ = 0` and `H₀ χ₀ = -V φ`,
written for `η = χ - χ₀`. -/
private theorem apply_sub_eq {H₀ V : E →ₗ[ℂ] E} (hK : ∀ x ∈ K, H₀ x = 0) {z : ℂ} {φ χ χ₀ : E}
    (hφ : φ ∈ K) (h₀ : H₀ χ₀ = -V φ) (hψ : H₀ (φ + χ) + V (φ + χ) = z • (φ + χ)) :
    H₀ (χ - χ₀) = z • φ + (z • (χ - χ₀) + z • χ₀ - V (χ - χ₀) - V χ₀) := by
  rw [map_add, map_add, hK φ hφ] at hψ
  rw [map_sub, map_sub, h₀]
  linear_combination (norm := module) hψ

/-- **The component of an eigenvector along `Kᗮ`**: for `ψ = φ + χ` with `φ ∈ K = ker H₀`,
`χ ∈ Kᗮ`, `(H₀ + V) ψ = z ψ` and `χ₀ ∈ Kᗮ` with `H₀ χ₀ = -V φ`,
`(Δ - ‖z‖ - v) ‖χ - χ₀‖ ≤ (‖z‖ + v) ‖χ₀‖`. This is the estimate of the Feshbach–Schur map
on `Kᗮ`, Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem sub_mul_norm_sub_le {H₀ V : E →ₗ[ℂ] E} (hK : ∀ x ∈ K, H₀ x = 0) {Δ v : ℝ}
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) {z : ℂ} {φ χ χ₀ : E} (hφ : φ ∈ K) (hχ : χ ∈ Kᗮ)
    (hχ₀ : χ₀ ∈ Kᗮ) (h₀ : H₀ χ₀ = -V φ) (hψ : H₀ (φ + χ) + V (φ + χ) = z • (φ + χ)) :
    (Δ - ‖z‖ - v) * ‖χ - χ₀‖ ≤ (‖z‖ + v) * ‖χ₀‖ := by
  have key := apply_sub_eq hK hφ h₀ hψ
  set η := χ - χ₀
  have hη : η ∈ Kᗮ := Submodule.sub_mem _ hχ hχ₀
  set w := z • η + z • χ₀ - V η - V χ₀
  have hw : ‖w‖ ≤ (‖z‖ + v) * ‖η‖ + (‖z‖ + v) * ‖χ₀‖ := by
    have h1 := norm_sub_le (z • η + z • χ₀ - V η) (V χ₀)
    have h2 := norm_sub_le (z • η + z • χ₀) (V η)
    have h3 := norm_add_le (z • η) (z • χ₀)
    rw [norm_smul, norm_smul] at h3
    have := hv η
    have := hv χ₀
    nlinarith
  have hre : RCLike.re ⟪η, H₀ η⟫_ℂ ≤ ‖η‖ * ‖w‖ := by
    rw [key, inner_add_right, inner_smul_right, Submodule.inner_left_of_mem_orthogonal hφ hη,
      mul_zero, zero_add]
    exact re_inner_le_norm η w
  have hg := (hgap η hη).trans hre
  rcases (norm_nonneg η).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact mul_nonneg (add_nonneg (norm_nonneg _) hv0) (norm_nonneg _)
  · nlinarith

/-- A symmetric operator vanishing on `K` maps `Kᗮ` into `Kᗮ`. -/
theorem apply_mem_orthogonal {H₀ : E →ₗ[ℂ] E} (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    {x : E} (_hx : x ∈ Kᗮ) : H₀ x ∈ Kᗮ := by
  rw [Submodule.mem_orthogonal]
  intro u hu
  rw [← hH₀ u x, hK u hu, inner_zero_left]

/-- **The component of an eigenvector along `K`**: under the hypotheses of
`LGT.Feshbach.sub_mul_norm_sub_le`, with `P` the orthogonal projection onto `K`,
`‖z φ - P V χ₀‖ ≤ v ‖χ - χ₀‖`. With `χ₀ = -R V φ` this compares `z φ` with `H_eff φ`.
Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem norm_smul_sub_starProjection_le [K.HasOrthogonalProjection] {H₀ V : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {v : ℝ} (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖)
    {z : ℂ} {φ χ χ₀ : E} (hφ : φ ∈ K) (hχ : χ ∈ Kᗮ) (hχ₀ : χ₀ ∈ Kᗮ) (h₀ : H₀ χ₀ = -V φ)
    (hψ : H₀ (φ + χ) + V (φ + χ) = z • (φ + χ)) :
    ‖z • φ - K.starProjection (V χ₀)‖ ≤ v * ‖χ - χ₀‖ := by
  have key := congrArg K.starProjection (apply_sub_eq hK hφ h₀ hψ)
  have hη : χ - χ₀ ∈ Kᗮ := Submodule.sub_mem _ hχ hχ₀
  have hP0 : ∀ {x}, x ∈ Kᗮ → K.starProjection x = 0 :=
    fun hx ↦ (K.starProjection_apply_eq_zero_iff).mpr hx
  rw [hP0 (apply_mem_orthogonal hH₀ hK hη), map_add, map_sub, map_sub, map_add, map_smul,
    map_smul, map_smul, hP0 hη, hP0 hχ₀, Submodule.starProjection_eq_self_iff.mpr hφ] at key
  have : z • φ - K.starProjection (V χ₀) = K.starProjection (V (χ - χ₀)) := by
    linear_combination (norm := module) -key
  rw [this]
  exact (K.norm_starProjection_apply_le _).trans (hv _)

/-- **The second-order effective Hamiltonian** `H_eff = -P V R V P`, with `P` the orthogonal
projection onto `K` and `R` the reduced resolvent `(H₀ - E₀)⁻¹` on `Kᗮ`. Source:
arXiv:1503.02312, lines 1757–1760 ("an effective Hamiltonian for the ground sector");
Bravyi–DiVincenzo–Loss, arXiv:1105.0675 (second order). -/
noncomputable def effective (K : Submodule ℂ E) [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) :
    E →ₗ[ℂ] E :=
  -((K.starProjection : E →ₗ[ℂ] E) ∘ₗ V ∘ₗ R ∘ₗ V ∘ₗ (K.starProjection : E →ₗ[ℂ] E))

/-- `H_eff x = -P V R V P x`. -/
theorem effective_apply [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) (x : E) :
    effective K V R x = -K.starProjection (V (R (V (K.starProjection x)))) :=
  rfl

/-- With the scalar resolvent `R = a • 1`, `H_eff = -a P V² P`. -/
theorem effective_smul_one_apply [K.HasOrthogonalProjection] (V : E →ₗ[ℂ] E) (a : ℂ) (x : E) :
    effective K V (a • 1) x = -(a • K.starProjection (V (V (K.starProjection x)))) := by
  rw [effective_apply, LinearMap.smul_apply, Module.End.one_apply, map_smul, map_smul]

/-- `H_eff` takes values in `K`. -/
theorem effective_apply_mem [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) (x : E) :
    effective K V R x ∈ K :=
  K.neg_mem (K.starProjection_apply_mem _)

/-- `H_eff` restricted to `K`. -/
noncomputable def effectiveOn (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (V R : E →ₗ[ℂ] E) : K →ₗ[ℂ] K :=
  (effective K V R).restrict fun x _ ↦ effective_apply_mem V R x

/-- **`H_eff` is symmetric** when `H₀` and `V` are and `R` inverts `H₀` on `V K` inside `Kᗮ`. -/
theorem isSymmetric_effective [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric) (hR : ∀ x ∈ K, H₀ (R (V x)) = V x) :
    (effective K V R).IsSymmetric := by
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

/-- `H_eff` restricted to `K` is symmetric. -/
theorem isSymmetric_effectiveOn [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric) (hR : ∀ x ∈ K, H₀ (R (V x)) = V x) :
    (effectiveOn K V R).IsSymmetric :=
  (isSymmetric_effective hH₀ hV hR).restrict_invariant _

/-- The estimates behind the bounds on an eigenvector `ψ` of `H₀ + V`: with `φ = P ψ`,
`φ ≠ 0`, and there are `ρ = ‖R V φ‖`, `η = ‖(1 - P) ψ + R V φ‖` with `Δ ρ ≤ v ‖φ‖`,
`(Δ - ‖z‖ - v) η ≤ (‖z‖ + v) ρ`, `‖z φ - H_eff φ‖ ≤ v η` and `‖H_eff φ‖ ≤ v ρ`. -/
private theorem estimates [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {Δ v : ℝ}
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {z : ℂ}
    {ψ : E} (hψ0 : ψ ≠ 0) (hψ : (H₀ + V) ψ = z • ψ) (hlt : ‖z‖ + v < Δ) :
    K.starProjection ψ ≠ 0 ∧ ∃ ρ η : ℝ, 0 ≤ ρ ∧ 0 ≤ η ∧ Δ * ρ ≤ v * ‖K.starProjection ψ‖ ∧
      (Δ - ‖z‖ - v) * η ≤ (‖z‖ + v) * ρ ∧
      ‖z • K.starProjection ψ - effective K V R (K.starProjection ψ)‖ ≤ v * η ∧
      ‖effective K V R (K.starProjection ψ)‖ ≤ v * ρ := by
  set φ := K.starProjection ψ
  set χ := ψ - φ
  have hφ : φ ∈ K := K.starProjection_apply_mem ψ
  have hχ : χ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal ψ
  have hψ' : H₀ (φ + χ) + V (φ + χ) = z • (φ + χ) := by
    rw [add_sub_cancel]
    exact hψ
  set χ₀ := -R (V φ)
  have hχ₀ : χ₀ ∈ Kᗮ := Submodule.neg_mem _ (hR φ hφ).1
  have h₀ : H₀ χ₀ = -V φ := by rw [map_neg, (hR φ hφ).2]
  have heff : effective K V R φ = K.starProjection (V χ₀) := by
    rw [effective_apply, Submodule.starProjection_eq_self_iff.mpr hφ, map_neg, map_neg]
  have hρ : Δ * ‖χ₀‖ ≤ v * ‖φ‖ := by
    have := mul_norm_le_norm_apply hgap hχ₀
    rw [h₀] at this
    exact this.trans ((norm_neg _).trans_le (hv φ))
  have hη := sub_mul_norm_sub_le hK hgap hv0 hv hφ hχ hχ₀ h₀ hψ'
  refine ⟨?_, ‖χ₀‖, ‖χ - χ₀‖, norm_nonneg _, norm_nonneg _, hρ, hη, ?_, ?_⟩
  · intro h0
    have hc0 : χ₀ = 0 := by
      change -R (V φ) = 0
      rw [h0, map_zero, map_zero, neg_zero]
    rw [hc0, norm_zero, mul_zero, sub_zero] at hη
    have hχ0 : χ = 0 := norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right hη (by linarith)) (norm_nonneg _))
    have hψχ : ψ = χ + φ := (sub_add_cancel ψ φ).symm
    exact hψ0 (by rw [hψχ, hχ0, h0, add_zero])
  · rw [heff]
    exact norm_smul_sub_starProjection_le hH₀ hK hv hφ hχ hχ₀ h₀ hψ'
  · rw [heff]
    exact (K.norm_starProjection_apply_le _).trans (hv _)

/-- **Feshbach–Schur bound for an eigenvector.** Let `K = ker H₀` with `H₀` symmetric and
`H₀ ≥ Δ` on `Kᗮ`, let `‖V x‖ ≤ v ‖x‖`, and let `R` invert `H₀` on `V K` with values in `Kᗮ`.
If `(H₀ + V) ψ = z ψ` with `ψ ≠ 0` and `‖z‖ + v < Δ`, then `φ = P ψ ≠ 0` and
`‖z φ - H_eff φ‖ ≤ v² (‖z‖ + v) / (Δ (Δ - ‖z‖ - v)) ‖φ‖`, with `H_eff = -P V R V P`.
Source: arXiv:1503.02312, lines 1749–1760; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem norm_smul_sub_effective_le [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {Δ v : ℝ}
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {z : ℂ}
    {ψ : E} (hψ0 : ψ ≠ 0) (hψ : (H₀ + V) ψ = z • ψ) (hlt : ‖z‖ + v < Δ) :
    K.starProjection ψ ≠ 0 ∧
      ‖z • K.starProjection ψ - effective K V R (K.starProjection ψ)‖ ≤
        v ^ 2 * (‖z‖ + v) / (Δ * (Δ - ‖z‖ - v)) * ‖K.starProjection ψ‖ := by
  obtain ⟨hφ0, ρ, η, hρ0, hη0, hρ, hη, hres, -⟩ :=
    estimates hH₀ hK hgap hv0 hv hR hψ0 hψ hlt
  refine ⟨hφ0, hres.trans ?_⟩
  have hD : 0 < Δ - ‖z‖ - v := by linarith
  have hΔ : 0 < Δ := by linarith [norm_nonneg z]
  rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hΔ hD)]
  have h1 : v * η * (Δ * (Δ - ‖z‖ - v)) ≤ v * ((‖z‖ + v) * ρ) * Δ := by
    have := mul_le_mul_of_nonneg_left hη (mul_nonneg hv0 hΔ.le)
    nlinarith
  have h2 : v * ((‖z‖ + v) * ρ) * Δ ≤ v ^ 2 * (‖z‖ + v) * ‖K.starProjection ψ‖ := by
    have := mul_le_mul_of_nonneg_left hρ (mul_nonneg hv0 (add_nonneg (norm_nonneg z) hv0))
    nlinarith
  linarith

/-- **Feshbach–Schur bound, third order**: under the hypotheses of
`LGT.Feshbach.norm_smul_sub_effective_le` with `4 v ≤ Δ` and `2 ‖z‖ ≤ Δ`,
`‖z φ - H_eff φ‖ ≤ 8 v³ / Δ² ‖φ‖` for `φ = P ψ ≠ 0`: the second-order effective Hamiltonian
reproduces the eigenvalue equation up to `O(‖V‖³ / Δ²)`. Source: arXiv:1503.02312,
lines 1749–1760 and 1815–1834; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem norm_smul_sub_effective_le_cube [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {z : ℂ} (hz : 2 * ‖z‖ ≤ Δ) {ψ : E}
    (hψ0 : ψ ≠ 0) (hψ : (H₀ + V) ψ = z • ψ) :
    K.starProjection ψ ≠ 0 ∧
      ‖z • K.starProjection ψ - effective K V R (K.starProjection ψ)‖ ≤
        8 * v ^ 3 / Δ ^ 2 * ‖K.starProjection ψ‖ := by
  have hlt : ‖z‖ + v < Δ := by linarith
  obtain ⟨hφ0, ρ, η, hρ0, hη0, hρ, hη, hres, hH⟩ :=
    estimates hH₀ hK hgap hv0 hv hR hψ0 hψ hlt
  refine ⟨hφ0, hres.trans ?_⟩
  set s := ‖K.starProjection ψ‖
  set a := ‖z‖
  have hs : 0 < s := norm_pos_iff.mpr hφ0
  have ha : 0 ≤ a := norm_nonneg z
  -- `a s ≤ v ρ + v η`
  have h3 : a * s ≤ v * ρ + v * η := by
    have := norm_sub_le (z • K.starProjection ψ) (effective K V R (K.starProjection ψ))
    have h := norm_le_insert' (z • K.starProjection ψ) (effective K V R (K.starProjection ψ))
    rw [norm_smul] at h
    linarith
  -- `Δ η ≤ 4 (a + v) ρ` and `Δ² η ≤ 4 (a + v) v s`
  have h4 : Δ * η ≤ 4 * ((a + v) * ρ) := by nlinarith
  have h5 : Δ ^ 2 * η ≤ 4 * (a + v) * (v * s) := by nlinarith
  -- `3 Δ a ≤ 2 Δ v`, so `a ≤ v`
  have h6 : Δ ^ 2 * (a * s) ≤ Δ * v ^ 2 * s + 4 * v ^ 2 * (a + v) * s := by
    have h6a := mul_le_mul_of_nonneg_left h3 (sq_nonneg Δ)
    have h6b := mul_le_mul_of_nonneg_left hρ (mul_nonneg hΔ.le hv0)
    have h6c := mul_le_mul_of_nonneg_left h5 hv0
    nlinarith
  have h7 : Δ ^ 2 * a ≤ Δ * v ^ 2 + 4 * v ^ 2 * (a + v) := by
    have : (Δ ^ 2 * a) * s ≤ (Δ * v ^ 2 + 4 * v ^ 2 * (a + v)) * s := by nlinarith
    exact le_of_mul_le_mul_right this hs
  have h8 : a ≤ v := by
    have e0 : 16 * v ^ 2 ≤ Δ ^ 2 := by nlinarith
    have e1 : 4 * v ^ 2 * a ≤ Δ ^ 2 * a / 4 := by nlinarith
    have e2 : 4 * v ^ 3 ≤ Δ * v ^ 2 := by nlinarith
    have e3 : Δ * (3 * Δ * a) ≤ Δ * (8 * v ^ 2) := by nlinarith
    have e4 := le_of_mul_le_mul_left e3 hΔ
    have e5 : Δ * (3 * a) ≤ Δ * (2 * v) := by nlinarith
    have e6 := le_of_mul_le_mul_left e5 hΔ
    linarith
  have h9 : Δ ^ 2 * η ≤ 8 * v ^ 2 * s := by
    have : 4 * (a + v) * (v * s) ≤ 4 * (2 * v) * (v * s) := by
      have := mul_nonneg hv0 hs.le
      nlinarith
    nlinarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h9 hv0
  nlinarith

/-- **An approximate eigenvalue of a symmetric operator is close to an eigenvalue**: on a
finite-dimensional space, if `‖T φ - z φ‖ ≤ ε ‖φ‖` with `φ ≠ 0`, then `T` has an eigenvalue `μ`
with `|z - μ| ≤ ε`. The proof expands `φ` in an orthonormal eigenbasis of `T` (the standard
residual bound `dist(z, spec T) ≤ ‖(T - z) φ‖ / ‖φ‖` for self-adjoint `T`). -/
theorem exists_hasEigenvalue_abs_sub_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {T : F →ₗ[ℂ] F} (hT : T.IsSymmetric)
    {z ε : ℝ} {φ : F} (hφ : φ ≠ 0) (h : ‖T φ - (z : ℂ) • φ‖ ≤ ε * ‖φ‖) :
    ∃ μ : ℝ, HasEigenvalue T μ ∧ |z - μ| ≤ ε := by
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank ℂ F = n := ⟨_, rfl⟩
  set b := hT.eigenvectorBasis hn
  set μ := hT.eigenvalues hn
  have hnorm : ∀ x : F, ‖x‖ ^ 2 = ∑ i, ‖b.repr x i‖ ^ 2 := fun x ↦ by
    rw [← b.repr.norm_map x, EuclideanSpace.norm_sq_eq]
  have hres : ∀ i, b.repr (T φ - (z : ℂ) • φ) i = ((μ i - z : ℝ) : ℂ) * b.repr φ i := by
    intro i
    rw [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, hT.eigenvectorBasis_apply_self_apply,
      smul_eq_mul]
    simp only [b, μ, RCLike.ofReal_eq_complex_ofReal]
    push_cast
    ring
  obtain ⟨i₀, -, hi₀⟩ : ∃ i₀ ∈ Finset.univ, ∀ i ∈ Finset.univ, |z - μ i₀| ≤ |z - μ i| := by
    refine Finset.exists_min_image _ _ ?_
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hφ
    rw [← norm_eq_zero, ← sq_eq_zero_iff, hnorm, hne, Finset.sum_empty]
  refine ⟨μ i₀, hT.hasEigenvalue_eigenvalues hn i₀, ?_⟩
  have hlow : |z - μ i₀| ^ 2 * ‖φ‖ ^ 2 ≤ ‖T φ - (z : ℂ) • φ‖ ^ 2 := by
    rw [hnorm φ, hnorm (T φ - (z : ℂ) • φ), Finset.mul_sum]
    gcongr with i
    rw [hres, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm (μ i) z]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) (hi₀ i (Finset.mem_univ _)) 2) (sq_nonneg _)
  have hpos : 0 < ‖φ‖ := norm_pos_iff.mpr hφ
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) hpos
  have h2 : |z - μ i₀| ^ 2 * ‖φ‖ ^ 2 ≤ ε ^ 2 * ‖φ‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith
  have h3 := le_of_mul_le_mul_right h2 (by positivity)
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) hε two_ne_zero).mp h3

/-- **Eigenvalues of `H` near `0` are within `O(‖V‖³ / Δ²)` of the spectrum of the
second-order effective Hamiltonian.** On a finite-dimensional complex inner product space, let
`H₀` be symmetric with kernel `K` and `H₀ ≥ Δ > 0` on `Kᗮ`, let `V` be symmetric with
`‖V x‖ ≤ v ‖x‖` and `4 v ≤ Δ`, and let `R` invert `H₀` on `V K` with values in `Kᗮ`. Then
every eigenvalue `e` of `H₀ + V` with `2 |e| ≤ Δ` lies within `8 v³ / Δ²` of an eigenvalue of
`H_eff = -P V R V P` on `K`. Source: the second-order effective Hamiltonian of
arXiv:1503.02312, lines 1749–1760 and 1815–1834; Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_effectiveOn [FiniteDimensional ℂ E] {H₀ V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x) {e : ℝ} (he : 2 * |e| ≤ Δ) {ψ : E}
    (hψ0 : ψ ≠ 0) (hψ : (H₀ + V) ψ = (e : ℂ) • ψ) :
    ∃ μ : ℝ, HasEigenvalue (effectiveOn K V R) μ ∧ |e - μ| ≤ 8 * v ^ 3 / Δ ^ 2 := by
  have hz : 2 * ‖(e : ℂ)‖ ≤ Δ := by rwa [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨hφ0, hres⟩ :=
    norm_smul_sub_effective_le_cube hH₀ hK hΔ hgap hv0 hv hv4 hR hz hψ0 hψ
  set φ : K := ⟨K.starProjection ψ, K.starProjection_apply_mem ψ⟩
  have hφ : φ ≠ 0 := fun h ↦ hφ0 (congrArg Subtype.val h)
  refine exists_hasEigenvalue_abs_sub_le (isSymmetric_effectiveOn hH₀ hV fun x hx ↦ (hR x hx).2)
    hφ ?_
  rw [← norm_neg, neg_sub]
  exact hres

end Feshbach

end LGT
