/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.FeshbachFourth

/-!
# Fourth-order perturbation theory with a term commuting with the unperturbed part

In the setting of `LGT.FeshbachFourth` (a symmetric `H₀` with kernel `K`, the gap `H₀ ≥ Δ` on
`Kᗮ`, a symmetric `V` with `‖V‖ ≤ v`, the reduced resolvent `R`, and the first and third orders
vanishing, `P V P = 0` and `P V R V R V P = 0`), add a symmetric operator `D` commuting with
`H₀`, with `‖D‖ ≤ d`. Then `D` commutes with the orthogonal projection `P` onto `K` and with `R`
(`LGT.Feshbach.starProjection_apply_of_commute`, `LGT.Feshbach.resolvent_apply_of_commute`), but
not with `V`; let `‖D V - V D‖ ≤ c`. The effective Hamiltonian of `H = H₀ + D + V` on `K` is

  `P D P + H_eff`, `H_eff = B + C - ½ (A B + B A)` (`LGT.Feshbach.fourthOrder`),

the first order of `D` plus the fourth-order effective Hamiltonian of `V` alone, with the
resolvent of `H₀` alone. If `H ψ = z ψ` with `ψ ≠ 0`, `2 |z| ≤ Δ` and `4 (v + d) ≤ Δ`, the
dressed vector `φ' = P ψ + ½ A P ψ` satisfies

  `‖(P D P + H_eff) φ' - z φ'‖ ≤ (32 v² (v + d)³ / Δ⁴ + 4 c v / Δ²) ‖φ'‖`,

so every eigenvalue of `H` with `2 |e| ≤ Δ` lies within `32 v² (v + d)³ / Δ⁴ + 4 c v / Δ²` of an
eigenvalue of `P D P + H_eff` on `K`. For `D = 0` this is the bound `32 v⁵ / Δ⁴` of
`LGT.Feshbach.exists_hasEigenvalue_fourthOrderOn`.

The mixed terms of `D` and `V` of the Schrieffer–Wolff series, which a perturbative treatment of
`D` produces at orders three and four (`P V R D R V P - ½ {A, P D P}`, and the renormalization
`P V R D R D R V P - …`), are not computed: they are differences of a term and its reordering,
hence commutators `[D, V]`, and enter the error through `c v / Δ²`. The error depends on `D`
through `c` and, at relative order `d / Δ` of the connected fourth order, through `d`.

The residual bound is `LGT.Feshbach.norm_fourthOrder_add_sub_smul_le`; its hypotheses are that `D`
commutes with `P` and `R`, which this file derives from `[D, H₀] = 0`.

This file states no gauge theory, and belongs in QICLean (`QICLean/Spectral/Perturbation/`). It
is stated here while its interface is settled against its one application, the electric term of
the loop method in `LGTLean.Examples.LoopMethodElectric`, and moves with the next QICLean pin,
together with `LGT.Feshbach`.

Source: the loop method with the electric term, Zohar, Cirac and Reznik, Phys. Rev. A 88,
023617 (2013), arXiv:1303.5040v3, lines 1075–1139 (`H₁ = H_E + H_int` with `H_E` the electric
energy, the first order `P₀ H₁ P₀ = H_E`, the third-order and renormalization terms of `H_E`);
the fourth-order Schrieffer–Wolff effective Hamiltonian, Bravyi, DiVincenzo and Loss, Ann.
Phys. 326 (2011) 2793, arXiv:1105.0675.

## Main results

* `LGT.Feshbach.apply_mem_of_commute`, `LGT.Feshbach.starProjection_apply_of_commute`,
  `LGT.Feshbach.resolvent_apply_of_commute` — an operator commuting with `H₀` preserves `K`
  and commutes with `P` and `R`.
* `LGT.Feshbach.norm_commutator_apply_le` — `‖D V - V D‖ ≤ 2 d v`.
* `LGT.Feshbach.isSymmetric_fourthOrder_add` — `H_eff + D` is symmetric.
* `LGT.Feshbach.exists_hasEigenvalue_fourthOrder_add` — every eigenvalue of `H₀ + D + V` with
  `2 |e| ≤ Δ` is within `32 v² (v + d)³ / Δ⁴ + 4 c v / Δ²` of an eigenvalue of `P D P + H_eff`.
-/

namespace LGT

namespace Feshbach

open Module.End

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}

/-! ### Operators commuting with `H₀` -/

section Commuting

variable [K.HasOrthogonalProjection] {H₀ D R : E →ₗ[ℂ] E}

/-- **An operator commuting with `H₀` preserves `K = ker H₀`**: under the gap, the kernel of
`H₀` is exactly `K`. -/
theorem apply_mem_of_commute (hK : ∀ x ∈ K, H₀ x = 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hDH : ∀ x, D (H₀ x) = H₀ (D x))
    {x : E} (hx : x ∈ K) : D x ∈ K := by
  have hy : H₀ (D x) = 0 := by rw [← hDH, hK x hx, map_zero]
  have h := mul_norm_le_norm_apply hgap (K.sub_starProjection_mem_orthogonal (D x))
  rw [map_sub, hy, hK _ (K.starProjection_apply_mem _), sub_zero, norm_zero] at h
  have h0 : ‖D x - K.starProjection (D x)‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (D x - K.starProjection (D x))]) (norm_nonneg _)
  rw [norm_eq_zero, sub_eq_zero] at h0
  rw [h0]
  exact K.starProjection_apply_mem _

/-- **A symmetric operator preserving `K` commutes with the orthogonal projection onto `K`.** -/
theorem starProjection_apply_of_commute (hD : D.IsSymmetric) (hDK : ∀ x ∈ K, D x ∈ K)
    (x : E) : D (K.starProjection x) = K.starProjection (D x) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hDK _ (K.starProjection_apply_mem x)) fun w hw ↦ ?_
  rw [← map_sub, hD, Submodule.inner_left_of_mem_orthogonal (hDK w hw)
    (K.sub_starProjection_mem_orthogonal x)]

/-- **A symmetric operator commuting with `H₀` commutes with the reduced resolvent.** -/
theorem resolvent_apply_of_commute (hK : ∀ x ∈ K, H₀ x = 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hD : D.IsSymmetric)
    (hDH : ∀ x, D (H₀ x) = H₀ (D x))
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) (x : E) :
    D (R x) = R (D x) := by
  have hDK : ∀ y ∈ K, D y ∈ K := fun y hy ↦ apply_mem_of_commute hK hΔ hgap hDH hy
  symm
  refine resolvent_apply_eq hΔ hgap hR ?_ ?_
  · rw [Submodule.mem_orthogonal]
    intro u hu
    rw [← hD, Submodule.inner_right_of_mem_orthogonal (hDK u hu) (hR x).1]
  · rw [← hDH, (hR x).2, map_sub, starProjection_apply_of_commute hD hDK]

end Commuting

/-- **The commutator bound from the norms**: `‖D V x - V D x‖ ≤ 2 d v ‖x‖`. -/
theorem norm_commutator_apply_le {D V : E →ₗ[ℂ] E} {d v : ℝ} (hd0 : 0 ≤ d)
    (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (x : E) :
    ‖D (V x) - V (D x)‖ ≤ 2 * d * v * ‖x‖ := by
  refine (norm_sub_le_of_le (norm_apply_le_mul hd hd0 (hv x))
    (norm_apply_le_mul hv hv0 (hd x))).trans_eq ?_
  ring

/-- **`H_eff + D` is symmetric** when `H₀`, `V` and `D` are, `R` is the reduced resolvent and
`P V P = 0`. -/
theorem isSymmetric_fourthOrder_add [K.HasOrthogonalProjection] {H₀ D V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric) (hD : D.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0) : (fourthOrder K V R + D).IsSymmetric :=
  (isSymmetric_fourthOrder hH₀ hV hR h1).add hD

/-- **Eigenvalues of `H₀ + D + V` near `0` are within `O(v² (v + d)³ / Δ⁴ + c v / Δ²)` of the
spectrum of `H_eff + D` on `K`.** On a finite-dimensional complex inner product space, let `H₀`
be symmetric with kernel `K` and `H₀ ≥ Δ > 0` on `Kᗮ`, let `V` be symmetric with
`‖V x‖ ≤ v ‖x‖`, let `R` be the reduced resolvent, and let `P V P = 0` and `P V R V R V P = 0`.
Let `D` be symmetric and commute with `H₀`, with `‖D x‖ ≤ d ‖x‖`, `‖D V x - V D x‖ ≤ c ‖x‖`
and `4 (v + d) ≤ Δ`, and let `T` act on `K` as `H_eff + D`, `H_eff` the fourth-order effective
Hamiltonian of `V` (`LGT.Feshbach.fourthOrder`). Then every eigenvalue `e` of `H₀ + D + V` with
`2 |e| ≤ Δ` lies within `32 v² (v + d)³ / Δ⁴ + 4 c v / Δ²` of an eigenvalue of `T`. Source:
arXiv:1303.5040v3, lines 1075–1139 (the loop method with the electric term `H_E`, which
commutes with the constraint `H_C`; the first order `P₀ H₁ P₀ = H_E`); Bravyi–DiVincenzo–Loss,
arXiv:1105.0675. -/
theorem exists_hasEigenvalue_fourthOrder_add [FiniteDimensional ℂ E] {H₀ D V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {Δ v d c : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hD : D.IsSymmetric) (hDH : ∀ x, D (H₀ x) = H₀ (D x))
    (hd0 : 0 ≤ d) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖) (hc : ∀ x, ‖D (V x) - V (D x)‖ ≤ c * ‖x‖)
    (hvd : 4 * (v + d) ≤ Δ) (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0) {T : K →ₗ[ℂ] K}
    (hT : T.IsSymmetric) (hTφ : ∀ φ : K, (T φ : E) = fourthOrder K V R φ + D φ) {e : ℝ}
    (he : 2 * |e| ≤ Δ) {ψ : E} (hψ0 : ψ ≠ 0) (hψ : (H₀ + D + V) ψ = (e : ℂ) • ψ) :
    ∃ μ : ℝ, HasEigenvalue T μ ∧
      |e - μ| ≤ 32 * v ^ 2 * (v + d) ^ 3 / Δ ^ 4 + 4 * c * v / Δ ^ 2 := by
  have hz : 2 * ‖(e : ℂ)‖ ≤ Δ := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hDK : ∀ x ∈ K, D x ∈ K := fun x hx ↦ apply_mem_of_commute hK hΔ hgap hDH hx
  obtain ⟨hφ0, hres⟩ := norm_fourthOrder_add_sub_smul_le hH₀ hK hΔ hgap hv0 hv hd0 hd hc hvd hR
    (starProjection_apply_of_commute hD hDK) (resolvent_apply_of_commute hK hΔ hgap hD hDH hR)
    h1 h3 hz hψ0 hψ
  set φ : K := ⟨_, dressed_mem V R (K.starProjection_apply_mem ψ)⟩
  have hφ : φ ≠ 0 := fun h ↦ hφ0 (congrArg Subtype.val h)
  refine exists_hasEigenvalue_abs_sub_le hT hφ ?_
  have e1 : ‖T φ - (e : ℂ) • φ‖ = ‖fourthOrder K V R φ + D φ - (e : ℂ) • (φ : E)‖ := by
    rw [← Submodule.norm_coe, Submodule.coe_sub, Submodule.coe_smul, hTφ]
  rw [e1, ← Submodule.norm_coe]
  exact hres

end Feshbach

end LGT
