/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.Feshbach

/-!
# Fourth-order perturbation theory with an error bound

In the setting of `LGT.Feshbach` (a symmetric `H₀` with kernel `K`, the gap `H₀ ≥ Δ` on `Kᗮ`,
`‖V x‖ ≤ v ‖x‖` with `4 v ≤ Δ`), let `R` be the reduced resolvent of `H₀`: `R x ∈ Kᗮ` and
`H₀ R x = x - P x` for every `x`, with `P` the orthogonal projection onto `K`. Assume that the
first and the third order vanish, `P V P = 0` and `P V R V R V P = 0`, as they do when a parity
commuting with `H₀` and anticommuting with `V` is `+1` on `K` (`LGT.ParityOrders`). The
fourth-order effective Hamiltonian of Schrieffer–Wolff perturbation theory is
`H_eff = -P V R V P - P V R V R V R V P + ½ (A · P V R V P + P V R V P · A)`, with
`A = P V R² V P` the norm of the first-order admixture `R V P`; in terms of the second-order term
`B = -P V R V P` and the connected fourth-order term `C = -P V R V R V R V P` it is
`H_eff = B + C - ½ (A B + B A)`.

The result: if `H ψ = z ψ` with `ψ ≠ 0` and `2 |z| ≤ Δ`, then `φ = P ψ ≠ 0` and the dressed
vector `φ' = φ + ½ A φ` satisfies `‖H_eff φ' - z φ'‖ ≤ 32 v⁵ / Δ⁴ ‖φ'‖`. In finite dimension,
every eigenvalue `e` of a symmetric `H` with `2 |e| ≤ Δ` lies within `32 v⁵ / Δ⁴` of an
eigenvalue of `H_eff` on `K`.

The proof follows the Feshbach–Schur map without inverting `H - z` on `Kᗮ`. With
`T y = R (V - z) y`, the component `χ` of `ψ` along `Kᗮ` is compared with the truncated Neumann
series `-ξ + T ξ - T² ξ`, `ξ = R V φ`; the gap gives `‖χ + ξ - T ξ + T² ξ‖ = O(v⁴ / Δ⁴) ‖φ‖`.
The component along `K` then reads `z φ = B φ + C φ - z A φ + O(v⁵ / Δ⁴) ‖φ‖`, the third-order
term `P V R V R V P` having dropped out. The energy-dependent term `-z A φ` is replaced by
`-A B φ` with the second-order bound `z φ = B φ + O(v³ / Δ²)` of `LGT.Feshbach`, and the dressing
`φ' = (1 + ½ A) φ` symmetrizes `B + C - A B` into `H_eff` up to `O(v⁶ / Δ⁵)`.

The converse direction, with multiplicities, and the error `O(v⁶ / Δ⁵)` when the words of order
five vanish, are in `LGT.Feshbach` (`Reduction/FeshbachFourthConverse.lean`), by a min–max
argument.

This file states no gauge theory, and belongs in QICLean (`QICLean/Spectral/Perturbation/`). It
is stated here while its interface is settled against its one application, the loop method of
`LGT.LoopMethodBound`, and moves with the next QICLean pin, together with `LGT.Feshbach`.

Source: the plaquette interaction of the loop method as a fourth-order process, Zohar, Cirac
and Reznik, arXiv:1503.02312, lines 2367–2379 ("these interactions are obtained as fourth-order
processes … the perturbative series … contains only even orders"); the fourth-order
Schrieffer–Wolff effective Hamiltonian, Bravyi, DiVincenzo and Loss, Ann. Phys. 326 (2011) 2793,
arXiv:1105.0675 (the terms of order four of the series of the effective Hamiltonian, with
`P V P = 0`).

## Main definitions

* `LGT.Feshbach.admixture` — `A = P V R² V P`.
* `LGT.Feshbach.connectedFourth` — `C = -P V R V R V R V P`.
* `LGT.Feshbach.fourthOrder` — `H_eff = B + C - ½ (A B + B A)`.
* `LGT.Feshbach.fourthOrderOn` — its restriction to `K`.
* `LGT.Feshbach.dressed` — `φ + ½ A φ`.

## Main results

* `LGT.Feshbach.isSymmetric_resolvent` — the reduced resolvent is symmetric.
* `LGT.Feshbach.isSymmetric_fourthOrder` — `H_eff` is symmetric.
* `LGT.Feshbach.norm_fourthOrder_sub_smul_le` — the residual bound for the dressed vector.
* `LGT.Feshbach.exists_hasEigenvalue_fourthOrderOn` — every eigenvalue of `H` with
  `2 |e| ≤ Δ` is within `32 v⁵ / Δ⁴` of an eigenvalue of `H_eff` on `K`.
-/

namespace LGT

namespace Feshbach

open Module.End

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {K : Submodule ℂ E}

/-- **The norm of the first-order admixture** `A = P V R² V P`: for `φ ∈ K`,
`⟨φ, A φ⟩ = ‖R V φ‖²`. It enters the fourth-order effective Hamiltonian through the
normalization of the low-energy eigenvectors. Bravyi–DiVincenzo–Loss, arXiv:1105.0675
(fourth order). -/
noncomputable def admixture (K : Submodule ℂ E) [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) :
    E →ₗ[ℂ] E :=
  (K.starProjection : E →ₗ[ℂ] E) ∘ₗ V ∘ₗ R ∘ₗ R ∘ₗ V ∘ₗ (K.starProjection : E →ₗ[ℂ] E)

theorem admixture_apply [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) (x : E) :
    admixture K V R x = K.starProjection (V (R (R (V (K.starProjection x))))) :=
  rfl

/-- **The connected fourth-order term** `C = -P V R V R V R V P`: four virtual transitions
returning to `K` only at the end. In the loop method it contains the plaquette, a virtual hop of
the ancilla around the plaquette. Source: arXiv:1503.02312, lines 2367–2379;
Bravyi–DiVincenzo–Loss, arXiv:1105.0675 (fourth order). -/
noncomputable def connectedFourth (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (V R : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  -((K.starProjection : E →ₗ[ℂ] E) ∘ₗ V ∘ₗ R ∘ₗ V ∘ₗ R ∘ₗ V ∘ₗ R ∘ₗ V ∘ₗ
    (K.starProjection : E →ₗ[ℂ] E))

theorem connectedFourth_apply [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) (x : E) :
    connectedFourth K V R x =
      -K.starProjection (V (R (V (R (V (R (V (K.starProjection x)))))))) :=
  rfl

/-- **The fourth-order effective Hamiltonian** `H_eff = B + C - ½ (A B + B A)`, with
`B = -P V R V P`, `C = -P V R V R V R V P` and `A = P V R² V P`: the Schrieffer–Wolff effective
Hamiltonian up to fourth order when the first and third orders vanish. Source: arXiv:1503.02312,
lines 2367–2379 (the plaquette at fourth order); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
noncomputable def fourthOrder (K : Submodule ℂ E) [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) :
    E →ₗ[ℂ] E :=
  effective K V R + connectedFourth K V R -
    (2⁻¹ : ℂ) • (admixture K V R ∘ₗ effective K V R + effective K V R ∘ₗ admixture K V R)

theorem fourthOrder_apply [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) (x : E) :
    fourthOrder K V R x = effective K V R x + connectedFourth K V R x -
      (2⁻¹ : ℂ) • (admixture K V R (effective K V R x) + effective K V R (admixture K V R x)) :=
  rfl

/-- `H_eff` takes values in `K`. -/
theorem fourthOrder_apply_mem [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) (x : E) :
    fourthOrder K V R x ∈ K := by
  rw [fourthOrder_apply]
  refine K.sub_mem (K.add_mem (effective_apply_mem V R x) ?_) (K.smul_mem _ (K.add_mem ?_ ?_))
  · exact K.neg_mem (K.starProjection_apply_mem _)
  · exact K.starProjection_apply_mem _
  · exact effective_apply_mem V R _

/-- `H_eff` restricted to `K`. -/
noncomputable def fourthOrderOn (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (V R : E →ₗ[ℂ] E) : K →ₗ[ℂ] K :=
  (fourthOrder K V R).restrict fun x _ ↦ fourthOrder_apply_mem V R x

/-- **The dressed low-energy vector** `φ + ½ A φ`: the similarity `1 + ½ A` carries the
nonsymmetric energy-independent operator `B + C - A B` into `H_eff` up to `O(v⁶ / Δ⁵)`.
Bravyi–DiVincenzo–Loss, arXiv:1105.0675 (the unitary of the Schrieffer–Wolff transformation
restricted to `K`). -/
noncomputable def dressed (K : Submodule ℂ E) [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E)
    (φ : E) : E :=
  φ + (2⁻¹ : ℂ) • admixture K V R φ

/-- **The reduced resolvent is symmetric**: if `H₀` is symmetric, `R x ∈ Kᗮ` and
`H₀ R x = x - P x` for every `x`, then `R` is symmetric. -/
theorem isSymmetric_resolvent [K.HasOrthogonalProjection] {H₀ R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) :
    R.IsSymmetric := by
  intro x y
  have hy : ⟪R x, y⟫_ℂ = ⟪R x, y - K.starProjection y⟫_ℂ := by
    rw [inner_sub_right, Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem y)
      (hR x).1, sub_zero]
  have hx : ⟪x, R y⟫_ℂ = ⟪x - K.starProjection x, R y⟫_ℂ := by
    rw [inner_sub_left, Submodule.inner_right_of_mem_orthogonal (K.starProjection_apply_mem x)
      (hR y).1, sub_zero]
  rw [hy, hx, ← (hR y).2, ← (hR x).2, hH₀]

/-- `‖R x‖ ≤ ‖x‖ / Δ` for the reduced resolvent. -/
theorem norm_resolvent_apply_le [K.HasOrthogonalProjection] {H₀ R : E →ₗ[ℂ] E} {Δ : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) (x : E) :
    ‖R x‖ ≤ Δ⁻¹ * ‖x‖ := by
  have h := mul_norm_le_norm_apply hgap (hR x).1
  have hq : ‖x - K.starProjection x‖ ≤ ‖x‖ := by
    have : Kᗮ.starProjection x = x - K.starProjection x := by
      rw [Submodule.starProjection_orthogonal]
      rfl
    rw [← this]
    exact Kᗮ.norm_starProjection_apply_le x
  rw [(hR x).2] at h
  rw [inv_mul_eq_div, le_div_iff₀ hΔ, mul_comm]
  exact h.trans hq

omit [InnerProductSpace ℂ E] in
/-- A composition step of operator bounds. -/
private theorem norm_le_chain {f : E → E} {c : ℝ} (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) (hc : 0 ≤ c)
    {x : E} {b : ℝ} (hx : ‖x‖ ≤ b) : ‖f x‖ ≤ c * b :=
  (hf x).trans (mul_le_mul_of_nonneg_left hx hc)

section Bounds

variable [K.HasOrthogonalProjection] {V R : E →ₗ[ℂ] E} {v r : ℝ}

private theorem norm_starProjection_le' (x : E) : ‖K.starProjection x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  exact K.norm_starProjection_apply_le x

/-- `‖B x‖ ≤ v² / Δ ‖x‖`, written with `r = 1 / Δ`. -/
theorem norm_effective_apply_le (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r)
    (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (x : E) :
    ‖effective K V R x‖ ≤ v * (v * r) * ‖x‖ := by
  rw [effective_apply, norm_neg]
  refine (norm_le_chain norm_starProjection_le' zero_le_one (norm_le_chain hv hv0
    (norm_le_chain hRb hr (norm_le_chain hv hv0 (norm_le_chain norm_starProjection_le'
    zero_le_one le_rfl))))).trans_eq ?_
  ring

/-- `‖A x‖ ≤ v² / Δ² ‖x‖`, written with `r = 1 / Δ`. -/
theorem norm_admixture_apply_le (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r)
    (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (x : E) :
    ‖admixture K V R x‖ ≤ (v * r) ^ 2 * ‖x‖ := by
  rw [admixture_apply]
  refine (norm_le_chain norm_starProjection_le' zero_le_one (norm_le_chain hv hv0
    (norm_le_chain hRb hr (norm_le_chain hRb hr (norm_le_chain hv hv0
    (norm_le_chain norm_starProjection_le' zero_le_one le_rfl)))))).trans_eq ?_
  ring

/-- `‖C x‖ ≤ v⁴ / Δ³ ‖x‖`, written with `r = 1 / Δ`. -/
theorem norm_connectedFourth_apply_le (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r)
    (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (x : E) :
    ‖connectedFourth K V R x‖ ≤ v * (v * r) ^ 3 * ‖x‖ := by
  rw [connectedFourth_apply, norm_neg]
  refine (norm_le_chain norm_starProjection_le' zero_le_one (norm_le_chain hv hv0
    (norm_le_chain hRb hr (norm_le_chain hv hv0 (norm_le_chain hRb hr (norm_le_chain hv hv0
    (norm_le_chain hRb hr (norm_le_chain hv hv0
    (norm_le_chain norm_starProjection_le' zero_le_one le_rfl))))))))).trans_eq ?_
  ring

end Bounds

/-- **The truncated Neumann series of the Feshbach–Schur map.** For an eigenvector
`ψ = φ + χ` of `H₀ + V` with eigenvalue `z`, `φ ∈ K`, `χ ∈ Kᗮ`, under `P V P = 0` and with
`ξ = R V φ`, `τ₁ = R V ξ - z R ξ`, `τ₂ = R V τ₁ - z R τ₁` and `η = χ + ξ - τ₁ + τ₂`,
`H₀ η = z φ + z η - V η + P V ξ - P V τ₁ + (V τ₂ - z τ₂)`. Bravyi–DiVincenzo–Loss,
arXiv:1105.0675 (the Feshbach–Schur map, expanded to fourth order). -/
private theorem apply_eta_eq [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E}
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) {z : ℂ} {φ χ ξ τ₁ τ₂ : E}
    (hφ0 : H₀ φ = 0) (h1φ : K.starProjection (V φ) = 0)
    (hψ : H₀ (φ + χ) + V (φ + χ) = z • (φ + χ)) (hξ : ξ = R (V φ))
    (hτ₁ : τ₁ = R (V ξ) - z • R ξ) (hτ₂ : τ₂ = R (V τ₁) - z • R τ₁) :
    H₀ (χ + ξ - τ₁ + τ₂) = z • φ + z • (χ + ξ - τ₁ + τ₂) - V (χ + ξ - τ₁ + τ₂) +
      K.starProjection (V ξ) - K.starProjection (V τ₁) + (V τ₂ - z • τ₂) := by
  have hP0 : ∀ x, K.starProjection (R x) = 0 := fun x ↦
    (K.starProjection_apply_eq_zero_iff).mpr (hR x).1
  have hHξ : H₀ ξ = V φ := by rw [hξ, (hR _).2, h1φ, sub_zero]
  have hPξ : K.starProjection ξ = 0 := by rw [hξ, hP0]
  have hHτ₁ : H₀ τ₁ = V ξ - K.starProjection (V ξ) - z • ξ := by
    rw [hτ₁, map_sub, map_smul, (hR _).2, (hR _).2, hPξ, sub_zero]
  have hPτ₁ : K.starProjection τ₁ = 0 := by
    rw [hτ₁, map_sub, map_smul, hP0, hP0, smul_zero, sub_zero]
  have hHτ₂ : H₀ τ₂ = V τ₁ - K.starProjection (V τ₁) - z • τ₁ := by
    rw [hτ₂, map_sub, map_smul, (hR _).2, (hR _).2, hPτ₁, sub_zero]
  rw [map_add, map_add, hφ0, zero_add] at hψ
  simp only [map_add, map_sub, hHξ, hHτ₁, hHτ₂]
  linear_combination (norm := module) hψ

set_option linter.longDeclaration false in
/-- **Fourth-order Feshbach–Schur bound for an eigenvector.** Let `K = ker H₀` with `H₀`
symmetric and `H₀ ≥ Δ > 0` on `Kᗮ`, let `‖V x‖ ≤ v ‖x‖` with `4 v ≤ Δ`, let `R` be the reduced
resolvent (`R x ∈ Kᗮ`, `H₀ R x = x - P x`), and let the first and third orders vanish,
`P V P = 0` and `P V R V R V P = 0`. If `(H₀ + V) ψ = z ψ` with `ψ ≠ 0` and `2 ‖z‖ ≤ Δ`, the
dressed vector `φ' = P ψ + ½ A P ψ` is nonzero and `‖H_eff φ' - z φ'‖ ≤ 32 v⁵ / Δ⁴ ‖φ'‖`, with
`H_eff` the fourth-order effective Hamiltonian. Source: arXiv:1503.02312, lines 2367–2379 (the
plaquette as a fourth-order process, odd orders vanishing); Bravyi–DiVincenzo–Loss,
arXiv:1105.0675 (the Schrieffer–Wolff series to fourth order). -/
theorem norm_fourthOrder_sub_smul_le [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0) {z : ℂ} (hz : 2 * ‖z‖ ≤ Δ)
    {ψ : E} (hψ0 : ψ ≠ 0) (hψ : (H₀ + V) ψ = z • ψ) :
    dressed K V R (K.starProjection ψ) ≠ 0 ∧
      ‖fourthOrder K V R (dressed K V R (K.starProjection ψ)) -
          z • dressed K V R (K.starProjection ψ)‖ ≤
        32 * v ^ 5 / Δ ^ 4 * ‖dressed K V R (K.starProjection ψ)‖ := by
  have hR' : ∀ x ∈ K, R (V x) ∈ Kᗮ ∧ H₀ (R (V x)) = V x := fun x hx ↦
    ⟨(hR _).1, by rw [(hR _).2, h1 x hx, sub_zero]⟩
  obtain ⟨hφ0, hε₂⟩ := norm_smul_sub_effective_le_cube hH₀ hK hΔ hgap hv0 hv hv4 hR' hz hψ0 hψ
  have hχ : ψ - K.starProjection ψ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal ψ
  have hφK : K.starProjection ψ ∈ K := K.starProjection_apply_mem ψ
  have hψ' : H₀ (K.starProjection ψ + (ψ - K.starProjection ψ)) +
      V (K.starProjection ψ + (ψ - K.starProjection ψ)) =
        z • (K.starProjection ψ + (ψ - K.starProjection ψ)) := by
    rw [add_sub_cancel]
    exact hψ
  generalize K.starProjection ψ = φ at hφ0 hε₂ hχ hφK hψ' ⊢
  generalize ψ - φ = χ at hχ hψ'
  have hPφ : K.starProjection φ = φ := Submodule.starProjection_eq_self_iff.mpr hφK
  have hPP : ∀ x, K.starProjection (K.starProjection x) = K.starProjection x := fun x ↦
    Submodule.starProjection_eq_self_iff.mpr (K.starProjection_apply_mem x)
  have hP0 : ∀ x, K.starProjection (R x) = 0 := fun x ↦
    (K.starProjection_apply_eq_zero_iff).mpr (hR x).1
  -- scalars: `r = 1 / Δ`, `w = v / Δ`, `b = |z| / Δ`
  set r := Δ⁻¹ with hrdef
  have hr : 0 ≤ r := inv_nonneg.mpr hΔ.le
  have hrΔ : r * Δ = 1 := inv_mul_cancel₀ hΔ.ne'
  have hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖ := norm_resolvent_apply_le hΔ hgap hR
  set w := v * r with hw
  have hw0 : 0 ≤ w := mul_nonneg hv0 hr
  have hw4 : 4 * w ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hv4 hr
    rw [← hrΔ, hw]
    linarith
  have hn : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
  have ha : 0 ≤ ‖z‖ := norm_nonneg z
  set b := ‖z‖ * r with hbdef
  have hb0 : 0 ≤ b := mul_nonneg ha hr
  have h8 : 8 * v ^ 3 / Δ ^ 2 = 8 * v * w ^ 2 := by
    rw [hw, hrdef]
    field_simp
  rw [h8] at hε₂
  have h32 : 32 * v ^ 5 / Δ ^ 4 = 32 * (v * w ^ 4) := by
    rw [hw, hrdef]
    field_simp
  rw [h32]
  clear_value r w b
  have hBb : ∀ x, ‖effective K V R x‖ ≤ v * w * ‖x‖ := fun x ↦
    (norm_effective_apply_le hv0 hv hr hRb x).trans_eq (by rw [hw])
  have hAb : ∀ x, ‖admixture K V R x‖ ≤ w ^ 2 * ‖x‖ := fun x ↦
    (norm_admixture_apply_le hv0 hv hr hRb x).trans_eq (by rw [hw])
  have hCb : ∀ x, ‖connectedFourth K V R x‖ ≤ v * w ^ 3 * ‖x‖ := fun x ↦
    (norm_connectedFourth_apply_le hv0 hv hr hRb x).trans_eq (by rw [hw])
  -- `|z| ≤ v w (8 w + 1)`, so `b ≤ 3 w²` and `b ≤ w`
  have hb3 : b ≤ 3 * w ^ 2 := by
    have h1' : ‖z‖ * ‖φ‖ ≤ 8 * v * w ^ 2 * ‖φ‖ + v * w * ‖φ‖ := by
      have := norm_sub_le (z • φ - effective K V R φ) (-effective K V R φ)
      rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_smul] at this
      linarith [hBb φ]
    have h2' : ‖z‖ ≤ 8 * v * w ^ 2 + v * w := by
      have : ‖z‖ * ‖φ‖ ≤ (8 * v * w ^ 2 + v * w) * ‖φ‖ := by linarith
      exact le_of_mul_le_mul_right this hn
    have h3' : b ≤ 8 * w ^ 3 + w ^ 2 := by
      have := mul_le_mul_of_nonneg_right h2' hr
      have e : (8 * v * w ^ 2 + v * w) * r = 8 * w ^ 3 + w ^ 2 := by rw [hw]; ring
      rw [e, ← hbdef] at this
      exact this
    nlinarith
  have hbw : b ≤ w := by nlinarith
  -- the operator `T y = R V y - z R y`
  have hT : ∀ y, ‖R (V y) - z • R y‖ ≤ (w + b) * ‖y‖ := by
    intro y
    have h1' := norm_sub_le (R (V y)) (z • R y)
    rw [norm_smul] at h1'
    have h2' := (hRb (V y)).trans (mul_le_mul_of_nonneg_left (hv y) hr)
    have h3' := mul_le_mul_of_nonneg_left (hRb y) ha
    have e : r * (v * ‖y‖) + ‖z‖ * (r * ‖y‖) = (w + b) * ‖y‖ := by rw [hw, hbdef]; ring
    linarith
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = R (V φ) := ⟨_, rfl⟩
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ, τ = R (V ξ) - z • R ξ := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ τ, τ = R (V τ₁) - z • R τ₁ := ⟨_, rfl⟩
  have hξb : ‖ξ‖ ≤ w * ‖φ‖ := by
    rw [hξ]
    refine ((hRb _).trans (mul_le_mul_of_nonneg_left (hv φ) hr)).trans_eq ?_
    rw [hw]
    ring
  have hτ₁b : ‖τ₁‖ ≤ (w + b) * (w * ‖φ‖) := by
    rw [hτ₁]
    exact norm_le_chain hT (add_nonneg hw0 hb0) hξb
  have hτ₂b : ‖τ₂‖ ≤ (w + b) * ((w + b) * (w * ‖φ‖)) := by
    rw [hτ₂]
    exact norm_le_chain hT (add_nonneg hw0 hb0) hτ₁b
  have hmem : ∀ x, R x ∈ Kᗮ := fun x ↦ (hR x).1
  have hξK : ξ ∈ Kᗮ := hξ ▸ hmem _
  have hτ₁K : τ₁ ∈ Kᗮ := hτ₁ ▸ Submodule.sub_mem _ (hmem _) (Submodule.smul_mem _ _ (hmem _))
  have hτ₂K : τ₂ ∈ Kᗮ := hτ₂ ▸ Submodule.sub_mem _ (hmem _) (Submodule.smul_mem _ _ (hmem _))
  have hηK : χ + ξ - τ₁ + τ₂ ∈ Kᗮ :=
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ hχ hξK) hτ₁K) hτ₂K
  have key := apply_eta_eq hR (hK φ hφK) (h1 φ hφK) hψ' hξ hτ₁ hτ₂
  generalize χ + ξ - τ₁ + τ₂ = η at key hηK
  -- the component along `Kᗮ`: `‖η‖ ≤ 16 w⁴ ‖φ‖`
  have hwv : ‖V τ₂ - z • τ₂‖ ≤ (v + ‖z‖) * ‖τ₂‖ := by
    have := norm_sub_le (V τ₂) (z • τ₂)
    rw [norm_smul] at this
    nlinarith [hv τ₂]
  have hηb : ‖η‖ ≤ 16 * w ^ 4 * ‖φ‖ := by
    have hin : ⟪η, H₀ η⟫_ℂ = ⟪η, z • η - V η + (V τ₂ - z • τ₂)⟫_ℂ := by
      have o1 : ⟪η, z • φ⟫_ℂ = 0 := by
        rw [inner_smul_right, Submodule.inner_left_of_mem_orthogonal hφK hηK, mul_zero]
      have o2 : ∀ x, ⟪η, K.starProjection x⟫_ℂ = 0 := fun x ↦
        Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem x) hηK
      rw [key]
      simp only [inner_add_right, inner_sub_right, o1, o2]
      ring
    have hu : ‖z • η - V η + (V τ₂ - z • τ₂)‖ ≤ (‖z‖ + v) * ‖η‖ + (v + ‖z‖) * ‖τ₂‖ := by
      have := norm_add_le (z • η - V η) (V τ₂ - z • τ₂)
      have := norm_sub_le (z • η) (V η)
      rw [norm_smul] at this
      nlinarith [hv η]
    have hg : Δ * ‖η‖ ^ 2 ≤ ‖η‖ * ‖z • η - V η + (V τ₂ - z • τ₂)‖ :=
      (hgap η hηK).trans (by rw [hin]; exact re_inner_le_norm _ _)
    have hg' := hg.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg η))
    have hΔη : Δ * ‖η‖ ≤ (‖z‖ + v) * ‖η‖ + (v + ‖z‖) * ‖τ₂‖ := by
      rcases (norm_nonneg η).eq_or_lt with h0 | hpos
      · rw [← h0]
        nlinarith [norm_nonneg τ₂]
      · nlinarith
    have hrη : ‖η‖ ≤ (b + w) * ‖η‖ + (w + b) * ‖τ₂‖ := by
      have := mul_le_mul_of_nonneg_left hΔη hr
      have e1 : r * (Δ * ‖η‖) = ‖η‖ := by rw [← mul_assoc, hrΔ, one_mul]
      have e2 : r * ((‖z‖ + v) * ‖η‖ + (v + ‖z‖) * ‖τ₂‖) =
          (b + w) * ‖η‖ + (w + b) * ‖τ₂‖ := by
        rw [hbdef, hw]
        ring
      rwa [e1, e2] at this
    have hs : w + b ≤ 2 * w := by linarith
    have hs3 : (w + b) ^ 3 ≤ 8 * w ^ 3 :=
      (pow_le_pow_left₀ (add_nonneg hw0 hb0) hs 3).trans_eq (by ring)
    have hτ : (w + b) * ‖τ₂‖ ≤ 8 * w ^ 4 * ‖φ‖ := by
      have h1' := mul_le_mul_of_nonneg_left hτ₂b (add_nonneg hw0 hb0)
      have h2' := mul_le_mul_of_nonneg_right hs3 (mul_nonneg hw0 hn.le)
      refine h1'.trans (le_of_eq_of_le (by ring) (h2'.trans_eq (by ring)))
    have hhalf : (b + w) * ‖η‖ ≤ 1 / 2 * ‖η‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg η)
    linarith
  -- the component along `K`: `z φ = B φ + C φ - z A φ + ε₁`
  have hHη : K.starProjection (H₀ η) = 0 :=
    (K.starProjection_apply_eq_zero_iff).mpr (apply_mem_orthogonal hH₀ hK hηK)
  have hPη : K.starProjection η = 0 := (K.starProjection_apply_eq_zero_iff).mpr hηK
  have hPτ₂ : K.starProjection τ₂ = 0 := (K.starProjection_apply_eq_zero_iff).mpr hτ₂K
  have hcomp : z • φ = K.starProjection (V η) - K.starProjection (V ξ) +
      K.starProjection (V τ₁) - K.starProjection (V τ₂) := by
    have h := congrArg K.starProjection key
    rw [hHη] at h
    simp only [map_add, map_sub, map_smul, hPφ, hPη, hPτ₂, hPP, smul_zero] at h
    linear_combination (norm := module) -h
  have hBφ : effective K V R φ = -K.starProjection (V ξ) := by
    rw [effective_apply, hPφ, hξ]
  have hAφ : admixture K V R φ = K.starProjection (V (R ξ)) := by
    rw [admixture_apply, hPφ, hξ]
  have hτ₁P : K.starProjection (V τ₁) = -(z • admixture K V R φ) := by
    rw [hAφ, hτ₁, map_sub, map_sub, map_smul, map_smul, hξ, h3 φ hφK, zero_sub]
  have hCφ : connectedFourth K V R φ = -K.starProjection (V (R (V (R (V ξ))))) := by
    rw [connectedFourth_apply, hPφ, hξ]
  have hRVτ₁ : R (V τ₁) = R (V (R (V ξ))) - z • R (V (R ξ)) := by
    rw [hτ₁, map_sub, map_smul, map_sub, map_smul]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = -(z • R (V (R ξ))) - z • R τ₁ := ⟨_, rfl⟩
  have hPVτ₂ : K.starProjection (V τ₂) =
      K.starProjection (V (R (V (R (V ξ))))) + K.starProjection (V δ) := by
    rw [← map_add, ← map_add, hδ, hτ₂, hRVτ₁]
    congr 2
    abel
  have hzφ : z • φ = effective K V R φ + connectedFourth K V R φ - z • admixture K V R φ +
      (K.starProjection (V η) - K.starProjection (V δ)) := by
    linear_combination (norm := module) hcomp - hBφ + hτ₁P - hCφ - hPVτ₂
  -- `‖δ‖ ≤ 9 w⁴ ‖φ‖` and `‖ε₁‖ ≤ 25 v w⁴ ‖φ‖`
  have hδb : ‖δ‖ ≤ 9 * w ^ 4 * ‖φ‖ := by
    have h1' : ‖R (V (R ξ))‖ ≤ r * (v * (r * (w * ‖φ‖))) :=
      norm_le_chain hRb hr (norm_le_chain hv hv0 (norm_le_chain hRb hr hξb))
    have h2' : ‖R τ₁‖ ≤ r * ((w + b) * (w * ‖φ‖)) := norm_le_chain hRb hr hτ₁b
    have h3' := norm_sub_le (-(z • R (V (R ξ)))) (z • R τ₁)
    rw [norm_neg, norm_smul, norm_smul] at h3'
    have h4' : ‖δ‖ ≤ b * w * (2 * w + b) * ‖φ‖ := by
      rw [hδ]
      refine h3'.trans ?_
      have e1 := mul_le_mul_of_nonneg_left h1' ha
      have e2 := mul_le_mul_of_nonneg_left h2' ha
      have e3 : ‖z‖ * (r * (v * (r * (w * ‖φ‖)))) + ‖z‖ * (r * ((w + b) * (w * ‖φ‖))) =
          b * w * (2 * w + b) * ‖φ‖ := by
        rw [hbdef, hw]
        ring
      linarith
    have h5' : b * w * (2 * w + b) ≤ 3 * w ^ 2 * w * (3 * w) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hb3 hw0) (by linarith) (by linarith)
        (by positivity)
    have h6' := mul_le_mul_of_nonneg_right h5' hn.le
    exact h4'.trans (h6'.trans_eq (by ring))
  have hε₁ : ‖K.starProjection (V η) - K.starProjection (V δ)‖ ≤ 25 * (v * w ^ 4) * ‖φ‖ := by
    have h1' := norm_sub_le (K.starProjection (V η)) (K.starProjection (V δ))
    have h2' := (K.norm_starProjection_apply_le (V η)).trans (hv η)
    have h3' := (K.norm_starProjection_apply_le (V δ)).trans (hv δ)
    have h4' := mul_le_mul_of_nonneg_left hηb hv0
    have h5' := mul_le_mul_of_nonneg_left hδb hv0
    have e : v * (16 * w ^ 4 * ‖φ‖) + v * (9 * w ^ 4 * ‖φ‖) = 25 * (v * w ^ 4) * ‖φ‖ := by ring
    linarith
  -- the dressing
  have hfin : fourthOrder K V R (dressed K V R φ) - z • dressed K V R φ =
      -(K.starProjection (V η) - K.starProjection (V δ)) +
        (2⁻¹ : ℂ) • admixture K V R (z • φ - effective K V R φ) +
        ((2⁻¹ : ℂ) • connectedFourth K V R (admixture K V R φ) -
          (4⁻¹ : ℂ) • admixture K V R (effective K V R (admixture K V R φ)) -
          (4⁻¹ : ℂ) • effective K V R (admixture K V R (admixture K V R φ))) := by
    rw [dressed, fourthOrder_apply]
    simp only [map_add, map_sub, map_smul]
    linear_combination (norm := module) -hzφ
  have h2n : ‖(2⁻¹ : ℂ)‖ = 1 / 2 := by norm_num
  have h4n : ‖(4⁻¹ : ℂ)‖ = 1 / 4 := by norm_num
  have hc : 0 ≤ v * w ^ 4 * ‖φ‖ := by positivity
  have hAε : ‖(2⁻¹ : ℂ) • admixture K V R (z • φ - effective K V R φ)‖ ≤
      4 * (v * w ^ 4) * ‖φ‖ := by
    rw [norm_smul, h2n]
    have := (hAb _).trans (mul_le_mul_of_nonneg_left hε₂ (sq_nonneg w))
    have e : 1 / 2 * (w ^ 2 * (8 * v * w ^ 2 * ‖φ‖)) = 4 * (v * w ^ 4) * ‖φ‖ := by ring
    linarith
  have hε₃ : ‖(2⁻¹ : ℂ) • connectedFourth K V R (admixture K V R φ) -
      (4⁻¹ : ℂ) • admixture K V R (effective K V R (admixture K V R φ)) -
      (4⁻¹ : ℂ) • effective K V R (admixture K V R (admixture K V R φ))‖ ≤
        w * (v * w ^ 4 * ‖φ‖) := by
    have hA1 := hAb φ
    have e1 := norm_le_chain hCb (by positivity) hA1
    have e2 := norm_le_chain hAb (by positivity) (norm_le_chain hBb (by positivity) hA1)
    have e3 := norm_le_chain hBb (by positivity) (norm_le_chain hAb (by positivity) hA1)
    have t1 := norm_sub_le ((2⁻¹ : ℂ) • connectedFourth K V R (admixture K V R φ) -
      (4⁻¹ : ℂ) • admixture K V R (effective K V R (admixture K V R φ)))
      ((4⁻¹ : ℂ) • effective K V R (admixture K V R (admixture K V R φ)))
    have t2 := norm_sub_le ((2⁻¹ : ℂ) • connectedFourth K V R (admixture K V R φ))
      ((4⁻¹ : ℂ) • admixture K V R (effective K V R (admixture K V R φ)))
    rw [norm_smul, norm_smul, h2n, h4n] at t2
    rw [norm_smul, h4n] at t1
    have e : 1 / 2 * (v * w ^ 3 * (w ^ 2 * ‖φ‖)) + 1 / 4 * (w ^ 2 * (v * w * (w ^ 2 * ‖φ‖))) +
        1 / 4 * (v * w * (w ^ 2 * (w ^ 2 * ‖φ‖))) = w * (v * w ^ 4 * ‖φ‖) := by ring
    linarith
  have hφ' : 31 / 32 * ‖φ‖ ≤ ‖dressed K V R φ‖ := by
    have h1' := norm_sub_le (dressed K V R φ) ((2⁻¹ : ℂ) • admixture K V R φ)
    rw [dressed, add_sub_cancel_right, norm_smul, h2n] at h1'
    rw [dressed]
    have h2' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 (by linarith : w ≤ 1 / 4) 2)
      hn.le
    have e : (1 / 4 : ℝ) ^ 2 * ‖φ‖ = 1 / 16 * ‖φ‖ := by norm_num
    linarith [hAb φ]
  refine ⟨fun h0 ↦ by rw [h0, norm_zero] at hφ'; linarith, ?_⟩
  rw [hfin]
  have t1 := norm_add_le (-(K.starProjection (V η) - K.starProjection (V δ)) +
    (2⁻¹ : ℂ) • admixture K V R (z • φ - effective K V R φ))
    ((2⁻¹ : ℂ) • connectedFourth K V R (admixture K V R φ) -
      (4⁻¹ : ℂ) • admixture K V R (effective K V R (admixture K V R φ)) -
      (4⁻¹ : ℂ) • effective K V R (admixture K V R (admixture K V R φ)))
  have t2 := norm_add_le (-(K.starProjection (V η) - K.starProjection (V δ)))
    ((2⁻¹ : ℂ) • admixture K V R (z • φ - effective K V R φ))
  rw [norm_neg] at t2
  have t3 : w * (v * w ^ 4 * ‖φ‖) ≤ 1 / 4 * (v * w ^ 4 * ‖φ‖) :=
    mul_le_mul_of_nonneg_right (by linarith) hc
  have t4 := mul_le_mul_of_nonneg_left hφ' (by positivity : (0 : ℝ) ≤ 32 * (v * w ^ 4))
  linarith

/-- `A x ∈ K`. -/
theorem admixture_apply_mem [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) (x : E) :
    admixture K V R x ∈ K :=
  K.starProjection_apply_mem _

/-- The dressed vector of `φ ∈ K` lies in `K`. -/
theorem dressed_mem [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) {φ : E} (hφ : φ ∈ K) :
    dressed K V R φ ∈ K :=
  K.add_mem hφ (K.smul_mem _ (admixture_apply_mem V R φ))

/-- **`H_eff` is symmetric** when `H₀` and `V` are, `R` is the reduced resolvent and
`P V P = 0`. Bravyi–DiVincenzo–Loss, arXiv:1105.0675 (the effective Hamiltonian is
Hermitian at every order). -/
theorem isSymmetric_fourthOrder [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0) : (fourthOrder K V R).IsSymmetric := by
  have hRs := isSymmetric_resolvent hH₀ hR
  have hP : ∀ a b, ⟪K.starProjection a, b⟫_ℂ = ⟪a, K.starProjection b⟫_ℂ :=
    K.inner_starProjection_left_eq_right
  have hB : (effective K V R).IsSymmetric :=
    isSymmetric_effective hH₀ hV fun x hx ↦ by rw [(hR _).2, h1 x hx, sub_zero]
  have hA : (admixture K V R).IsSymmetric := fun x y ↦ by
    simp only [admixture_apply]
    rw [hP, hV, hRs, hRs, hV, hP]
  have hC : (connectedFourth K V R).IsSymmetric := fun x y ↦ by
    simp only [connectedFourth_apply, inner_neg_left, inner_neg_right]
    rw [hP, hV, hRs, hV, hRs, hV, hRs, hV, hP]
  have hAB : (admixture K V R ∘ₗ effective K V R +
      effective K V R ∘ₗ admixture K V R).IsSymmetric := fun x y ↦ by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, inner_add_left, inner_add_right]
    rw [hA, hB, hB, hA, add_comm]
  exact (hB.add hC).sub (hAB.smul (by simp [map_ofNat]))

/-- `H_eff` restricted to `K` is symmetric. -/
theorem isSymmetric_fourthOrderOn [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0) : (fourthOrderOn K V R).IsSymmetric :=
  (isSymmetric_fourthOrder hH₀ hV hR h1).restrict_invariant _

/-- **Eigenvalues of `H` near `0` are within `O(‖V‖⁵ / Δ⁴)` of the spectrum of the
fourth-order effective Hamiltonian.** On a finite-dimensional complex inner product space, let
`H₀` be symmetric with kernel `K` and `H₀ ≥ Δ > 0` on `Kᗮ`, let `V` be symmetric with
`‖V x‖ ≤ v ‖x‖` and `4 v ≤ Δ`, let `R` be the reduced resolvent, and let the first and third
orders vanish, `P V P = 0` and `P V R V R V P = 0`. Then every eigenvalue `e` of `H₀ + V` with
`2 |e| ≤ Δ` lies within `32 v⁵ / Δ⁴` of an eigenvalue of
`H_eff = -P V R V P - P V R V R V R V P + ½ (P V R² V P · P V R V P + P V R V P · P V R² V P)`
on `K`. Source: arXiv:1503.02312, lines 2367–2379 (the plaquette at fourth order, the odd
orders vanishing); Bravyi–DiVincenzo–Loss, arXiv:1105.0675. -/
theorem exists_hasEigenvalue_fourthOrderOn [FiniteDimensional ℂ E] {H₀ V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {Δ v : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hV : V.IsSymmetric) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0) {e : ℝ} (he : 2 * |e| ≤ Δ)
    {ψ : E} (hψ0 : ψ ≠ 0) (hψ : (H₀ + V) ψ = (e : ℂ) • ψ) :
    ∃ μ : ℝ, HasEigenvalue (fourthOrderOn K V R) μ ∧ |e - μ| ≤ 32 * v ^ 5 / Δ ^ 4 := by
  have hz : 2 * ‖(e : ℂ)‖ ≤ Δ := by rwa [Complex.norm_real, Real.norm_eq_abs]
  obtain ⟨hφ0, hres⟩ :=
    norm_fourthOrder_sub_smul_le hH₀ hK hΔ hgap hv0 hv hv4 hR h1 h3 hz hψ0 hψ
  set φ : K := ⟨_, dressed_mem V R (K.starProjection_apply_mem ψ)⟩
  have hφ : φ ≠ 0 := fun h ↦ hφ0 (congrArg Subtype.val h)
  exact exists_hasEigenvalue_abs_sub_le (isSymmetric_fourthOrderOn hH₀ hV hR h1) hφ hres

/-! ### Computing with the reduced resolvent -/

/-- **The reduced resolvent is determined by the gap**: if `z ∈ Kᗮ` and `H₀ z = x - P x`, then
`R x = z`. In particular `R y = λ⁻¹ y` for an eigenvector `y ∈ Kᗮ` of `H₀` with eigenvalue
`λ ≠ 0`. -/
theorem resolvent_apply_eq [K.HasOrthogonalProjection] {H₀ R : E →ₗ[ℂ] E} {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) {x z : E} (hz : z ∈ Kᗮ)
    (hHz : H₀ z = x - K.starProjection x) : R x = z := by
  have h := mul_norm_le_norm_apply hgap (Kᗮ.sub_mem (hR x).1 hz)
  rw [map_sub, (hR x).2, hHz, sub_self, norm_zero] at h
  have h0 : ‖R x - z‖ = 0 :=
    le_antisymm (by nlinarith [norm_nonneg (R x - z)]) (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- **The reduced resolvent exists** in finite dimension: `H₀` is injective on `Kᗮ` by the gap,
hence invertible there. -/
theorem exists_resolvent [FiniteDimensional ℂ E] {H₀ : E →ₗ[ℂ] E} (hH₀ : H₀.IsSymmetric)
    (hK : ∀ x ∈ K, H₀ x = 0) {Δ : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) :
    ∃ R : E →ₗ[ℂ] E, ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x := by
  let T : Kᗮ →ₗ[ℂ] Kᗮ := H₀.restrict fun x hx ↦ apply_mem_orthogonal hH₀ hK hx
  have hT : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).mpr fun y hy ↦ ?_
    have h := mul_norm_le_norm_apply hgap y.property
    have hy' : H₀ y = 0 := congrArg Subtype.val hy
    rw [hy', norm_zero] at h
    have h0 : ‖(y : E)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (y : E)]) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.mp h0)
  let e := LinearEquiv.ofInjectiveEndo T hT
  refine ⟨Kᗮ.subtype ∘ₗ (e.symm : Kᗮ →ₗ[ℂ] Kᗮ) ∘ₗ
    (Kᗮ.orthogonalProjectionOnto : E →ₗ[ℂ] Kᗮ), fun x ↦ ⟨(e.symm _).property, ?_⟩⟩
  have h := congrArg Subtype.val (e.apply_symm_apply (Kᗮ.orthogonalProjectionOnto x))
  change H₀ (e.symm (Kᗮ.orthogonalProjectionOnto x) : E) = _
  rw [Submodule.orthogonalProjectionOnto_orthogonal] at h ⊢
  exact h

/-- **`P V R` from `R V P`**: if `R V x = c V x` for `x ∈ K`, with `c` real, then
`P V R y = c P V y` for every `y`, by the symmetry of `P`, `V` and `R`. -/
theorem starProjection_apply_resolvent [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) {c : ℝ}
    (hc : ∀ x ∈ K, R (V x) = (c : ℂ) • V x) (y : E) :
    K.starProjection (V (R y)) = (c : ℂ) • K.starProjection (V y) := by
  refine ext_inner_left ℂ fun w ↦ ?_
  rw [← K.inner_starProjection_left_eq_right, ← hV, ← isSymmetric_resolvent hH₀ hR,
    hc _ (K.starProjection_apply_mem w), inner_smul_left, inner_smul_right, Complex.conj_ofReal,
    hV, K.inner_starProjection_left_eq_right]

end Feshbach

end LGT
