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

The residual bound is proved for `H₀ + D + V` with an operator `D` commuting with `P` and `R`,
`‖D‖ ≤ d`, `‖D V - V D‖ ≤ c` and `4 (v + d) ≤ Δ` (`norm_fourthOrder_add_sub_smul_le`, used in
`Reduction/FeshbachFourthDiagonal.lean`); the statement above is the case `D = 0`. The proof
follows the Feshbach–Schur map without inverting `H - z` on `Kᗮ`. With `G = D - z` and
`T y = R (V + G) y`, the component `χ` of `ψ` along `Kᗮ` is compared with the truncated Neumann
series `-ξ + T ξ - T² ξ`, `ξ = R V φ`; the gap gives
`‖χ + ξ - T ξ + T² ξ‖ = O(v (v + d)³ / Δ⁴) ‖φ‖` (`norm_tail_le`). The component along `K` then
reads `-G φ = B φ + C φ + A G φ + ε` (`norm_component_sub_le`), the third-order term
`P V R V R V P` having dropped out: `G` reaches `φ` through `R` and `V` at the cost of commutators
`[D, V]`, and `G φ = -P V χ` is of second order, so that `G` is never applied to a remainder of
order lower than three. The energy-dependent term `A G φ` is replaced by `-A B φ`, and the dressing
`φ' = (1 + ½ A) φ` symmetrizes `B + C - A B` into `H_eff` up to `O(v⁶ / Δ⁵)` and the commutator
`½ [D, A] φ` (`norm_dressed_sub_le`).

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
* `LGT.Feshbach.norm_fourthOrder_add_sub_smul_le` — the residual bound for the dressed vector,
  with a term `D` commuting with `P` and `R`; `LGT.Feshbach.norm_fourthOrder_sub_smul_le` — the
  case `D = 0`.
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
theorem norm_apply_le_mul {f : E → E} {c : ℝ} (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) (hc : 0 ≤ c) {x : E}
    {b : ℝ} (hx : ‖x‖ ≤ b) : ‖f x‖ ≤ c * b :=
  (hf x).trans (mul_le_mul_of_nonneg_left hx hc)

section Bounds

variable [K.HasOrthogonalProjection] {V R : E →ₗ[ℂ] E} {v r : ℝ}

private theorem norm_proj_le {x : E} {b : ℝ} (hx : ‖x‖ ≤ b) :
    ‖K.starProjection x‖ ≤ b :=
  (K.norm_starProjection_apply_le x).trans hx

/-- `‖B x‖ ≤ v² / Δ ‖x‖`, written with `r = 1 / Δ`. -/
theorem norm_effective_apply_le (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r)
    (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (x : E) :
    ‖effective K V R x‖ ≤ v * (v * r) * ‖x‖ := by
  rw [effective_apply, norm_neg]
  refine (norm_proj_le (norm_apply_le_mul hv hv0 (norm_apply_le_mul hRb hr
    (norm_apply_le_mul hv hv0 (K.norm_starProjection_apply_le x))))).trans_eq ?_
  ring

/-- `‖A x‖ ≤ v² / Δ² ‖x‖`, written with `r = 1 / Δ`. -/
theorem norm_admixture_apply_le (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r)
    (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (x : E) :
    ‖admixture K V R x‖ ≤ (v * r) ^ 2 * ‖x‖ := by
  rw [admixture_apply]
  refine (norm_proj_le (norm_apply_le_mul hv hv0 (norm_apply_le_mul hRb hr
    (norm_apply_le_mul hRb hr (norm_apply_le_mul hv hv0
      (K.norm_starProjection_apply_le x)))))).trans_eq ?_
  ring

/-- `‖C x‖ ≤ v⁴ / Δ³ ‖x‖`, written with `r = 1 / Δ`. -/
theorem norm_connectedFourth_apply_le (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r)
    (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (x : E) :
    ‖connectedFourth K V R x‖ ≤ v * (v * r) ^ 3 * ‖x‖ := by
  have hRV : ∀ {y : E} {b : ℝ}, ‖y‖ ≤ b → ‖R (V y)‖ ≤ r * (v * b) := fun h ↦
    norm_apply_le_mul hRb hr (norm_apply_le_mul hv hv0 h)
  rw [connectedFourth_apply, norm_neg]
  refine (norm_proj_le (norm_apply_le_mul hv hv0
    (hRV (hRV (hRV (K.norm_starProjection_apply_le x)))))).trans_eq ?_
  ring

end Bounds

/-! ### The residual of the dressed vector -/

section Residual

omit [InnerProductSpace ℂ E] in
private theorem norm_smul_le_of_le [NormedSpace ℂ E] {a : ℂ} {x : E} {α b : ℝ} (ha : ‖a‖ ≤ α)
    (hx : ‖x‖ ≤ b) : ‖a • x‖ ≤ α * b :=
  (norm_smul_le a x).trans (mul_le_mul ha hx (norm_nonneg _) ((norm_nonneg _).trans ha))

variable [K.HasOrthogonalProjection] {H₀ D V R G : E →ₗ[ℂ] E}

omit [K.HasOrthogonalProjection] in
/-- **The gap on a vector of `Kᗮ`**: if `⟨y, H₀ y⟩ ≤ ‖y‖ (a ‖y‖ + b)`, then
`(Δ - a) ‖y‖ ≤ b`. -/
private theorem sub_mul_norm_le_of_re_inner_le {Δ a b : ℝ}
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) {y : E} (hy : y ∈ Kᗮ) (hb : 0 ≤ b)
    (h : RCLike.re ⟪y, H₀ y⟫_ℂ ≤ ‖y‖ * (a * ‖y‖ + b)) : (Δ - a) * ‖y‖ ≤ b := by
  have hg := (hgap y hy).trans h
  rcases (norm_nonneg y).eq_or_lt with h0 | hpos
  · rwa [← h0, mul_zero]
  · nlinarith

/-- **The truncated Neumann series of the Feshbach–Schur map**, with the operator `G = D - z` in
place of `-z`. For `ψ = φ + χ` with `(H₀ + V + G) ψ = 0`, `φ ∈ K`, `P V φ = 0`, `G` commuting with
`R`, and `ξ = R V φ`, `τ₁ = R (V ξ + G ξ)`, `τ₂ = R (V τ₁ + G τ₁)`, `η = χ + ξ - τ₁ + τ₂`,
`H₀ η = -G φ - G η - V η + P V ξ - P V τ₁ + (V τ₂ + G τ₂)`. Bravyi–DiVincenzo–Loss,
arXiv:1105.0675 (the Feshbach–Schur map, expanded to fourth order). -/
private theorem apply_eta_eq (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (hGR : ∀ x, G (R x) = R (G x)) {φ χ ξ τ₁ τ₂ : E} (hφ0 : H₀ φ = 0)
    (h1φ : K.starProjection (V φ) = 0) (hψ : H₀ (φ + χ) + V (φ + χ) + G (φ + χ) = 0)
    (hξ : ξ = R (V φ)) (hτ₁ : τ₁ = R (V ξ + G ξ)) (hτ₂ : τ₂ = R (V τ₁ + G τ₁)) :
    H₀ (χ + ξ - τ₁ + τ₂) = -G φ - G (χ + ξ - τ₁ + τ₂) - V (χ + ξ - τ₁ + τ₂) +
      K.starProjection (V ξ) - K.starProjection (V τ₁) + (V τ₂ + G τ₂) := by
  have hP0 : ∀ x, K.starProjection (R x) = 0 := fun x ↦
    (K.starProjection_apply_eq_zero_iff).mpr (hR x).1
  have hHξ : H₀ ξ = V φ := by rw [hξ, (hR _).2, h1φ, sub_zero]
  have hHτ₁ : H₀ τ₁ = V ξ + G ξ - K.starProjection (V ξ) := by
    rw [hτ₁, (hR _).2, map_add, hξ, hGR, hP0, add_zero]
  have hHτ₂ : H₀ τ₂ = V τ₁ + G τ₁ - K.starProjection (V τ₁) := by
    rw [hτ₂, (hR _).2, map_add, hτ₁, hGR, hP0, add_zero]
  rw [map_add, map_add, map_add, hφ0, zero_add] at hψ
  simp only [map_add, map_sub, hHξ, hHτ₁, hHτ₂]
  linear_combination (norm := module) hψ

/-- **The remainder along `Kᗮ`.** Under the hypotheses of `apply_eta_eq`, with the gap
`H₀ ≥ Δ` on `Kᗮ`, `‖V‖ ≤ v`, `‖G‖ ≤ g`, `‖R‖ ≤ r = 1 / Δ`, `t = (v + g) r ≤ 2 s` and
`4 s ≤ 1`: `‖χ + ξ - τ₁ + τ₂‖ ≤ 16 s³ (v / Δ) ‖φ‖`. -/
private theorem norm_tail_le (hK : ∀ x ∈ K, H₀ x = 0) {Δ v g r w t s : ℝ}
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hg0 : 0 ≤ g) (hGb : ∀ x, ‖G x‖ ≤ g * ‖x‖)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (hGR : ∀ x, G (R x) = R (G x)) (h1 : ∀ x ∈ K, K.starProjection (V x) = 0) (hr : 0 ≤ r)
    (hrΔ : r * Δ = 1) (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hw : w = v * r) (ht : t = w + g * r)
    (ht2 : t ≤ 2 * s) (hs4 : 4 * s ≤ 1) {φ χ ξ τ₁ τ₂ : E} (hφK : φ ∈ K) (hχ : χ ∈ Kᗮ)
    (hGφK : G φ ∈ K) (hψ : H₀ (φ + χ) + V (φ + χ) + G (φ + χ) = 0) (hξ : ξ = R (V φ))
    (hτ₁ : τ₁ = R (V ξ + G ξ)) (hτ₂ : τ₂ = R (V τ₁ + G τ₁)) :
    ‖χ + ξ - τ₁ + τ₂‖ ≤ 16 * s ^ 3 * (w * ‖φ‖) := by
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hv0 hr
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hT : ∀ y, ‖R (V y + G y)‖ ≤ t * ‖y‖ := fun y ↦
    (norm_apply_le_mul hRb hr (norm_add_le_of_le (hv y) (hGb y))).trans_eq (by rw [ht, hw]; ring)
  have hξb : ‖ξ‖ ≤ w * ‖φ‖ :=
    hξ ▸ (norm_apply_le_mul hRb hr (hv φ)).trans_eq (by rw [hw]; ring)
  have hτ₂b : ‖τ₂‖ ≤ t * (t * (w * ‖φ‖)) := by
    rw [hτ₂, hτ₁]
    exact norm_apply_le_mul hT ht0 (norm_apply_le_mul hT ht0 hξb)
  have hηK : χ + ξ - τ₁ + τ₂ ∈ Kᗮ := by
    rw [hτ₂, hτ₁, hξ]
    exact add_mem (sub_mem (add_mem hχ (hR _).1) (hR _).1) (hR _).1
  have key := apply_eta_eq hR hGR (hK φ hφK) (h1 φ hφK) hψ hξ hτ₁ hτ₂
  generalize χ + ξ - τ₁ + τ₂ = η at key hηK ⊢
  have hin : RCLike.re ⟪η, H₀ η⟫_ℂ ≤ ‖η‖ * ((v + g) * ‖η‖ + (v + g) * ‖τ₂‖) := by
    have o : ∀ x ∈ K, ⟪η, x⟫_ℂ = 0 := fun x hx ↦ Submodule.inner_left_of_mem_orthogonal hx hηK
    have hre : ⟪η, H₀ η⟫_ℂ = ⟪η, -G η - V η + (V τ₂ + G τ₂)⟫_ℂ := by
      rw [key]
      simp only [inner_add_right, inner_sub_right, inner_neg_right, o _ hGφK,
        o _ (K.starProjection_apply_mem _)]
      ring
    rw [hre]
    exact (re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((norm_add_le_of_le (norm_sub_le_of_le ((norm_neg _).trans_le (hGb η)) (hv η))
        (norm_add_le_of_le (hv τ₂) (hGb τ₂))).trans_eq (by ring)) (norm_nonneg _))
  have h := mul_le_mul_of_nonneg_left
    (sub_mul_norm_le_of_re_inner_le hgap hηK (by positivity) hin) hr
  have e1 : r * ((Δ - (v + g)) * ‖η‖) = (1 - t) * ‖η‖ := by
    rw [ht, hw]
    linear_combination ‖η‖ * hrΔ
  have e2 : r * ((v + g) * ‖τ₂‖) = t * ‖τ₂‖ := by rw [ht, hw]; ring
  rw [e1, e2] at h
  calc ‖η‖ ≤ 2 * t * ‖τ₂‖ := by
        nlinarith only [h, norm_nonneg η, ht2, hs4, norm_nonneg τ₂, ht0]
    _ ≤ 2 * t * (t * (t * (w * ‖φ‖))) := by gcongr
    _ = 2 * t ^ 3 * (w * ‖φ‖) := by ring
    _ ≤ 2 * (2 * s) ^ 3 * (w * ‖φ‖) := by gcongr
    _ = _ := by ring

/-- **The component along `K`.** Under the hypotheses of `norm_tail_le`, with `P V R V R V P = 0`,
`G` commuting with `P` up to `G φ ∈ K`, `G φ = -P V χ`, `‖G φ‖ ≤ 4 v w ‖φ‖` and
`‖G V x - V G x‖ ≤ c ‖x‖`: `-G φ = B φ + C φ + A G φ + ε` with
`‖ε‖ ≤ (28 v w s³ + 2 κ w) ‖φ‖`, `κ = c / Δ`. -/
private theorem norm_component_sub_le {v g c r w t s κ : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hg0 : 0 ≤ g) (hGb : ∀ x, ‖G x‖ ≤ g * ‖x‖) (hc0 : 0 ≤ c)
    (hGc : ∀ x, ‖G (V x) - V (G x)‖ ≤ c * ‖x‖) (hGR : ∀ x, G (R x) = R (G x))
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0) (hr : 0 ≤ r)
    (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hw : w = v * r) (hκ : κ = c * r) (ht : t = w + g * r)
    (hws : w ≤ s) (ht2 : t ≤ 2 * s) (hs4 : 4 * s ≤ 1) {φ χ ξ τ₁ τ₂ : E} (hφK : φ ∈ K)
    (hGφK : G φ ∈ K) (hGφ : G φ = -K.starProjection (V χ))
    (hGφb : ‖G φ‖ ≤ 4 * v * w * ‖φ‖) (hξ : ξ = R (V φ)) (hτ₁ : τ₁ = R (V ξ + G ξ))
    (hτ₂ : τ₂ = R (V τ₁ + G τ₁)) (hηb : ‖χ + ξ - τ₁ + τ₂‖ ≤ 16 * s ^ 3 * (w * ‖φ‖)) :
    ‖-G φ - (effective K V R φ + connectedFourth K V R φ + admixture K V R (G φ))‖ ≤
      (28 * (v * w * s ^ 3) + 2 * (κ * w)) * ‖φ‖ := by
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hv0 hr
  have hκ0 : 0 ≤ κ := hκ ▸ mul_nonneg hc0 hr
  have ht0 : 0 ≤ t := by rw [ht]; positivity
  have hs0 : 0 ≤ s := hw0.trans hws
  have hPφ : K.starProjection φ = φ := Submodule.starProjection_eq_self_iff.mpr hφK
  obtain ⟨η, hη⟩ : ∃ η, η = χ + ξ - τ₁ + τ₂ := ⟨_, rfl⟩
  rw [← hη] at hηb
  -- the commutators of `G` with `V`
  obtain ⟨κφ, hκφ⟩ : ∃ y, y = G (V φ) - V (G φ) := ⟨_, rfl⟩
  obtain ⟨κξ, hκξ⟩ : ∃ y, y = G (V ξ) - V (G ξ) := ⟨_, rfl⟩
  have hGξ : G ξ = R (V (G φ) + κφ) := by rw [hξ, hGR, hκφ, add_sub_cancel]
  have hGτ₁ : G τ₁ = R (V (G ξ) + κξ + G (G ξ)) := by
    rw [hτ₁, hGR, map_add, hκξ, add_sub_cancel]
  have hrel : -G φ - (effective K V R φ + connectedFourth K V R φ + admixture K V R (G φ)) =
      K.starProjection (V η) + K.starProjection (V (R (R κφ))) -
        K.starProjection (V (R (V (R (G ξ))))) - K.starProjection (V (R (G τ₁))) := by
    have hPVτ₁ : K.starProjection (V τ₁) =
        admixture K V R (G φ) + K.starProjection (V (R (R κφ))) := by
      rw [hτ₁, hGξ, admixture_apply, Submodule.starProjection_eq_self_iff.mpr hGφK]
      simp only [map_add]
      rw [hξ, h3 φ hφK, zero_add]
    have hPVτ₂ : K.starProjection (V τ₂) = -connectedFourth K V R φ +
        K.starProjection (V (R (V (R (G ξ))))) + K.starProjection (V (R (G τ₁))) := by
      rw [hτ₂, connectedFourth_apply, hPφ, neg_neg, ← hξ]
      simp only [map_add]
      rw [show V τ₁ = V (R (V ξ)) + V (R (G ξ)) by rw [hτ₁, map_add, map_add]]
      simp only [map_add]
    rw [hGφ, neg_neg, ← hGφ, show χ = η - ξ + τ₁ - τ₂ by rw [hη]; abel, effective_apply, hPφ, ← hξ]
    simp only [map_add, map_sub, hPVτ₁, hPVτ₂]
    abel
  rw [hrel]
  -- bounds on the four terms
  have hξb : ‖ξ‖ ≤ w * ‖φ‖ :=
    hξ ▸ (norm_apply_le_mul hRb hr (hv φ)).trans_eq (by rw [hw]; ring)
  have hGξb : ‖G ξ‖ ≤ (4 * v * w ^ 2 + κ) * ‖φ‖ := by
    rw [hGξ]
    exact (norm_apply_le_mul hRb hr (norm_add_le_of_le (norm_apply_le_mul hv hv0 hGφb)
      (hκφ ▸ hGc φ))).trans_eq (by rw [hκ, hw]; ring)
  have hGτ₁b : ‖G τ₁‖ ≤ t * ((4 * v * w ^ 2 + κ) * ‖φ‖) + κ * (w * ‖φ‖) := by
    rw [hGτ₁]
    exact (norm_apply_le_mul hRb hr (norm_add_le_of_le (norm_add_le_of_le
      (norm_apply_le_mul hv hv0 hGξb) (hκξ ▸ norm_apply_le_mul hGc hc0 hξb))
      (norm_apply_le_mul hGb hg0 hGξb))).trans_eq (by rw [ht, hκ, hw]; ring)
  refine (norm_sub_le_of_le (norm_sub_le_of_le (norm_add_le_of_le
    (norm_proj_le (norm_apply_le_mul hv hv0 hηb))
    (norm_proj_le (norm_apply_le_mul hv hv0 (norm_apply_le_mul hRb hr
      (norm_apply_le_mul hRb hr (hκφ ▸ hGc φ))))))
    (norm_proj_le (norm_apply_le_mul hv hv0 (norm_apply_le_mul hRb hr (norm_apply_le_mul hv hv0
      (norm_apply_le_mul hRb hr hGξb))))))
    (norm_proj_le (norm_apply_le_mul hv hv0 (norm_apply_le_mul hRb hr hGτ₁b)))).trans ?_
  -- the coefficients
  have c1 : v * w * w ^ 3 ≤ v * w * s ^ 3 := by gcongr
  have c2 : v * w * (w ^ 2 * t) ≤ v * w * (s ^ 2 * (2 * s)) := by gcongr
  have c3 : κ * w * (2 * w + t) ≤ κ * w * 1 := by gcongr; linarith
  calc _ = (16 * (v * w * s ^ 3) + 4 * (v * w * w ^ 3) + 4 * (v * w * (w ^ 2 * t)) + κ * w +
          κ * w * (2 * w + t)) * ‖φ‖ := by rw [hκ, hw]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- **The dressing.** For `φ ∈ K`, `φ ≠ 0`, with `‖D φ - z φ‖ ≤ 4 v w ‖φ‖` and
`-(D - z) φ = B φ + C φ + A (D - z) φ + ε`, `‖ε‖ ≤ (28 v w s³ + 2 κ w) ‖φ‖`, the dressed vector
`φ' = φ + ½ A φ` is nonzero and `‖(H_eff + D) φ' - z φ'‖ ≤ (32 v w s³ + 4 κ w) ‖φ'‖`. The
commutator `[D, A]` costs `2 κ w ‖φ‖`. -/
private theorem norm_dressed_sub_le {v c r w s κ : ℝ} (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r) (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hc0 : 0 ≤ c)
    (hc : ∀ x, ‖D (V x) - V (D x)‖ ≤ c * ‖x‖)
    (hDP : ∀ x, D (K.starProjection x) = K.starProjection (D x)) (hDR : ∀ x, D (R x) = R (D x))
    (hw : w = v * r) (hκ : κ = c * r) (hws : w ≤ s) (hs4 : 4 * s ≤ 1) {z : ℂ} {φ : E}
    (hφK : φ ∈ K) (hφ0 : φ ≠ 0) (hGφb : ‖D φ - z • φ‖ ≤ 4 * v * w * ‖φ‖)
    (hrel : ‖-(D φ - z • φ) - (effective K V R φ + connectedFourth K V R φ +
      admixture K V R (D φ - z • φ))‖ ≤ (28 * (v * w * s ^ 3) + 2 * (κ * w)) * ‖φ‖) :
    dressed K V R φ ≠ 0 ∧
      ‖fourthOrder K V R (dressed K V R φ) + D (dressed K V R φ) - z • dressed K V R φ‖ ≤
        (32 * (v * w * s ^ 3) + 4 * (κ * w)) * ‖dressed K V R φ‖ := by
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hv0 hr
  have hκ0 : 0 ≤ κ := hκ ▸ mul_nonneg hc0 hr
  have hs0 : 0 ≤ s := hw0.trans hws
  have hw4 : w ≤ 1 / 4 := by linarith
  have hn : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
  have hPφ : K.starProjection φ = φ := Submodule.starProjection_eq_self_iff.mpr hφK
  have hBb : ∀ x, ‖effective K V R x‖ ≤ v * w * ‖x‖ := hw ▸ norm_effective_apply_le hv0 hv hr hRb
  have hAb : ∀ x, ‖admixture K V R x‖ ≤ w ^ 2 * ‖x‖ := hw ▸ norm_admixture_apply_le hv0 hv hr hRb
  have hCb : ∀ x, ‖connectedFourth K V R x‖ ≤ v * w ^ 3 * ‖x‖ :=
    hw ▸ norm_connectedFourth_apply_le hv0 hv hr hRb
  have hA0 : 0 ≤ w ^ 2 := by positivity
  have hA1 := hAb φ
  obtain ⟨ε, hε⟩ : ∃ ε, ε = -(D φ - z • φ) - (effective K V R φ + connectedFourth K V R φ +
      admixture K V R (D φ - z • φ)) := ⟨_, rfl⟩
  rw [← hε] at hrel
  -- the commutator `[D, A] φ`
  have hcom : ‖D (admixture K V R φ) - admixture K V R (D φ)‖ ≤ 2 * (κ * w) * ‖φ‖ := by
    have e : D (admixture K V R φ) - admixture K V R (D φ) =
        K.starProjection (V (R (R (D (V φ) - V (D φ))))) +
          K.starProjection (D (V (R (R (V φ)))) - V (D (R (R (V φ))))) := by
      rw [admixture_apply, admixture_apply, hPφ, ← hDP φ, hPφ, hDP, hDR, hDR]
      simp only [map_sub]
      abel
    rw [e]
    exact (norm_add_le_of_le
      (norm_proj_le (norm_apply_le_mul hv hv0
        (norm_apply_le_mul hRb hr (norm_apply_le_mul hRb hr (hc φ)))))
      (norm_proj_le ((hc _).trans (mul_le_mul_of_nonneg_left (norm_apply_le_mul hRb hr
        (norm_apply_le_mul hRb hr (hv φ))) hc0)))).trans_eq (by rw [hκ, hw]; ring)
  -- the residual
  have hfin : fourthOrder K V R (dressed K V R φ) + D (dressed K V R φ) -
      z • dressed K V R φ =
      -ε + (2⁻¹ : ℂ) • admixture K V R (connectedFourth K V R φ +
          admixture K V R (D φ - z • φ) + ε) +
        (2⁻¹ : ℂ) • (D (admixture K V R φ) - admixture K V R (D φ)) +
        ((2⁻¹ : ℂ) • connectedFourth K V R (admixture K V R φ) -
          (4⁻¹ : ℂ) • admixture K V R (effective K V R (admixture K V R φ)) -
          (4⁻¹ : ℂ) • effective K V R (admixture K V R (admixture K V R φ))) := by
    rw [hε, dressed, fourthOrder_apply]
    simp only [map_add, map_sub, map_smul, map_neg]
    module
  have h2n : ‖(2⁻¹ : ℂ)‖ ≤ 1 / 2 := by norm_num
  have h4n : ‖(4⁻¹ : ℂ)‖ ≤ 1 / 4 := by norm_num
  have hφ' : 31 / 32 * ‖φ‖ ≤ ‖dressed K V R φ‖ := by
    have h := norm_sub_le_norm_add φ ((2⁻¹ : ℂ) • admixture K V R φ)
    have h1 := norm_smul_le_of_le h2n hA1
    have h2 : w ^ 2 * ‖φ‖ ≤ (1 / 4) ^ 2 * ‖φ‖ := by gcongr
    rw [dressed]
    linarith
  refine ⟨norm_pos_iff.mp (by linarith), ?_⟩
  have hres := norm_add_le_of_le (norm_add_le_of_le (norm_add_le_of_le ((norm_neg ε).trans_le hrel)
    (norm_smul_le_of_le h2n (norm_apply_le_mul hAb hA0 (norm_add_le_of_le (norm_add_le_of_le (hCb φ)
      (norm_apply_le_mul hAb hA0 hGφb)) hrel)))) (norm_smul_le_of_le h2n hcom))
    (norm_sub_le_of_le (norm_sub_le_of_le
      (norm_smul_le_of_le h2n (norm_apply_le_mul hCb (by positivity) hA1))
      (norm_smul_le_of_le h4n (norm_apply_le_mul hAb hA0
        (norm_apply_le_mul hBb (by positivity) hA1))))
      (norm_smul_le_of_le h4n (norm_apply_le_mul hBb (by positivity)
        (norm_apply_le_mul hAb hA0 hA1))))
  rw [← hfin] at hres
  -- the final count
  have m1 : v * w * w ^ 3 * w ≤ v * w * s ^ 3 * (1 / 4) := by gcongr
  have m2 : w ^ 2 ≤ (1 / 4) ^ 2 := by gcongr
  have m3 := mul_le_mul_of_nonneg_right m2 (by positivity : 0 ≤ v * w * s ^ 3)
  have m4 := mul_le_mul_of_nonneg_right m2 (mul_nonneg hκ0 hw0)
  have hU : 0 ≤ v * w * s ^ 3 := by positivity
  have hκw : 0 ≤ κ * w := by positivity
  calc _ ≤ _ := hres
    _ = (28 * (v * w * s ^ 3) + 3 * (κ * w) + 14 * (w ^ 2 * (v * w * s ^ 3)) +
          w ^ 2 * (κ * w) + 7 / 2 * (v * w * w ^ 3 * w)) * ‖φ‖ := by ring
    _ ≤ (32 * (v * w * s ^ 3) + 4 * (κ * w)) * (31 / 32) * ‖φ‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ = (32 * (v * w * s ^ 3) + 4 * (κ * w)) * (31 / 32 * ‖φ‖) := by ring
    _ ≤ _ := by gcongr

/-- **Fourth-order Feshbach–Schur bound with a term commuting with `H₀`.** Let `K = ker H₀` with
`H₀` symmetric and `H₀ ≥ Δ > 0` on `Kᗮ`, let `‖V x‖ ≤ v ‖x‖`, let `R` be the reduced resolvent,
and let the first and third orders vanish, `P V P = 0` and `P V R V R V P = 0`. Let `D` commute
with `P` and `R`, with `‖D x‖ ≤ d ‖x‖` and `‖D V x - V D x‖ ≤ c ‖x‖`, and `4 (v + d) ≤ Δ`. If
`(H₀ + D + V) ψ = z ψ` with `ψ ≠ 0` and `2 ‖z‖ ≤ Δ`, the dressed vector `φ' = P ψ + ½ A P ψ` is
nonzero and `‖(H_eff + D) φ' - z φ'‖ ≤ (32 v² (v + d)³ / Δ⁴ + 4 c v / Δ²) ‖φ'‖`, with `H_eff`
the fourth-order effective Hamiltonian of `V`. Source: arXiv:1303.5040v3, lines 1075–1139 (the
loop method with the electric term, the first order `P₀ H₁ P₀ = H_E`); Bravyi–DiVincenzo–Loss,
arXiv:1105.0675 (the Schrieffer–Wolff series to fourth order). -/
theorem norm_fourthOrder_add_sub_smul_le (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0)
    {Δ v d c : ℝ} (hΔ : 0 < Δ) (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ)
    (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hd0 : 0 ≤ d) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖)
    (hc : ∀ x, ‖D (V x) - V (D x)‖ ≤ c * ‖x‖) (hvd : 4 * (v + d) ≤ Δ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (hDP : ∀ x, D (K.starProjection x) = K.starProjection (D x)) (hDR : ∀ x, D (R x) = R (D x))
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0) {z : ℂ} (hz : 2 * ‖z‖ ≤ Δ)
    {ψ : E} (hψ0 : ψ ≠ 0) (hψ : (H₀ + D + V) ψ = z • ψ) :
    dressed K V R (K.starProjection ψ) ≠ 0 ∧
      ‖fourthOrder K V R (dressed K V R (K.starProjection ψ)) +
          D (dressed K V R (K.starProjection ψ)) - z • dressed K V R (K.starProjection ψ)‖ ≤
        (32 * v ^ 2 * (v + d) ^ 3 / Δ ^ 4 + 4 * c * v / Δ ^ 2) *
          ‖dressed K V R (K.starProjection ψ)‖ := by
  have hc0 : 0 ≤ c :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hc ψ)) (norm_pos_iff.mpr hψ0)
  -- the operator `G = D - z`
  obtain ⟨G, hG⟩ : ∃ G : E →ₗ[ℂ] E, ∀ x, G x = D x - z • x :=
    ⟨D - z • LinearMap.id, fun x ↦ by simp⟩
  have hGP : ∀ x, G (K.starProjection x) = K.starProjection (G x) := fun x ↦ by simp [hG, hDP]
  have hGR : ∀ x, G (R x) = R (G x) := fun x ↦ by simp [hG, hDR]
  have hGc : ∀ x, ‖G (V x) - V (G x)‖ ≤ c * ‖x‖ := fun x ↦ by simpa [hG] using hc x
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = K.starProjection ψ := ⟨_, rfl⟩
  obtain ⟨χ, hχψ⟩ : ∃ χ, ψ = φ + χ := ⟨ψ - φ, by abel⟩
  have hφK : φ ∈ K := hφ ▸ K.starProjection_apply_mem ψ
  have hχ : χ ∈ Kᗮ := by
    have := K.sub_starProjection_mem_orthogonal ψ
    rwa [← hφ, hχψ, add_sub_cancel_left] at this
  have hψ' : H₀ (φ + χ) + V (φ + χ) + G (φ + χ) = 0 := by
    rw [hG, ← hχψ]
    simp only [LinearMap.add_apply] at hψ
    linear_combination (norm := module) hψ
  rw [← hφ]
  rw [hχψ] at hψ0
  have hPφ : K.starProjection φ = φ := Submodule.starProjection_eq_self_iff.mpr hφK
  have hGφK : G φ ∈ K := by
    rw [← hPφ, hGP]
    exact K.starProjection_apply_mem _
  have hGφ : G φ = -K.starProjection (V χ) := by
    have h := congrArg K.starProjection hψ'
    simp only [map_add, map_zero, hK φ hφK, h1 φ hφK, ← hGP, hPφ, zero_add, add_zero,
      (K.starProjection_apply_eq_zero_iff).mpr hχ,
      (K.starProjection_apply_eq_zero_iff).mpr (apply_mem_orthogonal hH₀ hK hχ)] at h
    linear_combination (norm := module) h
  -- scalars: `r = 1 / Δ`, `w = v / Δ`, `s = (v + d) / Δ`, `κ = c / Δ`
  obtain ⟨r, hrdef⟩ : ∃ r, r = Δ⁻¹ := ⟨_, rfl⟩
  have hr : 0 ≤ r := hrdef ▸ inv_nonneg.mpr hΔ.le
  have hrΔ : r * Δ = 1 := hrdef ▸ inv_mul_cancel₀ hΔ.ne'
  have hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖ := hrdef ▸ norm_resolvent_apply_le hΔ hgap hR
  obtain ⟨w, hw⟩ : ∃ w, w = v * r := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = w + d * r := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hv0 hr
  have hdr : 0 ≤ d * r := mul_nonneg hd0 hr
  have hs4 : 4 * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hvd hr
    rw [hrΔ] at h
    linarith [show 4 * s = r * (4 * (v + d)) by rw [hs, hw]; ring]
  have hws : w ≤ s := by linarith
  -- the component along `Kᗮ` is of first order: `‖χ‖ ≤ 4 w ‖φ‖`
  have hGb : ∀ x, ‖G x‖ ≤ (d + ‖z‖) * ‖x‖ := fun x ↦ by
    rw [hG]
    exact (norm_sub_le_of_le (hd x) (norm_smul_le z x)).trans_eq (by ring)
  have hχb : ‖χ‖ ≤ 4 * w * ‖φ‖ := by
    have hin : RCLike.re ⟪χ, H₀ χ⟫_ℂ ≤ ‖χ‖ * ((v + (d + ‖z‖)) * ‖χ‖ + v * ‖φ‖) := by
      have hre : ⟪χ, H₀ χ⟫_ℂ = ⟪χ, -(V φ + V χ + G χ)⟫_ℂ := by
        rw [show H₀ χ = -(V φ + V χ + G φ + G χ) by
          simp only [map_add, hK φ hφK, zero_add] at hψ'
          linear_combination (norm := module) hψ']
        simp only [inner_neg_right, inner_add_right,
          Submodule.inner_left_of_mem_orthogonal hGφK hχ]
        ring
      rw [hre]
      refine (re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_neg]
      exact (norm_add_le_of_le (norm_add_le_of_le (hv φ) (hv χ)) (hGb χ)).trans_eq (by ring)
    have h := mul_le_mul_of_nonneg_left
      (sub_mul_norm_le_of_re_inner_le hgap hχ (by positivity) hin) hr
    have h2 : r * (Δ / 4 * ‖χ‖) ≤ r * ((Δ - (v + (d + ‖z‖))) * ‖χ‖) := by gcongr; linarith
    linarith [show r * (Δ / 4 * ‖χ‖) = r * Δ * ‖χ‖ / 4 by ring,
      show r * (v * ‖φ‖) = w * ‖φ‖ by rw [hw]; ring, show r * Δ * ‖χ‖ = ‖χ‖ by rw [hrΔ, one_mul]]
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    rw [norm_zero, mul_zero] at hχb
    exact hψ0 (by rw [norm_le_zero_iff.mp hχb, add_zero])
  have hGφb : ‖G φ‖ ≤ 4 * v * w * ‖φ‖ := by
    rw [hGφ, norm_neg]
    exact ((K.norm_starProjection_apply_le _).trans
      (norm_apply_le_mul hv hv0 hχb)).trans_eq (by ring)
  -- `t = w + (d + ‖z‖) / Δ ≤ 2 s`
  have ht2 : w + (d + ‖z‖) * r ≤ 2 * s := by
    have hzb : ‖z‖ ≤ d + 4 * v * w := by
      have h := norm_sub_le_of_le (hd φ) hGφb
      rw [hG, sub_sub_cancel, norm_smul, ← add_mul] at h
      exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hφ0)
    have h := mul_le_mul_of_nonneg_right hzb hr
    have : 4 * w * w ≤ 1 * w := by gcongr; linarith
    linarith [show (d + 4 * v * w) * r = d * r + 4 * w * w by rw [hw]; ring]
  -- the three estimates
  have hηb := norm_tail_le hK hgap hv0 hv (by positivity) hGb hR hGR h1 hr hrΔ hRb hw rfl ht2 hs4
    hφK hχ hGφK hψ' rfl rfl rfl
  have hrel := norm_component_sub_le hv0 hv (by positivity) hGb hc0 hGc hGR h3 hr hRb hw rfl rfl
    hws ht2 hs4 hφK hGφK hGφ hGφb rfl rfl rfl hηb
  rw [hG] at hrel hGφb
  refine (norm_dressed_sub_le hv0 hv hr hRb hc0 hc hDP hDR hw rfl hws hs4 hφK hφ0 hGφb hrel).imp
    id fun h ↦ h.trans_eq ?_
  rw [hs, hw, hrdef]
  field_simp

/-- **Fourth-order Feshbach–Schur bound for an eigenvector.** Let `K = ker H₀` with `H₀`
symmetric and `H₀ ≥ Δ > 0` on `Kᗮ`, let `‖V x‖ ≤ v ‖x‖` with `4 v ≤ Δ`, let `R` be the reduced
resolvent (`R x ∈ Kᗮ`, `H₀ R x = x - P x`), and let the first and third orders vanish,
`P V P = 0` and `P V R V R V P = 0`. If `(H₀ + V) ψ = z ψ` with `ψ ≠ 0` and `2 ‖z‖ ≤ Δ`, the
dressed vector `φ' = P ψ + ½ A P ψ` is nonzero and `‖H_eff φ' - z φ'‖ ≤ 32 v⁵ / Δ⁴ ‖φ'‖`, with
`H_eff` the fourth-order effective Hamiltonian. This is `norm_fourthOrder_add_sub_smul_le` for
`D = 0`. Source: arXiv:1503.02312, lines 2367–2379 (the plaquette as a fourth-order process, odd
orders vanishing); Bravyi–DiVincenzo–Loss, arXiv:1105.0675 (the Schrieffer–Wolff series to fourth
order). -/
theorem norm_fourthOrder_sub_smul_le (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {Δ v : ℝ}
    (hΔ : 0 < Δ) (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hv4 : 4 * v ≤ Δ)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0)
    (h3 : ∀ x ∈ K, K.starProjection (V (R (V (R (V x))))) = 0) {z : ℂ} (hz : 2 * ‖z‖ ≤ Δ)
    {ψ : E} (hψ0 : ψ ≠ 0) (hψ : (H₀ + V) ψ = z • ψ) :
    dressed K V R (K.starProjection ψ) ≠ 0 ∧
      ‖fourthOrder K V R (dressed K V R (K.starProjection ψ)) -
          z • dressed K V R (K.starProjection ψ)‖ ≤
        32 * v ^ 5 / Δ ^ 4 * ‖dressed K V R (K.starProjection ψ)‖ := by
  have h := norm_fourthOrder_add_sub_smul_le (D := 0) (d := 0) (c := 0) hH₀ hK hΔ hgap hv0 hv
    le_rfl (by simp) (by simp) (by simpa using hv4) hR (by simp) (by simp) h1 h3 hz hψ0
    (by simpa using hψ)
  simpa [show 32 * v ^ 2 * v ^ 3 = 32 * v ^ 5 by ring] using h

end Residual

/-- `A x ∈ K`. -/
theorem admixture_apply_mem [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) (x : E) :
    admixture K V R x ∈ K :=
  K.starProjection_apply_mem _

/-- The dressed vector of `φ ∈ K` lies in `K`. -/
theorem dressed_mem [K.HasOrthogonalProjection] (V R : E →ₗ[ℂ] E) {φ : E} (hφ : φ ∈ K) :
    dressed K V R φ ∈ K :=
  K.add_mem hφ (K.smul_mem _ (admixture_apply_mem V R φ))

/-- **`A = P V R² V P` is symmetric** when `H₀` and `V` are and `R` is the reduced resolvent. -/
theorem isSymmetric_admixture [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x) :
    (admixture K V R).IsSymmetric := fun x y ↦ by
  have hRs := isSymmetric_resolvent hH₀ hR
  simp only [admixture_apply]
  rw [K.inner_starProjection_left_eq_right, hV, hRs, hRs, hV, K.inner_starProjection_left_eq_right]

/-- **`H_eff` is symmetric** when `H₀` and `V` are, `R` is the reduced resolvent and
`P V P = 0`. Bravyi–DiVincenzo–Loss, arXiv:1105.0675 (the effective Hamiltonian is
Hermitian at every order). -/
theorem isSymmetric_fourthOrder [K.HasOrthogonalProjection] {H₀ V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hV : V.IsSymmetric)
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (h1 : ∀ x ∈ K, K.starProjection (V x) = 0) : (fourthOrder K V R).IsSymmetric := by
  have hRs := isSymmetric_resolvent hH₀ hR
  have hB : (effective K V R).IsSymmetric :=
    isSymmetric_effective hH₀ hV fun x hx ↦ by rw [(hR _).2, h1 x hx, sub_zero]
  have hA : (admixture K V R).IsSymmetric := isSymmetric_admixture hH₀ hV hR
  have hC : (connectedFourth K V R).IsSymmetric := fun x y ↦ by
    simp only [connectedFourth_apply, inner_neg_left, inner_neg_right]
    rw [K.inner_starProjection_left_eq_right, hV, hRs, hV, hRs, hV, hRs, hV,
      K.inner_starProjection_left_eq_right]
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
    have h := mul_norm_le_norm_apply hgap y.2
    have hy' : H₀ y = 0 := congrArg Subtype.val hy
    rw [hy', norm_zero] at h
    have h0 : ‖(y : E)‖ = 0 :=
      le_antisymm (by nlinarith [norm_nonneg (y : E)]) (norm_nonneg _)
    exact Subtype.ext (norm_eq_zero.mp h0)
  let e := LinearEquiv.ofInjectiveEndo T hT
  refine ⟨Kᗮ.subtype ∘ₗ (e.symm : Kᗮ →ₗ[ℂ] Kᗮ) ∘ₗ
    (Kᗮ.orthogonalProjectionOnto : E →ₗ[ℂ] Kᗮ), fun x ↦ ⟨(e.symm _).2, ?_⟩⟩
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
