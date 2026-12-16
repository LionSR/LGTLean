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

The proof is that of `LGT.Feshbach.norm_fourthOrder_sub_smul_le` with the scalar `z` replaced by
the operator `G = D - z`, which commutes with `P` and `R`. With `ξ = R V φ`,
`τ₁ = R (V ξ + G ξ)`, `τ₂ = R (V τ₁ + G τ₁)` and `η = χ + ξ - τ₁ + τ₂`, the gap of `H₀` gives
`‖η‖ = O(v (v + d)³ / Δ⁴) ‖φ‖`. The component along `K` reads `-G φ = B φ + C φ + A G φ + ε`:
`G` reaches `φ` through `R` and `V` at the cost of commutators `[D, V]`, and `G φ = -P V χ` is of
second order, so that `G` is never applied to a remainder of order lower than three. The dressing
`φ' = (1 + ½ A) φ` symmetrizes as before, up to the commutator `½ [D, A] φ`.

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
* `LGT.Feshbach.norm_fourthOrder_add_sub_smul_le` — the residual bound for the dressed vector.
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
  have h1 := norm_sub_le (D (V x)) (V (D x))
  have h2 := (hd (V x)).trans (mul_le_mul_of_nonneg_left (hv x) hd0)
  have h3 := (hv (D x)).trans (mul_le_mul_of_nonneg_left (hd x) hv0)
  have e : d * (v * ‖x‖) + v * (d * ‖x‖) = 2 * d * v * ‖x‖ := by ring
  linarith

omit [InnerProductSpace ℂ E] in
/-- A composition step of operator bounds. -/
private theorem norm_le_chain {f : E → E} {c : ℝ} (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) (hc : 0 ≤ c)
    {x : E} {b : ℝ} (hx : ‖x‖ ≤ b) : ‖f x‖ ≤ c * b :=
  (hf x).trans (mul_le_mul_of_nonneg_left hx hc)

/-- **The gap on a vector of `Kᗮ`**: if `⟨y, H₀ y⟩ ≤ ‖y‖ (a ‖y‖ + b)`, then
`(Δ - a) ‖y‖ ≤ b`. -/
private theorem sub_mul_norm_le_of_re_inner_le {H₀ : E →ₗ[ℂ] E} {Δ a b : ℝ}
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) {y : E} (hy : y ∈ Kᗮ) (hb : 0 ≤ b)
    (h : RCLike.re ⟪y, H₀ y⟫_ℂ ≤ ‖y‖ * (a * ‖y‖ + b)) : (Δ - a) * ‖y‖ ≤ b := by
  have hg := (hgap y hy).trans h
  rcases (norm_nonneg y).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    exact hb
  · nlinarith

/-- **The truncated Neumann series with the operator `G = D - z`.** For `ψ = φ + χ` with
`(H₀ + V + G) ψ = 0`, `φ ∈ K`, `P V φ = 0`, `G` commuting with `R`, and
`ξ = R V φ`, `τ₁ = R (V ξ + G ξ)`, `τ₂ = R (V τ₁ + G τ₁)`, `η = χ + ξ - τ₁ + τ₂`,
`H₀ η = -G φ - G η - V η + P V ξ - P V τ₁ + (V τ₂ + G τ₂)`. -/
private theorem apply_eta_eq_add [K.HasOrthogonalProjection] {H₀ V G R : E →ₗ[ℂ] E}
    (hR : ∀ x, R x ∈ Kᗮ ∧ H₀ (R x) = x - K.starProjection x)
    (hGR : ∀ x, G (R x) = R (G x)) {φ χ ξ τ₁ τ₂ : E} (hφ0 : H₀ φ = 0)
    (h1φ : K.starProjection (V φ) = 0) (hψ : H₀ (φ + χ) + V (φ + χ) + G (φ + χ) = 0)
    (hξ : ξ = R (V φ)) (hτ₁ : τ₁ = R (V ξ + G ξ)) (hτ₂ : τ₂ = R (V τ₁ + G τ₁)) :
    H₀ (χ + ξ - τ₁ + τ₂) = -G φ - G (χ + ξ - τ₁ + τ₂) - V (χ + ξ - τ₁ + τ₂) +
      K.starProjection (V ξ) - K.starProjection (V τ₁) + (V τ₂ + G τ₂) := by
  have hP0 : ∀ x, K.starProjection (R x) = 0 := fun x ↦
    (K.starProjection_apply_eq_zero_iff).mpr (hR x).1
  have hHξ : H₀ ξ = V φ := by rw [hξ, (hR _).2, h1φ, sub_zero]
  have hPGξ : K.starProjection (G ξ) = 0 := by rw [hξ, hGR, hP0]
  have hHτ₁ : H₀ τ₁ = V ξ + G ξ - K.starProjection (V ξ) := by
    rw [hτ₁, (hR _).2, map_add, hPGξ, add_zero]
  have hPGτ₁ : K.starProjection (G τ₁) = 0 := by rw [hτ₁, hGR, hP0]
  have hHτ₂ : H₀ τ₂ = V τ₁ + G τ₁ - K.starProjection (V τ₁) := by
    rw [hτ₂, (hR _).2, map_add, hPGτ₁, add_zero]
  rw [map_add, map_add, map_add, hφ0, zero_add] at hψ
  simp only [map_add, map_sub, hHξ, hHτ₁, hHτ₂]
  linear_combination (norm := module) hψ


/-- **The remainder along `Kᗮ`.** Under the hypotheses of `apply_eta_eq_add`, with the gap
`H₀ ≥ Δ` on `Kᗮ`, `‖V‖ ≤ v`, `‖G‖ ≤ g`, `‖R‖ ≤ r = 1 / Δ`, `t = (v + g) r ≤ 2 s` and
`4 s ≤ 1`: `‖χ + ξ - τ₁ + τ₂‖ ≤ 16 s³ (v / Δ) ‖φ‖`. -/
private theorem norm_tail_le [K.HasOrthogonalProjection] {H₀ V R G : E →ₗ[ℂ] E}
    (hK : ∀ x ∈ K, H₀ x = 0) {Δ v g r w t s : ℝ}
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
  have hT : ∀ y, ‖R (V y + G y)‖ ≤ t * ‖y‖ := by
    intro y
    refine (hRb _).trans ?_
    have := norm_add_le (V y) (G y)
    have h2 : r * ‖V y + G y‖ ≤ r * (v * ‖y‖ + g * ‖y‖) :=
      mul_le_mul_of_nonneg_left (by linarith [hv y, hGb y]) hr
    have e : r * (v * ‖y‖ + g * ‖y‖) = t * ‖y‖ := by rw [ht, hw]; ring
    linarith
  have hξb : ‖ξ‖ ≤ w * ‖φ‖ := by
    rw [hξ]
    refine ((hRb _).trans (mul_le_mul_of_nonneg_left (hv φ) hr)).trans_eq ?_
    rw [hw]
    ring
  have hτ₂b : ‖τ₂‖ ≤ t * (t * (w * ‖φ‖)) := by
    rw [hτ₂, hτ₁]
    exact norm_le_chain hT ht0 (norm_le_chain hT ht0 hξb)
  have hmem : ∀ x, R x ∈ Kᗮ := fun x ↦ (hR x).1
  have hηK : χ + ξ - τ₁ + τ₂ ∈ Kᗮ :=
    Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.add_mem _ hχ (hξ ▸ hmem _))
      (hτ₁ ▸ hmem _)) (hτ₂ ▸ hmem _)
  have key := apply_eta_eq_add hR hGR (hK φ hφK) (h1 φ hφK) hψ hξ hτ₁ hτ₂
  generalize χ + ξ - τ₁ + τ₂ = η at key hηK ⊢
  have hin : RCLike.re ⟪η, H₀ η⟫_ℂ ≤ ‖η‖ * ((v + g) * ‖η‖ + (v + g) * ‖τ₂‖) := by
    have hre : ⟪η, H₀ η⟫_ℂ = ⟪η, -G η - V η + (V τ₂ + G τ₂)⟫_ℂ := by
      have o1 : ⟪η, G φ⟫_ℂ = 0 := Submodule.inner_left_of_mem_orthogonal hGφK hηK
      have o2 : ∀ x, ⟪η, K.starProjection x⟫_ℂ = 0 := fun x ↦
        Submodule.inner_left_of_mem_orthogonal (K.starProjection_apply_mem x) hηK
      rw [key]
      simp only [inner_add_right, inner_sub_right, inner_neg_right, o1, o2]
      ring
    rw [hre]
    refine (re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h1' := norm_add_le (-G η - V η) (V τ₂ + G τ₂)
    have h2' := norm_sub_le (-G η) (V η)
    have h3' := norm_add_le (V τ₂) (G τ₂)
    rw [norm_neg] at h2'
    linarith [hv η, hGb η, hv τ₂, hGb τ₂]
  have h := sub_mul_norm_le_of_re_inner_le hgap hηK (by positivity) hin
  have h2 := mul_le_mul_of_nonneg_left h hr
  have e1 : r * ((Δ - (v + g)) * ‖η‖) = (1 - t) * ‖η‖ := by
    rw [ht, hw]
    linear_combination ‖η‖ * hrΔ
  have e2 : r * ((v + g) * ‖τ₂‖) = t * ‖τ₂‖ := by rw [ht, hw]; ring
  rw [e1, e2] at h2
  have h3 : ‖η‖ ≤ 2 * t * ‖τ₂‖ := by
    nlinarith only [h2, norm_nonneg η, ht2, hs4, norm_nonneg τ₂, ht0]
  have h4 := mul_le_mul_of_nonneg_left hτ₂b (by positivity : (0 : ℝ) ≤ 2 * t)
  have h5 : t ^ 3 ≤ (2 * s) ^ 3 := pow_le_pow_left₀ ht0 ht2 3
  have h6 := mul_le_mul_of_nonneg_right h5 (mul_nonneg hw0 (norm_nonneg φ))
  have e3 : 2 * t * (t * (t * (w * ‖φ‖))) = 2 * (t ^ 3 * (w * ‖φ‖)) := by ring
  have e4 : (2 * s) ^ 3 * (w * ‖φ‖) = 8 * (s ^ 3 * (w * ‖φ‖)) := by ring
  linarith

/-- **The component along `K`.** Under the hypotheses of `norm_tail_le`, with `P V R V R V P = 0`,
`G` commuting with `P` up to `G φ ∈ K`, `G φ = -P V χ`, `‖G φ‖ ≤ 4 v w ‖φ‖` and
`‖G V x - V G x‖ ≤ c ‖x‖`: `-G φ = B φ + C φ + A G φ + ε` with
`‖ε‖ ≤ (28 v w s³ + 2 κ w) ‖φ‖`, `κ = c / Δ`. -/
private theorem norm_component_sub_le [K.HasOrthogonalProjection] {V R G : E →ₗ[ℂ] E}
    {v g c r w t s κ : ℝ} (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hg0 : 0 ≤ g)
    (hGb : ∀ x, ‖G x‖ ≤ g * ‖x‖) (hc0 : 0 ≤ c) (hGc : ∀ x, ‖G (V x) - V (G x)‖ ≤ c * ‖x‖)
    (hGR : ∀ x, G (R x) = R (G x))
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
  have hPφ : K.starProjection φ = φ := Submodule.starProjection_eq_self_iff.mpr hφK
  obtain ⟨η, hη⟩ : ∃ η, η = χ + ξ - τ₁ + τ₂ := ⟨_, rfl⟩
  rw [← hη] at hηb
  have hχη : χ = η - ξ + τ₁ - τ₂ := by rw [hη]; abel
  have hBφ : effective K V R φ = -K.starProjection (V ξ) := by rw [effective_apply, hPφ, hξ]
  have hCφ : connectedFourth K V R φ = -K.starProjection (V (R (V (R (V ξ))))) := by
    rw [connectedFourth_apply, hPφ, hξ]
  obtain ⟨κφ, hκφ⟩ : ∃ y, y = G (V φ) - V (G φ) := ⟨_, rfl⟩
  have hGξ : G ξ = R (V (G φ) + κφ) := by
    rw [hξ, hGR, hκφ]
    abel_nf
  have hAGφ : admixture K V R (G φ) = K.starProjection (V (R (R (V (G φ))))) := by
    rw [admixture_apply, Submodule.starProjection_eq_self_iff.mpr hGφK]
  have hPVτ₁ : K.starProjection (V τ₁) =
      admixture K V R (G φ) + K.starProjection (V (R (R κφ))) := by
    rw [hτ₁, hGξ]
    simp only [map_add]
    rw [hξ, h3 φ hφK, zero_add, hAGφ]
  have hVτ₁ : V τ₁ = V (R (V ξ)) + V (R (G ξ)) := by rw [hτ₁, map_add, map_add]
  have hPVτ₂ : K.starProjection (V τ₂) = -connectedFourth K V R φ +
      K.starProjection (V (R (V (R (G ξ))))) + K.starProjection (V (R (G τ₁))) := by
    rw [hτ₂, hCφ, neg_neg]
    simp only [map_add]
    rw [hVτ₁]
    simp only [map_add]
  have hrel : -G φ - (effective K V R φ + connectedFourth K V R φ + admixture K V R (G φ)) =
      K.starProjection (V η) + K.starProjection (V (R (R κφ))) -
        K.starProjection (V (R (V (R (G ξ))))) - K.starProjection (V (R (G τ₁))) := by
    have hPVχ : K.starProjection (V χ) = K.starProjection (V η) - K.starProjection (V ξ) +
        K.starProjection (V τ₁) - K.starProjection (V τ₂) := by
      rw [hχη]
      simp only [map_add, map_sub]
    rw [show -G φ = K.starProjection (V χ) by rw [hGφ, neg_neg], hPVχ, hPVτ₁, hPVτ₂, hBφ]
    abel
  rw [hrel]
  -- bounds on the four terms
  have hP1 : ∀ x, ‖K.starProjection x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul]
    exact K.norm_starProjection_apply_le x
  have hκφb : ‖κφ‖ ≤ c * ‖φ‖ := hκφ ▸ hGc φ
  have hξb : ‖ξ‖ ≤ w * ‖φ‖ := by
    rw [hξ]
    refine ((hRb _).trans (mul_le_mul_of_nonneg_left (hv φ) hr)).trans_eq ?_
    rw [hw]
    ring
  have hGξb : ‖G ξ‖ ≤ (4 * v * w ^ 2 + κ) * ‖φ‖ := by
    rw [hGξ]
    refine (hRb _).trans ?_
    have h1' := norm_add_le (V (G φ)) κφ
    have h2' := (hv (G φ)).trans (mul_le_mul_of_nonneg_left hGφb hv0)
    have h3' : r * ‖V (G φ) + κφ‖ ≤ r * (v * (4 * v * w * ‖φ‖) + c * ‖φ‖) :=
      mul_le_mul_of_nonneg_left (by linarith only [h1', h2', hκφb]) hr
    have e : r * (v * (4 * v * w * ‖φ‖) + c * ‖φ‖) = (4 * v * w ^ 2 + κ) * ‖φ‖ := by
      rw [hκ, hw]
      ring
    linarith only [h3', e]
  have hb1 : ‖K.starProjection (V η)‖ ≤ 16 * (v * w * s ^ 3) * ‖φ‖ := by
    refine (K.norm_starProjection_apply_le _).trans ((hv η).trans ?_)
    have h := mul_le_mul_of_nonneg_left hηb hv0
    have e : v * (16 * s ^ 3 * (w * ‖φ‖)) = 16 * (v * w * s ^ 3) * ‖φ‖ := by ring
    linarith only [h, e]
  have hb2 : ‖K.starProjection (V (R (R κφ)))‖ ≤ κ * w * ‖φ‖ := by
    refine (norm_le_chain hP1 zero_le_one (norm_le_chain hv hv0 (norm_le_chain hRb hr
      (norm_le_chain hRb hr hκφb)))).trans_eq ?_
    rw [hκ, hw]
    ring
  have hb3 : ‖K.starProjection (V (R (V (R (G ξ)))))‖ ≤
      w ^ 2 * ((4 * v * w ^ 2 + κ) * ‖φ‖) := by
    refine (norm_le_chain hP1 zero_le_one (norm_le_chain hv hv0 (norm_le_chain hRb hr
      (norm_le_chain hv hv0 (norm_le_chain hRb hr hGξb))))).trans_eq ?_
    rw [hw]
    ring
  obtain ⟨κξ, hκξ⟩ : ∃ y, y = G (V ξ) - V (G ξ) := ⟨_, rfl⟩
  have hGτ₁ : G τ₁ = R (V (G ξ) + κξ + G (G ξ)) := by
    rw [hτ₁, hGR, map_add, hκξ]
    abel_nf
  have hGτ₁b : ‖G τ₁‖ ≤ t * ((4 * v * w ^ 2 + κ) * ‖φ‖) + κ * (w * ‖φ‖) := by
    rw [hGτ₁]
    refine (hRb _).trans ?_
    have h1' := norm_add_le (V (G ξ) + κξ) (G (G ξ))
    have h2' := norm_add_le (V (G ξ)) κξ
    have h3' : ‖κξ‖ ≤ c * (w * ‖φ‖) := hκξ ▸ norm_le_chain hGc hc0 hξb
    have h5' := mul_le_mul_of_nonneg_left hGξb (add_nonneg hv0 hg0)
    have h4' : r * ‖V (G ξ) + κξ + G (G ξ)‖ ≤
        r * ((v + g) * ((4 * v * w ^ 2 + κ) * ‖φ‖) + c * (w * ‖φ‖)) := by
      refine mul_le_mul_of_nonneg_left ?_ hr
      linarith only [h1', h2', h3', h5', hv (G ξ), hGb (G ξ)]
    have e : r * ((v + g) * ((4 * v * w ^ 2 + κ) * ‖φ‖) + c * (w * ‖φ‖)) =
        t * ((4 * v * w ^ 2 + κ) * ‖φ‖) + κ * (w * ‖φ‖) := by
      rw [ht, hκ, hw]
      ring
    linarith only [h4', e]
  have hb4 : ‖K.starProjection (V (R (G τ₁)))‖ ≤
      w * (t * ((4 * v * w ^ 2 + κ) * ‖φ‖) + κ * (w * ‖φ‖)) := by
    refine (norm_le_chain hP1 zero_le_one (norm_le_chain hv hv0 (norm_le_chain hRb hr
      hGτ₁b))).trans_eq ?_
    rw [hw]
    ring
  -- the coefficients
  have hw2 : w ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hw0 hws 2
  have hw3 : w ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hw0 hws 3
  have hs0 : 0 ≤ s := hw0.trans hws
  have c1 : v * w ^ 4 ≤ v * w * s ^ 3 := by
    have := mul_le_mul_of_nonneg_left hw3 (mul_nonneg hv0 hw0)
    linarith only [this]
  have c2 : v * w ^ 3 * t ≤ 2 * (v * w * s ^ 3) := by
    have h1' : w ^ 2 * t ≤ s ^ 2 * (2 * s) := mul_le_mul hw2 ht2 ht0 (sq_nonneg s)
    have := mul_le_mul_of_nonneg_left h1' (mul_nonneg hv0 hw0)
    linarith only [this]
  have c3 : κ * w * (2 * w + t) ≤ κ * w * 1 :=
    mul_le_mul_of_nonneg_left (by linarith only [hws, ht2, hs4]) (mul_nonneg hκ0 hw0)
  have hcoef : 16 * (v * w * s ^ 3) + κ * w + w ^ 2 * (4 * v * w ^ 2 + κ) +
      w * (t * (4 * v * w ^ 2 + κ) + κ * w) ≤ 28 * (v * w * s ^ 3) + 2 * (κ * w) := by
    linarith only [c1, c2, c3]
  have hcφ := mul_le_mul_of_nonneg_right hcoef (norm_nonneg φ)
  have t1 := norm_sub_le (K.starProjection (V η) + K.starProjection (V (R (R κφ))) -
    K.starProjection (V (R (V (R (G ξ)))))) (K.starProjection (V (R (G τ₁))))
  have t2 := norm_sub_le (K.starProjection (V η) + K.starProjection (V (R (R κφ))))
    (K.starProjection (V (R (V (R (G ξ))))))
  have t3 := norm_add_le (K.starProjection (V η)) (K.starProjection (V (R (R κφ))))
  linarith only [t1, t2, t3, hb1, hb2, hb3, hb4, hcφ]

/-- **The dressing.** For `φ ∈ K`, `φ ≠ 0`, with `G φ = D φ - z φ`, `‖G φ‖ ≤ 4 v w ‖φ‖` and
`-G φ = B φ + C φ + A G φ + ε`, `‖ε‖ ≤ (28 v w s³ + 2 κ w) ‖φ‖`, the dressed vector
`φ' = φ + ½ A φ` is nonzero and `‖(H_eff + D) φ' - z φ'‖ ≤ (32 v w s³ + 4 κ w) ‖φ'‖`. The
commutator `[D, A]` costs `2 κ w ‖φ‖`. -/
private theorem norm_dressed_sub_le [K.HasOrthogonalProjection] {D V R : E →ₗ[ℂ] E}
    {v c r w s κ : ℝ} (hv0 : 0 ≤ v) (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hr : 0 ≤ r)
    (hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖) (hc0 : 0 ≤ c) (hc : ∀ x, ‖D (V x) - V (D x)‖ ≤ c * ‖x‖)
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
  have hBb : ∀ x, ‖effective K V R x‖ ≤ v * w * ‖x‖ := fun x ↦
    (norm_effective_apply_le hv0 hv hr hRb x).trans_eq (by rw [hw])
  have hAb : ∀ x, ‖admixture K V R x‖ ≤ w ^ 2 * ‖x‖ := fun x ↦
    (norm_admixture_apply_le hv0 hv hr hRb x).trans_eq (by rw [hw])
  have hCb : ∀ x, ‖connectedFourth K V R x‖ ≤ v * w ^ 3 * ‖x‖ := fun x ↦
    (norm_connectedFourth_apply_le hv0 hv hr hRb x).trans_eq (by rw [hw])
  obtain ⟨ε, hε⟩ : ∃ ε, ε = -(D φ - z • φ) - (effective K V R φ + connectedFourth K V R φ +
      admixture K V R (D φ - z • φ)) := ⟨_, rfl⟩
  rw [← hε] at hrel
  -- the commutator `[D, A] φ`
  have hcomA : D (admixture K V R φ) - admixture K V R (D φ) =
      K.starProjection (V (R (R (D (V φ) - V (D φ))))) +
        K.starProjection (D (V (R (R (V φ)))) - V (D (R (R (V φ))))) := by
    rw [admixture_apply, admixture_apply, hPφ, ← hDP φ, hPφ, hDP, hDR, hDR]
    simp only [map_sub]
    abel
  have hP1 : ∀ x, ‖K.starProjection x‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul]
    exact K.norm_starProjection_apply_le x
  have hcomAb : ‖D (admixture K V R φ) - admixture K V R (D φ)‖ ≤ 2 * (κ * w) * ‖φ‖ := by
    rw [hcomA]
    have h1 : ‖K.starProjection (V (R (R (D (V φ) - V (D φ)))))‖ ≤ 1 * (v * (r * (r *
        (c * ‖φ‖)))) :=
      norm_le_chain hP1 zero_le_one (norm_le_chain hv hv0 (norm_le_chain hRb hr
        (norm_le_chain hRb hr (hc φ))))
    have h2 : ‖K.starProjection (D (V (R (R (V φ)))) - V (D (R (R (V φ)))))‖ ≤
        1 * (c * (r * (r * (v * ‖φ‖)))) :=
      norm_le_chain hP1 zero_le_one (norm_le_chain hc hc0 (norm_le_chain hRb hr
        (norm_le_chain hRb hr (hv φ))))
    have h3 := norm_add_le (K.starProjection (V (R (R (D (V φ) - V (D φ))))))
      (K.starProjection (D (V (R (R (V φ)))) - V (D (R (R (V φ))))))
    have e : 1 * (v * (r * (r * (c * ‖φ‖)))) + 1 * (c * (r * (r * (v * ‖φ‖)))) =
        2 * (κ * w) * ‖φ‖ := by
      rw [hκ, hw]
      ring
    linarith only [h1, h2, h3, e]
  -- the residual
  have hfin : fourthOrder K V R (dressed K V R φ) + D (dressed K V R φ) -
      z • dressed K V R φ =
      -ε + (2⁻¹ : ℂ) • admixture K V R (-(D φ - z • φ) - effective K V R φ) +
        (2⁻¹ : ℂ) • (D (admixture K V R φ) - admixture K V R (D φ)) +
        ((2⁻¹ : ℂ) • connectedFourth K V R (admixture K V R φ) -
          (4⁻¹ : ℂ) • admixture K V R (effective K V R (admixture K V R φ)) -
          (4⁻¹ : ℂ) • effective K V R (admixture K V R (admixture K V R φ))) := by
    rw [dressed, fourthOrder_apply]
    simp only [map_add, map_sub, map_smul, map_neg] at hε ⊢
    linear_combination (norm := module) hε
  have h2n : ‖(2⁻¹ : ℂ)‖ = 1 / 2 := by norm_num
  have h4n : ‖(4⁻¹ : ℂ)‖ = 1 / 4 := by norm_num
  -- `ε₂ = -G φ - B φ = C φ + A G φ + ε`
  have hε₂ : ‖-(D φ - z • φ) - effective K V R φ‖ ≤
      (5 * (v * w ^ 3) + (28 * (v * w * s ^ 3) + 2 * (κ * w))) * ‖φ‖ := by
    have e : -(D φ - z • φ) - effective K V R φ =
        connectedFourth K V R φ + admixture K V R (D φ - z • φ) + ε := by
      rw [hε]
      abel
    rw [e]
    have h1 := norm_add_le (connectedFourth K V R φ + admixture K V R (D φ - z • φ)) ε
    have h2 := norm_add_le (connectedFourth K V R φ) (admixture K V R (D φ - z • φ))
    have h3 := (hAb (D φ - z • φ)).trans (mul_le_mul_of_nonneg_left hGφb (sq_nonneg w))
    have e2 : w ^ 2 * (4 * v * w * ‖φ‖) = 4 * (v * w ^ 3) * ‖φ‖ := by ring
    have e3 : v * w ^ 3 * ‖φ‖ = (v * w ^ 3) * ‖φ‖ := rfl
    linarith only [h1, h2, h3, e2, hCb φ, hrel, e3]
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
    have h2' := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hw4 2) hn.le
    have e : (1 / 4 : ℝ) ^ 2 * ‖φ‖ = 1 / 16 * ‖φ‖ := by norm_num
    linarith [hAb φ]
  refine ⟨fun h0 ↦ by rw [h0, norm_zero] at hφ'; linarith, ?_⟩
  rw [hfin]
  -- the final count
  have hA2 := (hAb (-(D φ - z • φ) - effective K V R φ)).trans
    (mul_le_mul_of_nonneg_left hε₂ (sq_nonneg w))
  have t1 := norm_add_le (-ε + (2⁻¹ : ℂ) • admixture K V R (-(D φ - z • φ) - effective K V R φ) +
    (2⁻¹ : ℂ) • (D (admixture K V R φ) - admixture K V R (D φ)))
    ((2⁻¹ : ℂ) • connectedFourth K V R (admixture K V R φ) -
      (4⁻¹ : ℂ) • admixture K V R (effective K V R (admixture K V R φ)) -
      (4⁻¹ : ℂ) • effective K V R (admixture K V R (admixture K V R φ)))
  have t2 := norm_add_le (-ε + (2⁻¹ : ℂ) • admixture K V R (-(D φ - z • φ) - effective K V R φ))
    ((2⁻¹ : ℂ) • (D (admixture K V R φ) - admixture K V R (D φ)))
  have t3 := norm_add_le (-ε) ((2⁻¹ : ℂ) • admixture K V R (-(D φ - z • φ) - effective K V R φ))
  rw [norm_neg] at t3
  rw [norm_smul, h2n] at t2 t3
  -- monomials
  have hw2 : w ^ 2 ≤ 1 / 16 := by nlinarith
  have hw4' : w ^ 4 ≤ s ^ 3 * (1 / 4) := by
    have h1' : w ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hw0 hws 3
    have := mul_le_mul h1' hw4 hw0 (by positivity)
    nlinarith only [this]
  have hU0 : 0 ≤ v * w * s ^ 3 := by positivity
  have m1 : v * w ^ 5 ≤ (v * w * s ^ 3) * (1 / 4) := by
    have := mul_le_mul_of_nonneg_left hw4' (mul_nonneg hv0 hw0)
    nlinarith only [this]
  have m2 : w ^ 2 * (v * w ^ 3) = v * w ^ 5 := by ring
  have m3 := mul_le_mul_of_nonneg_right hw2 hU0
  have m4 := mul_le_mul_of_nonneg_right hw2 (mul_nonneg hκ0 hw0)
  have hcoef : 1 * (28 * (v * w * s ^ 3) + 2 * (κ * w)) +
      1 / 2 * (w ^ 2 * (5 * (v * w ^ 3) + (28 * (v * w * s ^ 3) + 2 * (κ * w)))) +
      1 / 2 * (2 * (κ * w)) + w * (v * w ^ 4) ≤
        31 / 32 * (32 * (v * w * s ^ 3) + 4 * (κ * w)) := by
    have e : w * (v * w ^ 4) = v * w ^ 5 := by ring
    nlinarith only [m1, m2, m3, m4, e, hU0, hκ0, hw0]
  have hfφ := mul_le_mul_of_nonneg_right hcoef hn.le
  have hfφ' := mul_le_mul_of_nonneg_left hφ' (by positivity : (0 : ℝ) ≤
    32 * (v * w * s ^ 3) + 4 * (κ * w))
  nlinarith only [t1, t2, t3, hrel, hA2, hcomAb, hε₃, hfφ, hfφ']

/-- **Fourth-order Feshbach–Schur bound with a term commuting with `H₀`.** Let `K = ker H₀` with
`H₀` symmetric and `H₀ ≥ Δ > 0` on `Kᗮ`, let `‖V x‖ ≤ v ‖x‖`, let `R` be the reduced resolvent,
and let the first and third orders vanish, `P V P = 0` and `P V R V R V P = 0`. Let `D` commute
with `P` and `R`, with `‖D x‖ ≤ d ‖x‖` and `‖D V x - V D x‖ ≤ c ‖x‖`, and `4 (v + d) ≤ Δ`. If
`(H₀ + D + V) ψ = z ψ` with `ψ ≠ 0` and `2 ‖z‖ ≤ Δ`, the dressed vector `φ' = P ψ + ½ A P ψ` is
nonzero and `‖(H_eff + D) φ' - z φ'‖ ≤ (32 v² (v + d)³ / Δ⁴ + 4 c v / Δ²) ‖φ'‖`, with `H_eff`
the fourth-order effective Hamiltonian of `V`. Source: arXiv:1303.5040v3, lines 1075–1139 (the
loop method with the electric term, the first order `P₀ H₁ P₀ = H_E`); Bravyi–DiVincenzo–Loss,
arXiv:1105.0675 (the Schrieffer–Wolff series to fourth order). -/
theorem norm_fourthOrder_add_sub_smul_le [K.HasOrthogonalProjection] {H₀ D V R : E →ₗ[ℂ] E}
    (hH₀ : H₀.IsSymmetric) (hK : ∀ x ∈ K, H₀ x = 0) {Δ v d c : ℝ} (hΔ : 0 < Δ)
    (hgap : ∀ x ∈ Kᗮ, Δ * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H₀ x⟫_ℂ) (hv0 : 0 ≤ v)
    (hv : ∀ x, ‖V x‖ ≤ v * ‖x‖) (hd0 : 0 ≤ d) (hd : ∀ x, ‖D x‖ ≤ d * ‖x‖)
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
  have hGP : ∀ x, G (K.starProjection x) = K.starProjection (G x) := fun x ↦ by
    rw [hG, hG, map_sub, map_smul, hDP]
  have hGR : ∀ x, G (R x) = R (G x) := fun x ↦ by rw [hG, hG, map_sub, map_smul, hDR]
  have hGc : ∀ x, ‖G (V x) - V (G x)‖ ≤ c * ‖x‖ := fun x ↦ by
    have e : G (V x) - V (G x) = D (V x) - V (D x) := by
      rw [hG, hG, map_sub, map_smul]
      abel
    rw [e]
    exact hc x
  have hψG : H₀ ψ + V ψ + G ψ = 0 := by
    have h := hψ
    simp only [LinearMap.add_apply] at h
    rw [hG]
    linear_combination (norm := module) h
  have hφK : K.starProjection ψ ∈ K := K.starProjection_apply_mem ψ
  have hχ : ψ - K.starProjection ψ ∈ Kᗮ := K.sub_starProjection_mem_orthogonal ψ
  have hψ' : H₀ (K.starProjection ψ + (ψ - K.starProjection ψ)) +
      V (K.starProjection ψ + (ψ - K.starProjection ψ)) +
        G (K.starProjection ψ + (ψ - K.starProjection ψ)) = 0 := by
    rw [add_sub_cancel]
    exact hψG
  have hψ0' : K.starProjection ψ + (ψ - K.starProjection ψ) ≠ 0 := by
    rwa [add_sub_cancel]
  generalize K.starProjection ψ = φ at hφK hχ hψ' hψ0' ⊢
  generalize ψ - φ = χ at hχ hψ' hψ0'
  have hPφ : K.starProjection φ = φ := Submodule.starProjection_eq_self_iff.mpr hφK
  have hPχ : K.starProjection χ = 0 := (K.starProjection_apply_eq_zero_iff).mpr hχ
  have hH₀φ : H₀ φ = 0 := hK φ hφK
  have hH₀χ : H₀ χ = -(V φ + V χ + G φ + G χ) := by
    have h := hψ'
    rw [map_add, map_add, map_add, hH₀φ, zero_add] at h
    linear_combination (norm := module) h
  have hGφK : G φ ∈ K := by
    rw [← hPφ, hGP]
    exact K.starProjection_apply_mem _
  have hGφ : G φ = -K.starProjection (V χ) := by
    have h := congrArg K.starProjection hψ'
    have hHχ : K.starProjection (H₀ χ) = 0 :=
      (K.starProjection_apply_eq_zero_iff).mpr (apply_mem_orthogonal hH₀ hK hχ)
    simp only [map_add, map_zero, hH₀φ, hHχ, h1 φ hφK, ← hGP, hPφ, hPχ, zero_add,
      add_zero] at h
    linear_combination (norm := module) h
  -- scalars: `r = 1 / Δ`, `w = v / Δ`, `s = (v + d) / Δ`, `κ = c / Δ`
  obtain ⟨r, hrdef⟩ : ∃ r, r = Δ⁻¹ := ⟨_, rfl⟩
  have hr : 0 ≤ r := hrdef ▸ inv_nonneg.mpr hΔ.le
  have hrΔ : r * Δ = 1 := hrdef ▸ inv_mul_cancel₀ hΔ.ne'
  have hRb : ∀ x, ‖R x‖ ≤ r * ‖x‖ := hrdef ▸ norm_resolvent_apply_le hΔ hgap hR
  obtain ⟨w, hw⟩ : ∃ w, w = v * r := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = w + d * r := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = c * r := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg hv0 hr
  have hdr : 0 ≤ d * r := mul_nonneg hd0 hr
  have hs4 : 4 * s ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hvd hr
    rw [hrΔ] at h
    have e : 4 * s = r * (4 * (v + d)) := by rw [hs, hw]; ring
    linarith
  have hws : w ≤ s := by linarith
  have hw4 : w ≤ 1 / 4 := by linarith
  -- the component along `Kᗮ` is of first order: `‖χ‖ ≤ 4 w ‖φ‖`
  have hGb' : ∀ x, ‖G x‖ ≤ (d + ‖z‖) * ‖x‖ := fun x ↦ by
    rw [hG]
    have := norm_sub_le (D x) (z • x)
    rw [norm_smul] at this
    linarith [hd x]
  have hχb : ‖χ‖ ≤ 4 * w * ‖φ‖ := by
    have hin : RCLike.re ⟪χ, H₀ χ⟫_ℂ ≤ ‖χ‖ * ((v + (d + ‖z‖)) * ‖χ‖ + v * ‖φ‖) := by
      have hre : ⟪χ, H₀ χ⟫_ℂ = ⟪χ, -(V φ + V χ + G χ)⟫_ℂ := by
        rw [hH₀χ]
        simp only [inner_neg_right, inner_add_right,
          Submodule.inner_left_of_mem_orthogonal hGφK hχ]
        ring
      rw [hre]
      refine (re_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [norm_neg]
      have := norm_add_le (V φ + V χ) (G χ)
      have := norm_add_le (V φ) (V χ)
      linarith [hv φ, hv χ, hGb' χ]
    have h := sub_mul_norm_le_of_re_inner_le hgap hχ (by positivity) hin
    have h2 : Δ / 4 * ‖χ‖ ≤ (Δ - (v + (d + ‖z‖))) * ‖χ‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg χ)
    have h3 := mul_le_mul_of_nonneg_left (h2.trans h) hr
    have e1 : r * (Δ / 4 * ‖χ‖) = ‖χ‖ / 4 := by
      rw [show r * (Δ / 4 * ‖χ‖) = r * Δ * ‖χ‖ / 4 by ring, hrΔ, one_mul]
    have e2 : r * (v * ‖φ‖) = w * ‖φ‖ := by rw [hw]; ring
    linarith
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    rw [norm_zero, mul_zero] at hχb
    have : χ = 0 := norm_le_zero_iff.mp hχb
    exact hψ0' (by rw [this, add_zero])
  have hn : 0 < ‖φ‖ := norm_pos_iff.mpr hφ0
  have hGφb : ‖G φ‖ ≤ 4 * v * w * ‖φ‖ := by
    rw [hGφ, norm_neg]
    refine (K.norm_starProjection_apply_le _).trans ((hv χ).trans ?_)
    have := mul_le_mul_of_nonneg_left hχb hv0
    linarith
  have hzb : ‖z‖ ≤ d + 4 * v * w := by
    have h := norm_sub_le (D φ) (G φ)
    have e : D φ - G φ = z • φ := by rw [hG]; abel
    rw [e, norm_smul] at h
    have : ‖z‖ * ‖φ‖ ≤ (d + 4 * v * w) * ‖φ‖ := by linarith [hd φ]
    exact le_of_mul_le_mul_right this hn
  -- `g = d + ‖z‖` and `t = w + g / Δ ≤ 2 s`
  obtain ⟨g, hgdef⟩ : ∃ g, g = d + ‖z‖ := ⟨_, rfl⟩
  have hGb : ∀ x, ‖G x‖ ≤ g * ‖x‖ := hgdef ▸ hGb'
  have hg0 : 0 ≤ g := by rw [hgdef]; positivity
  obtain ⟨t, ht⟩ : ∃ t, t = w + g * r := ⟨_, rfl⟩
  have ht2 : t ≤ 2 * s := by
    have h1' : g * r ≤ (2 * d + 4 * v * w) * r :=
      mul_le_mul_of_nonneg_right (by rw [hgdef]; linarith) hr
    have e : (2 * d + 4 * v * w) * r = 2 * (d * r) + 4 * w ^ 2 := by rw [hw]; ring
    nlinarith [mul_le_mul_of_nonneg_left hw4 hw0]
  -- the three estimates
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = R (V φ) := ⟨_, rfl⟩
  obtain ⟨τ₁, hτ₁⟩ : ∃ τ, τ = R (V ξ + G ξ) := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂⟩ : ∃ τ, τ = R (V τ₁ + G τ₁) := ⟨_, rfl⟩
  have hηb := norm_tail_le hK hgap hv0 hv hg0 hGb hR hGR h1 hr hrΔ hRb hw ht ht2 hs4 hφK hχ
    hGφK hψ' hξ hτ₁ hτ₂
  have hrel := norm_component_sub_le hv0 hv hg0 hGb hc0 hGc hGR h3 hr hRb hw hκ ht hws ht2
    hs4 hφK hGφK hGφ hGφb hξ hτ₁ hτ₂ hηb
  rw [hG] at hrel hGφb
  have h := norm_dressed_sub_le hv0 hv hr hRb hc0 hc hDP hDR hw hκ hws hs4 hφK hφ0 hGφb hrel
  have e : 32 * v ^ 2 * (v + d) ^ 3 / Δ ^ 4 + 4 * c * v / Δ ^ 2 =
      32 * (v * w * s ^ 3) + 4 * (κ * w) := by
    rw [hs, hκ, hw, hrdef]
    field_simp
  rw [e]
  exact h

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
