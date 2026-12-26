/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LatticeShell
import LGTLean.Net.LightConeHamiltonian
import LGTLean.Net.ProductFormula.OrderBound

/-!
# The light cone of a product formula and the evolution of a local observable

Let `H` be a sum of terms of finite range on a finite part of `ℤ^d` and let `O` be supported in a
ball of radius `x₀`. A formula with `Υ` stages and `r` steps reaches a ball of radius
`x₀ + r Γ ℓ`, `Γ = Υ + 1`, if the terms are grouped into shells of width `ℓ`. Childs, Su, Tran,
Wiebe and Zhu, arXiv:1912.08854, `app.tex`, `prop:pf-local-obs`, compare the evolution of `O` under
`H` with the evolution under a Hamiltonian `H_lc` with support in this ball: for power laws of
exponent `α > 2d` and a formula of order `p` the error is

`O(t (x₀ + r Γ ℓ)^{d-1} (ℓ^{-(α-d-1)} + ℓ t^p / r^p))`.

This file proves the bound for terms of finite range, with an explicit constant, for all times,
every finite part `Λ` of `ℤ^d` and on-site terms of any size, where `H_lc` consists of all terms
that are supported in the ball:

* `ProductFormula.norm_flow_sub_flow_lightCone_le_of_le` — for `ℓ` at least the range the first term
  is absent;
* `ProductFormula.norm_flow_sub_flow_lightCone_le` — for every `ℓ ≥ 1` and every exponent
  `β = α - d - 1 ≥ 0` in the first term.

The proof does not go through the formula: both evolutions are compared by the Lieb–Robinson bound
(`ManyBody.norm_flow_sub_flow_ball_le`), which gives the power `(|t| / r)^k` for every `k ≤ r Γ`.
The formula enters through its order `p` alone, which is at most `Υ + 1 = Γ`
(`ProductFormula.IsFormulaOfOrder.le_stages_add_one`).

**Scope restriction (finite range):** the source has power laws of exponent `α > 2d`. See
`docs/paper-gaps/cstwz19_local_observables.tex`.

These statements mention no gauge theory and belong in QICLean.
-/

open Finset ManyBody
open LGT.PeriodicAverage (flow)

noncomputable section

namespace ProductFormula

variable {A τ : Type*} [CStarAlgebra A] [Fintype τ] {d : ℕ} {𝔄 : LocalNet ℂ (Fin d → ℤ) A}
  {X : τ → Finset (Fin d → ℤ)} {T : τ → A} {K : (Fin d → ℤ) → A} {Λ : Finset (Fin d → ℤ)}

/-- **The evolution of a local observable and the ball of the light cone, for `ℓ` at least the
range.** Let `H = ∑_{v ∈ Λ} K_v + ∑_a T_a` on a finite set `Λ ⊆ ℤ^d`, `d ≥ 1`, with self-adjoint
on-site terms `K_v` of any size and self-adjoint terms `T_a` on sets `X_a ⊆ Λ` of at most `m` sites
and of diameter at most `ℓ`, `ℓ ≥ 1`, with `∑_{a : v ∈ X_a} ‖T_a‖ ≤ J` for every site. Let `O` be
localized in the ball of radius `x₀ ≥ 0` around `x`, and let `H_lc` be the sum of the terms that are
supported in the ball of radius `L = x₀ + r (Υ + 1) ℓ` around `x`, `r ≥ 1`. For `p ≤ Υ + 1`

`‖e^{itH} O e^{-itH} - e^{itH_lc} O e^{-itH_lc}‖ ≤
  12 d^{3/2} 3^{d-1} J ‖O‖ |t| L^{d-1} ℓ (2 e m J / (Υ + 1))^p (|t| / r)^p`. -/
theorem norm_flow_sub_flow_lightCone_le_of_le (hd : 0 < d) (hK : ∀ v, K v ∈ 𝔄.region {v})
    (hKs : ∀ v, IsSelfAdjoint (K v)) (hTX : ∀ a, T a ∈ 𝔄.region (X a))
    (hT : ∀ a, IsSelfAdjoint (T a)) (hX : ∀ a, X a ⊆ Λ) {m : ℕ} (hm : ∀ a, #(X a) ≤ m) {J : ℝ}
    (hJ0 : 0 ≤ J) (hJ : ∀ v ∈ Λ, ∑ a with v ∈ X a, ‖T a‖ ≤ J) {ℓ : ℝ} (hℓ : 1 ≤ ℓ)
    (hrange : ∀ a, ∀ u ∈ X a, ∀ v ∈ X a, dist (latticePoint u) (latticePoint v) ≤ ℓ)
    {x : EuclideanSpace ℝ (Fin d)} {O : A} {D₀ : Finset (Fin d → ℤ)} (hO : O ∈ 𝔄.region D₀)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hD₀ : ∀ v ∈ D₀, dist (latticePoint v) x ≤ x₀) {Υ p r : ℕ}
    (hp : p ≤ Υ + 1) (hr : 0 < r) (t : ℝ) :
    ‖flow (∑ v ∈ Λ, K v + ∑ a, T a) t O - flow (ballHamiltonian K T X Λ
        (fun v ↦ dist (latticePoint v) x) (x₀ + r * (Υ + 1) * ℓ)) t O‖ ≤
      12 * d * √d * 3 ^ (d - 1) * J * ‖O‖ * |t| * (x₀ + r * (Υ + 1) * ℓ) ^ (d - 1) *
        (ℓ * (2 * Real.exp 1 * m * J / (Υ + 1)) ^ p * (|t| / r) ^ p) := by
  have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
  have hk : (1 : ℝ) ≤ r * (Υ + 1) :=
    one_le_mul_of_one_le_of_one_le hr' (le_add_of_nonneg_left Υ.cast_nonneg)
  have hL : 1 ≤ x₀ + r * (Υ + 1) * ℓ := by
    have := one_le_mul_of_one_le_of_one_le hk hℓ
    linarith
  have h1 := norm_flow_sub_flow_ball_le (k := r * (Υ + 1)) (p := p) (ϱ := ℓ) (K := K) (Λ := Λ)
    (ρ := fun v ↦ dist (latticePoint v) x) (L := x₀ + r * (Υ + 1) * ℓ) hK hKs hTX hT hX hm
    (fun v hv ↦ by convert hJ v hv) (by linarith) (fun a u hu v hv ↦ by
      have := dist_triangle (latticePoint u) (latticePoint v) x
      have := hrange a u hu v hv
      linarith) hO hD₀ (by push_cast; rfl) (hp.trans (Nat.le_mul_of_pos_left _ hr)) t
  refine h1.trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (card_latticeShell_le hd x hℓ hL Λ) (by positivity))
    (norm_nonneg _)) (abs_nonneg _)) (by positivity)).trans_eq ?_
  rw [show 2 * Real.exp 1 * m * J * |t| / ((r * (Υ + 1) : ℕ) : ℝ) =
    2 * Real.exp 1 * m * J / (Υ + 1) * (|t| / r) by push_cast; field_simp, mul_pow, mul_pow]
  ring

/-- **The evolution of a local observable and the ball of the light cone, for terms of finite
range**, in the form of arXiv:1912.08854, `app.tex`, `prop:pf-local-obs`. Let `H`, `O` and `H_lc` be
as in `ProductFormula.norm_flow_sub_flow_lightCone_le_of_le`, with terms of range `ϱ ≥ 1`, and let a
formula with `Υ` stages have order `p`, where the relative order of two of the parts is reversed
from each stage to the next, as in `eq:loc_pf` of the source. Then, for all `r ≥ 1`, `ℓ ≥ 1`,
`β ≥ 0` and every time, with `Γ = Υ + 1`,

`‖e^{itH} O e^{-itH} - e^{itH_lc} O e^{-itH_lc}‖ ≤ 12 d^{3/2} 3^{d-1} J ‖O‖ |t| (x₀ + r Γ ℓ)^{d-1}
  (ϱ^{β+1} / ℓ^β + ℓ (2 e m J / Γ)^p (|t| / r)^p)`.

For an interaction of finite range that is bounded by a power law of exponent `α > 2d` one can take
`β = α - d - 1`. -/
theorem norm_flow_sub_flow_lightCone_le (hd : 0 < d) (hK : ∀ v, K v ∈ 𝔄.region {v})
    (hKs : ∀ v, IsSelfAdjoint (K v)) (hTX : ∀ a, T a ∈ 𝔄.region (X a))
    (hT : ∀ a, IsSelfAdjoint (T a)) (hX : ∀ a, X a ⊆ Λ) {m : ℕ} (hm : ∀ a, #(X a) ≤ m) {J : ℝ}
    (hJ0 : 0 ≤ J) (hJ : ∀ v ∈ Λ, ∑ a with v ∈ X a, ‖T a‖ ≤ J) {ϱ : ℝ} (hϱ : 1 ≤ ϱ)
    (hrange : ∀ a, ∀ u ∈ X a, ∀ v ∈ X a, dist (latticePoint u) (latticePoint v) ≤ ϱ)
    {x : EuclideanSpace ℝ (Fin d)} {O : A} {D₀ : Finset (Fin d → ℤ)} (hO : O ∈ 𝔄.region D₀)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hD₀ : ∀ v ∈ D₀, dist (latticePoint v) x ≤ x₀) {Υ M p : ℕ}
    {a : Fin Υ → Fin M → ℝ} {π : Fin Υ → Equiv.Perm (Fin M)}
    (hS : IsFormulaOfOrder (stages a π) p) {i j : Fin M} (hij : i ≠ j)
    (hπ : ∀ υ : Fin Υ, if Even (υ : ℕ) then (π υ).symm i < (π υ).symm j
      else (π υ).symm j < (π υ).symm i) {r : ℕ} (hr : 0 < r) {ℓ β : ℝ} (hℓ : 1 ≤ ℓ) (hβ : 0 ≤ β)
    (t : ℝ) :
    ‖flow (∑ v ∈ Λ, K v + ∑ a, T a) t O - flow (ballHamiltonian K T X Λ
        (fun v ↦ dist (latticePoint v) x) (x₀ + r * (Υ + 1) * ℓ)) t O‖ ≤
      12 * d * √d * 3 ^ (d - 1) * J * ‖O‖ * |t| * (x₀ + r * (Υ + 1) * ℓ) ^ (d - 1) *
        (ϱ ^ (β + 1) / ℓ ^ β + ℓ * (2 * Real.exp 1 * m * J / (Υ + 1)) ^ p * (|t| / r) ^ p) := by
  have hℓ0 : 0 < ℓ := by linarith
  have hϱ0 : 0 < ϱ := by linarith
  rcases le_total ϱ ℓ with h | h
  · refine (norm_flow_sub_flow_lightCone_le_of_le hd hK hKs hTX hT hX hm hJ0 hJ hℓ
      (fun a u hu v hv ↦ (hrange a u hu v hv).trans h) hO hx₀ hD₀
      (hS.le_stages_add_one hij hπ) hr t).trans ?_
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  · -- the trivial bound, by the terms at the boundary of the ball
    have hr' : (1 : ℝ) ≤ r := Nat.one_le_cast.2 hr
    have hk : (1 : ℝ) ≤ r * (Υ + 1) :=
      one_le_mul_of_one_le_of_one_le hr' (le_add_of_nonneg_left Υ.cast_nonneg)
    have hL : 1 ≤ x₀ + r * (Υ + 1) * ℓ := by
      have := one_le_mul_of_one_le_of_one_le hk hℓ
      linarith
    have h1 := norm_flow_sub_flow_ball_le (k := 0) (p := 0) (ϱ := ϱ) (K := K) (Λ := Λ)
      (ρ := fun v ↦ dist (latticePoint v) x) (L := x₀ + r * (Υ + 1) * ℓ) hK hKs hTX hT hX hm
      (fun v hv ↦ by convert hJ v hv) hϱ0 (fun a u hu v hv ↦ by
        have := dist_triangle (latticePoint u) (latticePoint v) x
        have := hrange a u hu v hv
        linarith) hO hD₀ (by
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact le_add_of_nonneg_right (by positivity)) le_rfl t
    rw [pow_zero, mul_one] at h1
    have h2 : ϱ ≤ ϱ ^ (β + 1) / ℓ ^ β := by
      rw [le_div_iff₀ (by positivity), Real.rpow_add_one hϱ0.ne', mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hℓ0.le h hβ) hϱ0.le
    refine h1.trans ?_
    calc _ ≤ 2 * J * (6 * d * √d * ϱ * (3 * (x₀ + r * (Υ + 1) * ℓ)) ^ (d - 1)) * ‖O‖ * |t| := by
          have h3 := card_latticeShell_le hd x hϱ hL Λ
          gcongr
      _ = 12 * d * √d * 3 ^ (d - 1) * J * ‖O‖ * |t| * (x₀ + r * (Υ + 1) * ℓ) ^ (d - 1) * ϱ := by
          rw [mul_pow]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans (le_add_of_nonneg_right (by positivity)))
          (by positivity)

end ProductFormula
