/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Models.YangMills.ExteriorFlux.CoefficientLimit
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Uniform ordering beyond the first magnetic coefficient

These are the scalar implications of a one-cell relative response
estimate. The analysis in `docs/new-results/square_chain.md` obtains the
hypothesis on square chains by comparing the charged and vacuum Schur
complements. The block inequalities are proved in
`LGTLean.Net.QuadraticResponse`. The representation-theoretic reduction
of the cell to those blocks is an analytic argument in the note.

For the normalized loss `ℓ = 1 - Vₐ/(w R Cₐ)`, the remainder after
`-t² e4/(8 N⁴)` is small enough to order even the nearest pair of charges
at half rank. A bound of order `N⁻⁵` alone would not suffice.
-/

open Filter Topology

noncomputable section

namespace LGT.YangMills.DPRV

variable {n a b t L C δ ℓ : ℝ}

private theorem gap_fifth (hn : 4 ≤ n) :
    32 * n ^ 3 * (n - 1) ^ 2 ≤ plaquetteGap n ^ 5 := by
  have hn₀ : 0 < n := by linarith
  have hi : 0 < n⁻¹ := by positivity
  have hi' : n⁻¹ ≤ 1 / 4 := by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hn
  have hs := mul_nonneg hi.le (show 0 ≤ 1 - 3 * n⁻¹ by linarith)
  have hb := one_add_mul_le_pow (a := -(n⁻¹ ^ 2)) (by nlinarith only [hi', hs]) 5
  norm_num only [Nat.cast_ofNat] at hb
  have hp : (1 - n⁻¹) ^ 2 ≤ (1 + -(n⁻¹ ^ 2)) ^ 5 := by linarith only [hs, hb]
  rw [show plaquetteGap n = 2 * n * (1 + -(n⁻¹ ^ 2)) by
    unfold plaquetteGap
    field_simp
    ring]
  refine le_trans ?_ (show (2 * n) ^ 5 * (1 - n⁻¹) ^ 2 ≤ _ by
    rw [mul_pow (2 * n) (1 + -(n⁻¹ ^ 2))]
    exact mul_le_mul_of_nonneg_left hp (by positivity))
  apply le_of_eq
  field_simp
  ring

private theorem e4_gap_bound (hn : 4 ≤ n) (ha : 1 ≤ a) (ha' : a ≤ n - 1) :
    -e4 n a / plaquetteGap n ^ 2 ≤ 2 / (n - 1) ^ 2 := by
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n - 1 := by linarith
  have hd : 0 < plaquetteGap n := by unfold plaquetteGap; positivity
  rw [e4_eq_response ha ha', neg_mul, neg_neg]
  refine (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (response_mem_Icc ha ha').2 (by positivity))
    (sq_nonneg _)).trans ?_
  field_simp
  linarith only [gap_fifth hn]

/-- \(8 N^4\) times the error in the normalized loss, with separate
upper and lower estimates to keep the ordering uniform down to \(N=4\). -/
def HasSquareRemainder (n a t ℓ : ℝ) : Prop :=
  8 * n ^ 4 * ℓ + t ^ 2 * e4 n a ∈
    Set.Icc (-50 * (t ^ 4 / (n - 1) ^ 2)) (302 * (t ^ 4 / (n - 1) ^ 2))

/-- Translate the interval of `LGT.blockForm_loss_bounds` from units of
the plaquette gap to a loss relative to the unperturbed string energy. -/
theorem square_remainder_of_block_loss (hn : 4 ≤ n) (ha : 1 ≤ a) (ha' : a ≤ n - 1)
    (hC : 0 < C) (hL : L = -e4 n a * C * plaquetteGap n / (8 * n ^ 4))
    (hδ : δ ∈ Set.Icc ((1 - 25 * (t / plaquetteGap n) ^ 2) * ((t / plaquetteGap n) ^ 2 * L))
      ((1 + 151 * (t / plaquetteGap n) ^ 2) * ((t / plaquetteGap n) ^ 2 * L))) :
    HasSquareRemainder n a t (plaquetteGap n * δ / C) := by
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n - 1 := by linarith
  have hd : 0 < plaquetteGap n := by unfold plaquetteGap; positivity
  let m := 8 * n ^ 4 * plaquetteGap n / C
  have hm : 0 ≤ m := by unfold m; positivity
  have he (c : ℝ) : m * ((1 + c * (t / plaquetteGap n) ^ 2) *
      ((t / plaquetteGap n) ^ 2 * L)) + t ^ 2 * e4 n a =
      c * (t ^ 4 * (-e4 n a / plaquetteGap n ^ 2)) := by
    unfold m
    rw [hL]
    field_simp
    ring
  have ht := mul_le_mul_of_nonneg_left (e4_gap_bound hn ha ha') (show 0 ≤ t ^ 4 by positivity)
  rw [show t ^ 4 * (2 / (n - 1) ^ 2) = 2 * (t ^ 4 / (n - 1) ^ 2) by ring] at ht
  rw [HasSquareRemainder, show 8 * n ^ 4 * (plaquetteGap n * δ / C) = m * δ by unfold m; ring]
  have he' := he (-25)
  rw [neg_mul, ← sub_eq_add_neg] at he'
  constructor
  · linarith only [he', ht, mul_le_mul_of_nonneg_left hδ.1 hm]
  · linarith only [he 151, ht, mul_le_mul_of_nonneg_left hδ.2 hm]

/-- **Uniform strict ordering at fixed magnetic coupling.** Integer
charges `1 ≤ a < b ≤ N/2` have Casimir numerators at least one apart.
This proof uses the full error interval, including its sign. -/
theorem square_loss_strict {ℓ₁ ℓ₂ : ℝ} (ha : 1 ≤ a) (ha' : a ≤ n - 1)
    (hb : 1 ≤ b) (hb' : b ≤ n - 1) (hp : a * (n - a) + 1 ≤ b * (n - b))
    (ht : 0 < t ^ 2) (ht' : t ^ 2 ≤ 1 / 400)
    (h₁ : HasSquareRemainder n a t ℓ₁) (h₂ : HasSquareRemainder n b t ℓ₂) :
    ℓ₂ < ℓ₁ := by
  have hn₀ : 0 < n := by linarith
  have hn₁ : 0 < n - 1 := by linarith
  have hd : 1 / (n - 1) ^ 2 ≤ e4 n b - e4 n a :=
    (div_le_div_of_nonneg_right (by linarith only [hp]) (sq_nonneg _)).trans
      (e4_sub_lower ha ha' hb hb' (by linarith only [hp]))
  have hsmall : 352 * (t ^ 4 / (n - 1) ^ 2) < t ^ 2 * (1 / (n - 1) ^ 2) := by
    rw [← mul_div_assoc, ← mul_div_assoc, mul_one]
    apply div_lt_div_of_pos_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left ht' ht.le, ht]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 8 * n ^ 4 by positivity)
  linarith only [h₁.1, h₂.2, hsmall.trans_le (mul_le_mul_of_nonneg_left hd ht.le)]

private theorem tendsto_remainder {ι : Type*} {l : Filter ι} {N k f : ι → ℝ}
    (hN : Tendsto N l atTop) (h : ∀ᶠ i in l, HasSquareRemainder (N i) (k i) t (f i)) :
    Tendsto (fun i ↦ N i * (8 * N i ^ 4 * f i + t ^ 2 * e4 (N i) (k i))) l (𝓝 0) := by
  have hn : Tendsto (fun i ↦ (N i - 1)⁻¹) l (𝓝 0) := by
    simp only [sub_eq_add_neg]
    exact (tendsto_atTop_add_const_right l (-1 : ℝ) hN).inv_tendsto_atTop
  have ht (c : ℝ) : Tendsto (fun i ↦ N i * (c * (t ^ 4 / (N i - 1) ^ 2))) l (𝓝 0) := by
    have h' := (tendsto_const_nhds (x := c * t ^ 4)).mul (hn.add (hn.pow 2))
    simp only [zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero] at h'
    apply h'.congr'
    filter_upwards [hN.eventually (eventually_gt_atTop 1)] with i hi
    have : 0 < N i - 1 := by linarith
    field_simp
    ring
  have hp := hN.eventually (eventually_ge_atTop 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht (-50)) (ht 302)
    ((h.and hp).mono fun _ hi ↦ mul_le_mul_of_nonneg_left hi.1.1 hi.2)
    ((h.and hp).mono fun _ hi ↦ mul_le_mul_of_nonneg_left hi.1.2 hi.2)

/-- **Fixed magnetic coupling and arbitrary sequences of charges.**
Includes fixed, sublinear and proportional charges, and the conjugate
sequences. The normalized loss absorbs the length of the string. -/
theorem tendsto_square_loss {ι : Type*} {l : Filter ι} {N k f : ι → ℝ} {ρ : ℝ}
    (hN : Tendsto N l atTop) (hk : ∀ᶠ i in l, 1 ≤ k i ∧ k i ≤ N i - 1)
    (hr : Tendsto (fun i ↦ k i / N i) l (𝓝 ρ)) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ᶠ i in l, HasSquareRemainder (N i) (k i) t (f i)) :
    Tendsto (fun i ↦ N i ^ 4 * f i) l (𝓝 (3 / 2 * t ^ 2 / (2 + ρ * (1 - ρ)))) := by
  have ht := ((hN.inv_tendsto_atTop.mul (tendsto_remainder hN h)).sub
    ((tendsto_const_nhds (x := t ^ 2)).mul (tendsto_e4_of_ratio hN hk hr hρ))).div_const 8
  rw [show ((0 : ℝ) * 0 - t ^ 2 * (-12 / (2 + ρ * (1 - ρ)))) / 8 =
    3 / 2 * t ^ 2 / (2 + ρ * (1 - ρ)) by ring] at ht
  apply ht.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with i hi
  rw [Pi.inv_apply, ← mul_assoc, inv_mul_cancel₀ hi.ne']
  ring

/-- **First difference at fixed charge.** Although the leading loss is
the same for all fixed charges, the next term strictly separates them. -/
theorem tendsto_square_loss_difference {ι : Type*} {l : Filter ι} {N f₁ fₐ : ι → ℝ}
    (hN : Tendsto N l atTop) (ha : 1 ≤ a)
    (h₁ : ∀ᶠ i in l, HasSquareRemainder (N i) 1 t (f₁ i))
    (hₐ : ∀ᶠ i in l, HasSquareRemainder (N i) a t (fₐ i)) :
    Tendsto (fun i ↦ N i ^ 5 * (f₁ i - fₐ i)) l (𝓝 (3 / 8 * t ^ 2 * (a - 1))) := by
  have h₁' := tendsto_remainder (k := fun _ ↦ 1) hN h₁
  have hₐ' := tendsto_remainder (k := fun _ ↦ a) hN hₐ
  have ht := ((h₁'.sub hₐ').add ((tendsto_const_nhds (x := t ^ 2)).mul
    ((tendsto_mul_e4_sub_one ha).comp hN))).div_const 8
  rw [show ((0 : ℝ) - 0 + t ^ 2 * (3 * (a - 1))) / 8 = 3 / 8 * t ^ 2 * (a - 1) by ring] at ht
  apply ht.congr'
  filter_upwards with i
  simp only [Function.comp_apply]
  ring

end LGT.YangMills.DPRV
