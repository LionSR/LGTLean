/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Gauge.CoulombCost

/-!
# Integer flows at a half-integral Coulomb field

When twice a charge distribution is an integer Laplacian, its Coulomb
field takes half-integer values. There is a rounding to nearest integers
which preserves the divergence. The excess of the least integer
square-sum over the real one is one quarter per odd drop.

This is a consequence of the signed integer flow duality of
arXiv:2007.03507v3, Theorem 5.2, (5.12). The key point is that the
integer potential giving the real Coulomb field after division by two
also certifies the optimum over integer flows.
-/

open Finset

noncomputable section

namespace LGT.Lattice

variable {V E : Type*} (Λ : Lattice V E) [Fintype E] [DecidableEq V]
  {w : E → ℤ} {φ q : V → ℤ}

/-- If twice an integral charge is realized, so is the charge itself. -/
theorem exists_flux_of_double [Finite V] (hd : ∀ v, Λ.divergence w v = 2 * q v) :
    ∃ l : E → ℤ, ∀ v, Λ.divergence l v = q v := by
  classical
  let := Fintype.ofFinite V
  refine Λ.exists_divergence_eq_of_sum_reachable fun v ↦ ?_
  have h := Λ.sum_divergence_reachable w v
  simp_rw [hd, ← mul_sum] at h
  omega

/-- At a half-integral Coulomb field it is possible to round every
coordinate to a nearest integer simultaneously, preserving Gauss's law. -/
theorem exists_nearest_of_double [Finite V]
    (hd : ∀ v, Λ.divergence (Λ.intGradient φ) v = 2 * q v) :
    ∃ z : E → ℤ, Λ.divergence z = q ∧ ∀ e, |2 * z e - Λ.intGradient φ e| ≤ 1 := by
  let := Fintype.ofFinite V
  obtain ⟨u, hu⟩ := Λ.exists_flux_of_double hd
  obtain ⟨z, ψ, hz, hψ⟩ := Λ.exists_nearest_flux u
  have he : Λ.divergence z = q := (funext hz).trans (funext hu)
  let c := z + z - Λ.intGradient φ
  have hc (v : V) : Λ.divergence c v = 0 := by
    unfold c
    rw [divergence_sub, divergence_add, he, hd]
    ring
  let d := Λ.intGradient (ψ - φ)
  have hs : ∑ e, c e * d e = 0 := by
    rw [show ∑ e, c e * d e = ∑ v, (ψ - φ) v * Λ.divergence c v from
      (Λ.sum_potential_mul_div c (ψ - φ)).symm]
    simp [hc]
  have hb (e : E) : |c e - d e| ≤ 1 := by
    have h := hψ e
    simp only [abs_le, c, d, intGradient, Pi.add_apply, Pi.sub_apply] at h ⊢
    omega
  have hnn (e : E) : 0 ≤ c e * d e := by
    have h := abs_le.mp (hb e)
    rcases lt_trichotomy (c e) 0 with h' | h' | h'
    · exact mul_nonneg_of_nonpos_of_nonpos h'.le (by omega)
    · rw [h', zero_mul]
    · exact mul_nonneg h'.le (by omega)
  refine ⟨z, he, fun e ↦ ?_⟩
  have h0 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hs e (mem_univ e)
  rw [two_mul]
  change |c e| ≤ 1
  rcases mul_eq_zero.mp h0 with h | h
  · simp [h]
  · simpa only [h, sub_zero] using hb e

/-- Twice a half-integer Coulomb field is the prescribed gradient. -/
theorem coulombCost_half [Fintype V]
    (hd : ∀ v, Λ.divergence (Λ.intGradient φ) v = 2 * q v) :
    Λ.coulombCost q = (∑ e, (Λ.intGradient φ e : ℝ) ^ 2) / 4 := by
  obtain ⟨z, hz⟩ := Λ.exists_flux_of_double hd
  have he : Λ.coulombCost q = Λ.coulombTest q (fun v ↦ φ v / 2) := by
    rw [← funext hz]
    exact Λ.coulombCost_eq_test_half z φ fun v ↦ by rw [hz, hd]
  have h := Λ.sum_divergence_zsmul (Λ.intGradient φ) (fun v ↦ (φ v : ℝ) / 2)
  simp only [zsmul_eq_mul', hd, Int.cast_mul, Int.cast_ofNat] at h
  have h' : (∑ v, (φ v : ℝ) / 2 * q v) =
      (∑ e, (Λ.intGradient φ e : ℝ) ^ 2) / 4 := by
    have h₁ : ∑ v, (φ v : ℝ) / 2 * (2 * q v) = 2 * ∑ v, (φ v : ℝ) / 2 * q v := by
      rw [mul_sum]
      exact sum_congr rfl fun v _ ↦ by ring
    rw [h₁] at h
    have h₂ : (∑ e, (φ (Λ.src e) / 2 - φ (Λ.dst e) / 2) * (Λ.intGradient φ e : ℝ)) =
        (∑ e, (Λ.intGradient φ e : ℝ) ^ 2) / 2 := by
      conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
      refine sum_congr rfl fun _ _ ↦ ?_
      simp only [intGradient, Int.cast_sub]
      ring
    linarith
  rw [he, coulombTest, h']
  have h₂ : ∑ e, ((φ (Λ.src e) : ℝ) / 2 - φ (Λ.dst e) / 2) ^ 2 =
      (∑ e, (Λ.intGradient φ e : ℝ) ^ 2) / 4 := by
    conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
    refine sum_congr rfl fun _ _ ↦ ?_
    simp only [intGradient, Int.cast_sub]
    ring
  rw [h₂]
  ring

omit [DecidableEq V] in
/-- Any integer potential has square-sum at least the number of links
on its parity cut. -/
theorem card_parityCut_le_sum_sq (φ : V → ℤ) :
    ((Λ.parityCut φ).card : ℝ) ≤ ∑ e, (Λ.intGradient φ e : ℝ) ^ 2 := by
  calc
    _ = ∑ _e ∈ Λ.parityCut φ, (1 : ℝ) := by simp
    _ ≤ ∑ e ∈ Λ.parityCut φ, (Λ.intGradient φ e : ℝ) ^ 2 := by
      refine sum_le_sum fun e he ↦ ?_
      have hn := (mem_filter.mp he).2
      have hb : (1 : ℤ) ≤ |Λ.intGradient φ e| := by
        rw [le_abs, intGradient]
        omega
      have hr : (1 : ℝ) ≤ |(Λ.intGradient φ e : ℝ)| := by exact_mod_cast hb
      nlinarith only [hr, sq_abs (Λ.intGradient φ e : ℝ)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _

omit [DecidableEq V] in
/-- For a zero-one potential the square-sum counts the cut exactly. -/
theorem sum_sq_eq_card_parityCut (hb : ∀ v, φ v = 0 ∨ φ v = 1) :
    ∑ e, (Λ.intGradient φ e : ℝ) ^ 2 = ((Λ.parityCut φ).card : ℝ) := by
  rw [parityCut, ← sum_boole]
  refine sum_congr rfl fun e _ ↦ ?_
  rcases hb (Λ.src e) with h | h <;> rcases hb (Λ.dst e) with h' | h' <;>
    norm_num [intGradient, h, h']

omit [DecidableEq V] [Fintype E] in
/-- An integral gradient splits into twice an integral gradient and
the gradient of a zero-one potential with the same parity cut. -/
theorem split_gradient (φ : V → ℤ) :
    Λ.intGradient φ =
      Λ.intGradient (fun v ↦ φ v % 2) +
        (Λ.intGradient (fun v ↦ φ v / 2) + Λ.intGradient (fun v ↦ φ v / 2)) := by
  funext e
  simp only [intGradient, Pi.add_apply]
  omega

/-- Subtracting the Laplacian of the integer part of the Coulomb
potential gives a charge in the same class whose Coulomb cost is the
smallest possible. -/
theorem half_representative [Fintype V]
    (hd : ∀ v, Λ.divergence (Λ.intGradient φ) v = 2 * q v) :
    let ψ := fun v ↦ φ v / 2
    let r := q - Λ.divergence (Λ.intGradient ψ)
    (∀ v, Λ.divergence (Λ.intGradient (fun v ↦ φ v % 2)) v = 2 * r v) ∧
      Λ.coulombCost r = (Λ.parityCut φ).card / 4 ∧
      ∀ p : V → ℤ, Λ.coulombCost r ≤ Λ.coulombCost (q + Λ.divergence (Λ.intGradient p)) := by
  intro ψ r
  have he (v) : Λ.divergence (Λ.intGradient (fun v ↦ φ v % 2)) v = 2 * r v := by
    have h := hd v
    rw [Λ.split_gradient φ, divergence_add, divergence_add] at h
    simp only [r, ψ, Pi.sub_apply]
    omega
  have hc : Λ.coulombCost r = (Λ.parityCut φ).card / 4 := by
    rw [Λ.coulombCost_half he, Λ.sum_sq_eq_card_parityCut (fun v ↦ by omega)]
    simp [parityCut]
  refine ⟨he, hc, fun p ↦ ?_⟩
  let t := fun v ↦ φ v + 2 * p v
  have ht (v) :
      Λ.divergence (Λ.intGradient t) v = 2 * (q + Λ.divergence (Λ.intGradient p)) v := by
    have ht' : Λ.intGradient t = Λ.intGradient φ + (Λ.intGradient p + Λ.intGradient p) := by
      funext i
      simp only [t, intGradient, Pi.add_apply]
      ring
    rw [ht', divergence_add, divergence_add, hd, Pi.add_apply]
    ring
  have hp : Λ.parityCut φ = Λ.parityCut t := by
    have he' (v : V) : t v % 2 = φ v % 2 := by
      simp [t, Int.add_emod]
    simp [parityCut, he']
  rw [hc, hp, Λ.coulombCost_half ht]
  gcongr
  exact Λ.card_parityCut_le_sum_sq t

/-- The divergence of an integer gradient determines the gradient,
including on a disconnected graph. -/
theorem intGradient_eq_of_divergence [Finite V] {ψ : V → ℤ}
    (hd : Λ.divergence (Λ.intGradient φ) = Λ.divergence (Λ.intGradient ψ)) :
    Λ.intGradient φ = Λ.intGradient ψ := by
  let := Fintype.ofFinite V
  let c := Λ.intGradient φ - Λ.intGradient ψ
  have hc : ∀ v, Λ.divergence c v = 0 := by
    intro v
    unfold c
    rw [divergence_sub, hd, sub_self]
  have hs : ∑ e, c e ^ 2 = 0 := by
    have hh := Λ.sum_potential_mul_div c (φ - ψ)
    change ∑ v, (φ - ψ) v * Λ.divergence c v = _ at hh
    simp only [hc, mul_zero, sum_const_zero] at hh
    rw [hh]
    refine sum_congr rfl fun e _ ↦ ?_
    simp only [c, intGradient, Pi.sub_apply]
    ring
  exact sub_eq_zero.mp (funext fun e ↦ sq_eq_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (c i)).mp hs e (mem_univ e)))

end LGT.Lattice
