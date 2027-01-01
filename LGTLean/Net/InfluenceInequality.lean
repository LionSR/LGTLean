/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IsingCorrelations
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Int.Order.Units

/-!
# The influence of one spin is largest without external fields

A ferromagnetic Ising model on a finite graph with the weight
`Π_e (1 + t_e σ_{src e} σ_{dst e}) Π_v φ_v(σ_v)`, `0 ≤ t_e < 1`, where `φ_v > 0` are arbitrary
functions, that is arbitrary external fields. The **influence** of the spin at `ω` on that at `o` is

`D(φ) = ⟨σ_o | σ_ω = 1⟩ - ⟨σ_o | σ_ω = -1⟩`.

* `LGT.Ising.influence_le`: `D(φ) ≤ D(1)`. This is Theorem `T:inf` of J. Ding, J. Song and R. Sun,
  arXiv:2107.09243, with the varied field written as the coupling to one more spin `ω`: a field
  `h_v ∈ [0, ∞)` is the coupling `t = tanh h_v` between `v` and `ω`, and `± h` are the two values of
  `σ_ω`.
* `LGT.Ising.covariance_le`: the truncated correlation with arbitrary fields is at most the
  correlation without fields, Corollary `C:corr` of the same source.

*Proof.* As in the source, with the following changes. The induction is on the number of links with
`t_e > 0`. For a link `e` between `ω` and `v` the state is compared with the one without `e` and
the one in which `v` is merged with `ω`; the latter is a graph with other ends of the links and
without `e`, so there are no infinite fields. The inequality for real numbers is
`LGT.Ising.exists_field`. That the influence is nonnegative is the inequality of Fortuin, Kasteleyn
and Ginibre, from Mathlib (`fkg`).

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

/-! ### An inequality for real numbers -/

/-- The mean of a spin with the mean `p` in a further field, `tanh (x + y)` for `p = tanh x`,
`d = tanh y`. -/
def shiftMean (p d : ℝ) : ℝ := (p + d) / (1 + p * d)

theorem one_sub_shiftMean {p d : ℝ} (h : 1 + p * d ≠ 0) :
    1 - shiftMean p d = (1 - p) * (1 - d) / (1 + p * d) := by
  rw [shiftMean]
  field_simp
  ring

theorem one_add_shiftMean {p d : ℝ} (h : 1 + p * d ≠ 0) :
    1 + shiftMean p d = (1 + p) * (1 + d) / (1 + p * d) := by
  rw [shiftMean]
  field_simp
  ring

theorem one_add_mul_pos {p d : ℝ} (hp : |p| ≤ 1) (hd : |d| < 1) : 0 < 1 + p * d := by
  have h1 : |p * d| < 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg d) hp).trans_lt hd
  linarith [(abs_lt.1 h1).1]

/-- The field `d`, if `p + q ≥ 0`. -/
theorem exists_field_aux {p q c : ℝ} (hp : p < 1) (hq : -1 < q) (hqp : q ≤ p) (hpq : 0 ≤ p + q)
    (hc : 0 ≤ c) (hc1 : c < 1) : ∃ d : ℝ, |d| < 1 ∧
      (1 - d) / (1 + p * d) * (1 / (1 + (p - q) / 2 * c)) ≤ 1 / (1 + p * c) ∧
      (1 + d) / (1 + q * d) * (1 / (1 + (p - q) / 2 * c)) ≤ 1 / (1 - q * c) := by
  have hp0 : 0 ≤ p := by linarith
  have hκ : 0 < 1 + (p - q) / 2 * c := by
    have := mul_nonneg (by linarith : 0 ≤ (p - q) / 2) hc
    linarith
  have h1c : 0 < 1 + p * c := by
    have := mul_nonneg hp0 hc
    linarith
  have h2c : 0 < 1 - q * c := by nlinarith
  -- `d` solves `(1 + p d)/(1 - d) = (1 + p c)/(1 + (p - q) c/2)`
  set S := (p + q) / 2 * c with hS
  have hS0 : 0 ≤ S := mul_nonneg (by linarith) hc
  set R := 1 + p * c + p * (1 + (p - q) / 2 * c) with hR
  have hR0 : 0 < R := by
    have := mul_nonneg hp0 hκ.le
    linarith
  have hSR : S < R := by
    have h1 : S ≤ p * c := by
      rw [hS]
      exact mul_le_mul_of_nonneg_right (by linarith) hc
    have := mul_nonneg hp0 hκ.le
    linarith
  set d := S / R with hd
  have hd0 : 0 ≤ d := div_nonneg hS0 hR0.le
  have hd1 : d < 1 := (div_lt_one hR0).2 hSR
  have hdR : d * R = S := div_mul_cancel₀ S hR0.ne'
  have hpd : 0 < 1 + p * d := by
    have := mul_nonneg hp0 hd0
    linarith
  have hqd : 0 < 1 + q * d := by nlinarith
  have hkey : (1 - d) * (1 + p * c) = (1 + p * d) * (1 + (p - q) / 2 * c) := by
    have h1 : d * R = (p + q) / 2 * c := hdR
    rw [hR] at h1
    linear_combination -h1
  refine ⟨d, by rwa [abs_of_nonneg hd0], ?_, ?_⟩
  · rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos hpd hκ) h1c, one_mul]
    exact hkey.le
  · rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (mul_pos hqd hκ) h2c, one_mul]
    refine le_of_mul_le_mul_left ?_ hpd
    have h1 : (1 + p * d) * ((1 + d) * (1 - q * c)) =
        (1 + p * c) * ((1 + d) * (1 - 2 * d - p * d)) := by
      linear_combination -2 * (1 + d) * hkey
    have h2 : (1 + p * d) * ((1 + q * d) * (1 + (p - q) / 2 * c)) =
        (1 + p * c) * ((1 + q * d) * (1 - d)) := by
      linear_combination -(1 + q * d) * hkey
    rw [h1, h2]
    refine mul_le_mul_of_nonneg_left ?_ h1c.le
    have h3 := mul_nonneg hpq hd0
    have h4 := mul_nonneg (by linarith : 0 ≤ 2 + p - q) (sq_nonneg d)
    nlinarith

/-- **The field `d`** for which the influence with fields is compared with that without. -/
theorem exists_field {p q c z : ℝ} (hp : |p| < 1) (hq : |q| < 1) (hqp : q ≤ p) (hz : p - q ≤ 2 * z)
    (hc : 0 ≤ c) (hc1 : c < 1) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) : ∃ d : ℝ, |d| < 1 ∧
      A * shiftMean p c - B * shiftMean q (-c) ≤
        (1 - c) / (1 + z * c) * (A * shiftMean p d - B * shiftMean q d) +
          (1 - (1 - c) / (1 + z * c)) * (A + B) := by
  obtain ⟨hp1, hp2⟩ := abs_lt.1 hp
  obtain ⟨hq1, hq2⟩ := abs_lt.1 hq
  have hκ0 : 0 ≤ (p - q) / 2 * c := mul_nonneg (by linarith) hc
  have hκz : (p - q) / 2 * c ≤ z * c := mul_le_mul_of_nonneg_right (by linarith) hc
  have hcabs : |c| < 1 := by rwa [abs_of_nonneg hc]
  have h1c := one_add_mul_pos hp.le hcabs
  have h2c : 0 < 1 + q * -c := one_add_mul_pos hq.le (by rwa [abs_neg])
  obtain ⟨d, hd, h1, h2⟩ : ∃ d : ℝ, |d| < 1 ∧
      (1 - d) / (1 + p * d) * (1 / (1 + (p - q) / 2 * c)) ≤ 1 / (1 + p * c) ∧
      (1 + d) / (1 + q * d) * (1 / (1 + (p - q) / 2 * c)) ≤ 1 / (1 - q * c) := by
    rcases le_total 0 (p + q) with h | h
    · exact exists_field_aux hp2 hq1 hqp h hc hc1
    · obtain ⟨d, hd, h1, h2⟩ := exists_field_aux (p := -q) (q := -p) (by linarith) (by linarith)
        (by linarith) (by linarith) hc hc1
      refine ⟨-d, by rwa [abs_neg], ?_, ?_⟩
      · convert h2 using 2 <;> ring_nf
      · convert h1 using 2 <;> ring_nf
  have hpd := one_add_mul_pos hp.le hd
  have hqd := one_add_mul_pos hq.le hd
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
  refine ⟨d, hd, ?_⟩
  set α := (1 - c) / (1 + z * c) with hα
  -- each of the two terms
  have hmono : 1 / (1 + z * c) ≤ 1 / (1 + (p - q) / 2 * c) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h3 : α * (1 - shiftMean p d) ≤ 1 - shiftMean p c := by
    rw [one_sub_shiftMean hpd.ne', one_sub_shiftMean h1c.ne']
    calc _ = (1 - p) * (1 - c) * ((1 - d) / (1 + p * d) * (1 / (1 + z * c))) := by rw [hα]; ring
      _ ≤ (1 - p) * (1 - c) * (1 / (1 + p * c)) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ h1)
            (mul_nonneg (by linarith) (by linarith))
          exact mul_le_mul_of_nonneg_left hmono (div_nonneg (by linarith) hpd.le)
      _ = _ := by ring
  have h4 : α * (1 + shiftMean q d) ≤ 1 + shiftMean q (-c) := by
    rw [one_add_shiftMean hqd.ne', one_add_shiftMean h2c.ne']
    calc _ = (1 + q) * (1 - c) * ((1 + d) / (1 + q * d) * (1 / (1 + z * c))) := by rw [hα]; ring
      _ ≤ (1 + q) * (1 - c) * (1 / (1 - q * c)) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ h2)
            (mul_nonneg (by linarith) (by linarith))
          exact mul_le_mul_of_nonneg_left hmono (div_nonneg (by linarith) hqd.le)
      _ = _ := by rw [mul_neg, ← sub_eq_add_neg]; ring
  have h5 := mul_le_mul_of_nonneg_left h3 hA
  have h6 := mul_le_mul_of_nonneg_left h4 hB
  linarith

/-! ### The model with fields -/

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

@[simp] theorem val_one : sgnR 1 = 1 := by simp [sgnR]

@[simp] theorem val_neg (u : ℤˣ) : sgnR (-u) = -sgnR u := by simp [sgnR]

/-- **The weight with external fields.** -/
def fieldWeight (src dst : E → V) (t : E → ℝ) (φ : V → ℤˣ → ℝ) (σ : V → ℤˣ) : ℝ :=
  (∏ e, (1 + t e * (sgnR (σ (src e)) * sgnR (σ (dst e))))) * ∏ v, φ v (σ v)

variable {src dst : E → V} {t : E → ℝ} {φ : V → ℤˣ → ℝ}

theorem link_pos {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (a b : ℤˣ) : 0 < 1 + t * (sgnR a * sgnR b) := by
  rcases sgnR_eq a with h | h <;> rcases sgnR_eq b with h' | h' <;> rw [h, h'] <;> linarith

theorem fieldWeight_pos (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (hφ : ∀ v x, 0 < φ v x)
    (σ : V → ℤˣ) : 0 < fieldWeight src dst t φ σ :=
  mul_pos (prod_pos fun e _ ↦ link_pos (ht e) (ht1 e) _ _) (prod_pos fun v _ ↦ hφ v _)

/-- The sum over the configurations with `σ_ω = x`. -/
def condSum (src dst : E → V) (t : E → ℝ) (φ : V → ℤˣ → ℝ) (ω : V) (x : ℤˣ)
    (f : (V → ℤˣ) → ℝ) : ℝ :=
  ∑ σ, if σ ω = x then f σ * fieldWeight src dst t φ σ else 0

/-- **The influence of the spin at `ω` on that at `o`.** -/
def influence (src dst : E → V) (t : E → ℝ) (φ : V → ℤˣ → ℝ) (ω o : V) : ℝ :=
  condSum src dst t φ ω 1 (fun σ ↦ sgnR (σ o)) / condSum src dst t φ ω 1 (fun _ ↦ 1) -
    condSum src dst t φ ω (-1) (fun σ ↦ sgnR (σ o)) / condSum src dst t φ ω (-1) fun _ ↦ 1

/-- The sum over the configurations with `σ_ω = x` and `σ_v = y`. -/
def condSum₂ (src dst : E → V) (t : E → ℝ) (φ : V → ℤˣ → ℝ) (ω v : V) (x y : ℤˣ)
    (f : (V → ℤˣ) → ℝ) : ℝ :=
  ∑ σ, if σ ω = x ∧ σ v = y then f σ * fieldWeight src dst t φ σ else 0

theorem condSum₂_pos (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (hφ : ∀ v x, 0 < φ v x) {ω v : V}
    (hv : v ≠ ω) (x y : ℤˣ) : 0 < condSum₂ src dst t φ ω v x y fun _ ↦ 1 := by
  refine sum_pos' (fun σ _ ↦ ?_) ⟨Function.update (fun _ ↦ x) v y, mem_univ _, ?_⟩
  · split_ifs
    · rw [one_mul]
      exact (fieldWeight_pos ht ht1 hφ σ).le
    · exact le_rfl
  · rw [ite_eq_left ⟨by rw [Function.update_of_ne hv.symm], Function.update_self _ _ _⟩, one_mul]
    exact fieldWeight_pos ht ht1 hφ _

/-- A factor that depends on the two spins only. -/
theorem condSum_factor {t' : E → ℝ} {φ' : V → ℤˣ → ℝ} {ω v : V} {r : ℤˣ → ℤˣ → ℝ}
    (h : ∀ σ, fieldWeight src dst t φ σ = r (σ ω) (σ v) * fieldWeight src dst t' φ' σ) (x : ℤˣ)
    (f : (V → ℤˣ) → ℝ) : condSum src dst t φ ω x f =
      r x 1 * condSum₂ src dst t' φ' ω v x 1 f +
        r x (-1) * condSum₂ src dst t' φ' ω v x (-1) f := by
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  rw [condSum, condSum₂, condSum₂, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ ↦ ?_
  by_cases h1 : σ ω = x
  · rcases Int.units_eq_one_or (σ v) with h2 | h2
    · simp only [h, h1, h2, true_and, ite_true, hne, ite_false]
      ring
    · simp only [h, h1, h2, true_and, ite_true, hne.symm, ite_false]
      ring
  · simp [h1]

/-- One link taken out. -/
theorem fieldWeight_update {e : E} (φ : V → ℤˣ → ℝ) (σ : V → ℤˣ) : fieldWeight src dst t φ σ =
    (1 + t e * (sgnR (σ (src e)) * sgnR (σ (dst e)))) *
      fieldWeight src dst (Function.update t e 0) φ σ := by
  rw [fieldWeight, fieldWeight, ← mul_assoc]
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ e), ← mul_prod_erase univ
    (fun e' ↦ 1 + Function.update t e 0 e' * _) (mem_univ e), Function.update_self, zero_mul,
    add_zero, one_mul]
  congr 1
  exact prod_congr rfl fun e' he' ↦ by rw [Function.update_of_ne (ne_of_mem_erase he')]

/-- A further field at `v`. -/
theorem fieldWeight_field (φ : V → ℤˣ → ℝ) (v : V) (d : ℝ) (σ : V → ℤˣ) :
    fieldWeight src dst t (Function.update φ v fun y ↦ φ v y * (1 + d * sgnR y)) σ =
      (1 + d * sgnR (σ v)) * fieldWeight src dst t φ σ := by
  rw [fieldWeight, fieldWeight, ← mul_prod_erase univ _ (mem_univ v),
    ← mul_prod_erase univ (fun v ↦ φ v (σ v)) (mem_univ v), Function.update_self]
  have h1 : ∏ v' ∈ univ.erase v, (Function.update φ v fun y ↦ φ v y * (1 + d * sgnR y)) v' (σ v') =
      ∏ v' ∈ univ.erase v, φ v' (σ v') :=
    prod_congr rfl fun v' hv' ↦ by rw [Function.update_of_ne (ne_of_mem_erase hv')]
  rw [h1]
  ring

/-! ### The inequality of Fortuin, Kasteleyn and Ginibre -/

theorem fieldWeight_supermodular (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1)
    (hφ : ∀ v x, 0 < φ v x) (σ τ : V → ℤˣ) :
    fieldWeight src dst t φ σ * fieldWeight src dst t φ τ ≤
      fieldWeight src dst t φ (σ ⊓ τ) * fieldWeight src dst t φ (σ ⊔ τ) := by
  have h1 : ∀ e, (1 + t e * (sgnR (σ (src e)) * sgnR (σ (dst e)))) *
      (1 + t e * (sgnR (τ (src e)) * sgnR (τ (dst e)))) ≤
      (1 + t e * (sgnR ((σ ⊓ τ) (src e)) * sgnR ((σ ⊓ τ) (dst e)))) *
        (1 + t e * (sgnR ((σ ⊔ τ) (src e)) * sgnR ((σ ⊔ τ) (dst e)))) := fun e ↦ by
    simp only [Pi.inf_apply, Pi.sup_apply]
    have hneg : (-1 : ℤˣ) ≤ 1 := by decide
    have h2 := ht e
    rcases Int.units_eq_one_or (σ (src e)) with a | a <;>
      rcases Int.units_eq_one_or (σ (dst e)) with b | b <;>
      rcases Int.units_eq_one_or (τ (src e)) with a' | a' <;>
      rcases Int.units_eq_one_or (τ (dst e)) with b' | b' <;>
      rw [a, b, a', b'] <;>
      simp only [inf_idem, sup_idem, inf_eq_left.2 hneg, inf_eq_right.2 hneg, sup_eq_left.2 hneg,
        sup_eq_right.2 hneg, val_one, val_neg] <;> nlinarith
  have h3 : ∀ v, φ v (σ v) * φ v (τ v) = φ v ((σ ⊓ τ) v) * φ v ((σ ⊔ τ) v) := fun v ↦ by
    rw [Pi.inf_apply, Pi.sup_apply]
    rcases le_total (σ v) (τ v) with h | h
    · rw [inf_eq_left.2 h, sup_eq_right.2 h]
    · rw [inf_eq_right.2 h, sup_eq_left.2 h, mul_comm]
  have h4 : ∏ v, φ v (σ v) * φ v (τ v) = ∏ v, φ v ((σ ⊓ τ) v) * φ v ((σ ⊔ τ) v) :=
    prod_congr rfl fun v _ ↦ h3 v
  have h5 := prod_le_prod₀ (s := univ)
    (fun e _ ↦ (mul_pos (link_pos (ht e) (ht1 e) (σ (src e)) (σ (dst e)))
      (link_pos (ht e) (ht1 e) (τ (src e)) (τ (dst e)))).le) fun e _ ↦ h1 e
  rw [prod_mul_distrib, prod_mul_distrib] at h5
  have h6 : 0 ≤ ∏ v, φ v (σ v) * φ v (τ v) :=
    prod_nonneg fun v _ ↦ (mul_pos (hφ v _) (hφ v _)).le
  have h7 := mul_le_mul_of_nonneg_right h5 h6
  rw [prod_mul_distrib] at h4 h7
  rw [prod_mul_distrib] at h4
  nth_rw 2 [h4] at h7
  calc _ = _ := by rw [fieldWeight, fieldWeight]; ring
    _ ≤ _ := h7
    _ = _ := by rw [fieldWeight, fieldWeight]; ring

/-- Positive correlations of the values of two spins, if the spins may be restricted by functions
`ρ ≥ 0` of the third one. -/
theorem fkg_spins (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (hφ : ∀ v x, 0 < φ v x) (ω : V)
    {ρ : ℤˣ → ℝ} (hρ : ∀ x, 0 ≤ ρ x) {f g : (V → ℤˣ) → ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hf' : Monotone f) (hg' : Monotone g) :
    (∑ σ, ρ (σ ω) * fieldWeight src dst t φ σ * f σ) *
      (∑ σ, ρ (σ ω) * fieldWeight src dst t φ σ * g σ) ≤
      (∑ σ, ρ (σ ω) * fieldWeight src dst t φ σ) *
        ∑ σ, ρ (σ ω) * fieldWeight src dst t φ σ * (f σ * g σ) := by
  refine fkg f g (fun σ ↦ ρ (σ ω) * fieldWeight src dst t φ σ)
    (fun σ ↦ mul_nonneg (hρ _) (fieldWeight_pos ht ht1 hφ σ).le) hf hg hf' hg' fun σ τ ↦ ?_
  have h1 : ρ (σ ω) * ρ (τ ω) = ρ ((σ ⊓ τ) ω) * ρ ((σ ⊔ τ) ω) := by
    rw [Pi.inf_apply, Pi.sup_apply]
    rcases le_total (σ ω) (τ ω) with h | h
    · rw [inf_eq_left.2 h, sup_eq_right.2 h]
    · rw [inf_eq_right.2 h, sup_eq_left.2 h, mul_comm]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (ρ ((σ ⊓ τ) ω)), h1]
  exact mul_le_mul_of_nonneg_left (fieldWeight_supermodular ht ht1 hφ σ τ)
    (mul_nonneg (hρ _) (hρ _))

theorem monotone_val (v : V) : Monotone fun σ : V → ℤˣ ↦ 1 + sgnR (σ v) := fun σ τ h ↦ by
  have h1 : ∀ a b : ℤˣ, a ≤ b → a = b ∨ a = -1 ∧ b = 1 := by decide
  have h2 : sgnR (σ v) ≤ sgnR (τ v) := by
    rcases h1 _ _ (h v) with h3 | ⟨h3, h4⟩
    · rw [h3]
    · rw [h3, h4]
      norm_num
  dsimp only
  linarith

theorem monotone_ite (v : V) : Monotone fun σ : V → ℤˣ ↦ if σ v = 1 then (1 : ℝ) else 0 :=
  fun σ τ h ↦ by
    have h1 : ∀ a b : ℤˣ, a ≤ b → a = 1 → b = 1 := by decide
    dsimp only
    split_ifs with h2 h3
    · exact le_rfl
    · exact (h3 (h1 _ _ (h v) h2)).elim
    · exact zero_le_one
    · exact le_rfl

/-- The spin at `v` acts in the same direction on that at `o`. -/
theorem condSum₂_mul_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (hφ : ∀ v x, 0 < φ v x)
    (ω v o : V) (x : ℤˣ) :
    condSum₂ src dst t φ ω v x (-1) (fun σ ↦ sgnR (σ o)) * condSum₂ src dst t φ ω v x 1 (fun _ ↦ 1)
        ≤
      condSum₂ src dst t φ ω v x 1 (fun σ ↦ sgnR (σ o)) *
        condSum₂ src dst t φ ω v x (-1) fun _ ↦ 1 := by
  have h1 := fkg_spins (src := src) (dst := dst) ht ht1 hφ ω (ρ := fun y ↦ if y = x then 1 else 0)
    (fun y ↦ by split_ifs <;> norm_num)
    (f := fun σ ↦ if σ v = 1 then (1 : ℝ) else 0) (g := fun σ ↦ 1 + sgnR (σ o))
    (fun σ ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> norm_num)
    (fun σ ↦ by
      dsimp only [Pi.zero_apply]
      rcases sgnR_eq (σ o) with h | h <;> rw [h] <;> norm_num) (monotone_ite v) (monotone_val o)
  set W := fieldWeight src dst t φ
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  have s1 : ∑ σ : V → ℤˣ, (if σ ω = x then (1 : ℝ) else 0) * W σ *
      (if σ v = 1 then (1 : ℝ) else 0) =
      condSum₂ src dst t φ ω v x 1 fun _ ↦ 1 := sum_congr rfl fun σ _ ↦ by
    by_cases a : σ ω = x <;> by_cases b : σ v = 1 <;> simp [a, b, W]
  have s2 : ∀ g : (V → ℤˣ) → ℝ, ∑ σ : V → ℤˣ, (if σ ω = x then (1 : ℝ) else 0) * W σ * g σ =
      condSum₂ src dst t φ ω v x 1 g + condSum₂ src dst t φ ω v x (-1) g := fun g ↦ by
    rw [condSum₂, condSum₂, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    rcases Int.units_eq_one_or (σ v) with b | b <;> by_cases a : σ ω = x <;>
      simp [a, b, hne, hne.symm, W, mul_comm]
  have s3 : ∑ σ : V → ℤˣ, (if σ ω = x then (1 : ℝ) else 0) * W σ *
      ((if σ v = 1 then (1 : ℝ) else 0) * (1 + sgnR (σ o))) =
        condSum₂ src dst t φ ω v x 1 fun σ ↦ 1 + sgnR (σ o) := sum_congr rfl fun σ _ ↦ by
    by_cases a : σ ω = x <;> by_cases b : σ v = 1 <;> simp [a, b, W, mul_comm]
  have s4 := s2 fun _ ↦ 1
  simp only [mul_one] at s4
  have s5 : ∀ y, condSum₂ src dst t φ ω v x y (fun σ ↦ 1 + sgnR (σ o)) =
      condSum₂ src dst t φ ω v x y (fun _ ↦ 1) +
        condSum₂ src dst t φ ω v x y fun σ ↦ sgnR (σ o) := fun y ↦ by
    rw [condSum₂, condSum₂, condSum₂, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    split_ifs <;> ring
  rw [s1, s2, s3, s4, s5, s5] at h1
  linarith

/-- The two spins `ω` and `v` have positive correlations. -/
theorem condSum₂_one_mul_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (hφ : ∀ v x, 0 < φ v x)
    (ω v : V) :
    condSum₂ src dst t φ ω v 1 (-1) (fun _ ↦ 1) * condSum₂ src dst t φ ω v (-1) 1 (fun _ ↦ 1) ≤
      condSum₂ src dst t φ ω v 1 1 (fun _ ↦ 1) * condSum₂ src dst t φ ω v (-1) (-1) fun _ ↦ 1 := by
  have h1 := fkg_spins (src := src) (dst := dst) ht ht1 hφ ω (ρ := fun _ ↦ 1) (fun _ ↦ zero_le_one)
    (f := fun σ ↦ if σ ω = 1 then (1 : ℝ) else 0) (g := fun σ ↦ if σ v = 1 then (1 : ℝ) else 0)
    (fun σ ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> norm_num)
    (fun σ ↦ by dsimp only [Pi.zero_apply]; split_ifs <;> norm_num) (monotone_ite ω)
    (monotone_ite v)
  set W := fieldWeight src dst t φ
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  have s : ∀ r : ℤˣ → ℤˣ → ℝ, ∑ σ : V → ℤˣ, 1 * W σ * r (σ ω) (σ v) =
      r 1 1 * condSum₂ src dst t φ ω v 1 1 (fun _ ↦ 1) +
      r 1 (-1) * condSum₂ src dst t φ ω v 1 (-1) (fun _ ↦ 1) +
      r (-1) 1 * condSum₂ src dst t φ ω v (-1) 1 (fun _ ↦ 1) +
      r (-1) (-1) * condSum₂ src dst t φ ω v (-1) (-1) (fun _ ↦ 1) := fun r ↦ by
    simp only [condSum₂, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    rcases Int.units_eq_one_or (σ ω) with a | a <;> rcases Int.units_eq_one_or (σ v) with b | b <;>
      simp [a, b, hne, hne.symm, W, mul_comm]
  have e1 := s fun a _ ↦ if a = 1 then 1 else 0
  have e2 := s fun _ b ↦ if b = 1 then 1 else 0
  have e3 := s fun _ _ ↦ 1
  have e4 := s fun a b ↦ (if a = 1 then 1 else 0) * if b = 1 then 1 else 0
  simp only [ite_true, hne.symm, ite_false, one_mul, zero_mul, mul_one, add_zero,
    mul_zero] at e1 e2 e3 e4 h1
  rw [e1, e2, e3, e4] at h1
  linarith

/-! ### Merging two vertices -/

theorem update_apply_merge (σ : V → ℤˣ) (v ω x : V) :
    Function.update σ v (σ ω) x = σ (Function.update id v ω x) := by
  by_cases h : x = v
  · subst h
    simp
  · simp [h]

/-- The weight on the merged graph. -/
theorem fieldWeight_merge (φ : V → ℤˣ → ℝ) (v ω : V) (σ : V → ℤˣ) :
    fieldWeight (Function.update id v ω ∘ src) (Function.update id v ω ∘ dst) t φ σ * φ v (σ ω) =
      fieldWeight src dst t φ (Function.update σ v (σ ω)) * φ v (σ v) := by
  rw [fieldWeight, fieldWeight, ← mul_prod_erase univ (fun v ↦ φ v (σ v)) (mem_univ v),
    ← mul_prod_erase univ (fun v' ↦ φ v' (Function.update σ v (σ ω) v')) (mem_univ v),
    Function.update_self]
  have h1 : ∏ v' ∈ univ.erase v, φ v' (Function.update σ v (σ ω) v') =
      ∏ v' ∈ univ.erase v, φ v' (σ v') :=
    prod_congr rfl fun v' hv' ↦ by rw [Function.update_of_ne (ne_of_mem_erase hv')]
  rw [h1]
  simp only [update_apply_merge, Function.comp_apply]
  ring

theorem sum_update_neg (v : V) (F : (V → ℤˣ) → ℝ) :
    ∑ σ, F (Function.update σ v (-σ v)) = ∑ σ, F σ :=
  Equiv.sum_comp (Function.Involutive.toPerm (fun σ : V → ℤˣ ↦ Function.update σ v (-σ v))
    fun σ ↦ by simp) F

/-- **The sums on the merged graph.** -/
theorem condSum_merge {v ω : V} (hv : v ≠ ω) (hφ : ∀ v x, 0 < φ v x) (x : ℤˣ)
    (f : (V → ℤˣ) → ℝ) :
    condSum (Function.update id v ω ∘ src) (Function.update id v ω ∘ dst) t φ ω x
      (fun σ ↦ f (Function.update σ v (σ ω))) =
        (φ v 1 + φ v (-1)) / φ v x * condSum₂ src dst t φ ω v x x f := by
  set W := fieldWeight src dst t φ with hW
  have h0 := (hφ v x).ne'
  -- the two values of the spin at `v`
  have h1 : ∀ σ : V → ℤˣ, (if σ ω = x then f (Function.update σ v (σ ω)) *
      fieldWeight (Function.update id v ω ∘ src) (Function.update id v ω ∘ dst) t φ σ else 0) =
      (φ v x)⁻¹ * ((if σ ω = x ∧ σ v = x then f σ * W σ * φ v x else 0) +
        if σ ω = x ∧ σ v = -x then
          f (Function.update σ v (-σ v)) * W (Function.update σ v (-σ v)) * φ v (-x) else 0) :=
    fun σ ↦ by
      have hx : x ≠ -x := (by decide : ∀ x : ℤˣ, x ≠ -x) x
      by_cases a : σ ω = x
      · have h2 := fieldWeight_merge (src := src) (dst := dst) (t := t) φ v ω σ
        rw [a] at h2
        have h3 : fieldWeight (Function.update id v ω ∘ src) (Function.update id v ω ∘ dst) t φ σ =
            (φ v x)⁻¹ * (W (Function.update σ v x) * φ v (σ v)) := by
          rw [← h2]
          field_simp
        rw [ite_eq_left a, a, h3]
        rcases (by decide : ∀ x y : ℤˣ, y = x ∨ y = -x) x (σ v) with b | b
        · have h4 : Function.update σ v x = σ := by rw [← b, Function.update_eq_self]
          simp only [b, true_and, ite_true, hx, ite_false, add_zero, h4]
          ring
        · simp only [b, true_and, ite_true, hx.symm, ite_false, zero_add, neg_neg]
          ring
      · simp [a]
  rw [condSum, sum_congr rfl fun σ _ ↦ h1 σ, ← mul_sum, sum_add_distrib]
  have h2 : ∑ σ : V → ℤˣ, (if σ ω = x ∧ σ v = -x then
      f (Function.update σ v (-σ v)) * W (Function.update σ v (-σ v)) * φ v (-x) else 0) =
      ∑ σ : V → ℤˣ, if σ ω = x ∧ σ v = x then f σ * W σ * φ v (-x) else 0 := by
    rw [← sum_update_neg v fun σ ↦ if σ ω = x ∧ σ v = x then f σ * W σ * φ v (-x) else 0]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [Function.update_of_ne hv.symm, Function.update_self]
    simp only [neg_eq_iff_eq_neg]
  have h3 : ∀ k : ℝ, ∑ σ : V → ℤˣ, (if σ ω = x ∧ σ v = x then f σ * W σ * k else 0) =
      condSum₂ src dst t φ ω v x x f * k := fun k ↦ by
    rw [condSum₂, sum_mul]
    exact sum_congr rfl fun σ _ ↦ by split_ifs <;> ring
  have h4 : φ v 1 + φ v (-1) = φ v x + φ v (-x) := by
    rcases Int.units_eq_one_or x with h | h
    · rw [h]
    · rw [h, neg_neg, add_comm]
  rw [h2, h3, h3, h4]
  ring

/-- The influence on the merged graph. -/
theorem influence_merge {v ω : V} (hv : v ≠ ω) (hφ : ∀ v x, 0 < φ v x) (o : V) :
    influence (Function.update id v ω ∘ src) (Function.update id v ω ∘ dst) t φ ω
        (Function.update id v ω o) =
      condSum₂ src dst t φ ω v 1 1 (fun σ ↦ sgnR (σ o)) / condSum₂ src dst t φ ω v 1 1 (fun _ ↦ 1) -
      condSum₂ src dst t φ ω v (-1) (-1) (fun σ ↦ sgnR (σ o)) /
        condSum₂ src dst t φ ω v (-1) (-1) fun _ ↦ 1 := by
  have h1 : ∀ x, condSum (Function.update id v ω ∘ src) (Function.update id v ω ∘ dst) t φ ω x
      (fun σ ↦ sgnR (σ (Function.update id v ω o))) = (φ v 1 + φ v (-1)) / φ v x *
        condSum₂ src dst t φ ω v x x fun σ ↦ sgnR (σ o) := fun x ↦ by
    rw [← condSum_merge hv hφ]
    simp only [update_apply_merge]
  have h2 := fun x ↦ condSum_merge (src := src) (dst := dst) (t := t) hv hφ x fun _ ↦ 1
  have h3 : ∀ x, (φ v 1 + φ v (-1)) / φ v x ≠ 0 := fun x ↦
    (div_pos (add_pos (hφ v 1) (hφ v (-1))) (hφ v x)).ne'
  rw [influence, h1, h1, h2, h2, mul_div_mul_left _ _ (h3 1), mul_div_mul_left _ _ (h3 (-1))]

/-! ### The step of the induction, for real numbers -/

/-- The mean of the spin at `o` with a field on the spin at `v`. -/
theorem mix_eq {P Q F G d : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hd : |d| < 1) :
    ((1 + d) * F + (1 - d) * G) / ((1 + d) * P + (1 - d) * Q) =
      (F / P + G / Q) / 2 + (F / P - G / Q) / 2 * shiftMean ((P - Q) / (P + Q)) d := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hd
  have h3 : 0 < (1 + d) * P + (1 - d) * Q :=
    add_pos (mul_pos (by linarith) hP) (mul_pos (by linarith) hQ)
  have h4 : 1 + (P - Q) / (P + Q) * d = ((1 + d) * P + (1 - d) * Q) / (P + Q) := by
    field_simp
    ring
  have h5 : (P - Q) / (P + Q) + d = ((1 + d) * P - (1 - d) * Q) / (P + Q) := by
    field_simp
    ring
  rw [shiftMean, h4, h5, div_div_div_cancel_right₀ (add_pos hP hQ).ne']
  field_simp
  ring

theorem abs_ratio_lt_one {P Q : ℝ} (hP : 0 < P) (hQ : 0 < Q) : |(P - Q) / (P + Q)| < 1 := by
  rw [abs_div, abs_of_pos (add_pos hP hQ), div_lt_one (add_pos hP hQ), abs_lt]
  constructor <;> linarith

/-- **One link**, with fields. -/
theorem exists_mix_le {P Q P' Q' F G F' G' c z : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hP' : 0 < P')
    (hQ' : 0 < Q') (hFG : G * P ≤ F * Q) (hFG' : G' * P' ≤ F' * Q') (hPQ : Q * P' ≤ P * Q')
    (hz : (P - Q) / (P + Q) - (P' - Q') / (P' + Q') ≤ 2 * z) (hc : 0 ≤ c) (hc1 : c < 1) :
    ∃ d : ℝ, |d| < 1 ∧ ((1 + c) * F + (1 - c) * G) / ((1 + c) * P + (1 - c) * Q) -
      ((1 - c) * F' + (1 + c) * G') / ((1 - c) * P' + (1 + c) * Q') ≤
        (1 - c) / (1 + z * c) * (((1 + d) * F + (1 - d) * G) / ((1 + d) * P + (1 - d) * Q) -
          ((1 + d) * F' + (1 - d) * G') / ((1 + d) * P' + (1 - d) * Q')) +
            (1 - (1 - c) / (1 + z * c)) * (F / P - G' / Q') := by
  have hcabs : |c| < 1 := by rwa [abs_of_nonneg hc]
  have h1 : 0 ≤ (F / P - G / Q) / 2 := by
    have : G / Q ≤ F / P := (div_le_div_iff₀ hQ hP).2 hFG
    linarith
  have h2 : 0 ≤ (F' / P' - G' / Q') / 2 := by
    have : G' / Q' ≤ F' / P' := (div_le_div_iff₀ hQ' hP').2 hFG'
    linarith
  have h3 : (P' - Q') / (P' + Q') ≤ (P - Q) / (P + Q) := by
    rw [div_le_div_iff₀ (add_pos hP' hQ') (add_pos hP hQ)]
    linarith
  obtain ⟨d, hd, h⟩ := exists_field (abs_ratio_lt_one hP hQ) (abs_ratio_lt_one hP' hQ') h3 hz hc hc1
    h1 h2
  refine ⟨d, hd, ?_⟩
  have h4 := mix_eq (F := F') (G := G') hP' hQ' (d := -c) (by rwa [abs_neg])
  rw [sub_neg_eq_add, ← sub_eq_add_neg] at h4
  rw [mix_eq hP hQ hcabs, h4, mix_eq hP hQ hd, mix_eq hP' hQ' hd]
  linarith

/-- **One link**, without fields. -/
theorem mix_symm {P Q F G c : ℝ} (hP : 0 < P) (hQ : 0 < Q) (hc : 0 ≤ c) (hc1 : c < 1) :
    ((1 + c) * F + (1 - c) * G) / ((1 + c) * P + (1 - c) * Q) -
      ((1 - c) * -G + (1 + c) * -F) / ((1 - c) * Q + (1 + c) * P) =
        (1 - c) / (1 + (P - Q) / (P + Q) * c) * ((F + G) / (P + Q) - (-G + -F) / (Q + P)) +
          (1 - (1 - c) / (1 + (P - Q) / (P + Q) * c)) * (F / P - -F / P) := by
  have h3 : 0 < (1 + c) * P + (1 - c) * Q :=
    add_pos (mul_pos (by linarith) hP) (mul_pos (by linarith) hQ)
  have h4 : 1 + (P - Q) / (P + Q) * c = ((1 + c) * P + (1 - c) * Q) / (P + Q) := by
    field_simp
    ring
  have h5 : (1 - c) * Q + (1 + c) * P = (1 + c) * P + (1 - c) * Q := add_comm _ _
  have h6 := (add_pos hP hQ).ne'
  rw [h4, h5, add_comm Q P]
  field_simp
  ring

/-! ### The theorem -/

theorem condSum₂_neg {φ : V → ℤˣ → ℝ} (hφ : ∀ v x, φ v (-x) = φ v x) (ω v : V) (x y : ℤˣ)
    (f : (V → ℤˣ) → ℝ) : condSum₂ src dst t φ ω v (-x) (-y) f =
      condSum₂ src dst t φ ω v x y fun σ ↦ f (-σ) := by
  rw [condSum₂, condSum₂, ← Equiv.sum_comp (Equiv.neg (V → ℤˣ))]
  refine sum_congr rfl fun σ _ ↦ ?_
  have h1 : fieldWeight src dst t φ (-σ) = fieldWeight src dst t φ σ := by
    simp [fieldWeight, hφ]
  simp only [Equiv.neg_apply, h1, Pi.neg_apply, neg_inj]

/-- The case without a link between `ω` and another vertex. -/
theorem influence_of_no_link (hφ : ∀ v x, 0 < φ v x) {ω o : V} (ho : o ≠ ω)
    (h : ∀ e, t e = 0 ∨ (src e = ω ↔ dst e = ω)) : influence src dst t φ ω o = 0 := by
  have h1 : ∀ σ : V → ℤˣ, fieldWeight src dst t φ (Function.update σ ω (-σ ω)) * φ ω (σ ω) =
      fieldWeight src dst t φ σ * φ ω (-σ ω) := fun σ ↦ by
    have h2 : ∀ e, 1 + t e * (sgnR (Function.update σ ω (-σ ω) (src e)) *
        sgnR (Function.update σ ω (-σ ω) (dst e))) = 1 + t e * (sgnR (σ (src e)) * sgnR (σ (dst e)))
            :=
      fun e ↦ by
        rcases h e with h3 | h3
        · rw [h3, zero_mul, zero_mul]
        · by_cases h4 : src e = ω
          · rw [h4, h3.1 h4, Function.update_self]
            simp
          · rw [Function.update_of_ne h4, Function.update_of_ne fun h5 ↦ h4 (h3.2 h5)]
    rw [fieldWeight, fieldWeight, prod_congr rfl fun e _ ↦ h2 e,
      ← mul_prod_erase univ (fun v ↦ φ v (σ v)) (mem_univ ω),
      ← mul_prod_erase univ (fun v ↦ φ v (Function.update σ ω (-σ ω) v)) (mem_univ ω),
      Function.update_self]
    have h3 : ∏ v ∈ univ.erase ω, φ v (Function.update σ ω (-σ ω) v) =
        ∏ v ∈ univ.erase ω, φ v (σ v) :=
      prod_congr rfl fun v hv ↦ by rw [Function.update_of_ne (ne_of_mem_erase hv)]
    rw [h3]
    ring
  have h2 : ∀ f : (V → ℤˣ) → ℝ, (∀ σ, f (Function.update σ ω (-σ ω)) = f σ) →
      condSum src dst t φ ω 1 f = φ ω 1 / φ ω (-1) * condSum src dst t φ ω (-1) f := fun f hf ↦ by
    rw [condSum, condSum, mul_sum, ← sum_update_neg ω]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [Function.update_self, hf]
    simp only [neg_eq_iff_eq_neg]
    split_ifs with h3
    · have h4 := h1 σ
      rw [h3, neg_neg] at h4
      have h5 := (hφ ω (-1)).ne'
      have h6 : fieldWeight src dst t φ (Function.update σ ω (-σ ω)) =
          φ ω 1 / φ ω (-1) * fieldWeight src dst t φ σ := by
        rw [h3, neg_neg]
        field_simp
        linarith
      rw [h6]
      ring
    · rw [mul_zero]
  have h3 : φ ω 1 / φ ω (-1) ≠ 0 := (div_pos (hφ ω 1) (hφ ω (-1))).ne'
  rw [influence, h2 _ fun σ ↦ by rw [Function.update_of_ne ho], h2 (fun _ ↦ 1) fun _ ↦ rfl,
    mul_div_mul_left _ _ h3, sub_self]

theorem condSum_pos (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (hφ : ∀ v x, 0 < φ v x) (ω : V)
    (x : ℤˣ) : 0 < condSum src dst t φ ω x fun _ ↦ 1 := by
  refine sum_pos' (fun σ _ ↦ ?_) ⟨fun _ ↦ x, mem_univ _, ?_⟩
  · split_ifs
    · rw [one_mul]
      exact (fieldWeight_pos ht ht1 hφ σ).le
    · exact le_rfl
  · rw [ite_eq_left rfl, one_mul]
    exact fieldWeight_pos ht ht1 hφ _

theorem influence_self (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (hφ : ∀ v x, 0 < φ v x) (ω : V) :
    influence src dst t φ ω ω = 2 := by
  have h1 : ∀ x, condSum src dst t φ ω x (fun σ ↦ sgnR (σ ω)) =
      sgnR x * condSum src dst t φ ω x fun _ ↦ 1 := fun x ↦ by
    rw [condSum, condSum, mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    split_ifs with h
    · rw [h, one_mul]
    · rw [mul_zero]
  rw [influence, h1, h1, mul_div_cancel_right₀ _ (condSum_pos ht ht1 hφ ω 1).ne',
    mul_div_cancel_right₀ _ (condSum_pos ht ht1 hφ ω (-1)).ne', val_neg, val_one]
  norm_num

/-- **The influence of one spin on another is largest without external fields.** This is Theorem
`T:inf` of arXiv:2107.09243 for finite varied fields. -/
theorem influence_le (src dst : E → V) (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1)
    (hφ : ∀ v x, 0 < φ v x) (ω o : V) :
    influence src dst t φ ω o ≤ influence src dst t (fun _ _ ↦ 1) ω o := by
  classical
  have hone : ∀ (v : V) (x : ℤˣ), 0 < (fun _ _ ↦ 1 : V → ℤˣ → ℝ) v x := fun _ _ ↦ one_pos
  induction h : (univ.filter fun e ↦ t e ≠ 0).card using Nat.strong_induction_on
    generalizing src dst t φ o with
  | _ n ih =>
    by_cases ho : o = ω
    · subst ho
      rw [influence_self ht ht1 hφ, influence_self ht ht1 hone]
    by_cases hlink : ∀ e, t e = 0 ∨ (src e = ω ↔ dst e = ω)
    · rw [influence_of_no_link hφ ho hlink, influence_of_no_link hone ho hlink]
    push Not at hlink
    obtain ⟨e, he0, he⟩ := hlink
    -- the other end of the link
    obtain ⟨v, hv, hends⟩ : ∃ v, v ≠ ω ∧ ∀ σ : V → ℤˣ,
        sgnR (σ (src e)) * sgnR (σ (dst e)) = sgnR (σ ω) * sgnR (σ v) := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨dst e, h2, fun σ ↦ by rw [h1]⟩
      · exact ⟨src e, h1, fun σ ↦ by rw [h2, mul_comm]⟩
    set c := t e with hc
    set t' := Function.update t e 0 with ht'
    have ht'0 : ∀ e, 0 ≤ t' e := fun e' ↦ by
      by_cases h1 : e' = e
      · rw [h1, ht', Function.update_self]
      · rw [ht', Function.update_of_ne h1]
        exact ht e'
    have ht'1 : ∀ e, t' e < 1 := fun e' ↦ by
      by_cases h1 : e' = e
      · rw [h1, ht', Function.update_self]
        exact one_pos
      · rw [ht', Function.update_of_ne h1]
        exact ht1 e'
    have hcard : (univ.filter fun e ↦ t' e ≠ 0).card < n := by
      rw [← h]
      refine card_lt_card ⟨fun e' he' ↦ ?_, fun hsub ↦ ?_⟩
      · have h1 := (mem_filter.1 he').2
        refine mem_filter.2 ⟨mem_univ _, fun h2 ↦ h1 ?_⟩
        by_cases h3 : e' = e
        · rw [h3, ht', Function.update_self]
        · rw [ht', Function.update_of_ne h3, h2]
      · have h1 := (mem_filter.1 (hsub (mem_filter.2 ⟨mem_univ e, he0⟩))).2
        exact h1 (by rw [ht', Function.update_self])
    have hc0 : 0 ≤ c := ht e
    have hc1 : c < 1 := ht1 e
    -- the four sums
    set S : (V → ℤˣ → ℝ) → ℤˣ → ℤˣ → ((V → ℤˣ) → ℝ) → ℝ :=
      fun φ ↦ condSum₂ src dst t' φ ω v with hS
    have hfull : ∀ φ x f, condSum src dst t φ ω x f =
        (1 + c * sgnR x) * S φ x 1 f + (1 - c * sgnR x) * S φ x (-1) f := fun φ x f ↦ by
      have h1 := condSum_factor (src := src) (dst := dst) (t := t) (t' := t') (φ := φ) (φ' := φ)
        (ω := ω) (v := v) (r := fun x y ↦ 1 + c * (sgnR x * sgnR y))
        (fun σ ↦ by rw [fieldWeight_update (e := e), hends]) x f
      rw [h1]
      simp only [val_neg, val_one, hS]
      ring
    have hfield : ∀ (φ : V → ℤˣ → ℝ) (d : ℝ) x f, condSum src dst t'
        (Function.update φ v fun y ↦ φ v y * (1 + d * sgnR y)) ω x f =
          (1 + d) * S φ x 1 f + (1 - d) * S φ x (-1) f := fun φ d x f ↦ by
      have h1 := condSum_factor (src := src) (dst := dst) (t := t') (t' := t')
        (φ := Function.update φ v fun y ↦ φ v y * (1 + d * sgnR y)) (φ' := φ)
        (ω := ω) (v := v) (r := fun _ y ↦ 1 + d * sgnR y) (fun σ ↦ fieldWeight_field φ v d σ) x f
      rw [h1]
      simp only [val_neg, val_one, hS]
      ring
    have hplain : ∀ (φ : V → ℤˣ → ℝ) x f, condSum src dst t' φ ω x f =
        S φ x 1 f + S φ x (-1) f := fun φ x f ↦ by
      have h1 := condSum_factor (src := src) (dst := dst) (t := t') (t' := t') (φ := φ) (φ' := φ)
        (ω := ω) (v := v) (r := fun _ _ ↦ 1) (fun σ ↦ (one_mul _).symm) x f
      rw [h1, one_mul, one_mul]
    have hpos : ∀ φ : V → ℤˣ → ℝ, (∀ v x, 0 < φ v x) → ∀ x y, 0 < S φ x y fun _ ↦ 1 :=
      fun φ hφ x y ↦ condSum₂_pos ht'0 ht'1 hφ hv x y
    -- the model without fields
    have hsymm : ∀ x y f, S (fun _ _ ↦ 1) (-x) (-y) f = S (fun _ _ ↦ 1) x y fun σ ↦ f (-σ) :=
      fun x y f ↦ condSum₂_neg (fun _ _ ↦ rfl) ω v x y f
    have hneg : ∀ x y (o : V), S (fun _ _ ↦ 1) x y (fun σ ↦ sgnR ((-σ) o)) =
        -S (fun _ _ ↦ 1) x y fun σ ↦ sgnR (σ o) := fun x y o ↦ by
      simp only [hS, condSum₂, ← sum_neg_distrib]
      refine sum_congr rfl fun σ _ ↦ ?_
      split_ifs
      · rw [Pi.neg_apply, val_neg]
        ring
      · rw [neg_zero]
    set P₀ := S (fun _ _ ↦ 1) 1 1 fun _ ↦ 1 with hP₀
    set Q₀ := S (fun _ _ ↦ 1) 1 (-1) fun _ ↦ 1 with hQ₀
    set F₀ := S (fun _ _ ↦ 1) 1 1 fun σ ↦ sgnR (σ o) with hF₀
    set G₀ := S (fun _ _ ↦ 1) 1 (-1) fun σ ↦ sgnR (σ o) with hG₀
    have hP₀' : 0 < P₀ := hpos _ hone _ _
    have hQ₀' : 0 < Q₀ := hpos _ hone _ _
    have s1 : S (fun _ _ ↦ 1) (-1) 1 (fun _ ↦ 1) = Q₀ := by
      have h1 := hsymm 1 (-1) fun _ ↦ 1
      rwa [neg_neg] at h1
    have s2 : S (fun _ _ ↦ 1) (-1) (-1) (fun _ ↦ 1) = P₀ := hsymm 1 1 fun _ ↦ 1
    have s3 : ∀ o, S (fun _ _ ↦ 1) (-1) 1 (fun σ ↦ sgnR (σ o)) =
        -S (fun _ _ ↦ 1) 1 (-1) fun σ ↦ sgnR (σ o) := fun o ↦ by
      have h1 := hsymm 1 (-1) fun σ ↦ sgnR (σ o)
      rw [neg_neg, hneg] at h1
      exact h1
    have s4 : ∀ o, S (fun _ _ ↦ 1) (-1) (-1) (fun σ ↦ sgnR (σ o)) =
        -S (fun _ _ ↦ 1) 1 1 fun σ ↦ sgnR (σ o) := fun o ↦ (hsymm 1 1 _).trans (hneg _ _ _)
    -- the spin at `v` itself
    have hvv : ∀ φ x y, S φ x y (fun σ ↦ sgnR (σ v)) = sgnR y * S φ x y fun _ ↦ 1 := fun φ x y ↦ by
      simp only [hS, condSum₂, mul_sum]
      refine sum_congr rfl fun σ _ ↦ ?_
      split_ifs with h1
      · rw [h1.2, one_mul]
      · rw [mul_zero]
    set z := (P₀ - Q₀) / (P₀ + Q₀) with hz
    have hzv : (S φ 1 1 (fun _ ↦ 1) - S φ 1 (-1) fun _ ↦ 1) /
        (S φ 1 1 (fun _ ↦ 1) + S φ 1 (-1) fun _ ↦ 1) -
        (S φ (-1) 1 (fun _ ↦ 1) - S φ (-1) (-1) fun _ ↦ 1) /
          (S φ (-1) 1 (fun _ ↦ 1) + S φ (-1) (-1) fun _ ↦ 1) ≤ 2 * z := by
      have h1 := ih _ hcard src dst ht'0 ht'1 hφ v rfl
      simp only [influence, hplain, hvv, s1, s2, val_one, val_neg] at h1
      rw [← hP₀, ← hQ₀] at h1
      have h2 : (1 * P₀ + -1 * Q₀) / (P₀ + Q₀) - (1 * Q₀ + -1 * P₀) / (Q₀ + P₀) = 2 * z := by
        rw [hz, add_comm Q₀ P₀]
        ring
      rw [h2] at h1
      refine le_trans (le_of_eq ?_) h1
      ring
    obtain ⟨d, hd, hmain⟩ := exists_mix_le (hpos φ hφ 1 1) (hpos φ hφ 1 (-1)) (hpos φ hφ (-1) 1)
      (hpos φ hφ (-1) (-1)) (condSum₂_mul_le ht'0 ht'1 hφ ω v o 1)
      (condSum₂_mul_le ht'0 ht'1 hφ ω v o (-1)) (condSum₂_one_mul_le ht'0 ht'1 hφ ω v) hzv hc0 hc1
    -- the two states without the link
    have hφd : ∀ v' x, 0 < Function.update φ v (fun y ↦ φ v y * (1 + d * sgnR y)) v' x :=
      fun v' x ↦ by
        by_cases h1 : v' = v
        · subst h1
          rw [Function.update_self]
          refine mul_pos (hφ _ x) ?_
          obtain ⟨h2, h3⟩ := abs_lt.1 hd
          rcases sgnR_eq x with h4 | h4 <;> rw [h4] <;> linarith
        · rw [Function.update_of_ne h1]
          exact hφ v' x
    have i1 := ih _ hcard src dst ht'0 ht'1 hφd o rfl
    have i2 := ih _ hcard (Function.update id v ω ∘ src) (Function.update id v ω ∘ dst) ht'0 ht'1 hφ
        (Function.update id v ω o) rfl
    rw [influence_merge hv hφ, influence_merge hv hone] at i2
    simp only [influence, hfield, hplain, s1, s2, s3, s4] at i1
    change S φ 1 1 _ / S φ 1 1 _ - S φ (-1) (-1) _ / S φ (-1) (-1) _ ≤
      S _ 1 1 _ / S _ 1 1 _ - S _ (-1) (-1) _ / S _ (-1) (-1) _ at i2
    rw [s2, s4] at i2
    have hzabs : |z| < 1 := abs_ratio_lt_one hP₀' hQ₀'
    have hzc : 0 < 1 + z * c := one_add_mul_pos hzabs.le (by rwa [abs_of_nonneg hc0])
    have hα0 : 0 ≤ (1 - c) / (1 + z * c) := div_nonneg (by linarith) hzc.le
    have hα1 : 0 ≤ 1 - (1 - c) / (1 + z * c) := by
      rw [sub_nonneg, div_le_one hzc]
      nlinarith [(abs_lt.1 hzabs).1]
    have i1' := mul_le_mul_of_nonneg_left i1 hα0
    have i2' := mul_le_mul_of_nonneg_left i2 hα1
    have hsym := mix_symm (F := F₀) (G := G₀) hP₀' hQ₀' hc0 hc1
    have e1 : influence src dst t φ ω o =
        ((1 + c) * S φ 1 1 (fun σ ↦ sgnR (σ o)) + (1 - c) * S φ 1 (-1) fun σ ↦ sgnR (σ o)) /
          ((1 + c) * S φ 1 1 (fun _ ↦ 1) + (1 - c) * S φ 1 (-1) fun _ ↦ 1) -
        ((1 - c) * S φ (-1) 1 (fun σ ↦ sgnR (σ o)) + (1 + c) * S φ (-1) (-1) fun σ ↦ sgnR (σ o)) /
          ((1 - c) * S φ (-1) 1 (fun _ ↦ 1) + (1 + c) * S φ (-1) (-1) fun _ ↦ 1) := by
      simp only [influence, hfull, val_one, val_neg, mul_one, mul_neg, sub_neg_eq_add,
        ← sub_eq_add_neg]
    have e2 : influence src dst t (fun _ _ ↦ 1) ω o =
        ((1 + c) * F₀ + (1 - c) * G₀) / ((1 + c) * P₀ + (1 - c) * Q₀) -
          ((1 - c) * -G₀ + (1 + c) * -F₀) / ((1 - c) * Q₀ + (1 + c) * P₀) := by
      simp only [influence, hfull, val_one, val_neg, mul_one, mul_neg, sub_neg_eq_add,
        ← sub_eq_add_neg, s1, s2, s3, s4, hF₀, hG₀, hP₀, hQ₀]
    rw [e1, e2, hsym]
    linarith

/-! ### The truncated correlation -/

/-- The mean with external fields. -/
def fieldMean (src dst : E → V) (t : E → ℝ) (φ : V → ℤˣ → ℝ) (f : (V → ℤˣ) → ℝ) : ℝ :=
  (∑ σ, f σ * fieldWeight src dst t φ σ) / ∑ σ, fieldWeight src dst t φ σ

theorem sum_eq_condSum (ω : V) (f : (V → ℤˣ) → ℝ) : ∑ σ, f σ * fieldWeight src dst t φ σ =
    condSum src dst t φ ω 1 f + condSum src dst t φ ω (-1) f := by
  have hne : (1 : ℤˣ) ≠ -1 := by decide
  rw [condSum, condSum, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ ↦ ?_
  rcases Int.units_eq_one_or (σ ω) with a | a <;> simp [a, hne, hne.symm]

/-- The influence is nonnegative. -/
theorem influence_nonneg (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (hφ : ∀ v x, 0 < φ v x)
    (ω o : V) : 0 ≤ influence src dst t φ ω o := by
  by_cases ho : o = ω
  · subst ho
    rw [influence_self ht ht1 hφ]
    norm_num
  have h1 := condSum₂_one_mul_le (src := src) (dst := dst) ht ht1 hφ ω o
  have hpos := fun x y ↦ condSum₂_pos (src := src) (dst := dst) ht ht1 hφ ho x y
  have h2 : ∀ x f, condSum src dst t φ ω x f = condSum₂ src dst t φ ω o x 1 f +
      condSum₂ src dst t φ ω o x (-1) f := fun x f ↦ by
    have h3 := condSum_factor (src := src) (dst := dst) (t := t) (t' := t) (φ := φ) (φ' := φ)
      (ω := ω) (v := o) (r := fun _ _ ↦ 1) (fun σ ↦ (one_mul _).symm) x f
    rw [h3, one_mul, one_mul]
  have h3 : ∀ x y, condSum₂ src dst t φ ω o x y (fun σ ↦ sgnR (σ o)) =
      sgnR y * condSum₂ src dst t φ ω o x y fun _ ↦ 1 := fun x y ↦ by
    rw [condSum₂, condSum₂, mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    split_ifs with h
    · rw [h.2, one_mul]
    · rw [mul_zero]
  simp only [influence, h2, h3, val_one, val_neg]
  rw [sub_nonneg, div_le_div_iff₀ (add_pos (hpos _ _) (hpos _ _)) (add_pos (hpos _ _) (hpos _ _))]
  linarith

/-- The truncated correlation and the influence. -/
theorem covariance_eq (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (hφ : ∀ v x, 0 < φ v x) (ω o : V) :
    fieldMean src dst t φ (fun σ ↦ sgnR (σ o) * sgnR (σ ω)) -
      fieldMean src dst t φ (fun σ ↦ sgnR (σ o)) * fieldMean src dst t φ (fun σ ↦ sgnR (σ ω)) =
      (1 - fieldMean src dst t φ (fun σ ↦ sgnR (σ ω)) ^ 2) / 2 * influence src dst t φ ω o := by
  have hP := condSum_pos (src := src) (dst := dst) ht ht1 hφ ω 1
  have hQ := condSum_pos (src := src) (dst := dst) ht ht1 hφ ω (-1)
  have h1 : ∀ x (g : (V → ℤˣ) → ℝ), condSum src dst t φ ω x (fun σ ↦ g σ * sgnR (σ ω)) =
      sgnR x * condSum src dst t φ ω x g := fun x g ↦ by
    rw [condSum, condSum, mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    split_ifs with h
    · rw [h]
      ring
    · rw [mul_zero]
  have hZ : ∑ σ, fieldWeight src dst t φ σ = condSum src dst t φ ω 1 (fun _ ↦ 1) +
      condSum src dst t φ ω (-1) fun _ ↦ 1 := by
    rw [← sum_eq_condSum]
    simp
  have h2 : ∀ x, condSum src dst t φ ω x (fun σ ↦ sgnR (σ ω)) =
      sgnR x * condSum src dst t φ ω x fun _ ↦ 1 := fun x ↦ by
    have h3 := h1 x fun _ ↦ 1
    simpa only [one_mul] using h3
  simp only [fieldMean, hZ, sum_eq_condSum ω, influence, h1, h2, val_neg, val_one]
  have h3 := (add_pos hP hQ).ne'
  field_simp
  ring

theorem abs_fieldMean_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (hφ : ∀ v x, 0 < φ v x) (v : V) :
    |fieldMean src dst t φ (fun σ ↦ sgnR (σ v))| ≤ 1 := by
  have h1 := fun σ ↦ fieldWeight_pos (src := src) (dst := dst) ht ht1 hφ σ
  have hZ : 0 < ∑ σ, fieldWeight src dst t φ σ := sum_pos (fun σ _ ↦ h1 σ) univ_nonempty
  rw [fieldMean, abs_div, abs_of_pos hZ, div_le_one hZ]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ ↦ ?_)
  rw [abs_mul, abs_of_pos (h1 σ)]
  rcases sgnR_eq (σ v) with h | h <;> rw [h] <;> simp

/-- Without fields the mean of a spin vanishes. -/
theorem fieldMean_one_val (v : V) : fieldMean src dst t (fun _ _ ↦ 1) (fun σ ↦ sgnR (σ v)) = 0 := by
  have h1 : ∑ σ : V → ℤˣ, sgnR (σ v) * fieldWeight src dst t (fun _ _ ↦ 1) σ = 0 := by
    have h2 := Equiv.sum_comp (Equiv.neg (V → ℤˣ))
      fun σ ↦ sgnR (σ v) * fieldWeight src dst t (fun _ _ ↦ 1) σ
    have h3 : ∀ σ : V → ℤˣ, fieldWeight src dst t (fun _ _ ↦ 1) (-σ) =
        fieldWeight src dst t (fun _ _ ↦ 1) σ := fun σ ↦ by simp [fieldWeight]
    simp only [Equiv.neg_apply, h3, Pi.neg_apply, val_neg, neg_mul, sum_neg_distrib] at h2
    linarith
  rw [fieldMean, h1, zero_div]

/-- Without fields the influence is twice the correlation. -/
theorem influence_one (src dst : E → V) (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (ω o : V) :
    influence src dst t (fun _ _ ↦ 1) ω o =
      2 * fieldMean src dst t (fun _ _ ↦ 1) fun σ ↦ sgnR (σ o) * sgnR (σ ω) := by
  have h1 := covariance_eq (src := src) (dst := dst) (φ := fun _ _ ↦ 1) ht ht1
    (fun _ _ ↦ one_pos) ω o
  rw [fieldMean_one_val, fieldMean_one_val] at h1
  linarith

/-- **Truncated correlations are largest without external fields**, Corollary `C:corr` of
arXiv:2107.09243, and they are nonnegative. -/
theorem covariance_le (src dst : E → V) (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1)
    (hφ : ∀ v x, 0 < φ v x) (o ω : V) :
    0 ≤ fieldMean src dst t φ (fun σ ↦ sgnR (σ o) * sgnR (σ ω)) -
      fieldMean src dst t φ (fun σ ↦ sgnR (σ o)) * fieldMean src dst t φ (fun σ ↦ sgnR (σ ω)) ∧
    fieldMean src dst t φ (fun σ ↦ sgnR (σ o) * sgnR (σ ω)) -
      fieldMean src dst t φ (fun σ ↦ sgnR (σ o)) * fieldMean src dst t φ (fun σ ↦ sgnR (σ ω)) ≤
        fieldMean src dst t (fun _ _ ↦ 1) fun σ ↦ sgnR (σ o) * sgnR (σ ω) := by
  rw [covariance_eq ht ht1 hφ]
  have h1 := influence_nonneg (src := src) (dst := dst) ht ht1 hφ ω o
  have h2 := influence_le src dst ht ht1 hφ ω o
  rw [influence_one src dst ht ht1] at h2
  have h3 := (sq_le_one_iff_abs_le_one _).2 (abs_fieldMean_le (src := src) (dst := dst) ht ht1 hφ ω)
  have h4 := sq_nonneg (fieldMean src dst t φ fun σ ↦ sgnR (σ ω))
  constructor
  · exact mul_nonneg (by linarith) h1
  · nlinarith [mul_nonneg h4 h1]

end LGT.Ising

end
