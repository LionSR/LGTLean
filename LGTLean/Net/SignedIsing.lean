/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.IsingCorrelations

/-!
# Ferromagnetic couplings with some signs reversed

Spins `σ_v = ±1` with the weight `Π_e (1 + t_e σ_{S_e})`, `0 ≤ t_e < 1`, and the same with the
couplings `J_e t_e`, `J_e = ±1`. Let `⟨·⟩` and `⟨·⟩_J` be the means.

* **Two vertices** (`LGT.Ising.abs_sub_le_pairMean_sub`). For `j = ±1` and all vertices `u, v, z`
  `|⟨σ_z σ_u⟩ j ⟨σ_z σ_v⟩_J - ⟨σ_z σ_v⟩ ⟨σ_z σ_u⟩_J| ≤ ⟨σ_u σ_v⟩ - j ⟨σ_u σ_v⟩_J`.
* **Circuits** (`LGT.Ising.two_mul_sq_le_sum_circuit`). Let `k_0, k_1, …, k_n = k_0` be vertices
  and `j_i = ±1` signs with the product `-1`. If `⟨σ_{k_0} σ_{k_i}⟩ ≥ m > 0` for all `i`, then
  `Σ_{i < n} (⟨σ_{k_i} σ_{k_{i+1}}⟩ - j_i ⟨σ_{k_i} σ_{k_{i+1}}⟩_J) ≥ 2 m²`.

If the `σ_{k_i} σ_{k_{i+1}}` are couplings and `j_i` their signs, the second statement says that the
reversed signs cost energy on every circuit with an odd number of them, if the spins are ordered.
For the `ℤ₂` gauge theory see `docs/conjectures/z2_quantum_transition.md`.

*Proof.* For the first statement take two independent copies `σ` and `σ' = σ τ`. For fixed `τ` the
weight of `σ` is ferromagnetic,
`(1 + t σ_S)(1 + J t σ_S τ_S) = 1 + J t² τ_S + t (1 + J τ_S) σ_S`, and the function is
`σ_u σ_v (1 ± τ_z τ_u)(1 ∓ j τ_z τ_v)`. For the second one divide `⟨σ_{k_0} σ_{k_i}⟩_J`, with the
product of the signs up to `i`, by `⟨σ_{k_0} σ_{k_i}⟩`. The quotient changes from `1` to `-1`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The product of two spins. -/
def pairSpin (u v : V) (σ : V → ℤˣ) : ℝ := ((σ u : ℤ) : ℝ) * ((σ v : ℤ) : ℝ)

omit [Fintype V] in
theorem pairSpin_eq (u v : V) (σ : V → ℤˣ) : pairSpin u v σ = spin (symmDiff {u} {v}) σ := by
  rw [← spin_mul_spin]
  simp [spin, pairSpin]

omit [Fintype V] [DecidableEq V] in
theorem pairSpin_self (u : V) (σ : V → ℤˣ) : pairSpin u u σ = 1 := unit_sq _

theorem isPositive_pairSpin (u v : V) : IsPositive (pairSpin (V := V) u v) := by
  have h1 : pairSpin (V := V) u v = spin (symmDiff {u} {v}) := funext fun σ ↦ pairSpin_eq u v σ
  rw [h1]
  exact isPositive_spin _

/-- A sign as a real number. -/
def sgnR (j : ℤˣ) : ℝ := ((j : ℤ) : ℝ)

theorem sgnR_eq (j : ℤˣ) : sgnR j = 1 ∨ sgnR j = -1 := unit_eq j

variable {S : E → Finset V} {t : E → ℝ} (J : E → ℤˣ)

/-- The product of the weights of the two copies as a function of the first one. -/
theorem isPositive_mul_signed (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (τ : V → ℤˣ) :
    IsPositive fun σ : V → ℤˣ ↦ coupledWeight S t σ *
      coupledWeight S (fun e ↦ sgnR (J e) * t e) (σ * τ) := by
  have h1 : (fun σ : V → ℤˣ ↦ coupledWeight S t σ *
      coupledWeight S (fun e ↦ sgnR (J e) * t e) (σ * τ)) = fun σ ↦
        ∏ e, ((1 + sgnR (J e) * spin (S e) τ * t e ^ 2) +
          (t e * (1 + sgnR (J e) * spin (S e) τ)) * spin (S e) σ) := funext fun σ ↦ by
    rw [coupledWeight, coupledWeight, ← prod_mul_distrib]
    refine prod_congr rfl fun e _ ↦ ?_
    rw [spin_mul]
    have h2 : spin (S e) σ * spin (S e) σ = 1 := by
      rcases spin_eq (S e) σ with h | h <;> rw [h] <;> norm_num
    linear_combination (sgnR (J e) * spin (S e) τ * t e ^ 2) * h2
  rw [h1]
  refine IsPositive.prod _ fun e _ ↦ ?_
  have h3 : t e ^ 2 ≤ 1 := pow_le_one₀ (ht e) (ht1 e)
  have h4 : sgnR (J e) * spin (S e) τ = 1 ∨ sgnR (J e) * spin (S e) τ = -1 := by
    rcases sgnR_eq (J e) with h | h <;> rcases spin_eq (S e) τ with h' | h' <;> rw [h, h'] <;>
      norm_num
  refine (IsPositive.const ?_).add ((isPositive_spin _).smul (mul_nonneg (ht e) ?_))
  · rcases h4 with h | h <;> rw [h] <;> nlinarith [sq_nonneg (t e)]
  · rcases h4 with h | h <;> rw [h] <;> norm_num

/-- The mean with the signs `J` of the couplings. -/
def signedMean (S : E → Finset V) (t : E → ℝ) (J : E → ℤˣ) (f : (V → ℤˣ) → ℝ) : ℝ :=
  coupledMean S (fun e ↦ sgnR (J e) * t e) f

omit [Fintype V] [DecidableEq V] in
theorem signedWeight_pos (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (σ : V → ℤˣ) :
    0 < coupledWeight S (fun e ↦ sgnR (J e) * t e) σ := prod_pos fun e _ ↦ by
  have h1 := ht e
  have h2 := ht1 e
  change 0 < 1 + sgnR (J e) * t e * spin (S e) σ
  rcases sgnR_eq (J e) with h | h <;> rcases spin_eq (S e) σ with h' | h' <;> rw [h, h'] <;>
    linarith

theorem signedMean_eq (f : (V → ℤˣ) → ℝ) : signedMean S t J f =
    (∑ σ, f σ * coupledWeight S (fun e ↦ sgnR (J e) * t e) σ) /
      ∑ σ, coupledWeight S (fun e ↦ sgnR (J e) * t e) σ := rfl

/-- One of the two inequalities for two vertices. -/
theorem signed_pair_nonneg (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (ε j : ℤˣ) (u v z : V) :
    0 ≤ coupledMean S t (pairSpin u v) - sgnR j * signedMean S t J (pairSpin u v) +
      sgnR ε * (coupledMean S t (pairSpin z v) * signedMean S t J (pairSpin z u) -
        sgnR j * (coupledMean S t (pairSpin z u) * signedMean S t J (pairSpin z v))) := by
  set w := coupledWeight S t with hw
  set w' := coupledWeight S (fun e ↦ sgnR (J e) * t e) with hw'
  have hZ : 0 < ∑ σ : V → ℤˣ, w σ := sum_coupledWeight_pos ht fun e ↦ (ht1 e).le
  have hZ' : 0 < ∑ σ : V → ℤˣ, w' σ := sum_pos (fun σ _ ↦ signedWeight_pos J ht ht1 σ) univ_nonempty
  -- the sum over the two copies
  have h1 : 0 ≤ ∑ τ : V → ℤˣ, ∑ σ : V → ℤˣ, (pairSpin u v σ *
      ((1 + sgnR ε * pairSpin z u τ) * (1 - sgnR ε * sgnR j * pairSpin z v τ))) *
        (w σ * w' (σ * τ)) := sum_nonneg fun τ _ ↦ by
    have h2 : 0 ≤ (1 + sgnR ε * pairSpin z u τ) * (1 - sgnR ε * sgnR j * pairSpin z v τ) := by
      have h3 : ∀ a b, pairSpin (V := V) a b τ = 1 ∨ pairSpin (V := V) a b τ = -1 := fun a b ↦ by
        rw [pairSpin_eq]
        exact spin_eq _ _
      rcases sgnR_eq ε with h | h <;> rcases sgnR_eq j with h' | h' <;>
        rcases h3 z u with h4 | h4 <;> rcases h3 z v with h5 | h5 <;> rw [h, h', h4, h5] <;>
          norm_num
    have h3 := (((isPositive_pairSpin u v).smul h2).mul
      (isPositive_mul_signed (S := S) J ht (fun e ↦ (ht1 e).le) τ)).sum_nonneg
    refine h3.trans_eq (sum_congr rfl fun σ _ ↦ ?_)
    ring
  have h2 : ∑ τ : V → ℤˣ, ∑ σ : V → ℤˣ, (pairSpin u v σ *
      ((1 + sgnR ε * pairSpin z u τ) * (1 - sgnR ε * sgnR j * pairSpin z v τ))) *
        (w σ * w' (σ * τ)) = ∑ σ : V → ℤˣ, ∑ σ' : V → ℤˣ,
      (pairSpin u v σ - sgnR j * pairSpin u v σ' + sgnR ε * (pairSpin z v σ * pairSpin z u σ' -
        sgnR j * (pairSpin z u σ * pairSpin z v σ'))) * (w σ * w' σ') := by
    rw [sum_comm]
    refine sum_congr rfl fun σ _ ↦ ?_
    refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft σ) _)
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [Equiv.coe_mulLeft]
    congr 1
    have a1 := unit_sq (σ z)
    have a4 := unit_sq (τ z)
    have a5 : sgnR ε * sgnR ε = 1 := unit_sq ε
    simp only [pairSpin, Pi.mul_apply, Units.val_mul, Int.cast_mul]
    linear_combination (-(((σ u : ℤ) : ℝ) * ((σ v : ℤ) : ℝ) * sgnR j * ((τ u : ℤ) : ℝ) *
      ((τ v : ℤ) : ℝ))) * a5 + (-(((σ u : ℤ) : ℝ) * ((σ v : ℤ) : ℝ) * sgnR j *
      ((τ u : ℤ) : ℝ) * ((τ v : ℤ) : ℝ) * (sgnR ε * sgnR ε))) * a4 +
      (sgnR ε * sgnR j * ((σ u : ℤ) : ℝ) * ((σ v : ℤ) : ℝ) * ((τ z : ℤ) : ℝ) * ((τ v : ℤ) : ℝ) -
        sgnR ε * ((σ u : ℤ) : ℝ) * ((σ v : ℤ) : ℝ) * ((τ z : ℤ) : ℝ) * ((τ u : ℤ) : ℝ)) * a1
  have h3 : ∀ (f g : (V → ℤˣ) → ℝ), ∑ σ : V → ℤˣ, ∑ σ' : V → ℤˣ, (f σ * g σ') * (w σ * w' σ') =
      (∑ σ, f σ * w σ) * ∑ σ', g σ' * w' σ' := fun f g ↦ by
    rw [sum_mul_sum]
    exact sum_congr rfl fun σ _ ↦ sum_congr rfl fun σ' _ ↦ by ring
  have h4 : ∑ σ : V → ℤˣ, ∑ σ' : V → ℤˣ,
      (pairSpin u v σ - sgnR j * pairSpin u v σ' + sgnR ε * (pairSpin z v σ * pairSpin z u σ' -
        sgnR j * (pairSpin z u σ * pairSpin z v σ'))) * (w σ * w' σ') =
      (∑ σ, pairSpin u v σ * w σ) * (∑ σ, w' σ) -
        sgnR j * ((∑ σ, w σ) * ∑ σ, pairSpin u v σ * w' σ) +
        sgnR ε * ((∑ σ, pairSpin z v σ * w σ) * (∑ σ, pairSpin z u σ * w' σ) -
          sgnR j * ((∑ σ, pairSpin z u σ * w σ) * ∑ σ, pairSpin z v σ * w' σ)) := by
    have b1 := h3 (pairSpin u v) fun _ ↦ 1
    have b2 := h3 (fun _ ↦ 1) (pairSpin u v)
    simp only [one_mul] at b1 b2
    rw [← b1, ← b2, ← h3, ← h3]
    simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun σ _ ↦ sum_congr rfl fun σ' _ ↦ by ring
  rw [h2, h4] at h1
  have h5 := div_nonneg h1 (mul_pos hZ hZ').le
  refine h5.trans_eq ?_
  simp only [signedMean_eq, coupledMean, ← hw, ← hw']
  field_simp

/-- **Two vertices.** Reversed signs lower the correlation of two spins at least by the variation of
the correlations with any third spin. -/
theorem abs_sub_le_pairMean_sub (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (j : ℤˣ) (u v z : V) :
    |coupledMean S t (pairSpin z u) * (sgnR j * signedMean S t J (pairSpin z v)) -
      coupledMean S t (pairSpin z v) * signedMean S t J (pairSpin z u)| ≤
        coupledMean S t (pairSpin u v) - sgnR j * signedMean S t J (pairSpin u v) := by
  have h1 := signed_pair_nonneg (S := S) J ht ht1 1 j u v z
  have h2 := signed_pair_nonneg (S := S) J ht ht1 (-1) j u v z
  have h3 : sgnR 1 = 1 := by simp [sgnR]
  have h4 : sgnR (-1) = -1 := by simp [sgnR]
  rw [h3] at h1
  rw [h4] at h2
  rw [abs_le]
  constructor <;> linarith

theorem coupledMean_pairSpin_self (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (u : V) :
    coupledMean S t (pairSpin u u) = 1 := by
  simp only [coupledMean, pairSpin_self, one_mul]
  exact div_self (sum_coupledWeight_pos ht fun e ↦ (ht1 e).le).ne'

theorem signedMean_pairSpin_self (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (u : V) :
    signedMean S t J (pairSpin u u) = 1 := by
  simp only [signedMean_eq, pairSpin_self, one_mul]
  exact div_self (sum_pos (fun σ _ ↦ signedWeight_pos J ht ht1 σ) univ_nonempty).ne'

/-- **Circuits with an odd number of reversed signs cost energy where the spins are ordered.** -/
theorem two_mul_sq_le_sum_circuit (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) {n : ℕ} {k : ℕ → V}
    (hk : k n = k 0) {j : ℕ → ℤˣ} (hj : ∏ i ∈ range n, j i = -1) {m : ℝ} (hm : 0 < m)
    (hf : ∀ i ≤ n, m ≤ coupledMean S t (pairSpin (k 0) (k i))) :
    2 * m ^ 2 ≤ ∑ i ∈ range n, (coupledMean S t (pairSpin (k i) (k (i + 1))) -
      sgnR (j i) * signedMean S t J (pairSpin (k i) (k (i + 1)))) := by
  set f : ℕ → ℝ := fun i ↦ coupledMean S t (pairSpin (k 0) (k i)) with hfdef
  set P : ℕ → ℝ := fun i ↦ sgnR (∏ l ∈ range i, j l) with hP
  set g : ℕ → ℝ := fun i ↦ P i * signedMean S t J (pairSpin (k 0) (k i)) with hg
  have hPs : ∀ i, P (i + 1) = P i * sgnR (j i) := fun i ↦ by
    simp only [hP, prod_range_succ, sgnR, Units.val_mul, Int.cast_mul]
  have hPa : ∀ i, |P i| = 1 := fun i ↦ by
    rcases sgnR_eq (∏ l ∈ range i, j l) with h | h <;> simp [hP, h]
  have hstep : ∀ i ∈ range n, m ^ 2 * |g (i + 1) / f (i + 1) - g i / f i| ≤
      coupledMean S t (pairSpin (k i) (k (i + 1))) -
        sgnR (j i) * signedMean S t J (pairSpin (k i) (k (i + 1))) := fun i hi ↦ by
    have hi' := mem_range.1 hi
    have h1 : m ≤ f i := hf i hi'.le
    have h2 : m ≤ f (i + 1) := hf (i + 1) hi'
    have h3 : 0 < f i := hm.trans_le h1
    have h4 : 0 < f (i + 1) := hm.trans_le h2
    refine le_trans ?_ (abs_sub_le_pairMean_sub (S := S) J ht ht1 (j i) (k i) (k (i + 1)) (k 0))
    have h5 : |f i * (sgnR (j i) * signedMean S t J (pairSpin (k 0) (k (i + 1)))) -
        f (i + 1) * signedMean S t J (pairSpin (k 0) (k i))| =
          f i * f (i + 1) * |g (i + 1) / f (i + 1) - g i / f i| := by
      have h6 : f i * f (i + 1) * |g (i + 1) / f (i + 1) - g i / f i| =
          |f i * f (i + 1) * (g (i + 1) / f (i + 1) - g i / f i)| := by
        rw [abs_mul, abs_of_pos (mul_pos h3 h4)]
      rw [h6, ← one_mul |f i * _ - _|, ← hPa i, ← abs_mul]
      congr 1
      simp only [hg, hPs]
      field_simp
    rw [h5]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [sq]
    exact mul_le_mul h1 h2 hm.le h3.le
  refine le_trans ?_ (sum_le_sum hstep)
  rw [← mul_sum]
  have h1 : (2 : ℝ) ≤ ∑ i ∈ range n, |g (i + 1) / f (i + 1) - g i / f i| := by
    refine le_trans (le_of_eq ?_) (abs_sum_le_sum_abs _ _)
    rw [sum_range_sub (fun i ↦ g i / f i)]
    have h2 : f 0 = 1 := coupledMean_pairSpin_self ht ht1 _
    have h3 : f n = 1 := by
      simp only [hfdef, hk]
      exact h2
    have h4 : g 0 = 1 := by
      simp only [hg, hP, range_zero, prod_empty, signedMean_pairSpin_self J ht ht1, mul_one]
      simp [sgnR]
    have h5 : g n = -1 := by
      simp only [hg, hP, hj, hk, signedMean_pairSpin_self J ht ht1, mul_one]
      simp [sgnR]
    rw [h2, h3, h4, h5]
    norm_num
  have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg m)
  linarith

end LGT.Ising

end
