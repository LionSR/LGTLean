/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/

import LGTLean.Net.InfluenceInequality
import Mathlib.Algebra.BigOperators.Pi

/-!
# Covariances of local functions in the Ising model with external fields

Let `V` be a finite set of sites and let the links `e ∈ E` have the ends `src e` and `dst e` in `V`.
For `0 ≤ t e < 1` and positive functions `φ v` on `{1, -1}`, the spins `σ : V → {1, -1}` have the
weight

`∏_e (1 + t e σ_{src e} σ_{dst e}) ∏_v φ v (σ v)`

(`LGT.Ising.fieldWeight`, with the mean `LGT.Ising.fieldMean`). This is the ferromagnetic Ising
model with arbitrary fields. Let `⟨f; g⟩` be the covariance (`LGT.Ising.fieldCovariance`). If
`|f| ≤ 1` and `|g| ≤ 1`, and `f` only depends on the spins in `P` and `g` on those in `Q`, then

`|⟨f; g⟩| ≤ ∑_{x ∈ P} ∑_{y ∈ Q} ⟨σ_x; σ_y⟩`.

For the proof, `∑_{x ∈ P} σ_x ± f` and `∑_{y ∈ Q} σ_y ± g` are increasing functions of the spins,
and covariances of increasing functions are nonnegative.

## Main results

* `LGT.Ising.fieldCovariance.nonneg`: positive association.
* `LGT.Ising.fieldCovariance.abs_le_sum`: the bound above.
* `LGT.Ising.fieldCovariance.abs_le_sum_zero_field`: the same with the two-point functions without
  fields on the right.
* `LGT.Ising.fieldCovariance.abs_spin_le_sum`: the case of products of spins.
-/

open Finset
noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V]

local notation "Ω" => V → ℤˣ

/-- The covariance `⟨f g⟩ - ⟨f⟩ ⟨g⟩` of two real functions of the spins, in the mean with the
external fields `φ`. -/
def fieldCovariance (src dst : E → V) (t : E → ℝ) (φ : V → ℤˣ → ℝ)
    (f g : Ω → ℝ) : ℝ :=
  fieldMean src dst t φ (f * g) - fieldMean src dst t φ f * fieldMean src dst t φ g

variable {src dst : E → V} {t : E → ℝ} {φ : V → ℤˣ → ℝ}
local notation "C" => fieldCovariance src dst t φ

namespace fieldCovariance

theorem comm (f g : Ω → ℝ) : C f g = C g f := by
  rw [fieldCovariance, fieldCovariance, mul_comm f g, mul_comm (fieldMean src dst t φ f)]

theorem add_left (f g k : Ω → ℝ) : C (f + g) k = C f k + C g k := by
  simp only [fieldCovariance, fieldMean, Pi.mul_apply, Pi.add_apply, add_mul, sum_add_distrib,
    add_div]
  ring

theorem add_right (f g k : Ω → ℝ) : C f (g + k) = C f g + C f k := by
  rw [comm, add_left, comm g, comm k]

theorem neg_left (f g : Ω → ℝ) : C (-f) g = - C f g := by
  simp only [fieldCovariance, fieldMean, Pi.mul_apply, Pi.neg_apply, neg_mul, sum_neg_distrib,
    neg_div]
  ring

theorem neg_right (f g : Ω → ℝ) : C f (-g) = - C f g := by
  rw [comm, neg_left, comm g]

private theorem sum_left (P : Finset V) (f : V → Ω → ℝ) (g : Ω → ℝ) :
    C (∑ x ∈ P, f x) g = ∑ x ∈ P, C (f x) g := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [fieldCovariance, fieldMean]
  | @insert a s ha ih => rw [sum_insert ha, add_left, ih, sum_insert ha]

private theorem sum_both (P Q : Finset V) (f : V → Ω → ℝ) :
    C (∑ x ∈ P, f x) (∑ y ∈ Q, f y) = ∑ x ∈ P, ∑ y ∈ Q, C (f x) (f y) := by
  rw [sum_left]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [comm, sum_left]
  exact sum_congr rfl fun _ _ ↦ comm _ _

private theorem const_left (h : 0 < ∑ σ, fieldWeight src dst t φ σ) (c : ℝ) (g : Ω → ℝ) :
    C (fun _ ↦ c) g = 0 := by
  simp only [fieldCovariance, fieldMean, Pi.mul_apply, mul_assoc, ← mul_sum]
  field_simp
  ring

/-- **Positive association**: increasing functions of the spins have a nonnegative covariance, for
ferromagnetic couplings and arbitrary fields. -/
theorem nonneg (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1)
    (hφ : ∀ v x, 0 < φ v x) {f g : Ω → ℝ} (hf : Monotone f) (hg : Monotone g) :
    0 ≤ C f g := by
  classical
  let w := fieldWeight src dst t φ
  have hw (σ : Ω) : 0 < w σ := fieldWeight_pos ht ht1 hφ σ
  have hz : 0 < ∑ σ, w σ := sum_pos (fun σ _ ↦ hw σ) univ_nonempty
  have hs (F G : Ω → ℝ) (hF : 0 ≤ F) (hG : 0 ≤ G) (hf' : Monotone F) (hg' : Monotone G) :
      0 ≤ C F G := by
    have H := fkg F G w (fun σ ↦ (hw σ).le) hF hG hf' hg'
      (fieldWeight_supermodular ht ht1 hφ)
    rw [fieldCovariance, sub_nonneg]
    unfold fieldMean
    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hz hz) hz]
    have h := mul_le_mul_of_nonneg_right H hz.le
    simp only [Pi.mul_apply]
    simpa only [w, mul_comm, mul_left_comm, mul_assoc] using h
  obtain ⟨x, _, hx⟩ := exists_min_image univ f univ_nonempty
  obtain ⟨y, _, hy⟩ := exists_min_image univ g univ_nonempty
  have H := hs (f + fun _ ↦ -f x) (g + fun _ ↦ -g y)
    (fun σ ↦ sub_nonneg.mpr (hx σ (mem_univ σ)))
    (fun σ ↦ sub_nonneg.mpr (hy σ (mem_univ σ)))
    (fun _ _ h ↦ add_le_add_left (hf h) _) (fun _ _ h ↦ add_le_add_left (hg h) _)
  rw [add_left, const_left hz, add_zero, add_right, comm f (fun _ ↦ -g y),
    const_left hz, add_zero] at H
  exact H

/-- If `F ± f` and `G ± g` are increasing, then `|⟨f; g⟩| ≤ ⟨F; G⟩`. -/
theorem abs_le (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1)
    (hφ : ∀ v x, 0 < φ v x) {f g F G : Ω → ℝ}
    (hf : Monotone (F + f)) (hf' : Monotone (F + -f))
    (hg : Monotone (G + g)) (hg' : Monotone (G + -g)) :
    |C f g| ≤ C F G := by
  have H {u v : Ω → ℝ} (hu : Monotone u) (hv : Monotone v) :=
    nonneg (src := src) (dst := dst) ht ht1 hφ hu hv
  have h₁ := H hf hg
  have h₂ := H hf' hg
  have h₃ := H hf hg'
  have h₄ := H hf' hg'
  simp only [add_left, add_right, neg_left, neg_right] at h₁ h₂ h₃ h₄
  exact abs_le'.mpr ⟨by linarith only [h₂, h₃], by linarith only [h₁, h₄]⟩

omit [Fintype V] [DecidableEq V] in
private theorem monotone_sum {P : Finset V} {f : Ω → ℝ} (hf : ∀ σ, |f σ| ≤ 1)
    (hp : ∀ σ τ, (∀ x ∈ P, σ x = τ x) → f σ = f τ) :
    Monotone ((∑ x ∈ P, fun σ : Ω ↦ sgnR (σ x)) + f) := by
  intro σ τ h
  simp only [Pi.add_apply, Finset.sum_apply]
  have hle (x : V) : sgnR (σ x) ≤ sgnR (τ x) := by
    have hd := (show ∀ a b : ℤˣ, a ≤ b → a = b ∨ (a = -1 ∧ b = 1) by decide) _ _ (h x)
    rcases hd with h' | ⟨h', h''⟩
    · rw [h']
    norm_num [h', h'']
  by_cases he : ∀ x ∈ P, σ x = τ x
  · rw [hp σ τ he]
    exact add_le_add_left (sum_le_sum fun x _ ↦ hle x) _
  push Not at he
  obtain ⟨x, hx, hn⟩ := he
  have hh : σ x = -1 ∧ τ x = 1 :=
    (show ∀ a b : ℤˣ, a ≤ b → a ≠ b → a = -1 ∧ b = 1 by decide) _ _ (h x) hn
  have hd : (2 : ℝ) ≤ ∑ z ∈ P, (sgnR (τ z) - sgnR (σ z)) := by
    refine le_trans ?_ (single_le_sum (f := fun z ↦ sgnR (τ z) - sgnR (σ z))
      (fun z _ ↦ sub_nonneg.mpr (hle z)) hx)
    norm_num [hh.1, hh.2]
  rw [sum_sub_distrib] at hd
  linarith only [hd, (_root_.abs_le.mp (hf σ)).2, (_root_.abs_le.mp (hf τ)).1]

/-- Two local tests bounded in absolute value by one have absolute covariance
at most the sum of the truncated two-point functions between their supports.
In the notation of arXiv:1808.00439v2, lines 180–185, the coefficient here
is one, including for singletons. The support sets may overlap, and arbitrary
finite site fields are allowed. For the singleton example see
`docs/paper-gaps/dgr18_singletons.tex`. -/
theorem abs_le_sum (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1) (hφ : ∀ v x, 0 < φ v x)
    {P Q : Finset V} {f g : Ω → ℝ} (hf : ∀ σ, |f σ| ≤ 1) (hg : ∀ σ, |g σ| ≤ 1)
    (hp : ∀ σ τ, (∀ x ∈ P, σ x = τ x) → f σ = f τ)
    (hq : ∀ σ τ, (∀ x ∈ Q, σ x = τ x) → g σ = g τ) :
    |C f g| ≤ ∑ x ∈ P, ∑ y ∈ Q, C (fun σ ↦ sgnR (σ x)) (fun σ ↦ sgnR (σ y)) := by
  rw [← sum_both P Q (fun x σ ↦ sgnR (σ x))]
  exact abs_le ht ht1 hφ (monotone_sum hf hp)
    (monotone_sum (fun σ ↦ by simpa using hf σ) fun σ τ h ↦ congrArg Neg.neg (hp σ τ h))
    (monotone_sum hg hq)
    (monotone_sum (fun σ ↦ by simpa using hg σ) fun σ τ h ↦ congrArg Neg.neg (hq σ τ h))

/-- The covariance of two functions of absolute value at most one, which depend on the spins in `P`
and in `Q`, is at most `∑_{x ∈ P} ∑_{y ∈ Q} ⟨σ_x σ_y⟩₀`, where `⟨·⟩₀` is the mean without external
fields. -/
theorem abs_le_sum_zero_field (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1)
    (hφ : ∀ v x, 0 < φ v x) {P Q : Finset V} {f g : Ω → ℝ}
    (hf : ∀ σ, |f σ| ≤ 1) (hg : ∀ σ, |g σ| ≤ 1)
    (hp : ∀ σ τ, (∀ x ∈ P, σ x = τ x) → f σ = f τ)
    (hq : ∀ σ τ, (∀ x ∈ Q, σ x = τ x) → g σ = g τ) :
    |C f g| ≤ ∑ x ∈ P, ∑ y ∈ Q,
      fieldMean src dst t (fun _ _ ↦ 1) (fun σ ↦ sgnR (σ x) * sgnR (σ y)) := by
  classical
  exact (abs_le_sum ht ht1 hφ hf hg hp hq).trans (sum_le_sum fun x _ ↦
    sum_le_sum fun y _ ↦ (covariance_le src dst ht ht1 hφ x y).2)

/-- **Corrected (false-source) coefficient** for spin products in a finite
ferromagnet. The upper bound in arXiv:1808.00439v2,
`Correlation_decay_revision.tex`, lines 180–185, holds with coefficient
one. The fields may have either sign. See `docs/paper-gaps/dgr18_singletons.tex`. -/
theorem abs_spin_le_sum (ht : ∀ i, 0 ≤ t i) (ht1 : ∀ i, t i < 1)
    (hφ : ∀ v x, 0 < φ v x) (A B : Finset V) :
    |C (spin A) (spin B)| ≤
      ∑ x ∈ A, ∑ y ∈ B, C (fun σ ↦ sgnR (σ x)) (fun σ ↦ sgnR (σ y)) := by
  apply abs_le_sum ht ht1 hφ (fun σ ↦ (abs_spin A σ).le) (fun σ ↦ (abs_spin B σ).le)
  · intro σ τ h
    exact prod_congr rfl fun x hx ↦ by rw [h x hx]
  intro σ τ h
  exact prod_congr rfl fun x hx ↦ by rw [h x hx]

end fieldCovariance

end LGT.Ising
