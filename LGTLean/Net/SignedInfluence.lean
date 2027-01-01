/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SignedIsing

/-!
# Ising models with arbitrary signs: the influence of the boundary

Spins `σ_v = ±1` with the weight `Π_e (1 + J_e t_e σ_{S_e})`, `0 ≤ t_e < 1`, `J_e = ±1`, where every
`S_e` has at most two vertices. A coupling with `S_e = {v}` is a field at `v`, or the coupling of
`v` to a boundary with fixed spins; its sign `J_e` contains the spin at the boundary.

**Theorem** (`LGT.Ising.abs_signedMean_sub_le_magnetization`). Let `J` and `J'` be equal at the
couplings of two vertices, and arbitrary at the fields. Let `f` depend on the
spins in `B` only, with `sup f - inf f ≤ 1`. Then

`|⟨f⟩_J - ⟨f⟩_{J'}| ≤ Σ_{z ∈ B} ⟨σ_z⟩`,

where the right side is the magnetization of the ferromagnetic model, with all signs `+`. So if
the boundary has a small influence in the ferromagnetic model, it has for all signs of the couplings
inside, frustrated or not.

**Correlations** (`LGT.Ising.abs_signedMean_mul_sub_le_magnetization`). If `f` depends on the spins
in `B` and `g` on those in `Y`, `|g| ≤ 1`, then `|⟨f g⟩_J - ⟨f⟩_J ⟨g⟩_J| ≤ Σ_{z ∈ B} ⟨σ_z⟩`, in the
ferromagnetic model with the spins in `Y` fixed to `+`.

*Proof.* Induction on the number of couplings. Take a field at a vertex `y`, with the coupling `t`.
From `1 + J t σ_y = (1 - t) + 2t 1[σ_y = J]` the mean is `(1 - q_J)` times the mean without this
field plus `q_J` times that with `σ_y = J` fixed. By Griffiths' inequality `q_J ≤ q`, the value for
the ferromagnetic model. So the mean is `(1 - q)` times the mean without the field, plus `q` times
an average of means with `σ_y` fixed to `1` or `-1`, *with the same `q` for `J` and `J'`*. For
`σ_y` fixed the couplings of `y` are fields. If no fields are left, `J = J'`.

The bound is due to C. M. Newman, *Disordered Ising systems and random cluster representations*, in
G. Grimmett (ed.), Probability and Phase Transition, Kluwer 1994, pp. 247–260, Theorem 2, (3.5) and
(3.6), where it is obtained by a coupling of random clusters. The proof here is by induction over
the couplings.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-! ### Griffiths' inequality for signs -/

/-- **Reversed signs do not increase correlations.** -/
theorem abs_signedMean_spin_le {S : E → Finset V} {t : E → ℝ} (J : E → ℤˣ) (ht : ∀ e, 0 ≤ t e)
    (ht1 : ∀ e, t e < 1) (A : Finset V) :
    |signedMean S t J (spin A)| ≤ coupledMean S t (spin A) := by
  set w := coupledWeight S t with hw
  set w' := coupledWeight S (fun e ↦ sgnR (J e) * t e) with hw'
  have hZ : 0 < ∑ σ : V → ℤˣ, w σ := sum_coupledWeight_pos ht fun e ↦ (ht1 e).le
  have hZ' : 0 < ∑ σ : V → ℤˣ, w' σ := sum_pos (fun σ _ ↦ signedWeight_pos J ht ht1 σ) univ_nonempty
  have key : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → 0 ≤ (∑ σ, spin A σ * w σ) * ∑ σ, w' σ +
      ε * ((∑ σ, w σ) * ∑ σ, spin A σ * w' σ) := fun ε hε ↦ by
    have h1 : (∑ σ, spin A σ * w σ) * ∑ σ, w' σ + ε * ((∑ σ, w σ) * ∑ σ, spin A σ * w' σ) =
        ∑ τ : V → ℤˣ, ∑ σ : V → ℤˣ,
          (spin A σ * (1 + ε * spin A τ)) * (w σ * w' (σ * τ)) := by
      have h2 : ∀ F G : (V → ℤˣ) → ℝ, (∑ σ, F σ) * ∑ σ, G σ =
          ∑ τ : V → ℤˣ, ∑ σ : V → ℤˣ, F σ * G (σ * τ) := fun F G ↦ by
        rw [sum_comm, sum_mul]
        refine sum_congr rfl fun σ _ ↦ ?_
        rw [← mul_sum]
        congr 1
        exact (Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun _ ↦ rfl).symm
      rw [h2, h2, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun σ _ ↦ ?_
      rw [spin_mul]
      ring
    rw [h1]
    refine sum_nonneg fun τ _ ↦ ?_
    have h3 : 0 ≤ 1 + ε * spin A τ := by
      rcases hε with rfl | rfl <;> rcases spin_eq A τ with h | h <;> rw [h] <;> norm_num
    refine IsPositive.sum_nonneg (f := fun σ ↦ (spin A σ * (1 + ε * spin A τ)) *
      (w σ * w' (σ * τ))) (IsPositive.mul ?_ (isPositive_mul_signed J ht (fun e ↦ (ht1 e).le) τ))
    simpa only [mul_comm] using (isPositive_spin A).smul h3
  have h1 := key 1 (.inl rfl)
  have h2 := key (-1) (.inr rfl)
  change |(∑ σ, spin A σ * w' σ) / ∑ σ, w' σ| ≤ (∑ σ, spin A σ * w σ) / ∑ σ, w σ
  rw [abs_le, ← neg_div, div_le_div_iff₀ hZ hZ', div_le_div_iff₀ hZ' hZ]
  constructor <;> linarith

/-! ### One spin fixed -/

/-- The configuration `σ` with the spin at `y` replaced by `ε`. -/
def fixAt (y : V) (ε : ℤˣ) (σ : V → ℤˣ) : V → ℤˣ := Function.update σ y ε

theorem sum_fixAt (y : V) (h : (V → ℤˣ) → ℝ) :
    ∑ σ, h (fixAt y 1 σ) + ∑ σ, h (fixAt y (-1) σ) = 2 * ∑ σ, h σ := by
  have h1 : ∑ σ, h (fixAt y (-σ y) σ) = ∑ σ, h σ := by
    have hinv : Function.Involutive fun σ : V → ℤˣ ↦ fixAt y (-σ y) σ := fun σ ↦ by
      ext v
      by_cases hv : v = y
      · subst hv; simp [fixAt]
      · simp [fixAt, hv]
    exact Fintype.sum_equiv hinv.toPerm _ _ fun _ ↦ rfl
  rw [two_mul]
  nth_rewrite 2 [← h1]
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ ↦ ?_
  have h2 : fixAt y (σ y) σ = σ := Function.update_eq_self y σ
  rcases Int.units_eq_one_or (σ y) with h | h
  · rw [h] at h2 ⊢
    rw [h2]
  · rw [h] at h2 ⊢
    rw [h2, neg_neg, add_comm]

omit [Fintype V] in
theorem spin_fixAt (y : V) (ε : ℤˣ) (A : Finset V) (σ : V → ℤˣ) :
    spin A (fixAt y ε σ) = (if y ∈ A then sgnR ε else 1) * spin (A.erase y) σ := by
  have h1 : spin (A.erase y) (fixAt y ε σ) = spin (A.erase y) σ :=
    prod_congr rfl fun v hv ↦ by rw [fixAt, Function.update_of_ne (ne_of_mem_erase hv)]
  split_ifs with h
  · rw [← h1, spin, ← mul_prod_erase A _ h]
    simp [fixAt, sgnR, spin]
  · rw [← h1, erase_eq_of_notMem h, one_mul]

/-- The signs after the spin at `y` is fixed to `ε`. -/
def fixSigns (S : E → Finset V) (y : V) (ε : ℤˣ) (J : E → ℤˣ) (e : E) : ℤˣ :=
  J e * if y ∈ S e then ε else 1

omit [Fintype V] in
theorem coupledWeight_fixAt (S : E → Finset V) (t : E → ℝ) (J : E → ℤˣ) (y : V) (ε : ℤˣ)
    (σ : V → ℤˣ) : coupledWeight S (fun e ↦ sgnR (J e) * t e) (fixAt y ε σ) =
      coupledWeight (fun e ↦ (S e).erase y) (fun e ↦ sgnR (fixSigns S y ε J e) * t e) σ :=
  prod_congr rfl fun e _ ↦ by
    simp only [spin_fixAt, fixSigns]
    split_ifs
    · simp [sgnR]; ring
    · simp [sgnR]

omit [Fintype V] [DecidableEq V] in
/-- One coupling removed. -/
theorem coupledWeight_eq_mul [DecidableEq E] (S : E → Finset V) (t : E → ℝ) (J : E → ℤˣ) (e : E)
    (σ : V → ℤˣ) : coupledWeight S (fun e ↦ sgnR (J e) * t e) σ =
      (1 + sgnR (J e) * t e * spin (S e) σ) *
        coupledWeight S (fun e' ↦ sgnR (J e') * Function.update t e 0 e') σ := by
  rw [coupledWeight, coupledWeight, ← mul_prod_erase _ _ (mem_univ e),
    ← mul_prod_erase univ (fun e' ↦ 1 + sgnR (J e') * Function.update t e 0 e' * spin (S e') σ)
      (mem_univ e)]
  rw [Function.update_self, mul_zero, zero_mul, add_zero, one_mul]
  congr 1
  exact prod_congr rfl fun e' he' ↦ by rw [Function.update_of_ne (ne_of_mem_erase he')]

/-! ### The influence of the fields -/

/-- Averages of numbers `x` and of numbers `y` with `x - y ≤ b`. -/
theorem average_sub_le {b s x₁ x₂ y₁ y₂ α₁ α₂ β₁ β₂ : ℝ} (h₁₁ : x₁ - y₁ ≤ b) (h₁₂ : x₁ - y₂ ≤ b)
    (h₂₁ : x₂ - y₁ ≤ b) (h₂₂ : x₂ - y₂ ≤ b) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 ≤ β₂) (hα : α₁ + α₂ = s) (hβ : β₁ + β₂ = s) :
    α₁ * x₁ + α₂ * x₂ - (β₁ * y₁ + β₂ * y₂) ≤ s * b := by
  have h2 : max x₁ x₂ - b ≤ y₁ := by rcases max_choice x₁ x₂ with h | h <;> rw [h] <;> linarith
  have h3 : max x₁ x₂ - b ≤ y₂ := by rcases max_choice x₁ x₂ with h | h <;> rw [h] <;> linarith
  have h4 := mul_le_mul_of_nonneg_left (le_max_left x₁ x₂) hα₁
  have h5 := mul_le_mul_of_nonneg_left (le_max_right x₁ x₂) hα₂
  have h6 := mul_le_mul_of_nonneg_left h2 hβ₁
  have h7 := mul_le_mul_of_nonneg_left h3 hβ₂
  subst hα
  have h8 : (β₁ + β₂) * (max x₁ x₂ - b) = (α₁ + α₂) * (max x₁ x₂ - b) := by rw [hβ]
  nlinarith

/-- The probability of the coupling as a function of the probability `p` of `σ_y = J`. -/
def openRate (t p : ℝ) : ℝ := 2 * t * p / (1 - t + 2 * t * p)

theorem openRate_mono {t p p' : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (hp : 0 ≤ p) (h : p ≤ p') :
    openRate t p ≤ openRate t p' := by
  have h1 := mul_nonneg ht hp
  have h2 := mul_le_mul_of_nonneg_left h ht
  rw [openRate, openRate, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem openRate_mem {t p : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) (hp : 0 ≤ p) :
    0 ≤ openRate t p ∧ openRate t p ≤ 1 := by
  have h1 := mul_nonneg ht hp
  exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

section Step

variable [DecidableEq E] {S : E → Finset V} {t : E → ℝ} {e : E} {y : V}

/-- **One field.** The mean, that without the field, and those with the spin fixed. -/
theorem signedMean_step (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) (he : S e = {y}) (J : E → ℤˣ)
    (f : (V → ℤˣ) → ℝ) :
    let t' := Function.update t e 0
    let p := (1 + sgnR (J e) * signedMean S t' J (spin {y})) / 2
    let a := fun ε ↦ signedMean (fun e ↦ (S e).erase y) t' (fixSigns S y ε J)
      fun σ ↦ f (fixAt y ε σ)
    0 ≤ p ∧ p ≤ 1 ∧
      signedMean S t' J f = p * a (J e) + (1 - p) * a (-J e) ∧
      signedMean S t J f = (1 - openRate (t e) p) * signedMean S t' J f +
        openRate (t e) p * a (J e) := by
  intro t' p a
  have ht' : ∀ e', 0 ≤ t' e' := fun e' ↦ by
    by_cases h : e' = e
    · subst h; simp [t']
    · simp [t', h, ht e']
  have ht1' : ∀ e', t' e' < 1 := fun e' ↦ by
    by_cases h : e' = e
    · subst h; simp [t']
    · simp [t', h, ht1 e']
  set w := coupledWeight S (fun e' ↦ sgnR (J e') * t' e') with hw
  set F : ℤˣ → ((V → ℤˣ) → ℝ) → ℝ := fun ε h ↦ ∑ σ, h (fixAt y ε σ) *
    coupledWeight (fun e ↦ (S e).erase y) (fun e' ↦ sgnR (fixSigns S y ε J e') * t' e') σ with hF
  have hpos : ∀ ε, 0 < F ε 1 := fun ε ↦ sum_pos (fun σ _ ↦ by
    rw [Pi.one_apply, one_mul]
    exact signedWeight_pos _ ht' ht1' σ) univ_nonempty
  have hA : ∀ h : (V → ℤˣ) → ℝ, 2 * ∑ σ, h σ * w σ = F 1 h + F (-1) h := fun h ↦ by
    rw [← sum_fixAt y]
    simp only [hw, coupledWeight_fixAt, hF]
  have hAy : ∀ h : (V → ℤˣ) → ℝ, 2 * ∑ σ, h σ * spin {y} σ * w σ = F 1 h - F (-1) h := fun h ↦ by
    rw [← sum_fixAt y]
    simp only [hw, coupledWeight_fixAt, hF, spin_fixAt]
    rw [sub_eq_add_neg, ← sum_neg_distrib]
    simp [sgnR]
  have hN : ∀ h : (V → ℤˣ) → ℝ, 2 * ∑ σ, h σ * coupledWeight S (fun e ↦ sgnR (J e) * t e) σ =
      (1 + t e) * F (J e) h + (1 - t e) * F (-J e) h := fun h ↦ by
    have h1 : ∑ σ, h σ * coupledWeight S (fun e ↦ sgnR (J e) * t e) σ =
        ∑ σ, h σ * w σ + sgnR (J e) * t e * ∑ σ, h σ * spin {y} σ * w σ := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun σ _ ↦ ?_
      rw [coupledWeight_eq_mul S t J e, he]
      ring
    rw [h1, mul_add, hA, mul_left_comm, hAy]
    rcases Int.units_eq_one_or (J e) with h | h <;> rw [h] <;> simp [sgnR] <;> ring
  have hA1 : 2 * ∑ σ, w σ = F 1 1 + F (-1) 1 := by rw [← hA]; simp
  have hAy1 : 2 * ∑ σ, spin {y} σ * w σ = F 1 1 - F (-1) 1 := by rw [← hAy]; simp
  have hN1 : 2 * ∑ σ, coupledWeight S (fun e ↦ sgnR (J e) * t e) σ =
      (1 + t e) * F (J e) 1 + (1 - t e) * F (-J e) 1 := by rw [← hN]; simp
  have ha : ∀ ε, a ε = F ε f / F ε 1 := fun ε ↦ by
    change _ / _ = _ / _
    congr 1
    exact sum_congr rfl fun σ _ ↦ (one_mul _).symm
  have hsum : F 1 1 + F (-1) 1 = F (J e) 1 + F (-J e) 1 := by
    rcases Int.units_eq_one_or (J e) with h | h <;> rw [h]
    rw [neg_neg, add_comm]
  have hsumf : F 1 f + F (-1) f = F (J e) f + F (-J e) f := by
    rcases Int.units_eq_one_or (J e) with h | h <;> rw [h]
    rw [neg_neg, add_comm]
  have hP := hpos (J e)
  have hQ := hpos (-J e)
  have hp : p = F (J e) 1 / (F (J e) 1 + F (-J e) 1) := by
    have h1 : signedMean S t' J (spin {y}) = (F 1 1 - F (-1) 1) / (F 1 1 + F (-1) 1) := by
      rw [signedMean_eq, ← mul_div_mul_left _ _ (two_ne_zero' ℝ), hA1, hAy1]
    have h2 := hpos 1
    have h3 := hpos (-1)
    change (1 + sgnR (J e) * signedMean S t' J (spin {y})) / 2 = _
    rw [h1]
    rcases Int.units_eq_one_or (J e) with h | h <;> rw [h] <;> simp [sgnR] <;> field_simp <;> ring
  have hm' : signedMean S t' J f =
      (F (J e) f + F (-J e) f) / (F (J e) 1 + F (-J e) 1) := by
    rw [signedMean_eq, ← mul_div_mul_left _ _ (two_ne_zero' ℝ), hA1, hA, hsum, hsumf]
  have hm : signedMean S t J f = ((1 + t e) * F (J e) f + (1 - t e) * F (-J e) f) /
      ((1 + t e) * F (J e) 1 + (1 - t e) * F (-J e) 1) := by
    rw [signedMean_eq, ← mul_div_mul_left _ _ (two_ne_zero' ℝ), hN1, hN]
  have h0 := ht e
  have h1 := ht1 e
  have hd : 0 < (1 + t e) * F (J e) 1 + (1 - t e) * F (-J e) 1 :=
    add_pos (mul_pos (by linarith) hP) (mul_pos (by linarith) hQ)
  refine ⟨hp ▸ by positivity, hp ▸ (div_le_one (by positivity)).2 (by linarith), ?_, ?_⟩
  · rw [hm', ha, ha, hp]
    field_simp
    ring
  · have hq : openRate (t e) p = 2 * t e * F (J e) 1 /
        ((1 + t e) * F (J e) 1 + (1 - t e) * F (-J e) 1) := by
      have h2 : (1 - t e + 2 * t e * p) * (F (J e) 1 + F (-J e) 1) =
          (1 + t e) * F (J e) 1 + (1 - t e) * F (-J e) 1 := by
        rw [hp]; field_simp; ring
      have h3 : 2 * t e * p * (F (J e) 1 + F (-J e) 1) = 2 * t e * F (J e) 1 := by
        rw [hp]; field_simp
      rw [openRate, ← h2, ← h3, mul_div_mul_right _ _ (by positivity)]
    rw [hm, hm', ha, hq]
    field_simp
    ring

end Step

/-- The mean of a function between `m` and `m + 1`. -/
theorem abs_signedMean_sub_le_one {S S' : E → Finset V} {t : E → ℝ} {J J' : E → ℤˣ}
    (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e < 1) {f f' : (V → ℤˣ) → ℝ} (h : ∀ σ σ', |f σ - f' σ'| ≤ 1) :
    |signedMean S t J f - signedMean S' t J' f'| ≤ 1 := by
  set w := coupledWeight S (fun e ↦ sgnR (J e) * t e)
  set w' := coupledWeight S' (fun e ↦ sgnR (J' e) * t e)
  have hZ : 0 < ∑ σ : V → ℤˣ, w σ := sum_pos (fun σ _ ↦ signedWeight_pos J ht ht1 σ) univ_nonempty
  have hZ' : 0 < ∑ σ : V → ℤˣ, w' σ :=
    sum_pos (fun σ _ ↦ signedWeight_pos J' ht ht1 σ) univ_nonempty
  change |(∑ σ, f σ * w σ) / ∑ σ, w σ - (∑ σ, f' σ * w' σ) / ∑ σ, w' σ| ≤ 1
  rw [div_sub_div _ _ hZ.ne' hZ'.ne', abs_div, abs_of_pos (mul_pos hZ hZ'),
    div_le_one (mul_pos hZ hZ')]
  have h1 : (∑ σ, f σ * w σ) * ∑ σ, w' σ - (∑ σ, w σ) * ∑ σ, f' σ * w' σ =
      ∑ σ, ∑ σ', (f σ - f' σ') * (w σ * w' σ') := by
    rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun σ' _ ↦ by ring
  rw [h1, sum_mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ' _ ↦ ?_))
  have h2 : 0 < w σ * w' σ' := mul_pos (signedWeight_pos J ht ht1 σ) (signedWeight_pos J' ht ht1 σ')
  rw [abs_mul, abs_of_pos h2]
  exact mul_le_of_le_one_left h2.le (h σ σ')

/-- **The influence of the fields, for couplings with arbitrary signs**, is at most the
magnetization of the ferromagnetic model. -/
theorem abs_signedMean_sub_le_magnetization {S : E → Finset V} {t : E → ℝ} (ht : ∀ e, 0 ≤ t e)
    (ht1 : ∀ e, t e < 1) (hS : ∀ e, #(S e) ≤ 2) {J J' : E → ℤˣ}
    (hJ : ∀ e, #(S e) = 2 → J e = J' e) (B : Finset V) {f : (V → ℤˣ) → ℝ}
    (hf : ∀ σ σ', |f σ - f σ'| ≤ 1) (hB : ∀ σ σ', (∀ z ∈ B, σ z = σ' z) → f σ = f σ') :
    |signedMean S t J f - signedMean S t J' f| ≤ ∑ z ∈ B, coupledMean S t (spin {z}) := by
  classical
  obtain ⟨n, hn⟩ : ∃ n, #{e | t e ≠ 0 ∧ (S e).Nonempty} = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing S t J J' with
  | _ n ih =>
  have hone : ∀ J₀ : E → ℤˣ, (∀ e, J₀ e = 1) → ∀ (S : E → Finset V) (t : E → ℝ) g,
      signedMean S t J₀ g = coupledMean S t g := fun J₀ h S t g ↦ by
    simp [signedMean, h, sgnR]
  by_cases hex : ∃ e y, t e ≠ 0 ∧ S e = {y}
  · obtain ⟨e, y, hte, he⟩ := hex
    set t' := Function.update t e 0 with ht'def
    set S' : E → Finset V := fun e ↦ (S e).erase y with hS'
    have ht' : ∀ e', 0 ≤ t' e' := fun e' ↦ by
      by_cases h : e' = e
      · subst h; simp [t']
      · simp [t', h, ht e']
    have ht1' : ∀ e', t' e' < 1 := fun e' ↦ by
      by_cases h : e' = e
      · subst h; simp [t']
      · simp [t', h, ht1 e']
    have hlt : ∀ S₀ : E → Finset V, (∀ e', S₀ e' ⊆ S e') →
        #{e' | t' e' ≠ 0 ∧ (S₀ e').Nonempty} < n := fun S₀ hS₀ ↦ by
      rw [← hn]
      refine card_lt_card ((ssubset_iff_of_subset fun e' h ↦ ?_).2 ⟨e, ?_, ?_⟩)
      · simp only [mem_filter, mem_univ, true_and] at h ⊢
        refine ⟨fun h0 ↦ h.1 ?_, h.2.mono (hS₀ e')⟩
        by_cases h' : e' = e
        · subst h'; simp [t']
        · simp [t', h', h0]
      · simp [hte, he]
      · simp [t']
    -- the three models
    obtain ⟨hp0, hp1, hA, hN⟩ := signedMean_step ht ht1 he J f
    obtain ⟨hp0', hp1', hA', hN'⟩ := signedMean_step ht ht1 he J' f
    obtain ⟨hr0, hr1, -, hG⟩ := signedMean_step ht ht1 he (fun _ ↦ 1) (fun σ ↦ ∑ z ∈ B, spin {z} σ)
    change _ = _ + _ * signedMean S' t' (fixSigns S y 1 fun _ ↦ 1)
      (fun σ ↦ ∑ z ∈ B, spin {z} (fixAt y 1 σ)) at hG
    rw [hone (fixSigns S y 1 fun _ ↦ 1) fun e' ↦ by simp [fixSigns]] at hG
    rw [hone _ fun _ ↦ rfl] at hr0 hr1 hG
    rw [hone _ fun _ ↦ rfl] at hG
    rw [hone _ fun _ ↦ rfl] at hG
    have hle : ∀ J₀ : E → ℤˣ, (1 + sgnR (J₀ e) * signedMean S t' J₀ (spin {y})) / 2 ≤
        (1 + sgnR 1 * coupledMean S t' (spin {y})) / 2 := fun J₀ ↦ by
      have h1 := abs_le.1 (abs_signedMean_spin_le (S := S) J₀ ht' ht1' {y})
      rcases Int.units_eq_one_or (J₀ e) with h | h <;> rw [h] <;> simp [sgnR] <;> linarith
    have hq := openRate_mono (ht e) (ht1 e) hp0 (hle J)
    have hq' := openRate_mono (ht e) (ht1 e) hp0' (hle J')
    have hq0 := (openRate_mem (ht e) (ht1 e) hp0).1
    have hq0' := (openRate_mem (ht e) (ht1 e) hp0').1
    have hq1 := (openRate_mem (ht e) (ht1 e) hr0).2
    -- the means without the field
    have h1 := ih _ (hlt S fun _ ↦ subset_rfl) ht' ht1' hS hJ rfl
    -- the means with the spin fixed
    have h2 : ∀ ε ε', |signedMean S' t' (fixSigns S y ε J) (fun σ ↦ f (fixAt y ε σ)) -
        signedMean S' t' (fixSigns S y ε' J') (fun σ ↦ f (fixAt y ε' σ))| ≤
          coupledMean S' t' fun σ ↦ ∑ z ∈ B, spin {z} (fixAt y 1 σ) := fun ε ε' ↦ by
      by_cases hy : y ∈ B
      · refine (abs_signedMean_sub_le_one ht' ht1' fun σ σ' ↦ hf _ _).trans ?_
        have hZ := sum_coupledWeight_pos (S := S') ht' fun e ↦ (ht1' e).le
        have h3 : (fun σ ↦ ∑ z ∈ B, spin {z} (fixAt y 1 σ)) =
            fun σ ↦ 1 + ∑ z ∈ B.erase y, spin {z} σ := funext fun σ ↦ by
          rw [← add_sum_erase B _ hy]
          congr 1
          · simp [spin, fixAt]
          · refine sum_congr rfl fun z hz ↦ ?_
            simp [spin, fixAt, Function.update_of_ne (ne_of_mem_erase hz)]
        have h4 : 0 ≤ coupledMean S' t' fun σ ↦ ∑ z ∈ B.erase y, spin {z} σ :=
          coupledMean_nonneg ht' (fun e ↦ (ht1' e).le)
            (IsPositive.sum _ fun z _ ↦ isPositive_spin _)
        rw [h3]
        have h5 : coupledMean S' t' (fun σ ↦ 1 + ∑ z ∈ B.erase y, spin {z} σ) =
            1 + coupledMean S' t' fun σ ↦ ∑ z ∈ B.erase y, spin {z} σ := by
          simp only [coupledMean, add_mul, one_mul, sum_add_distrib, add_div]
          rw [div_self hZ.ne']
        rw [h5]
        linarith
      · have h3 : ∀ ε, (fun σ ↦ f (fixAt y ε σ)) = f := fun ε ↦ funext fun σ ↦
          hB _ _ fun z hz ↦ Function.update_of_ne (fun h : z = y ↦ hy (h ▸ hz)) _ _
        have h4 : (fun σ ↦ ∑ z ∈ B, spin {z} (fixAt y 1 σ)) = fun σ ↦ ∑ z ∈ B, spin {z} σ :=
          funext fun σ ↦ sum_congr rfl fun z hz ↦ by
            simp [spin, fixAt, Function.update_of_ne (fun h : z = y ↦ hy (h ▸ hz))]
        rw [h3, h3, h4]
        refine (ih _ (hlt S' fun _ ↦ erase_subset _ _) ht' ht1'
          (fun e' ↦ (card_erase_le).trans (hS e')) (fun e' h ↦ ?_) rfl).trans (le_of_eq ?_)
        · have h5 : y ∉ S e' := fun h6 ↦ by
            have h7 := card_erase_of_mem h6
            have h8 := hS e'
            change #((S e').erase y) = 2 at h
            omega
          change #((S e').erase y) = 2 at h
          rw [erase_eq_of_notMem h5] at h
          simp [fixSigns, h5, hJ e' h]
        · simp only [coupledMean, sum_mul, ← sum_div]
          rw [sum_comm]
    -- the sum
    have hGl : coupledMean S t (fun σ ↦ ∑ z ∈ B, spin {z} σ) =
        ∑ z ∈ B, coupledMean S t (spin {z}) := by
      simp only [coupledMean, sum_mul, ← sum_div]
      rw [sum_comm]
    have hGl' : coupledMean S t' (fun σ ↦ ∑ z ∈ B, spin {z} σ) =
        ∑ z ∈ B, coupledMean S t' (spin {z}) := by
      simp only [coupledMean, sum_mul, ← sum_div]
      rw [sum_comm]
    rw [← hGl, hG, hGl', hN, hN']
    set p := (1 + sgnR (J e) * signedMean S t' J (spin {y})) / 2
    set p' := (1 + sgnR (J' e) * signedMean S t' J' (spin {y})) / 2
    set q := openRate (t e) p
    set q' := openRate (t e) p'
    set q₀ := openRate (t e) ((1 + sgnR 1 * coupledMean S t' (spin {y})) / 2)
    set a : ℤˣ → ℝ := fun ε ↦ signedMean S' t' (fixSigns S y ε J) fun σ ↦ f (fixAt y ε σ)
    set a' : ℤˣ → ℝ := fun ε ↦ signedMean S' t' (fixSigns S y ε J') fun σ ↦ f (fixAt y ε σ)
    set b := coupledMean S' t' fun σ ↦ ∑ z ∈ B, spin {z} (fixAt y 1 σ)
    have h3 : ∀ ε ε', a ε - a' ε' ≤ b := fun ε ε' ↦ (abs_le.1 (h2 ε ε')).2
    have h4 : ∀ ε ε', a' ε' - a ε ≤ b := fun ε ε' ↦ by linarith [(abs_le.1 (h2 ε ε')).1]
    have e1 : (1 - q) * signedMean S t' J f + q * a (J e) =
        (1 - q₀) * signedMean S t' J f +
          (((q₀ - q) * p + q) * a (J e) + (q₀ - q) * (1 - p) * a (-J e)) := by rw [hA]; ring
    have e2 : (1 - q') * signedMean S t' J' f + q' * a' (J' e) =
        (1 - q₀) * signedMean S t' J' f +
          (((q₀ - q') * p' + q') * a' (J' e) + (q₀ - q') * (1 - p') * a' (-J' e)) := by
      rw [hA']; ring
    have c1 : 0 ≤ (q₀ - q) * p + q := add_nonneg (mul_nonneg (by linarith) hp0) hq0
    have c2 : 0 ≤ (q₀ - q) * (1 - p) := mul_nonneg (by linarith) (by linarith)
    have c3 : 0 ≤ (q₀ - q') * p' + q' := add_nonneg (mul_nonneg (by linarith) hp0') hq0'
    have c4 : 0 ≤ (q₀ - q') * (1 - p') := mul_nonneg (by linarith) (by linarith)
    have h5 := average_sub_le (h3 (J e) (J' e)) (h3 (J e) (-J' e)) (h3 (-J e) (J' e))
      (h3 (-J e) (-J' e)) c1 c2 c3 c4
      (show _ = q₀ by ring) (show _ = q₀ by ring)
    have h6 := average_sub_le (h4 (J e) (J' e)) (h4 (-J e) (J' e)) (h4 (J e) (-J' e))
      (h4 (-J e) (-J' e)) c3 c4 c1 c2
      (show _ = q₀ by ring) (show _ = q₀ by ring)
    have h7 := mul_le_mul_of_nonneg_left (abs_le.1 h1).1 (sub_nonneg.2 hq1)
    have h8 := mul_le_mul_of_nonneg_left (abs_le.1 h1).2 (sub_nonneg.2 hq1)
    refine (abs_le.2 ⟨?_, ?_⟩ : |((1 - q) * signedMean S t' J f + q * a (J e)) -
      ((1 - q') * signedMean S t' J' f + q' * a' (J' e))| ≤ _)
    · rw [e1, e2]; linarith
    · rw [e1, e2]; linarith
  · -- no field is left
    push Not at hex
    set c : (E → ℤˣ) → ℝ := fun J ↦ ∏ e, if S e = ∅ then 1 + sgnR (J e) * t e else 1 with hc
    have hcpos : ∀ J, c J ≠ 0 := fun J ↦ prod_ne_zero_iff.2 fun e _ ↦ by
      split_ifs
      · have h1 := ht e
        have h2 := ht1 e
        rcases sgnR_eq (J e) with h | h <;> rw [h] <;> intro h3 <;> linarith
      · exact one_ne_zero
    have h1 : ∀ σ, coupledWeight S (fun e ↦ sgnR (J e) * t e) σ * c J' =
        coupledWeight S (fun e ↦ sgnR (J' e) * t e) σ * c J := fun σ ↦ by
      rw [coupledWeight, coupledWeight, ← prod_mul_distrib, ← prod_mul_distrib]
      refine prod_congr rfl fun e _ ↦ ?_
      by_cases h0 : S e = ∅
      · simp only [h0, spin_empty, ite_true]
        ring
      by_cases h2 : t e = 0
      · simp [h2]
      have h3 : #(S e) = 2 := by
        have h4 := hS e
        have h5 : 0 < #(S e) := card_pos.2 (nonempty_of_ne_empty h0)
        have h6 : #(S e) ≠ 1 := fun h ↦ by
          obtain ⟨y, hy⟩ := card_eq_one.1 h
          exact hex e y h2 hy
        omega
      rw [hJ e h3]
    have h2 : signedMean S t J f = signedMean S t J' f := by
      rw [signedMean_eq, signedMean_eq, ← mul_div_mul_right _ _ (hcpos J'), sum_mul, sum_mul,
        ← mul_div_mul_right (∑ σ, f σ * coupledWeight S (fun e ↦ sgnR (J' e) * t e) σ) _ (hcpos J),
        sum_mul, sum_mul]
      congr 1
      · exact sum_congr rfl fun σ _ ↦ by rw [mul_assoc, h1, mul_assoc]
      · exact sum_congr rfl fun σ _ ↦ h1 σ
    rw [h2, sub_self, abs_zero]
    exact sum_nonneg fun z _ ↦ coupledMean_nonneg ht (fun e ↦ (ht1 e).le) (isPositive_spin _)

/-! ### Truncated means -/

/-- The configuration that is `τ` on `Y` and `σ` elsewhere. -/
def glue (Y : Finset V) (τ σ : V → ℤˣ) : V → ℤˣ := Y.piecewise τ σ

theorem sum_glue (Y : Finset V) (h : (V → ℤˣ) → ℝ) :
    ∑ τ, ∑ σ, h (glue Y τ σ) = Fintype.card (V → ℤˣ) * ∑ σ, h σ := by
  let e : (V → ℤˣ) × (V → ℤˣ) → (V → ℤˣ) × (V → ℤˣ) := fun p ↦ (glue Y p.2 p.1, glue Y p.1 p.2)
  have he : Function.Involutive e := fun p ↦ by
    ext v <;> by_cases hv : v ∈ Y <;> simp [e, glue, hv]
  have h1 : ∑ p : (V → ℤˣ) × (V → ℤˣ), h (glue Y p.1 p.2) =
      ∑ p : (V → ℤˣ) × (V → ℤˣ), h p.2 := Fintype.sum_equiv he.toPerm _ _ fun _ ↦ rfl
  rw [← Fintype.sum_prod_type' fun τ σ ↦ h (glue Y τ σ), h1, Fintype.sum_prod_type]
  simp

/-- The signs after the spins in `Y` are fixed to `τ`. -/
def glueSigns (S : E → Finset V) (Y : Finset V) (τ : V → ℤˣ) (J : E → ℤˣ) (e : E) : ℤˣ :=
  J e * ∏ v ∈ S e ∩ Y, τ v

omit [Fintype V] in
theorem coupledWeight_glue (S : E → Finset V) (t : E → ℝ) (J : E → ℤˣ) (Y : Finset V)
    (τ σ : V → ℤˣ) : coupledWeight S (fun e ↦ sgnR (J e) * t e) (glue Y τ σ) =
      coupledWeight (fun e ↦ S e \ Y) (fun e ↦ sgnR (glueSigns S Y τ J e) * t e) σ :=
  prod_congr rfl fun e _ ↦ by
    have h1 : spin (S e) (glue Y τ σ) = spin (S e ∩ Y) τ * spin (S e \ Y) σ := by
      rw [spin, ← prod_inter_mul_prod_sdiff (S e) Y, spin, spin]
      congr 1
      · exact prod_congr rfl fun v hv ↦ by simp [glue, (mem_inter.1 hv).2]
      · exact prod_congr rfl fun v hv ↦ by simp [glue, (mem_sdiff.1 hv).2]
    have h2 : sgnR (glueSigns S Y τ J e) = sgnR (J e) * spin (S e ∩ Y) τ := by
      simp [sgnR, glueSigns, spin]
    dsimp only
    rw [h1, h2]
    ring

/-- **Decay of correlations for couplings with arbitrary signs.** If `f` depends on the spins in `B`
and `g` on those in `Y`, then `⟨f g⟩ - ⟨f⟩ ⟨g⟩` is at most the magnetization in `B` of the
ferromagnetic model with the spins in `Y` fixed to `+`. -/
theorem abs_signedMean_mul_sub_le_magnetization {S : E → Finset V} {t : E → ℝ} (ht : ∀ e, 0 ≤ t e)
    (ht1 : ∀ e, t e < 1) (hS : ∀ e, #(S e) ≤ 2) (J : E → ℤˣ) {B Y : Finset V}
    (hBY : Disjoint B Y) {f g : (V → ℤˣ) → ℝ} (hf : ∀ σ σ', |f σ - f σ'| ≤ 1)
    (hB : ∀ σ σ', (∀ z ∈ B, σ z = σ' z) → f σ = f σ') (hg : ∀ σ, |g σ| ≤ 1)
    (hY : ∀ σ σ', (∀ z ∈ Y, σ z = σ' z) → g σ = g σ') :
    |signedMean S t J (fun σ ↦ f σ * g σ) - signedMean S t J f * signedMean S t J g| ≤
      ∑ z ∈ B, coupledMean (fun e ↦ S e \ Y) t (spin {z}) := by
  set M := ∑ z ∈ B, coupledMean (fun e ↦ S e \ Y) t (spin {z})
  set W := coupledWeight S (fun e ↦ sgnR (J e) * t e) with hW
  set m : (V → ℤˣ) → ℝ := fun τ ↦ signedMean (fun e ↦ S e \ Y) t (glueSigns S Y τ J) f
  set Z : (V → ℤˣ) → ℝ := fun τ ↦
    ∑ σ, coupledWeight (fun e ↦ S e \ Y) (fun e ↦ sgnR (glueSigns S Y τ J e) * t e) σ with hZ
  have hZpos : ∀ τ, 0 < Z τ := fun τ ↦
    sum_pos (fun σ _ ↦ signedWeight_pos _ ht ht1 σ) univ_nonempty
  have hm : ∀ τ τ', |m τ - m τ'| ≤ M := fun τ τ' ↦
    abs_signedMean_sub_le_magnetization ht ht1 (fun e ↦ (card_le_card sdiff_subset).trans (hS e))
      (fun e h ↦ by
      have h1 : S e \ Y = S e := eq_of_subset_of_card_le sdiff_subset (h ▸ hS e)
      have h2 : S e ∩ Y = ∅ := disjoint_iff_inter_eq_empty.1 (sdiff_eq_self_iff_disjoint.1 h1)
      rw [glueSigns, glueSigns, h2, prod_empty, prod_empty]) B hf hB
  -- the sums over the spins in `Y` first
  have key : ∀ F : (V → ℤˣ) → ℝ, (∀ σ σ', (∀ z ∈ Y, σ z = σ' z) → F σ = F σ') →
      (Fintype.card (V → ℤˣ) * ∑ σ, F σ * W σ = ∑ τ, F τ * Z τ) ∧
      Fintype.card (V → ℤˣ) * ∑ σ, f σ * F σ * W σ = ∑ τ, m τ * F τ * Z τ := fun F hF ↦ by
    have h1 : ∀ τ σ, F (glue Y τ σ) = F τ := fun τ σ ↦ hF _ _ fun z hz ↦ by simp [glue, hz]
    have h2 : ∀ τ σ, f (glue Y τ σ) = f σ := fun τ σ ↦ hB _ _ fun z hz ↦ by
      simp [glue, Finset.disjoint_left.1 hBY hz]
    constructor
    · rw [← sum_glue Y]
      refine sum_congr rfl fun τ _ ↦ ?_
      rw [hZ, mul_sum]
      exact sum_congr rfl fun σ _ ↦ by rw [h1, hW, coupledWeight_glue]
    · rw [← sum_glue Y]
      refine sum_congr rfl fun τ _ ↦ ?_
      have h3 : m τ * Z τ = ∑ σ, f σ *
          coupledWeight (fun e ↦ S e \ Y) (fun e ↦ sgnR (glueSigns S Y τ J e) * t e) σ :=
        div_mul_cancel₀ _ (hZpos τ).ne'
      rw [mul_right_comm, h3, sum_mul]
      exact sum_congr rfl fun σ _ ↦ by rw [h1, h2, hW, coupledWeight_glue]; ring
  have hN : (0 : ℝ) < Fintype.card (V → ℤˣ) := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨k1, k2⟩ := key g hY
  obtain ⟨k3, k4⟩ := key (fun _ ↦ 1) fun _ _ _ ↦ rfl
  simp only [mul_one, one_mul] at k3 k4
  have hZt : 0 < ∑ τ, Z τ := sum_pos (fun τ _ ↦ hZpos τ) univ_nonempty
  have hq : ∀ F : (V → ℤˣ) → ℝ, signedMean S t J F =
      (Fintype.card (V → ℤˣ) * ∑ σ, F σ * W σ) / ∑ τ, Z τ := fun F ↦ by
    rw [← k3, signedMean_eq, mul_div_mul_left _ _ hN.ne']
  rw [hq, hq f, hq g, k2, k4, k1, div_mul_div_comm, ← mul_div_mul_right _ _ hZt.ne', ← sub_div,
    abs_div, abs_of_pos (mul_pos hZt hZt), div_le_iff₀ (mul_pos hZt hZt)]
  have h1 : (∑ τ, m τ * g τ * Z τ) * ∑ τ, Z τ - (∑ τ, m τ * Z τ) * ∑ τ, g τ * Z τ =
      ∑ τ, ∑ τ', (m τ - m τ') * g τ * (Z τ * Z τ') := by
    rw [mul_comm (∑ τ, m τ * Z τ), sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun τ _ ↦ ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun τ' _ ↦ by ring
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm 1 1)
  rw [h1, sum_mul_sum, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun τ _ ↦ ?_)
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun τ' _ ↦ ?_)
  have h2 := mul_pos (hZpos τ) (hZpos τ')
  rw [abs_mul, abs_mul, abs_of_pos h2]
  refine mul_le_mul_of_nonneg_right ?_ h2.le
  exact (mul_le_mul (hm τ τ') (hg τ) (abs_nonneg _) hM).trans_eq (mul_one M)

end LGT.Ising
