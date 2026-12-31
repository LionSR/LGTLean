/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.InfluenceInequality
import LGTLean.Net.JoinedExcess

/-!
# Local expectations do not depend on what happens far away

An Ising model on a finite graph with ferromagnetic links, multiplied by **any** nonnegative
function `G` of the spins in a set `P`. Let `f` be a function of the spins in a set `A` with
`|f| ≤ 1`. Then the mean of `f` depends on `G` by at most `4 Σ_{a ∈ A} ⟨σ_a⟩_P`, where `⟨σ_a⟩_P` is
the mean with all spins in `P` equal to `+1` (`LGT.Ising.abs_weightedMean_sub_le`).

*Proof.* Let `m_±` be the means with all spins in `P` equal to `±1`. By the inequality of Fortuin,
Kasteleyn and Ginibre, in the form of the four functions theorem, the mean of an increasing
function is between `m_-` and `m_+`. Both `f + S` and `-f + S` are increasing, `S = Σ_{a ∈ A} σ_a`.
So the mean of `f` differs from `m_+(f)` by at most `m_+(S) - m_-(S) = 2 m_+(S)`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.Ising

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- The mean with the weight `W`. -/
def weightedMean (W f : (V → ℤˣ) → ℝ) : ℝ := (∑ σ, f σ * W σ) / ∑ σ, W σ

theorem weightedMean_add (W f g : (V → ℤˣ) → ℝ) : weightedMean W (fun σ ↦ f σ + g σ) =
    weightedMean W f + weightedMean W g := by
  simp only [weightedMean, add_mul, sum_add_distrib, add_div]

theorem weightedMean_neg (W f : (V → ℤˣ) → ℝ) :
    weightedMean W (fun σ ↦ -f σ) = -weightedMean W f := by
  simp only [weightedMean, neg_mul, sum_neg_distrib, neg_div]

theorem weightedMean_const {W : (V → ℤˣ) → ℝ} (hW : 0 < ∑ σ, W σ) (c : ℝ) :
    weightedMean W (fun _ ↦ c) = c := by
  rw [weightedMean, ← mul_sum, mul_div_cancel_right₀ _ hW.ne']

/-- **The comparison of two weights**, a form of the inequality of Holley. -/
theorem weightedMean_mono {W W' : (V → ℤˣ) → ℝ} (h0 : 0 ≤ W) (h0' : 0 ≤ W') (hW : 0 < ∑ σ, W σ)
    (hW' : 0 < ∑ σ, W' σ) (h : ∀ σ τ, W σ * W' τ ≤ W (σ ⊓ τ) * W' (σ ⊔ τ))
    {g : (V → ℤˣ) → ℝ} (hg : Monotone g) : weightedMean W g ≤ weightedMean W' g := by
  -- a constant makes `g` nonnegative
  set c := g fun _ ↦ -1 with hc
  have hneg : ∀ x : ℤˣ, (-1 : ℤˣ) ≤ x := by decide
  have hg0 : ∀ σ, 0 ≤ g σ + -c := fun σ ↦ by
    have := hg (fun v ↦ hneg (σ v) : (fun _ ↦ -1 : V → ℤˣ) ≤ σ)
    linarith
  have h1 := four_functions_theorem_univ (fun σ ↦ (g σ + -c) * W σ) W' W
    (fun σ ↦ (g σ + -c) * W' σ) (fun σ ↦ mul_nonneg (hg0 σ) (h0 σ)) h0' h0
    (fun σ ↦ mul_nonneg (hg0 σ) (h0' σ)) fun σ τ ↦ by
      have h2 := mul_le_mul_of_nonneg_left (h σ τ) (hg0 σ)
      have h3 : g σ + -c ≤ g (σ ⊔ τ) + -c := by
        have := hg (le_sup_left : σ ≤ σ ⊔ τ)
        linarith
      have h4 := mul_le_mul_of_nonneg_right h3 (mul_nonneg (h0 (σ ⊓ τ)) (h0' (σ ⊔ τ)))
      linarith
  have h2 : weightedMean W (fun σ ↦ g σ + -c) ≤ weightedMean W' fun σ ↦ g σ + -c := by
    rw [weightedMean, weightedMean, div_le_div_iff₀ hW hW']
    linarith
  rw [weightedMean_add, weightedMean_add, weightedMean_const hW, weightedMean_const hW'] at h2
  linarith

variable {src dst : E → V} {t : E → ℝ}

theorem weight_eq_prod_val (σ : V → ℤˣ) : Ising.weight src dst t σ =
    ∏ e, (1 + t e * (sgnR (σ (src e)) * sgnR (σ (dst e)))) := by
  rw [weight_apply]
  exact prod_congr rfl fun e _ ↦ by rw [bond_apply]; rfl

theorem link_nonneg {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (a b : ℤˣ) :
    0 ≤ 1 + t * (sgnR a * sgnR b) := by
  rcases sgnR_eq a with h | h <;> rcases sgnR_eq b with h' | h' <;> rw [h, h'] <;> linarith

/-- The weight is supermodular. -/
theorem weight_supermodular (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (σ τ : V → ℤˣ) :
    Ising.weight src dst t σ * Ising.weight src dst t τ ≤
      Ising.weight src dst t (σ ⊓ τ) * Ising.weight src dst t (σ ⊔ τ) := by
  simp only [weight_eq_prod_val]
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun e _ ↦ mul_nonneg (link_nonneg (ht e) (ht1 e) _ _)
    (link_nonneg (ht e) (ht1 e) _ _)) fun e _ ↦ ?_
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

/-- The weight with all spins in `P` equal to `x`. -/
def fixedWeight (src dst : E → V) (t : E → ℝ) (P : Finset V) (x : ℤˣ) (σ : V → ℤˣ) : ℝ :=
  if ∀ b ∈ P, σ b = x then Ising.weight src dst t σ else 0

theorem weight_const_pos (ht : ∀ e, 0 ≤ t e) (x : ℤˣ) : 0 < Ising.weight src dst t fun _ ↦ x := by
  rw [weight_eq_prod_val]
  refine prod_pos fun e _ ↦ ?_
  have h1 : sgnR x * sgnR x = 1 := by rcases sgnR_eq x with h | h <;> rw [h] <;> norm_num
  rw [h1]
  linarith [ht e]

theorem fixedWeight_nonneg (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (P : Finset V) (x : ℤˣ) :
    0 ≤ fixedWeight src dst t P x := fun σ ↦ by
  rw [fixedWeight]
  split_ifs
  exacts [weight_nonneg ht ht1 σ, le_rfl]

theorem sum_fixedWeight_pos (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (P : Finset V) (x : ℤˣ) :
    0 < ∑ σ, fixedWeight src dst t P x σ :=
  sum_pos' (fun σ _ ↦ fixedWeight_nonneg ht ht1 P x σ) ⟨fun _ ↦ x, mem_univ _, by
    rw [fixedWeight, ite_eq_left fun _ _ ↦ rfl]
    exact weight_const_pos ht x⟩

theorem weightedMean_fixed_one (P : Finset V) (a : V) :
    weightedMean (fixedWeight src dst t P 1) (fun σ ↦ sgnR (σ a)) = plusMean src dst t P a := by
  classical
  rw [weightedMean, plusMean, sum_filter, sum_filter]
  have h : ∀ σ : V → ℤˣ, σ ∈ plus P ↔ ∀ b ∈ P, σ b = 1 := fun σ ↦ Iff.rfl
  congr 1
  · refine sum_congr rfl fun σ _ ↦ ?_
    rw [fixedWeight]
    simp only [h]
    split_ifs
    · rfl
    · rw [mul_zero]
  · refine sum_congr rfl fun σ _ ↦ ?_
    rw [fixedWeight]
    simp only [h]

theorem weightedMean_fixed_neg (P : Finset V) (a : V) :
    weightedMean (fixedWeight src dst t P (-1)) (fun σ ↦ sgnR (σ a)) = -plusMean src dst t P a := by
  have h1 : ∀ σ : V → ℤˣ, fixedWeight src dst t P (-1) (-σ) = fixedWeight src dst t P 1 σ :=
    fun σ ↦ by
      have h2 : Ising.weight src dst t (-σ) = Ising.weight src dst t σ := by
        simp [weight_eq_prod_val]
      simp only [fixedWeight, h2, Pi.neg_apply, neg_inj]
  rw [← weightedMean_fixed_one, ← weightedMean_neg, weightedMean, weightedMean,
    ← Equiv.sum_comp (Equiv.neg (V → ℤˣ)), ← Equiv.sum_comp (Equiv.neg (V → ℤˣ))
      (fixedWeight src dst t P (-1))]
  simp only [Equiv.neg_apply, h1, Pi.neg_apply, val_neg]

theorem monotone_add_sum {A : Finset V} {f : (V → ℤˣ) → ℝ} (hf : ∀ σ, |f σ| ≤ 1)
    (hA : ∀ σ τ : V → ℤˣ, (∀ a ∈ A, σ a = τ a) → f σ = f τ) :
    Monotone fun σ ↦ f σ + ∑ a ∈ A, sgnR (σ a) := fun σ τ h ↦ by
  have h1 : ∀ a b : ℤˣ, a ≤ b → a = b ∨ a = -1 ∧ b = 1 := by decide
  have hle : ∀ a, sgnR (σ a) ≤ sgnR (τ a) := fun a ↦ by
    rcases h1 _ _ (h a) with h2 | ⟨h2, h3⟩
    · rw [h2]
    · rw [h2, h3]
      norm_num
  dsimp only
  by_cases hall : ∀ a ∈ A, σ a = τ a
  · rw [hA σ τ hall, sum_congr rfl fun a ha ↦ by rw [hall a ha]]
  · push Not at hall
    obtain ⟨a, ha, hne⟩ := hall
    have h2 := (h1 _ _ (h a)).resolve_left hne
    have h3 : ∑ a ∈ A, sgnR (σ a) + 2 ≤ ∑ a ∈ A, sgnR (τ a) := by
      rw [← add_sum_erase A _ ha, ← add_sum_erase A (fun a ↦ sgnR (τ a)) ha, h2.1, h2.2, val_neg,
        val_one]
      have := sum_le_sum fun a' (_ : a' ∈ A.erase a) ↦ hle a'
      linarith
    have h4 := abs_le.1 (hf σ)
    have h5 := abs_le.1 (hf τ)
    linarith

/-- The mean of `f` with any function of the spins in `P`, compared with all of them `+1`. -/
theorem abs_weightedMean_sub_fixed_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (P A : Finset V)
    {f G : (V → ℤˣ) → ℝ} (hf : ∀ σ, |f σ| ≤ 1)
    (hA : ∀ σ τ : V → ℤˣ, (∀ a ∈ A, σ a = τ a) → f σ = f τ) (hG : 0 ≤ G)
    (hP : ∀ σ τ : V → ℤˣ, (∀ b ∈ P, σ b = τ b) → G σ = G τ)
    (hW : 0 < ∑ σ, Ising.weight src dst t σ * G σ) :
    |weightedMean (fun σ ↦ Ising.weight src dst t σ * G σ) f -
      weightedMean (fixedWeight src dst t P 1) f| ≤ 2 * ∑ a ∈ A, plusMean src dst t P a := by
  set W : (V → ℤˣ) → ℝ := fun σ ↦ Ising.weight src dst t σ * G σ with hWdef
  have hw0 : ∀ σ, 0 ≤ Ising.weight src dst t σ := weight_nonneg ht ht1
  have hW0 : 0 ≤ W := fun σ ↦ mul_nonneg (hw0 σ) (hG σ)
  have hsup := weight_supermodular (src := src) (dst := dst) ht ht1
  have hneg : ∀ x : ℤˣ, (-1 : ℤˣ) ≤ x := by decide
  have hone : ∀ x : ℤˣ, x ≤ 1 := by decide
  -- the two comparisons
  have hup : ∀ g : (V → ℤˣ) → ℝ, Monotone g →
      weightedMean W g ≤ weightedMean (fixedWeight src dst t P 1) g := fun g hg ↦ by
    refine weightedMean_mono hW0 (fixedWeight_nonneg ht ht1 P 1) hW
      (sum_fixedWeight_pos ht ht1 P 1) (fun σ τ ↦ ?_) hg
    by_cases h : ∀ b ∈ P, τ b = 1
    · have h1 : ∀ b ∈ P, (σ ⊔ τ) b = 1 := fun b hb ↦ by
        rw [Pi.sup_apply, h b hb]
        exact sup_eq_right.2 (hone _)
      have h2 : G (σ ⊓ τ) = G σ := hP _ _ fun b hb ↦ by
        rw [Pi.inf_apply, h b hb]
        exact inf_eq_left.2 (hone _)
      rw [fixedWeight, fixedWeight, ite_eq_left h, ite_eq_left h1, hWdef]
      dsimp only
      rw [h2]
      have := mul_le_mul_of_nonneg_right (hsup σ τ) (hG σ)
      linarith
    · rw [fixedWeight, ite_eq_right h, mul_zero]
      exact mul_nonneg (hW0 _) (fixedWeight_nonneg ht ht1 P 1 _)
  have hlow : ∀ g : (V → ℤˣ) → ℝ, Monotone g →
      weightedMean (fixedWeight src dst t P (-1)) g ≤ weightedMean W g := fun g hg ↦ by
    refine weightedMean_mono (fixedWeight_nonneg ht ht1 P (-1)) hW0
      (sum_fixedWeight_pos ht ht1 P (-1)) hW (fun σ τ ↦ ?_) hg
    by_cases h : ∀ b ∈ P, σ b = -1
    · have h1 : ∀ b ∈ P, (σ ⊓ τ) b = -1 := fun b hb ↦ by
        rw [Pi.inf_apply, h b hb]
        exact inf_eq_left.2 (hneg _)
      have h2 : G (σ ⊔ τ) = G τ := hP _ _ fun b hb ↦ by
        rw [Pi.sup_apply, h b hb]
        exact sup_eq_right.2 (hneg _)
      rw [fixedWeight, fixedWeight, ite_eq_left h, ite_eq_left h1, hWdef]
      dsimp only
      rw [h2]
      have := mul_le_mul_of_nonneg_right (hsup σ τ) (hG τ)
      linarith
    · rw [fixedWeight, ite_eq_right h, zero_mul]
      exact mul_nonneg (fixedWeight_nonneg ht ht1 P (-1) _) (hW0 _)
  -- the sum of the spins in `A`
  set S : (V → ℤˣ) → ℝ := fun σ ↦ ∑ a ∈ A, sgnR (σ a) with hS
  have hSsum : ∀ W' : (V → ℤˣ) → ℝ, weightedMean W' S =
      ∑ a ∈ A, weightedMean W' fun σ ↦ sgnR (σ a) := fun W' ↦ by
    simp only [weightedMean, hS, sum_mul, ← sum_div]
    rw [sum_comm]
  have hSmono : Monotone S := by
    have h1 := monotone_add_sum (A := A) (f := fun _ ↦ 0) (fun _ ↦ by simp) fun _ _ _ ↦ rfl
    simpa only [zero_add] using h1
  have hp : weightedMean (fixedWeight src dst t P 1) S = ∑ a ∈ A, plusMean src dst t P a := by
    rw [hSsum]
    exact sum_congr rfl fun a _ ↦ weightedMean_fixed_one P a
  have hm : weightedMean (fixedWeight src dst t P (-1)) S =
      -∑ a ∈ A, plusMean src dst t P a := by
    rw [hSsum, ← sum_neg_distrib]
    exact sum_congr rfl fun a _ ↦ weightedMean_fixed_neg P a
  have h1 := hlow S hSmono
  have h2 := hup _ (monotone_add_sum hf hA)
  have h3 := hup _ (monotone_add_sum (f := fun σ ↦ -f σ) (fun σ ↦ by rw [abs_neg]; exact hf σ)
    fun σ τ h ↦ by rw [hA σ τ h])
  rw [weightedMean_add, weightedMean_add] at h2 h3
  rw [weightedMean_neg, weightedMean_neg] at h3
  change _ + weightedMean W S ≤ _ + weightedMean _ S at h2 h3
  rw [hp] at h2 h3
  rw [hm] at h1
  rw [abs_le]
  constructor <;> linarith

/-- **Local expectations do not depend on the function of the spins far away.** -/
theorem abs_weightedMean_sub_le (ht : ∀ e, 0 ≤ t e) (ht1 : ∀ e, t e ≤ 1) (P A : Finset V)
    {f G G' : (V → ℤˣ) → ℝ} (hf : ∀ σ, |f σ| ≤ 1)
    (hA : ∀ σ τ : V → ℤˣ, (∀ a ∈ A, σ a = τ a) → f σ = f τ) (hG : 0 ≤ G) (hG' : 0 ≤ G')
    (hP : ∀ σ τ : V → ℤˣ, (∀ b ∈ P, σ b = τ b) → G σ = G τ)
    (hP' : ∀ σ τ : V → ℤˣ, (∀ b ∈ P, σ b = τ b) → G' σ = G' τ)
    (hW : 0 < ∑ σ, Ising.weight src dst t σ * G σ)
    (hW' : 0 < ∑ σ, Ising.weight src dst t σ * G' σ) :
    |weightedMean (fun σ ↦ Ising.weight src dst t σ * G σ) f -
      weightedMean (fun σ ↦ Ising.weight src dst t σ * G' σ) f| ≤
        4 * ∑ a ∈ A, plusMean src dst t P a := by
  have h1 := abs_le.1 (abs_weightedMean_sub_fixed_le ht ht1 P A hf hA hG hP hW)
  have h2 := abs_le.1 (abs_weightedMean_sub_fixed_le ht ht1 P A hf hA hG' hP' hW')
  rw [abs_le]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

end LGT.Ising

end
