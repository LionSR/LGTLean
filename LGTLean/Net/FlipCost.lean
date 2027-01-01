/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FieldResponse
import Mathlib.Algebra.Order.Ring.Abs

/-!
# An energy lower bound from commuting flips

Let `M` be minus a Hamiltonian with top eigenvalue `Λ`. Suppose that a
nonnegative shift `P = c + M` dominates a sum of translations with positive
weights. In `n` steps, each ordering of `n` prescribed flips gives a path to
the same endpoint. Its total contribution to the matrix element is at least
`n!` times the product of the weights.

An odd function under the product of the flips has opposite signs at the
two ends. Replacing it by its absolute value thus gains at least twice that
matrix element in the quadratic form of `P^n`. A scalar bound on differences
of powers converts the estimate to a gap for the original Hamiltonian.

The estimate is independent of the dimension of the finite matrix. It belongs
with `LGT.FieldResponse` when that file moves to QICLean.
-/

open Matrix Finset LGT.FieldResponse

noncomputable section

namespace LGT.FlipCost

variable {G I : Type*} [Fintype G] [DecidableEq G] [Fintype I]

/-- The diagonal shift used to count paths. -/
def shift (M : Matrix G G ℝ) (c : ℝ) : Matrix G G ℝ := c • (1 : Matrix G G ℝ) + M

theorem shift_apply (M : Matrix G G ℝ) (c : ℝ) (f : G → ℝ) (x : G) :
    (shift M c *ᵥ f) x = c * f x + (M *ᵥ f) x := by
  simp [shift, add_mulVec, smul_mulVec]

section Paths

variable [CommMonoid G] {P : Matrix G G ℝ} {d : I → G} {b : I → ℝ}

/-- The sum of one-step contributions from the listed flips is a lower bound
on the action of `P` on every nonnegative function. -/
def Dominates (P : Matrix G G ℝ) (d : I → G) (b : I → ℝ) : Prop :=
  ∀ f : G → ℝ, (∀ x, 0 ≤ f x) → ∀ x, ∑ i, b i * f (x * d i) ≤ (P *ᵥ f) x

omit [DecidableEq G] in
theorem Dominates.nonneg (h : Dominates P d b) (hb : ∀ i, 0 ≤ b i)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (x : G) : 0 ≤ (P *ᵥ f) x :=
  (sum_nonneg (fun i _ ↦ mul_nonneg (hb i) (hf _))).trans (h f hf x)

theorem Dominates.pow_nonneg (h : Dominates P d b) (hb : ∀ i, 0 ≤ b i)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : G) : 0 ≤ (P ^ n *ᵥ f) x := by
  induction n generalizing x with
  | zero => simpa using hf x
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact h.nonneg hb _ ih x

/-- All orders of a given set of commuting flips contribute to the same entry. -/
theorem Dominates.paths (h : Dominates P d b) (hb : ∀ i, 0 ≤ b i)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) (s : Finset I) (x : G) :
    (s.card.factorial : ℝ) * (∏ i ∈ s, b i) * f (x * ∏ i ∈ s, d i) ≤
      (P ^ s.card *ᵥ f) x := by
  classical
  suffices hh : ∀ n : ℕ, ∀ s : Finset I, s.card = n → ∀ x : G,
      (n.factorial : ℝ) * (∏ i ∈ s, b i) * f (x * ∏ i ∈ s, d i) ≤
        (P ^ n *ᵥ f) x from hh s.card s rfl x
  intro n
  induction n with
  | zero =>
    intro s hs x
    simp [card_eq_zero.mp hs]
  | succ n ih =>
    intro s hs x
    rw [pow_succ', ← mulVec_mulVec]
    have hn := h.pow_nonneg hb _ hf n
    refine le_trans ?_ (h _ hn x)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ s)
      (fun i _ _ ↦ mul_nonneg (hb i) (hn _)))
    rw [show ((n + 1).factorial : ℝ) * (∏ i ∈ s, b i) * f (x * ∏ i ∈ s, d i) =
      ∑ _ ∈ s, (n.factorial : ℝ) * (∏ i ∈ s, b i) * f (x * ∏ i ∈ s, d i) by
        rw [sum_const, nsmul_eq_mul, hs, Nat.factorial_succ, Nat.cast_mul]
        ring]
    refine sum_le_sum fun i hi ↦ ?_
    have ht := ih (s.erase i) (by rw [card_erase_of_mem hi, hs]; rfl) (x * d i)
    have hm := mul_le_mul_of_nonneg_left ht (hb i)
    rw [mul_assoc x, mul_prod_erase _ _ hi] at hm
    rw [← mul_prod_erase s b hi]
    linarith only [hm]

end Paths

omit [DecidableEq G] in
/-- The form gained by taking the absolute value counts transitions between
points where the signs differ. -/
theorem gain {P : Matrix G G ℝ} {w : G → G} {r : ℝ}
    (h : ∀ f : G → ℝ, (∀ x, 0 ≤ f x) → ∀ x, r * f (w x) ≤ (P *ᵥ f) x)
    {f : G → ℝ} (hf : ∀ x, f (w x) = -f x) :
    2 * r * (∑ x, f x ^ 2) ≤ form P (fun x ↦ |f x|) - form P f := by
  let g (x : G) := |f x|
  rw [form, form, ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun x _ ↦ ?_
  have hu := h (g x • g - f x • f) (by
    intro y
    change 0 ≤ |f x| * |f y| - f x * f y
    rw [← abs_mul]
    exact sub_nonneg.mpr (le_abs_self _)) x
  rw [mulVec_sub, mulVec_smul, mulVec_smul, Pi.sub_apply, Pi.sub_apply,
    Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply] at hu
  simp only [g, smul_eq_mul, hf, abs_neg, ← sq, sq_abs] at hu
  linarith only [hu]

variable {M : Matrix G G ℝ} (hM : M.IsHermitian) {Λ c : ℝ}

include hM in
private theorem pow_eigenfunction (i : G) (c : ℝ) (n : ℕ) :
    shift M c ^ n *ᵥ hM.eigenfunction i = (c + hM.eigenvalues i) ^ n • hM.eigenfunction i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, pow_succ, mul_smul]
    congr 1
    funext x
    rw [shift_apply, hM.mulVec_eigenfunction, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, add_mul]

theorem pow_form (c : ℝ) (n : ℕ) (f : G → ℝ) :
    form (shift M c ^ n) f =
      ∑ i, (c + hM.eigenvalues i) ^ n * hM.realCoefficient f i ^ 2 := by
  have he : f = ∑ i, hM.realCoefficient f i • hM.eigenfunction i := funext fun x ↦ by
    rw [Finset.sum_apply]
    exact hM.eq_sum_realCoefficient f x
  rw [form]
  conv_lhs => arg 2; ext x; rhs; arg 2; rw [he]
  simp only [mulVec_sum, mulVec_smul, pow_eigenfunction, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sq, ← mul_assoc]
  nth_rw 3 [Matrix.IsHermitian.realCoefficient]
  rw [mul_sum]
  exact sum_congr rfl fun x _ ↦ by ring

include hM in
private theorem abs_shift (hΛ : IsGreatest (Set.range hM.eigenvalues) Λ)
    (hp : ∀ f : G → ℝ, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (shift M c *ᵥ f) x)
    (i : G) : |c + hM.eigenvalues i| ≤ c + Λ := by
  let f := hM.eigenfunction i
  let g (x : G) := |f x|
  have hg : ∑ x, g x ^ 2 = 1 := by
    simp only [g, f, sq_abs]
    simpa only [sq, ite_true] using hM.sum_eigenfunction_mul i i
  have he : shift M c *ᵥ f = (c + hM.eigenvalues i) • f := by
    simpa only [pow_one] using pow_eigenfunction hM i c 1
  have ht (x : G) : |c + hM.eigenvalues i| * g x ≤ (shift M c *ᵥ g) x := by
    have h₁ := hp (g - f) (fun y ↦ sub_nonneg.mpr (le_abs_self (f y))) x
    have h₂ := hp (g + f) (fun y ↦ neg_le_iff_add_nonneg.mp (neg_le_abs (f y))) x
    rw [mulVec_sub, Pi.sub_apply, he, Pi.smul_apply, smul_eq_mul] at h₁
    rw [mulVec_add, Pi.add_apply, he, Pi.smul_apply, smul_eq_mul] at h₂
    dsimp only [g] at *
    rw [← abs_mul, abs_le]
    constructor <;> linarith
  calc
    _ = |c + hM.eigenvalues i| * ∑ x, g x ^ 2 := by rw [hg, mul_one]
    _ ≤ form (shift M c) g := by
      rw [mul_sum, form]
      refine sum_le_sum fun x _ ↦ ?_
      rw [sq, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (ht x) (abs_nonneg _)
    _ ≤ (c + Λ) * ∑ x, g x ^ 2 := by
      rw [← pow_one (shift M c), pow_form hM, hM.sum_sq, mul_sum]
      exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (by
        rw [pow_one]
        exact add_le_add_right (hΛ.2 ⟨j, rfl⟩) _) (sq_nonneg _)
    _ = _ := by rw [hg, mul_one]

include hM in
private theorem gap_power (hΛ : IsGreatest (Set.range hM.eigenvalues) Λ)
    (hp : ∀ f : G → ℝ, (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ (shift M c *ᵥ f) x)
    {C : ℝ} (hc : c + Λ ≤ C) (n : ℕ) (f : G → ℝ) :
    form (shift M c ^ n) (fun x ↦ |f x|) - form (shift M c ^ n) f ≤
      (n * C ^ (n - 1)) * (Λ * (∑ x, f x ^ 2) - form M f) := by
  have hρ := abs_shift hM hΛ hp
  have hu : form (shift M c ^ n) (fun x ↦ |f x|) ≤ (c + Λ) ^ n * ∑ x, f x ^ 2 := by
    have he : ∑ x, f x ^ 2 = ∑ x, |f x| ^ 2 := by simp
    rw [he, pow_form hM, hM.sum_sq (fun x ↦ |f x|), mul_sum]
    refine sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (le_abs_self _).trans ((abs_pow _ _).le.trans
      (pow_le_pow_left₀ (abs_nonneg _) (hρ i) _))
  refine (sub_le_sub hu le_rfl).trans ?_
  rw [pow_form hM, form, hM.sum_mul_mulVec, hM.sum_sq, mul_sum, mul_sum, ← sum_sub_distrib,
    ← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sub_mul, ← sub_mul, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hc' : 0 ≤ c + Λ := (abs_nonneg _).trans (hρ i)
  have hle : hM.eigenvalues i ≤ Λ := hΛ.2 ⟨i, rfl⟩
  have ht := abs_pow_sub_pow_le (c + Λ) (c + hM.eigenvalues i) n
  rw [add_sub_add_left_eq_sub, abs_of_nonneg (sub_nonneg.mpr hle), abs_of_nonneg hc',
    max_eq_left (hρ i)] at ht
  refine (le_abs_self _).trans (ht.trans ?_)
  rw [mul_assoc, mul_comm (Λ - _)]
  gcongr

variable [CommMonoid G] {d : I → G} {b : I → ℝ}

include hM in
/-- **Cost of an odd character.** Let `C` bound the largest eigenvalue after
the shift, and let `f` change sign under a product of `n` flips with weights
`b i`. The form of `Λ - M` on `f` is at least
`2 (n-1)! (∏ b i) / C^(n-1)` times its squared norm. -/
theorem cost (hΛ : IsGreatest (Set.range hM.eigenvalues) Λ)
    (h : Dominates (shift M c) d b) (hb : ∀ i, 0 ≤ b i)
    {C : ℝ} (hc : c + Λ ≤ C) (hC : 0 < C) (s : Finset I) (hs : s.Nonempty)
    {f : G → ℝ} (hf : ∀ x, f (x * ∏ i ∈ s, d i) = -f x) :
    form M f ≤ (Λ - 2 * ((s.card - 1).factorial : ℝ) * (∏ i ∈ s, b i) / C ^ (s.card - 1)) *
      ∑ x, f x ^ 2 := by
  have hn := card_pos.mpr hs
  have ht := (gain (fun u hu ↦ h.paths hb u hu s) hf).trans
    (gap_power hM hΛ (h.nonneg hb) hc s.card f)
  have he : s.card.factorial = s.card * (s.card - 1).factorial := by
    simpa only [Nat.sub_add_cancel hn] using Nat.factorial_succ (s.card - 1)
  rw [he, Nat.cast_mul] at ht
  have hh : (2 * ((s.card - 1).factorial : ℝ) * (∏ i ∈ s, b i) / C ^ (s.card - 1)) *
      (∑ x, f x ^ 2) ≤ Λ * (∑ x, f x ^ 2) - form M f := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < s.card by positivity)
    linarith only [ht]
  rw [sub_mul]
  linarith only [hh]

include hM in
/-- For equal weights, if the shifted top is at most `A` per flip, the
lower bound decreases at most exponentially in the number of flips. -/
theorem cost_uniform {t A : ℝ} (hΛ : IsGreatest (Set.range hM.eigenvalues) Λ)
    (h : Dominates (shift M c) d (fun _ ↦ t)) (ht : 0 ≤ t) (hA : 0 < A)
    (s : Finset I) (hs : s.Nonempty) (hc : c + Λ ≤ s.card * A)
    {f : G → ℝ} (hf : ∀ x, f (x * ∏ i ∈ s, d i) = -f x) :
    form M f ≤ (Λ - 2 * A * (t / (Real.exp 1 * A)) ^ s.card) * ∑ x, f x ^ 2 := by
  have hn := card_pos.mpr hs
  have hp : (0 : ℝ) < s.card := by positivity
  have hu := (gain (fun u hv ↦ h.paths (fun _ ↦ ht) u hv s) hf).trans
    (gap_power hM hΛ (h.nonneg (fun _ ↦ ht)) hc s.card f)
  rw [prod_const] at hu
  have hfac := Real.pow_div_factorial_le_exp _ hp.le s.card
  rw [div_le_iff₀ (by positivity), show Real.exp (s.card : ℝ) = Real.exp 1 ^ s.card by
    rw [← Real.exp_natCast_mul, mul_one]] at hfac
  let Δ := 2 * A * (t / (Real.exp 1 * A)) ^ s.card
  have hΔ : ((s.card : ℝ) * (s.card * A) ^ (s.card - 1)) * Δ ≤
      2 * ((s.card.factorial : ℝ) * t ^ s.card) := by
    have he : ((s.card : ℝ) * A) ^ (s.card - 1) * (s.card * A) = ((s.card : ℝ) * A) ^ s.card :=
      by rw [← pow_succ, Nat.sub_add_cancel hn]
    dsimp only [Δ]
    calc
      _ = 2 * (((s.card : ℝ) * A) ^ (s.card - 1) * (s.card * A)) *
          (t / (Real.exp 1 * A)) ^ s.card := by ring
      _ = 2 * ((s.card : ℝ) ^ s.card / Real.exp 1 ^ s.card) * t ^ s.card := by
        rw [he, div_pow, mul_pow, mul_pow]
        field_simp
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          ((div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm _ (Real.exp 1 ^ s.card)]))
          (by positivity)) (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_right hΔ (show 0 ≤ ∑ x, f x ^ 2 from
    sum_nonneg (fun _ _ ↦ sq_nonneg _))
  have h₂ := h₁.trans hu
  rw [mul_assoc] at h₂
  have h₃ := le_of_mul_le_mul_left h₂ (by positivity)
  change _ ≤ (Λ - Δ) * _
  rw [sub_mul]
  linarith only [h₃]

end LGT.FlipCost
