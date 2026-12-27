/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.LinkStep

/-!
# Local mixing of a transfer matrix

A product of single-coordinate kernels, times a positive diagonal weight of bounded
single-coordinate oscillation, forgets one initial coordinate in a fixed time with a
uniform probability. If a local group acts by symmetries, the dependence on its action
then decays exponentially. The bounds are entrywise and independent of the number of
coordinates. No stochastic normalization is required.
-/

open Finset Function Matrix

noncomputable section

namespace LGT.TransferMixing

variable {X : Type*} [Fintype X] [DecidableEq X]

theorem pow_nonneg {K : Matrix X X ℝ} (hK : ∀ i j, 0 ≤ K i j) (n : ℕ) (i j : X) :
    0 ≤ (K ^ n) i j := by
  induction n generalizing i with
  | zero => rw [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact sum_nonneg fun k _ ↦ mul_nonneg (hK i k) (ih k)

section Product

variable {G E : Type*} [Fintype G] [DecidableEq G] [Fintype E] [DecidableEq E]

/-- Comparison for one step on the distinguished coordinate. -/
private theorem refresh_le {s r t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 1) (hr : t * (s + 1) ≤ s + r)
    {f : G → ℝ} (hf : ∀ y, 0 ≤ f y) (i j : G) (h : r * f j ≤ f i) :
    t * (∑ y, (s + if y = j then 1 else 0) * f y) ≤
      ∑ y, (s + if y = i then 1 else 0) * f y := by
  simp only [add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, ← mul_sum, sum_ite_eq',
    mem_univ, ite_true]
  have h1 := single_le_sum (f := f) (fun y _ ↦ hf y) (mem_univ j)
  linarith only [h, mul_le_mul_of_nonneg_right hr (hf j),
    mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) hs) (sub_nonneg.mpr h1)]

/-- **Minorization after `n` steps.** The factor on the left stays strictly positive
as the step tends to zero with `n s` and `n d` fixed. -/
theorem pow_update_le [Nonempty G] {K : Matrix (E → G) (E → G) ℝ}
    {D : (E → G) → ℝ} {s d : ℝ} (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hD : ∀ x, 0 ≤ D x) (hosc : ∀ x i g, D (update x i g) ≤ Real.exp d * D x)
    (hK : ∀ x y, K x y = D x * ∏ i, (s + if y i = x i then 1 else 0))
    (n : ℕ) (x y : E → G) (i : E) (g : G) :
    (n * s / Real.exp (n * (s + d))) * (K ^ n) (update x i g) y ≤ (K ^ n) x y := by
  have hp : ∀ x y, 0 ≤ K x y := fun x y ↦ by
    rw [hK]
    exact mul_nonneg (hD _) (prod_nonneg fun _ _ ↦ by split <;> positivity)
  induction n generalizing x with
  | zero => simpa only [Nat.cast_zero, zero_mul, zero_div] using pow_nonneg hp 0 x y
  | succ n ih =>
    let r := n * s / Real.exp (n * (s + d))
    let t := ((n : ℝ) + 1) * s / Real.exp (((n : ℝ) + 1) * (s + d))
    have ht : t * Real.exp d ≤ 1 := by
      unfold t
      rw [div_mul_eq_mul_div, div_le_iff₀ (Real.exp_pos _), one_mul,
        show ((n : ℝ) + 1) * (s + d) = ((n : ℝ) + 1) * s + n * d + d by ring, Real.exp_add]
      exact mul_le_mul_of_nonneg_right (by
        linarith only [Real.add_one_le_exp (((n : ℝ) + 1) * s + n * d),
          show 0 ≤ (n : ℝ) * d by positivity]) (Real.exp_pos _).le
    have hr : t * Real.exp d * (s + 1) ≤ s + r := by
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp s)
        (show 0 ≤ t * Real.exp d by unfold t; positivity)
      refine h.trans ?_
      unfold t r
      rw [mul_assoc, ← Real.exp_add, show ((n : ℝ) + 1) * (s + d) =
        n * (s + d) + (d + s) by ring, Real.exp_add]
      field_simp
      linarith only [mul_le_mul_of_nonneg_left
        (Real.one_le_exp_iff.mpr (by positivity : 0 ≤ (n : ℝ) * (s + d))) hs]
    let F := fun z : E → G ↦ (∏ j ∈ univ.erase i, (s + if z j = x j then 1 else 0)) * (K ^ n) z y
    have hF : ∀ z, 0 ≤ F z := fun z ↦
      mul_nonneg (prod_nonneg fun _ _ ↦ by split <;> positivity) (pow_nonneg hp _ _ _)
    have hcomp : ∀ z, r * F (update z i g) ≤ F (update z i (x i)) := fun z ↦ by
      have hprod : ∀ a : G, (∏ j ∈ univ.erase i, (s + if update z i a j = x j then 1 else 0)) =
          ∏ j ∈ univ.erase i, (s + if z j = x j then 1 else 0) := fun a ↦
        prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]
      dsimp only [F]
      rw [hprod, hprod, mul_left_comm]
      have h := ih (update z i (x i))
      rw [update_idem] at h
      exact mul_le_mul_of_nonneg_left h (prod_nonneg fun _ _ ↦ by split <;> positivity)
    let A := fun a : G ↦ ∑ z, (s + if z i = a then 1 else 0) * F z
    have hA : t * Real.exp d * A g ≤ A (x i) := by
      have hsum : ∀ a, Fintype.card G * A a =
          ∑ z, ∑ u, (s + if u = a then 1 else 0) * F (update z i u) := fun a ↦ by
        have h := LinkPotential.sum_update i
          (fun _ z ↦ (s + if z i = a then 1 else 0) * F z)
        simpa only [update_self, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, A] using h.symm
      refine le_of_mul_le_mul_left ?_ (show 0 < (Fintype.card G : ℝ) by positivity)
      rw [mul_left_comm, hsum, hsum, mul_sum]
      exact sum_le_sum fun z _ ↦ refresh_le hs ht hr (fun u ↦ hF (update z i u)) _ _ (hcomp z)
    have he : ∀ a, (K ^ (n + 1)) (update x i a) y = D (update x i a) * A a := fun a ↦ by
      rw [pow_succ', Matrix.mul_apply]
      dsimp only [A, F]
      rw [mul_sum]
      refine sum_congr rfl fun z _ ↦ ?_
      rw [hK, ← mul_prod_erase _ _ (mem_univ i), update_self]
      have h : (∏ j ∈ univ.erase i, (s + if z j = update x i a j then 1 else 0)) =
          ∏ j ∈ univ.erase i, (s + if z j = x j then 1 else 0) :=
        prod_congr rfl fun j hj ↦ by rw [update_of_ne (ne_of_mem_erase hj)]
      rw [h]
      ring
    have h0 := he (x i)
    rw [update_eq_self] at h0
    rw [he, h0, Nat.cast_succ]
    have ha : 0 ≤ A g := sum_nonneg fun z _ ↦ mul_nonneg (by split <;> positivity) (hF z)
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hosc x i g) ha)
      (show 0 ≤ t by unfold t; positivity)
    exact h1.trans (by linarith only [mul_le_mul_of_nonneg_left hA (hD x)])

end Product

section Symmetry

variable {H : Type*} [Group H] [Fintype H] {K : Matrix X X ℝ} {α : ℝ}

/-- **Forgetting a group action.** If the kernel is bounded below by `α` times each
translate, the dependence on the translate decays at rate `(1-α)^n`. -/
theorem sub_translate_le (τ : H → X → X) (h1 : ∀ i, τ 1 i = i)
    (hm : ∀ g h i, τ g (τ h i) = τ (g * h) i)
    (hs : ∀ g i j, K (τ g i) (τ g j) = K i j)
    (hK : ∀ i j, 0 ≤ K i j) (h : ∀ g i j, α * K (τ g i) j ≤ K i j)
    (n : ℕ) (g : H) (i j : X) :
    (K ^ n) i j - (K ^ n) (τ g i) j ≤ (1 - α) ^ n * ∑ a, (K ^ n) (τ a i) j := by
  let q := (Fintype.card H : ℝ)
  have hq : 0 < q := by unfold q; positivity
  let S := fun n i ↦ ∑ a, (K ^ n) (τ a i) j
  have hS : ∀ n a i, S n (τ a i) = S n i := fun n a i ↦ by
    simp only [S, hm]
    exact Equiv.sum_comp (Equiv.mulRight a) fun t ↦ (K ^ n) (τ t i) j
  have hrec : ∀ n i, ∑ k, K i k * S n k = S (n + 1) i := fun n i ↦ by
    simp only [S, pow_succ', Matrix.mul_apply, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ ↦ ?_
    let e : Equiv.Perm X := {
      toFun := τ a
      invFun := τ a⁻¹
      left_inv := fun i ↦ by rw [hm, inv_mul_cancel, h1]
      right_inv := fun i ↦ by rw [hm, mul_inv_cancel, h1] }
    exact Fintype.sum_equiv e _ _ fun k ↦ by
      change _ = K (τ a i) (τ a k) * _
      rw [hs]; rfl
  let c := fun n : ℕ ↦ (1 - (1 - α) ^ n) / q
  let B := fun n i ↦ (K ^ n) i j - c n * S n i
  have hsum : ∀ n i, ∑ a, B n (τ a i) = (1 - α) ^ n * S n i := fun n i ↦ by
    simp only [B, sum_sub_distrib, hS, sum_const, card_univ, nsmul_eq_mul]
    change S n i - q * (c n * S n i) = _
    unfold c
    field_simp
    ring
  have hB : ∀ n i, 0 ≤ B n i := by
    intro m
    induction m with
    | zero =>
      intro i
      simpa only [B, c, pow_zero, sub_self, zero_div, zero_mul, sub_zero] using pow_nonneg hK 0 i j
    | succ n ih =>
      intro i
      have hstep : ∀ i, ∑ k, K i k * B n k = (K ^ (n + 1)) i j - c n * S (n + 1) i := by
        intro i
        simp only [B, mul_sub, mul_left_comm (K _ _) (c n), sum_sub_distrib, ← mul_sum, hrec]
        rw [pow_succ', Matrix.mul_apply]
      have h2 : ∀ a, α * ((K ^ (n + 1)) (τ a i) j - c n * S (n + 1) (τ a i)) ≤
          (K ^ (n + 1)) i j - c n * S (n + 1) i := by
        intro a
        rw [← hstep, ← hstep, mul_sum]
        exact sum_le_sum fun k _ ↦ by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (h a i k) (ih k)
      have h3 := sum_le_sum (s := univ) fun a _ ↦ h2 a
      simp only [← mul_sum, sum_sub_distrib, hS, sum_const, card_univ, nsmul_eq_mul] at h3
      change α * (S (n + 1) i - c n * (q * S (n + 1) i)) ≤
        q * (K ^ (n + 1)) i j - c n * (q * S (n + 1) i) at h3
      dsimp only [B, c] at h3 ⊢
      rw [pow_succ (1 - α)]
      field_simp at h3 ⊢
      linarith only [h3]
  have h0 := single_le_sum (f := fun a ↦ B n (τ a i)) (fun a _ ↦ hB n _) (mem_univ 1)
  rw [h1, hsum] at h0
  have h4 := hB n (τ g i)
  simp only [B, hS] at h0 h4
  exact le_trans (by linarith only [h4] :
    (K ^ n) i j - (K ^ n) (τ g i) j ≤ (K ^ n) i j - c n * S n i) h0

end Symmetry

/-- A function of finitely many variables with bounded one-coordinate differences. -/
theorem sub_le_card_mul {V G : Type*} [Fintype V] [DecidableEq V] {Z : (V → G) → ℝ}
    {c : ℝ} (h : ∀ k v a, Z k - Z (update k v a) ≤ c) (k l : V → G) :
    Z k - Z l ≤ Fintype.card V * c := by
  let f := fun (s : Finset V) v ↦ if v ∈ s then l v else k v
  have H : ∀ s, Z k - Z (f s) ≤ (s.card : ℝ) * c := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [f]
    | @insert v s hv ih =>
      have he : f (insert v s) = update (f s) v (l v) := by
        funext u
        by_cases hu : u = v
        · subst u; simp [f]
        · simp [f, hu]
      rw [he, card_insert_of_notMem hv, Nat.cast_add, Nat.cast_one]
      linarith only [ih, h (f s) v (l v)]
  simpa [f] using H univ

/-- **Local mixing controls every twisted trace.** The trace with any product of
local symmetries inserted is at least the displayed fraction of the untwisted trace. -/
theorem trace_le_twisted {H V : Type*} [Group H] [Fintype H] [Fintype V] [DecidableEq V]
    {K : Matrix X X ℝ} {α : ℝ} (τ : (V → H) → X → X) (h1 : ∀ i, τ 1 i = i)
    (hm : ∀ g h i, τ g (τ h i) = τ (g * h) i)
    (hs : ∀ g i j, K (τ g i) (τ g j) = K i j)
    (hK : ∀ i j, 0 ≤ K i j) (hα1 : α ≤ 1)
    (h : ∀ v a i j, α * K (τ (Pi.mulSingle v a) i) j ≤ K i j)
    (n : ℕ) (g : V → H) :
    (1 - Fintype.card V * (Fintype.card H : ℝ) * (1 - α) ^ n) * (K ^ n).trace ≤
      ∑ i, (K ^ n) (τ g i) i := by
  let Z := fun k ↦ ∑ i, (K ^ n) (τ k i) i
  obtain ⟨k₀, hmax⟩ := Finite.exists_max Z
  have h0 : (K ^ n).trace = Z 1 := by simp [Z, h1, Matrix.trace]
  have hpos : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  have hdiff : ∀ k v a, Z k - Z (update k v a) ≤
      (1 - α) ^ n * (Fintype.card H * Z k₀) := by
    intro k v a
    let T := fun b : H ↦ τ (Pi.mulSingle v b)
    have hT : ∀ i, T (a * (k v)⁻¹) (τ k i) = τ (update k v a) i := by
      intro i
      unfold T
      rw [hm]
      congr 2
      funext u
      by_cases hu : u = v
      · subst u; simp
      · simp [hu]
    refine le_trans (b := (1 - α) ^ n * ∑ i, ∑ b, (K ^ n) (T b (τ k i)) i) ?_ ?_
    · unfold Z
      rw [← sum_sub_distrib, mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      rw [← hT]
      exact sub_translate_le T (fun i ↦ by simp [T, h1])
        (fun b b' j ↦ by simp only [T, hm, Pi.mulSingle_mul]) (fun b ↦ hs _)
        hK (h v) _ _ _ _
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [sum_comm]
      have hsum : ∑ b : H, Z (Pi.mulSingle v b * k) ≤ ∑ _ : H, Z k₀ :=
        sum_le_sum fun _ _ ↦ hmax _
      simpa only [Z, T, hm, sum_const, card_univ, nsmul_eq_mul] using hsum
  rw [h0]
  have h2 := sub_le_card_mul hdiff k₀ g
  rcases le_total 0 (1 - (Fintype.card V : ℝ) * Fintype.card H * (1 - α) ^ n) with hc | hc
  · exact (mul_le_mul_of_nonneg_left (hmax 1) hc).trans (by linarith only [h2])
  · exact (mul_nonpos_of_nonpos_of_nonneg hc
      (sum_nonneg fun _ _ ↦ pow_nonneg hK _ _ _)).trans (sum_nonneg fun _ _ ↦ pow_nonneg hK _ _ _)

end LGT.TransferMixing

end
