/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ClassHeatKernel
import LGTLean.Net.TraceLevels
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Traces, intertwining matrices and sums over a group of signs

* `Matrix.trace_mul_exp_le_of_intertwines` — let `M`, `N` be real symmetric, `M K = K N`,
  `K Kᵀ = c P` with `c > 0`, and `P K = v K`, `v > 0`. Then `tr (P e^{u M}) ≤ v tr e^{u N}`. If
  `P/v` is the projection on the states that are invariant under a group with `v` elements, this
  bounds the partition function of the invariant states of `M` by the partition function of `N`,
  without a description of the range of `Kᵀ`.
* `Matrix.exp_sum_flip_eq` — for a representation `ρ` of `{±1}^V` the exponential of
  `t Σ_v ρ_v` is a sum over the group with the weights `cosh t`, `sinh t`.
* `Matrix.exp_sum_flip_apply_le` — for a representation `ρ` of `{±1}^V` by matrices with
  nonnegative entries, every entry of `e^{t Σ_v ρ_v}`, `t ≥ 0`, is at most `(cosh t)^{|V|}` times
  that of `Σ_k ρ_k`.

*Proof of the first one.* `c tr (P e^{uM}) = tr (G e^{uN})` with `G = Kᵀ K`, and `G² = c v G`. So
`H = c v - G` satisfies `H² = c v H`, and `c v tr (H e^{uN}) = tr (H² e^{uN})` is a sum of squares.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Matrix
open scoped Matrix.Norms.Operator

noncomputable section

namespace Matrix

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- An intertwining matrix intertwines the exponentials. -/
theorem exp_mul_of_intertwines {M : Matrix m m ℝ} {N : Matrix n n ℝ} {K : Matrix m n ℝ}
    (h : M * K = K * N) : NormedSpace.exp M * K = K * NormedSpace.exp N := by
  have hp : ∀ j : ℕ, M ^ j * K = K * N ^ j := fun j ↦ by
    induction j with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ j ih =>
      rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M).map
    (AddMonoidHom.mk' (fun X : Matrix m m ℝ ↦ X * K) fun _ _ ↦ Matrix.add_mul _ _ _)
    (continuous_id.matrix_mul continuous_const)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) N).map
    (AddMonoidHom.mk' (fun X : Matrix n n ℝ ↦ K * X) fun _ _ ↦ Matrix.mul_add _ _ _)
    (continuous_const.matrix_mul continuous_id)
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  change ((k.factorial : ℝ)⁻¹ • M ^ k) * K = K * ((k.factorial : ℝ)⁻¹ • N ^ k)
  rw [Matrix.smul_mul, Matrix.mul_smul, hp]

/-- The trace of a square times an exponential. -/
theorem trace_sq_mul_exp_nonneg {H N : Matrix n n ℝ} (hH : Hᵀ = H) (hN : N.IsHermitian) :
    0 ≤ (H * H * NormedSpace.exp N).trace := by
  set F := NormedSpace.exp ((1 / 2 : ℝ) • N) with hF
  have hFt : Fᵀ = F := by
    have h1 : ((1 / 2 : ℝ) • N)ᵀ = (1 / 2 : ℝ) • N := by
      rw [transpose_smul, ← conjTranspose_eq_transpose_of_trivial, hN.eq]
    rw [hF, ← Matrix.exp_transpose, h1]
  have h2 : NormedSpace.exp N = F * F := by
    rw [hF, ← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul]
    norm_num
  rw [h2, show H * H * (F * F) = (H * (H * F)) * F by simp only [Matrix.mul_assoc],
    trace_mul_comm, ← Matrix.mul_assoc, show F * H = (H * F)ᵀ by rw [transpose_mul, hH, hFt],
    trace]
  refine sum_nonneg fun i _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply]
  exact sum_nonneg fun j _ ↦ by rw [transpose_apply]; exact mul_self_nonneg _

/-- **A partition function of invariant states** is bounded by that of an intertwined matrix. -/
theorem trace_mul_exp_le_of_intertwines {M P : Matrix m m ℝ} {N : Matrix n n ℝ} {K : Matrix m n ℝ}
    (hN : N.IsHermitian) (h : M * K = K * N) {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hP : K * Kᵀ = c • P) (hK : P * K = v • K) (u : ℝ) :
    (P * NormedSpace.exp (u • M)).trace ≤ v * (NormedSpace.exp (u • N)).trace := by
  have he : NormedSpace.exp (u • M) * K = K * NormedSpace.exp (u • N) :=
    exp_mul_of_intertwines (by rw [Matrix.smul_mul, h, Matrix.mul_smul])
  set G := Kᵀ * K with hG
  have hGt : Gᵀ = G := by rw [hG, transpose_mul, transpose_transpose]
  have hGG : G * G = (c * v) • G := by
    rw [hG, show Kᵀ * K * (Kᵀ * K) = Kᵀ * ((K * Kᵀ) * K) by simp only [Matrix.mul_assoc], hP,
      Matrix.smul_mul, hK, smul_smul, Matrix.mul_smul]
  have h1 : c * (P * NormedSpace.exp (u • M)).trace = (G * NormedSpace.exp (u • N)).trace := by
    rw [← smul_eq_mul, ← trace_smul, ← Matrix.smul_mul, ← hP, Matrix.mul_assoc, trace_mul_comm,
      hG, Matrix.mul_assoc, Matrix.mul_assoc Kᵀ K, ← he]
  set H := (c * v) • (1 : Matrix n n ℝ) - G with hH
  have hHt : Hᵀ = H := by rw [hH, transpose_sub, transpose_smul, transpose_one, hGt]
  have hHH : H * H = (c * v) • H := by
    rw [hH, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hGG]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [sub_self, sub_zero, smul_sub]
  have hcv : 0 < c * v := mul_pos hc hv
  have h2 := trace_sq_mul_exp_nonneg hHt (hN.smul (IsSelfAdjoint.all u))
  rw [hHH, Matrix.smul_mul, trace_smul, smul_eq_mul] at h2
  have h3 := nonneg_of_mul_nonneg_right h2 hcv
  rw [hH, Matrix.sub_mul, trace_sub, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul,
    ← h1] at h3
  have h4 : c * (P * NormedSpace.exp (u • M)).trace ≤
      c * (v * (NormedSpace.exp (u • N)).trace) := by linarith
  exact le_of_mul_le_mul_left h4 hc

/-! ### A group of signs -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The signs that are `-1` on a set. -/
def signOn (T : Finset V) : V → ℤˣ := fun v ↦ if v ∈ T then -1 else 1

omit [Fintype V] in
theorem signOn_mul_self (T : Finset V) : signOn T * signOn T = 1 :=
  funext fun _ ↦ Int.units_mul_self _

omit [Fintype V] in
theorem signOn_insert {v : V} {T : Finset V} (h : v ∉ T) :
    signOn (insert v T) = Pi.mulSingle v (-1) * signOn T := by
  funext w
  rw [Pi.mul_apply, signOn, signOn, Pi.mulSingle_apply]
  by_cases hw : w = v
  · subst hw
    simp [h]
  · simp [hw]

theorem sum_signOn {M : Type*} [AddCommMonoid M] (f : (V → ℤˣ) → M) :
    ∑ T : Finset V, f (signOn T) = ∑ k, f k := by
  refine Fintype.sum_bijective signOn ⟨fun T T' h ↦ ?_, fun k ↦ ⟨univ.filter fun v ↦ k v = -1, ?_⟩⟩
    _ _ fun _ ↦ rfl
  · ext v
    have h1 := congrFun h v
    simp only [signOn] at h1
    by_cases h2 : v ∈ T <;> by_cases h3 : v ∈ T' <;> simp_all
  · funext v
    rcases Int.units_eq_one_or (k v) with h | h <;> simp [signOn, h]

/-- The exponential of an involution. -/
theorem exp_smul_involution {A : Matrix n n ℝ} (hA : A * A = 1) (t : ℝ) :
    NormedSpace.exp (t • A) = Real.cosh t • (1 : Matrix n n ℝ) + Real.sinh t • A := by
  have h0 : ∀ k : ℕ, A ^ (2 * k) = 1 := fun k ↦ by rw [pow_mul, pow_two, hA, one_pow]
  refine (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)).unique (HasSum.even_add_odd ?_ ?_)
  · refine ((Real.hasSum_cosh t).smul_const (1 : Matrix n n ℝ)).congr_fun fun k ↦ ?_
    rw [smul_pow, h0, smul_smul, inv_mul_eq_div]
  · refine ((Real.hasSum_sinh t).smul_const A).congr_fun fun k ↦ ?_
    rw [smul_pow, pow_succ A, h0, one_mul, smul_smul, inv_mul_eq_div]

/-- **The exponential of the generators of a group of signs** as a sum over the group. -/
theorem exp_sum_flip_eq (ρ : (V → ℤˣ) →* Matrix n n ℝ) (t : ℝ) :
    NormedSpace.exp (t • ∑ v, ρ (Pi.mulSingle v (-1))) =
      ∑ k, (∏ v, if k v = 1 then Real.cosh t else Real.sinh t) • ρ k := by
  have hcomm : ∀ k k', Commute (ρ k) (ρ k') := fun k k' ↦ (Commute.all k k').map ρ
  have key : ∀ T : Finset V, NormedSpace.exp (t • ∑ v ∈ T, ρ (Pi.mulSingle v (-1))) =
      ∑ S ∈ T.powerset, (∏ v ∈ T, if signOn S v = 1 then Real.cosh t else Real.sinh t) •
        ρ (signOn S) := fun T ↦ by
    induction T using Finset.induction_on with
    | empty =>
      have h1 : signOn (∅ : Finset V) = 1 := funext fun v ↦ by simp [signOn]
      simp [h1]
    | insert v T hv ih =>
      set A := ρ (Pi.mulSingle v (-1)) with hA
      have hAA : A * A = 1 := by
        rw [hA, ← map_mul, ← Pi.mulSingle_mul, neg_one_mul, neg_neg, Pi.mulSingle_one, map_one]
      rw [sum_insert hv, smul_add, Matrix.exp_add_of_commute _ _
        (((Commute.sum_right _ _ _ fun w _ ↦ hcomm _ _).smul_left t).smul_right t),
        exp_smul_involution hAA, ih, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
        Matrix.smul_mul, sum_powerset_insert hv, Finset.mul_sum, smul_sum, smul_sum]
      congr 1
      · refine sum_congr rfl fun S hS ↦ ?_
        have hvS : v ∉ S := fun h ↦ hv (mem_powerset.1 hS h)
        rw [prod_insert hv, smul_smul]
        simp [signOn, hvS]
      · refine sum_congr rfl fun S hS ↦ ?_
        have hvS : v ∉ S := fun h ↦ hv (mem_powerset.1 hS h)
        have h1 : ∏ w ∈ T, (if signOn (insert v S) w = 1 then Real.cosh t else Real.sinh t) =
            ∏ w ∈ T, if signOn S w = 1 then Real.cosh t else Real.sinh t :=
          prod_congr rfl fun w hw ↦ by
            have hwv : w ≠ v := fun h ↦ hv (h ▸ hw)
            simp [signOn, hwv]
        have h2 : signOn (insert v S) v ≠ 1 := by simp [signOn]
        rw [prod_insert hv, h1, ite_eq_right h2, signOn_insert hvS, map_mul, Matrix.mul_smul,
          smul_smul]
  have h1 := key univ
  rw [powerset_univ] at h1
  rw [h1]
  exact sum_signOn fun k ↦ (∏ v, if k v = 1 then Real.cosh t else Real.sinh t) • ρ k

/-- The two values of the exponential of an involution as one coupling. -/
theorem ite_cosh_sinh (t : ℝ) (u : ℤˣ) : (if u = 1 then Real.cosh t else Real.sinh t) =
    Real.exp t / 2 * (1 + Real.exp (-(2 * t)) * ((u : ℤ) : ℝ)) := by
  have h1 : Real.exp t * Real.exp (-(2 * t)) = Real.exp (-t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [ite_eq_left rfl, Real.cosh_eq]
    push_cast
    linear_combination (-1 / 2) * h1
  · rw [ite_eq_right (by decide), Real.sinh_eq]
    push_cast
    linear_combination (1 / 2) * h1

/-- **A sum over a group of signs bounds the exponential of the generators.** -/
theorem exp_sum_flip_apply_le (ρ : (V → ℤˣ) →* Matrix n n ℝ) (hρ : ∀ k i j, 0 ≤ ρ k i j) {t : ℝ}
    (ht : 0 ≤ t) (i j : n) :
    NormedSpace.exp (t • ∑ v, ρ (Pi.mulSingle v (-1))) i j ≤
      Real.cosh t ^ Fintype.card V * (∑ k, ρ k) i j := by
  have hsc : Real.sinh t ≤ Real.cosh t := (Real.sinh_lt_cosh t).le
  have hs0 : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.2 ht
  have hc0 : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
  have hcomm : ∀ k k', Commute (ρ k) (ρ k') := fun k k' ↦ (Commute.all k k').map ρ
  have key : ∀ T : Finset V, (∀ i j, 0 ≤ NormedSpace.exp (t • ∑ v ∈ T, ρ (Pi.mulSingle v (-1))) i j)
      ∧ ∀ i j, NormedSpace.exp (t • ∑ v ∈ T, ρ (Pi.mulSingle v (-1))) i j ≤
        Real.cosh t ^ T.card * (∑ S ∈ T.powerset, ρ (signOn S)) i j := fun T ↦ by
    induction T using Finset.induction_on with
    | empty =>
      have h1 : signOn (∅ : Finset V) = 1 := funext fun v ↦ by simp [signOn]
      have h2 : ∀ i j, 0 ≤ (1 : Matrix n n ℝ) i j := fun i j ↦ by
        rw [Matrix.one_apply]
        split_ifs <;> norm_num
      simp only [sum_empty, smul_zero, NormedSpace.exp_zero, powerset_empty, sum_singleton, h1,
        map_one, card_empty, pow_zero, one_mul]
      exact ⟨h2, fun _ _ ↦ le_rfl⟩
    | insert v T hv ih =>
      set A := ρ (Pi.mulSingle v (-1)) with hA
      set X := NormedSpace.exp (t • ∑ v ∈ T, ρ (Pi.mulSingle v (-1))) with hX
      have hAA : A * A = 1 := by
        rw [hA, ← map_mul, ← Pi.mulSingle_mul, neg_one_mul, neg_neg, Pi.mulSingle_one, map_one]
      have hA0 : ∀ i j, 0 ≤ A i j := hρ _
      have hAX : ∀ i j, 0 ≤ (A * X) i j := fun i j ↦ by
        rw [Matrix.mul_apply]
        exact sum_nonneg fun l _ ↦ mul_nonneg (hA0 i l) (ih.1 l j)
      have h1 : NormedSpace.exp (t • ∑ w ∈ insert v T, ρ (Pi.mulSingle w (-1))) =
          Real.cosh t • X + Real.sinh t • (A * X) := by
        rw [sum_insert hv, smul_add, Matrix.exp_add_of_commute _ _
          (((Commute.sum_right _ _ _ fun w _ ↦ hcomm _ _).smul_left t).smul_right t),
          exp_smul_involution hAA, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
          Matrix.smul_mul]
      have h2 : ∑ S ∈ (insert v T).powerset, ρ (signOn S) =
          ∑ S ∈ T.powerset, ρ (signOn S) + A * ∑ S ∈ T.powerset, ρ (signOn S) := by
        rw [sum_powerset_insert hv, Finset.mul_sum]
        congr 1
        refine sum_congr rfl fun S hS ↦ ?_
        rw [signOn_insert fun h ↦ hv (mem_powerset.1 hS h), map_mul]
      rw [h1, h2, card_insert_of_notMem hv]
      refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
      · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
        exact add_nonneg (mul_nonneg hc0 (ih.1 i j)) (mul_nonneg hs0 (hAX i j))
      · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
          smul_eq_mul, pow_succ', mul_assoc, mul_add, mul_add]
        have h3 : (A * X) i j ≤
            Real.cosh t ^ T.card * (A * ∑ S ∈ T.powerset, ρ (signOn S)) i j := by
          rw [Matrix.mul_apply, Matrix.mul_apply, mul_sum]
          refine sum_le_sum fun l _ ↦ ?_
          rw [mul_left_comm]
          exact mul_le_mul_of_nonneg_left (ih.2 l j) (hA0 i l)
        exact add_le_add (mul_le_mul_of_nonneg_left (ih.2 i j) hc0)
          (mul_le_mul hsc h3 (hAX i j) hc0)
  have h1 := (key univ).2 i j
  rwa [powerset_univ, sum_signOn fun k ↦ ρ k, card_univ] at h1

/-- **The partition function with a term for the generators.** `M` has nonnegative entries off the
diagonal and commutes with the group. -/
theorem trace_exp_add_flip_le {M : Matrix n n ℝ} (hM : ∀ i j, i ≠ j → 0 ≤ M i j)
    (ρ : (V → ℤˣ) →* Matrix n n ℝ) (hρ : ∀ k i j, 0 ≤ ρ k i j) (hc : ∀ k, Commute (ρ k) M)
    {J u : ℝ} (hJ : 0 ≤ J) (hu : 0 ≤ u) :
    (NormedSpace.exp (u • (M + J • ∑ v, ρ (Pi.mulSingle v (-1))))).trace ≤
      Real.cosh (u * J) ^ Fintype.card V * ((∑ k, ρ k) * NormedSpace.exp (u • M)).trace := by
  have h0 : ∀ i j, 0 ≤ NormedSpace.exp (u • M) i j  :=
  LGT.ClassHeat.exp_apply_nonneg _ fun i j hij ↦ mul_nonneg hu (hM i j hij)
  rw [smul_add, smul_smul, add_comm, Matrix.exp_add_of_commute _ _
    (((Commute.sum_left _ _ _ fun v _ ↦ hc _).smul_left _).smul_right _), trace, trace, mul_sum]
  refine sum_le_sum fun i _ ↦ ?_
  rw [diag_apply, diag_apply, Matrix.mul_apply, Matrix.mul_apply, mul_sum]
  refine sum_le_sum fun j _ ↦ ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (exp_sum_flip_apply_le ρ hρ (mul_nonneg hu hJ) i j) (h0 j i)

end Matrix

end
