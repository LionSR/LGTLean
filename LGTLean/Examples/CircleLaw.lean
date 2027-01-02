/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.KernelLaw

/-!
# Closed histories of variables with any positive weight

`V` is a finite set of variables with values in a finite set `X`. A closed history gives to each of
them a value at each of the times `ℤ/(L r)`, `L = 2 ℓ`. Its weight `LGT.CircleLaw.law` is the
product over the steps of `∏_e (z e + 1{the value of e does not change})` and a positive function
`W` of the configuration.

* `LGT.CircleLaw.sum_event_two_le`: the correlation of an event at two times decreases with their
  distance, up to a slab of `r` steps.
* `LGT.CircleLaw.event_not_le_two`: so if for a family of events the pair "one happens at a time
  and another one does not at another time" has at most the weight `K` at the beginnings of slabs,
  it has at most `2 K` at all times.
* `LGT.CircleLaw.sum_density_le`: then the density `y` of the events in space and time satisfies
  `Σ law · y (1 - y) ≤ 2 K`.
* `LGT.CircleLaw.eventually_log_sum`: for short steps the logarithm of the total weight is `L l`, up
  to an error that does not depend on `r`, with `l` the eigenvalue of
  `Σ_e a e P_e + U` that has a positive eigenvector (`LGT.VariableRates.op`).

The proofs are those of `LGTLean/Examples/KernelLaw.lean` for new values with a kernel. Here the new
values are chosen uniformly.

For links with one rate and the weight of the flat plaquettes these are the statements of
`LGTLean/Examples/HistoryTwoTimes.lean` and `LGTLean/Examples/HistoryPressure.lean`, which are
older.
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.CircleLaw

open HistoryCells

variable {ℓ r : ℕ} [NeZero ℓ] [NeZero r] {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X]
  [DecidableEq X]

/-- **The weight of a closed history.** -/
def law (z : V → ℝ) (W : (V → X) → ℝ) (g : V × ZMod (2 * ℓ * r) → X) : ℝ :=
  ∏ t, ((∏ e, (z e + if conf g (t + 1) e = conf g t e then 1 else 0)) * W (conf g t))

theorem law_eq_kernelLaw (z : V → ℝ) (W : (V → X) → ℝ) :
    law (ℓ := ℓ) (r := r) z W = kernelLaw (fun e _ _ ↦ z e) W := rfl

/-! ### The matrix of a step -/

/-- The factor of the variables for one step. -/
def rateMatrix (X : Type*) [DecidableEq X] (z : V → ℝ) : Matrix (V → X) (V → X) ℝ :=
  .of fun h h' ↦ ∏ e, (z e + if h' e = h e then 1 else 0)

theorem rateMatrix_mul (z z' : V → ℝ) : rateMatrix X z * rateMatrix X z' =
    rateMatrix X fun e ↦ z e + z' e + Fintype.card X * z e * z' e := by
  ext h h'
  rw [Matrix.mul_apply]
  simp only [rateMatrix, Matrix.of_apply, ← prod_mul_distrib]
  have h1 := (prod_univ_sum (fun _ : V ↦ (univ : Finset X))
    fun e a ↦ (z e + if a = h e then 1 else 0) * (z' e + if h' e = a then 1 else 0)).symm
  rw [Fintype.piFinset_univ] at h1
  rw [h1]
  refine prod_congr rfl fun e _ ↦ ?_
  simp only [add_mul, mul_add, sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, sum_ite_eq', sum_ite_eq, sum_const, card_univ, nsmul_eq_mul, mem_univ, ite_true]
  ring

/-- The uniform choice of the new values gives positive semidefinite matrices. -/
theorem isPosRate_const {z : V → ℝ} (hz : ∀ e, 0 ≤ z e) :
    IsPosRate fun e (_ _ : X) ↦ z e := fun e ↦ by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, oneMatrix, Matrix.of_apply, @eq_comm X a b]
  have h1 : star u ⬝ᵥ (oneMatrix fun _ _ ↦ z e).mulVec u =
      ∑ a, u a ^ 2 + z e * (∑ a, u a) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, oneMatrix, Matrix.of_apply, star_trivial, add_mul,
      sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_add,
      Pi.star_apply, ← mul_sum, ← sum_mul]
    rw [add_comm]
    exact congrArg₂ (· + ·) (sum_congr rfl fun a _ ↦ by ring) (by ring)
  rw [h1]
  have := hz e
  positivity

/-- The matrix of a step. -/
def stepMatrix (z : V → ℝ) (W : (V → X) → ℝ) : Matrix (V → X) (V → X) ℝ :=
  Matrix.diagonal W * rateMatrix X z

/-- The symmetric matrix of a step. -/
def symStep (z : V → ℝ) (W : (V → X) → ℝ) : Matrix (V → X) (V → X) ℝ :=
  Matrix.diagonal (fun h ↦ √(W h)) * rateMatrix X z * Matrix.diagonal fun h ↦ √(W h)

theorem symStep_posSemidef {z : V → ℝ} (hz : ∀ e, 0 ≤ z e) (W : (V → X) → ℝ) :
    (symStep z W).PosSemidef := symKernel_posSemidef (isPosRate_const hz) W

theorem symStep_nonneg {z : V → ℝ} (hz : ∀ e, 0 ≤ z e) (W : (V → X) → ℝ) (h h' : V → X) :
    0 ≤ symStep z W h h' := symKernel_nonneg (fun e _ _ ↦ hz e) W h h'

variable {z : V → ℝ} {W : (V → X) → ℝ}

/-- The trace with two diagonal matrices, by the symmetric matrix. -/
theorem trace_stepMatrix_eq (hW : ∀ h, 0 < W h) (z : V → ℝ) (f f' : (V → X) → ℝ) (m k : ℕ) :
    (Matrix.diagonal f * stepMatrix z W ^ m * Matrix.diagonal f' * stepMatrix z W ^ k).trace =
    (Matrix.diagonal f * symStep z W ^ m * Matrix.diagonal f' * symStep z W ^ k).trace :=
  trace_kernelStep_eq hW (fun e _ _ ↦ z e) f f' m k

/-! ### Histories as paths of configurations -/

theorem law_nonneg (hz : ∀ e, 0 ≤ z e) (hW : ∀ h, 0 < W h) (g : V × ZMod (2 * ℓ * r) → X) :
    0 ≤ law z W g := kernelLaw_nonneg (fun e _ _ ↦ hz e) hW g

/-- **The correlation of two functions at two times.** -/
theorem sum_law_two (hW : ∀ h, 0 < W h) (z : V → ℝ) (f f' : (V → X) → ℝ) {m : ℕ}
    (hm0 : 0 < m) (hm : m < 2 * ℓ * r) :
    ∑ g : V × ZMod (2 * ℓ * r) → X,
        law z W g * (f (conf g 0) * f' (conf g (m : ZMod (2 * ℓ * r)))) =
      (Matrix.diagonal f * symStep z W ^ m * Matrix.diagonal f' *
        symStep z W ^ (2 * ℓ * r - m)).trace :=
  sum_kernelLaw_two hW (fun e _ _ ↦ z e) f f' hm0 hm

open scoped Classical in
/-- **The correlation of one event at two times decreases with the time.** -/
theorem sum_event_two_le (hz : ∀ e, 0 ≤ z e) (hW : ∀ h, 0 < W h) (Q : (V → X) → Prop)
    {m : ℕ} (hm : m ≤ r) :
    ∑ g : V × ZMod (2 * ℓ * r) → X, law z W g * (if Q (conf g 0) ∧
        Q (conf g (r : ZMod (2 * ℓ * r))) then 1 else 0) ≤
      ∑ g : V × ZMod (2 * ℓ * r) → X, law z W g * (if Q (conf g 0) ∧
        Q (conf g (m : ZMod (2 * ℓ * r))) then 1 else 0) :=
  kernel_event_two_le (isPosRate_const hz) hW Q hm

/-- **From the beginnings of the slabs to all times**, for a family of events. -/
theorem event_not_le_two {ι : Type*} {K : ℝ} (hz : ∀ e, 0 ≤ z e) (hW : ∀ h, 0 < W h)
    (Q : ι → (V → X) → Prop)
    (h : ∀ (i i' : ι) (n n' : ZMod (2 * ℓ)),
      eventWeight (law z W) {g : V × ZMod (2 * ℓ * r) → X |
        Q i (conf g (slabStart ℓ r n)) ∧ ¬ Q i' (conf g (slabStart ℓ r n'))} ≤ K)
    (i i' : ι) (s s' : ZMod (2 * ℓ * r)) :
    eventWeight (law z W) {g : V × ZMod (2 * ℓ * r) → X |
      Q i (conf g s) ∧ ¬ Q i' (conf g s')} ≤ 2 * K :=
  kernel_event_not_le_two (fun e _ _ ↦ hz e) (isPosRate_const hz) hW Q h i i' s s'

/-! ### The density -/

section Density

variable {ι : Type*} [Fintype ι] (Q : ι → (V → X) → Prop)

open scoped Classical in
/-- The density of the events in space and time. -/
def density (g : V × ZMod (2 * ℓ * r) → X) : ℝ :=
  (∑ b : ZMod (2 * ℓ * r) × ι, if Q b.2 (conf g b.1) then 1 else 0) /
    Fintype.card (ZMod (2 * ℓ * r) × ι)

theorem density_mem (g : V × ZMod (2 * ℓ * r) → X) : density Q g ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨div_nonneg (sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num) (Nat.cast_nonneg _),
    div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
  refine (sum_le_sum fun b _ ↦ (by split_ifs <;> norm_num :
    (if Q b.2 (conf g b.1) then (1 : ℝ) else 0) ≤ 1)).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, mul_one]

/-- **The density is nearly zero or nearly one.** -/
theorem sum_density_le [Nonempty ι] {ρ : (V × ZMod (2 * ℓ * r) → X) → ℝ} {K : ℝ}
    (h : ∀ (i i' : ι) (s s' : ZMod (2 * ℓ * r)),
      eventWeight (ρ) {g : V × ZMod (2 * ℓ * r) → X |
        Q i (conf g s) ∧ ¬ Q i' (conf g s')} ≤ K) :
    ∑ g : V × ZMod (2 * ℓ * r) → X, ρ g * (density Q g * (1 - density Q g)) ≤ K := by
  classical
  set B := ZMod (2 * ℓ * r) × ι with hB
  set n : ℝ := (Fintype.card B : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set f : (V × ZMod (2 * ℓ * r) → X) → B → ℝ := fun g b ↦ if Q b.2 (conf g b.1) then 1 else 0
    with hf
  have h1 : ∀ g, density Q g = (∑ b, f g b) / n := fun g ↦ by
    unfold density
    congr!
  have h2 : ∀ g, 1 - density Q g = (∑ b, (1 - f g b)) / n := fun g ↦ by
    rw [h1, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← hn, sub_div,
      div_self hn0.ne']
  have h3 : ∑ g : V × ZMod (2 * ℓ * r) → X, ρ g * (density Q g * (1 - density Q g)) =
      (∑ b, ∑ b', ∑ g : V × ZMod (2 * ℓ * r) → X, ρ g * (f g b * (1 - f g b'))) /
        n ^ 2 := by
    rw [eq_div_iff (by positivity), sum_mul]
    have h4 : ∀ g : V × ZMod (2 * ℓ * r) → X, ρ g * (density Q g * (1 - density Q g)) *
        n ^ 2 = ∑ b, ∑ b', ρ g * (f g b * (1 - f g b')) := fun g ↦ by
      rw [h2, h1]
      simp only [← mul_sum, ← sum_mul]
      field_simp
    rw [sum_congr rfl fun g _ ↦ h4 g, sum_comm]
    exact sum_congr rfl fun b _ ↦ sum_comm
  rw [h3, div_le_iff₀ (by positivity)]
  calc _ ≤ ∑ _b : B, ∑ _b' : B, K := by
        refine sum_le_sum fun b _ ↦ sum_le_sum fun b' _ ↦ le_trans (le_of_eq ?_)
          (h b.2 b'.2 b.1 b'.1)
        rw [eventWeight]
        refine sum_congr rfl fun g _ ↦ ?_
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, hf]
        by_cases h5 : Q b.2 (conf g b.1) <;> by_cases h6 : Q b'.2 (conf g b'.1) <;>
          simp [h5, h6]
    _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, ← hn]
        ring

end Density

/-! ### The rate of the total weight -/

/-- **The rate of the total weight at a fixed size**, for short steps. -/
theorem eventually_log_sum [Nonempty X] {a : V → ℝ} (ha : ∀ e, 0 ≤ a e) {U : (V → X) → ℝ}
    {l ε : ℝ} {φ : (V → X) → ℝ} (hφ : VariableRates.IsTop a U l φ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], |Real.log (∑ g : V × ZMod (2 * ℓ * r) → X,
      law (fun e ↦ (r : ℝ)⁻¹ * (a e / Fintype.card X)) (fun h ↦ Real.exp ((r : ℝ)⁻¹ * U h)) g) -
        2 * ℓ * l| ≤ ε + Real.log (Fintype.card (V → X)) := by
  have hq : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact eventually_log_sum_kernel ha (K := fun _ _ _ ↦ (Fintype.card X : ℝ)⁻¹)
    (fun _ _ _ ↦ by positivity) (fun _ _ _ ↦ rfl) (fun _ _ ↦ by simp [hq])
    ⟨hφ.pos, fun h ↦ by rw [KernelRates.op_const, hφ.op_eq]⟩ hε

end LGT.CircleLaw

end
