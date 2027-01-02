/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryPressure
import LGTLean.Net.KernelRates
import Mathlib.Analysis.Matrix.Order

/-!
# Closed histories of variables whose new values have a kernel

`V` is a finite set of variables with values in a finite set `X`. A closed history gives to each of
them a value at each of the times `ℤ/(L r)`, `L = 2 ℓ`. Its weight `LGT.CircleLaw.kernelLaw` is the
product over the steps of `∏_e (s e a a' + 1{a' = a})`, `a` and `a'` the old and the new value of
`e`, and a positive function `W` of the configuration. For a rate `s e a a' = z e` that does not
depend on the values see `LGTLean/Examples/CircleLaw.lean`.

Let the matrices `1 + s e` be positive semidefinite (`LGT.CircleLaw.IsPosRate`). This holds for
`s e = x K` with a symmetric matrix `K ≥ 0` whose rows have the sum `q`, if `x q ≤ 1`
(`LGT.CircleLaw.isPosRate_kernel`), so for short steps.

* `LGT.CircleLaw.kernel_event_two_le`: the correlation of an event at two times decreases with their
  distance, up to a slab of `r` steps.
* `LGT.CircleLaw.kernel_event_not_le_two`: so if for a family of events the pair "one happens at a
  time and another one does not at another time" has at most the weight `C` at the beginnings of
  slabs, it has at most `2 C` at all times.
* `LGT.CircleLaw.eventually_log_sum_kernel`: for short steps the logarithm of the total weight is
  `L l`, up to an error that does not depend on `r`, with `l` the eigenvalue of
  `Σ_e a e K_e + U` that has a positive eigenvector (`LGT.KernelRates.op`).
-/

open Finset Function Filter Topology

noncomputable section

namespace LGT.CircleLaw

open HistoryCells

variable {ℓ r : ℕ} [NeZero ℓ] [NeZero r] {V X : Type*} [Fintype V] [DecidableEq V] [Fintype X]
  [DecidableEq X]

/-- The configuration at a time. -/
def conf (g : V × ZMod (2 * ℓ * r) → X) (t : ZMod (2 * ℓ * r)) (e : V) : X := g (e, t)

/-- **The weight of a closed history** for rates that depend on the old and the new value. -/
def kernelLaw (s : V → X → X → ℝ) (W : (V → X) → ℝ) (g : V × ZMod (2 * ℓ * r) → X) : ℝ :=
  ∏ t, ((∏ e, (s e (conf g t e) (conf g (t + 1) e) +
    if conf g (t + 1) e = conf g t e then 1 else 0)) * W (conf g t))

/-! ### The matrix of a step -/

/-- The factor of the variables for one step. -/
def kernelMatrix (s : V → X → X → ℝ) : Matrix (V → X) (V → X) ℝ :=
  .of fun h h' ↦ ∏ e, (s e (h e) (h' e) + if h' e = h e then 1 else 0)

/-- The matrix of a step of one variable. -/
def oneMatrix (s : X → X → ℝ) : Matrix X X ℝ := .of fun a b ↦ s a b + if b = a then 1 else 0

/-- **The rates give positive semidefinite matrices.** -/
def IsPosRate (s : V → X → X → ℝ) : Prop := ∀ e, (oneMatrix (s e)).PosSemidef

/-- A product of matrices of single variables. -/
theorem prod_matrix_mul (A B : V → Matrix X X ℝ) :
    (Matrix.of fun h h' : V → X ↦ ∏ e, A e (h e) (h' e)) *
      (Matrix.of fun h h' : V → X ↦ ∏ e, B e (h e) (h' e)) =
        Matrix.of fun h h' : V → X ↦ ∏ e, (A e * B e) (h e) (h' e) := by
  ext h h'
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, ← prod_mul_distrib]
  have h1 := (prod_univ_sum (fun _ : V ↦ (univ : Finset X))
    fun e a ↦ A e (h e) a * B e a (h' e)).symm
  rw [Fintype.piFinset_univ] at h1
  rw [h1]
  exact prod_congr rfl fun e _ ↦ (Matrix.mul_apply).symm

open scoped MatrixOrder Matrix.Norms.L2Operator in
/-- A positive semidefinite matrix is a square. -/
theorem exists_eq_conjTranspose_mul {M : Matrix X X ℝ} (hM : M.PosSemidef) :
    ∃ B : Matrix X X ℝ, M = B.conjTranspose * B :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hM.nonneg

theorem kernelMatrix_posSemidef {s : V → X → X → ℝ} (hs : IsPosRate s) :
    (kernelMatrix s).PosSemidef := by
  choose B hB using fun e ↦ exists_eq_conjTranspose_mul (hs e)
  have h1 : kernelMatrix s = (Matrix.of fun h h' : V → X ↦ ∏ e, B e (h e) (h' e)).conjTranspose *
      Matrix.of fun h h' : V → X ↦ ∏ e, B e (h e) (h' e) := by
    have h2 : (Matrix.of fun h h' : V → X ↦ ∏ e, B e (h e) (h' e)).conjTranspose =
        Matrix.of fun h h' : V → X ↦ ∏ e, (B e).conjTranspose (h e) (h' e) := by
      ext h h'
      simp [Matrix.conjTranspose_apply]
    rw [h2, prod_matrix_mul]
    ext h h'
    simp only [kernelMatrix, Matrix.of_apply, ← hB]
    rfl
  rw [h1]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Short steps with a kernel are positive.** -/
theorem isPosRate_kernel [Nonempty X] {x : V → ℝ} (hx : ∀ e, 0 ≤ x e) {K : V → X → X → ℝ}
    (hK0 : ∀ e a b, 0 ≤ K e a b) (hK : ∀ e a b, K e a b = K e b a)
    (hK1 : ∀ e a, ∑ b, K e a b = Fintype.card X) (hxq : ∀ e, x e * Fintype.card X ≤ 1) :
    IsPosRate fun e a b ↦ x e * K e a b := fun e ↦ by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u ↦ ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, oneMatrix, Matrix.of_apply, hK e b a,
      @eq_comm X a b]
  have h1 : star u ⬝ᵥ (oneMatrix fun a b ↦ x e * K e a b).mulVec u =
      ∑ a, u a ^ 2 + x e * ∑ a, ∑ b, K e a b * (u a * u b) := by
    simp only [dotProduct, Matrix.mulVec, oneMatrix, Matrix.of_apply, star_trivial, add_mul,
      sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, mul_add,
      mul_sum, Pi.star_apply]
    rw [add_comm]
    exact congrArg₂ (· + ·) (sum_congr rfl fun a _ ↦ by ring)
      (sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring)
  have h2 : -∑ a, ∑ b, K e a b * (u a * u b) ≤ Fintype.card X * ∑ a, u a ^ 2 := by
    have h3 : ∑ a, ∑ b, K e a b * u a ^ 2 = Fintype.card X * ∑ a, u a ^ 2 := by
      simp only [← sum_mul, hK1, mul_sum]
    have h4 : ∑ a, ∑ b, K e a b * u b ^ 2 = Fintype.card X * ∑ a, u a ^ 2 := by
      rw [sum_comm, ← h3]
      exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by rw [hK]
    have h5 : ∑ a, ∑ b, -(K e a b * (u a * u b)) ≤
        ∑ a, ∑ b, (K e a b * u a ^ 2 + K e a b * u b ^ 2) / 2 :=
      sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ by
        nlinarith [mul_nonneg (hK0 e a b) (sq_nonneg (u a + u b))]
    simp only [sum_neg_distrib, ← sum_div, sum_add_distrib, h3, h4] at h5
    linarith
  have h3 : 0 ≤ ∑ a, u a ^ 2 := sum_nonneg fun a _ ↦ sq_nonneg _
  rw [h1]
  nlinarith [mul_le_mul_of_nonneg_left h2 (hx e), mul_le_mul_of_nonneg_right (hxq e) h3]

/-- Short steps with a stochastic matrix are positive. -/
theorem eventually_isPosRate [Nonempty X] {a : V → ℝ} (ha : ∀ e, 0 ≤ a e) {K : V → X → X → ℝ}
    (hK0 : ∀ e x y, 0 ≤ K e x y) (hK : ∀ e x y, K e x y = K e y x)
    (hK1 : ∀ e x, ∑ y, K e x y = 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsPosRate fun e x y ↦ t * (a e * K e x y) := by
  have hq : (0 : ℝ) < Fintype.card X := Nat.cast_pos.2 Fintype.card_pos
  have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ e, t * a e ≤ 1 := eventually_all.2 fun e ↦ by
    have h2 : Tendsto (fun t : ℝ ↦ t * a e) (𝓝[>] 0) (𝓝 (0 * a e)) :=
      ((continuous_mul_const (a e)).tendsto 0).mono_left nhdsWithin_le_nhds
    rw [zero_mul] at h2
    exact (h2.eventually (gt_mem_nhds one_pos)).mono fun _ h ↦ h.le
  filter_upwards [h1, self_mem_nhdsWithin] with t ht ht0
  have ht0 : 0 < t := ht0
  have h2 := isPosRate_kernel (x := fun e ↦ t * a e / Fintype.card X)
    (fun e ↦ div_nonneg (mul_nonneg ht0.le (ha e)) hq.le)
    (K := fun e x y ↦ Fintype.card X * K e x y) (fun e x y ↦ mul_nonneg hq.le (hK0 e x y))
    (fun e x y ↦ by rw [hK]) (fun e x ↦ by rw [← mul_sum, hK1, mul_one])
    (fun e ↦ by rw [div_mul_cancel₀ _ hq.ne']; exact ht e)
  convert h2 using 4
  field_simp

/-- The matrix of a step. -/
def kernelStep (s : V → X → X → ℝ) (W : (V → X) → ℝ) : Matrix (V → X) (V → X) ℝ :=
  Matrix.diagonal W * kernelMatrix s

/-- The symmetric matrix of a step. -/
def symKernel (s : V → X → X → ℝ) (W : (V → X) → ℝ) : Matrix (V → X) (V → X) ℝ :=
  Matrix.diagonal (fun h ↦ √(W h)) * kernelMatrix s * Matrix.diagonal fun h ↦ √(W h)

theorem symKernel_posSemidef {s : V → X → X → ℝ} (hs : IsPosRate s) (W : (V → X) → ℝ) :
    (symKernel s W).PosSemidef := by
  have h1 := (kernelMatrix_posSemidef hs).mul_mul_conjTranspose_same
    (Matrix.diagonal fun h ↦ √(W h))
  rwa [Matrix.diagonal_conjTranspose, star_trivial] at h1

theorem symKernel_nonneg {s : V → X → X → ℝ} (hs : ∀ e a b, 0 ≤ s e a b) (W : (V → X) → ℝ)
    (h h' : V → X) : 0 ≤ symKernel s W h h' := by
  rw [symKernel, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (prod_nonneg fun e _ ↦ ?_))
    (Real.sqrt_nonneg _)
  have := hs e (h e) (h' e)
  split_ifs <;> linarith

variable {s : V → X → X → ℝ} {W : (V → X) → ℝ}

theorem kernelStep_pow_mul (hW : ∀ h, 0 < W h) (s : V → X → X → ℝ) (m : ℕ) :
    kernelStep s W ^ m * Matrix.diagonal (fun h ↦ √(W h)) =
      Matrix.diagonal (fun h ↦ √(W h)) * symKernel s W ^ m := by
  set β : Matrix (V → X) (V → X) ℝ := Matrix.diagonal fun h ↦ √(W h) with hβ
  have h1 : kernelStep s W * β = β * symKernel s W := by
    have h2 : Matrix.diagonal W = β * β := by
      rw [hβ, Matrix.diagonal_mul_diagonal]
      congr 1
      funext h
      exact (Real.mul_self_sqrt (hW h).le).symm
    simp only [kernelStep, symKernel, h2, ← hβ, Matrix.mul_assoc]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h1, Matrix.mul_assoc,
      ← pow_succ']

/-- The trace with two diagonal matrices, by the symmetric matrix. -/
theorem trace_kernelStep_eq (hW : ∀ h, 0 < W h) (s : V → X → X → ℝ) (f f' : (V → X) → ℝ)
    (m k : ℕ) :
    (Matrix.diagonal f * kernelStep s W ^ m * Matrix.diagonal f' * kernelStep s W ^ k).trace =
    (Matrix.diagonal f * symKernel s W ^ m * Matrix.diagonal f' * symKernel s W ^ k).trace := by
  set β : Matrix (V → X) (V → X) ℝ := Matrix.diagonal fun h ↦ √(W h) with hβ
  set γ : Matrix (V → X) (V → X) ℝ := Matrix.diagonal fun h ↦ (√(W h))⁻¹ with hγ
  have hs : ∀ h, √(W h) ≠ 0 := fun h ↦ (Real.sqrt_pos.2 (hW h)).ne'
  have h1 : β * γ = 1 := by
    rw [hβ, hγ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext h
    exact mul_inv_cancel₀ (hs h)
  have h2 : γ * β = 1 := by
    rw [hβ, hγ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext h
    exact inv_mul_cancel₀ (hs h)
  have h3 : ∀ m, kernelStep s W ^ m = β * symKernel s W ^ m * γ := fun m ↦ by
    rw [← kernelStep_pow_mul hW, Matrix.mul_assoc, h1, Matrix.mul_one]
  have h4 : ∀ f : (V → X) → ℝ, γ * Matrix.diagonal f * β = Matrix.diagonal f := fun f ↦ by
    have h5 : γ * Matrix.diagonal f = Matrix.diagonal f * γ := by
      rw [hγ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext h
      exact mul_comm _ _
    rw [h5, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [h3, h3]
  calc _ = (Matrix.diagonal f * β * symKernel s W ^ m * (γ * Matrix.diagonal f' * β) *
        symKernel s W ^ k * γ).trace := by simp only [Matrix.mul_assoc]
    _ = ((γ * Matrix.diagonal f * β) * symKernel s W ^ m * Matrix.diagonal f' *
        symKernel s W ^ k).trace := by
        rw [h4, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h4]

/-! ### Histories as paths of configurations -/

/-- The histories as closed paths of configurations. -/
def pathEquiv : (V × ZMod (2 * ℓ * r) → X) ≃ (ZMod (2 * ℓ * r) → V → X) where
  toFun g t := conf g t
  invFun h i := h i.2 i.1
  left_inv _ := rfl
  right_inv _ := rfl

theorem kernelLaw_eq_prod (s : V → X → X → ℝ) (W : (V → X) → ℝ) (g : V × ZMod (2 * ℓ * r) → X) :
    kernelLaw s W g = ∏ t, kernelStep s W (conf g t) (conf g (t + 1)) := by
  rw [kernelLaw]
  refine prod_congr rfl fun t _ ↦ ?_
  rw [kernelStep, Matrix.diagonal_mul, mul_comm]
  rfl

theorem kernelLaw_nonneg (hs : ∀ e a b, 0 ≤ s e a b) (hW : ∀ h, 0 < W h)
    (g : V × ZMod (2 * ℓ * r) → X) : 0 ≤ kernelLaw s W g :=
  prod_nonneg fun t _ ↦ mul_nonneg (prod_nonneg fun e _ ↦ by
    have := hs e (conf g t e) (conf g (t + 1) e)
    split_ifs <;> linarith) (hW _).le

/-- **The correlation of two functions at two times.** -/
theorem sum_kernelLaw_two (hW : ∀ h, 0 < W h) (s : V → X → X → ℝ) (f f' : (V → X) → ℝ) {m : ℕ}
    (hm0 : 0 < m) (hm : m < 2 * ℓ * r) :
    ∑ g : V × ZMod (2 * ℓ * r) → X,
        kernelLaw s W g * (f (conf g 0) * f' (conf g (m : ZMod (2 * ℓ * r)))) =
      (Matrix.diagonal f * symKernel s W ^ m * Matrix.diagonal f' *
        symKernel s W ^ (2 * ℓ * r - m)).trace := by
  rw [← trace_kernelStep_eq hW, ← TwoTimes.sum_circle_eq_trace _ _ _ hm0 hm]
  refine Fintype.sum_equiv pathEquiv _ _ fun g ↦ ?_
  rw [kernelLaw_eq_prod, mul_comm]
  rfl

open scoped Classical in
/-- **The correlation of one event at two times decreases with the time.** -/
theorem kernel_event_two_le (hs : IsPosRate s) (hW : ∀ h, 0 < W h) (Q : (V → X) → Prop)
    {m : ℕ} (hm : m ≤ r) :
    ∑ g : V × ZMod (2 * ℓ * r) → X, kernelLaw s W g * (if Q (conf g 0) ∧
        Q (conf g (r : ZMod (2 * ℓ * r))) then 1 else 0) ≤
      ∑ g : V × ZMod (2 * ℓ * r) → X, kernelLaw s W g * (if Q (conf g 0) ∧
        Q (conf g (m : ZMod (2 * ℓ * r))) then 1 else 0) := by
  set f : (V → X) → ℝ := fun h ↦ if Q h then 1 else 0 with hf
  have hff : ∀ h h' : V → X, (if Q h ∧ Q h' then (1 : ℝ) else 0) = f h * f h' :=
    fun h h' ↦ by
      by_cases h1 : Q h <;> by_cases h2 : Q h' <;> simp [hf, h1, h2]
  have hr0 : 0 < r := NeZero.pos r
  have hrR := r_lt (ℓ := ℓ) (r := r)
  have hR := two_r_le (ℓ := ℓ) (r := r)
  simp only [hff]
  have hQ : (Matrix.diagonal f).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose, star_trivial]
  have h1 := TwoTimes.trace_le (symKernel_posSemidef hs W) hQ hm (R := 2 * ℓ * r) (by omega)
  rw [sum_kernelLaw_two hW s f f hr0 hrR]
  refine h1.trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · -- the same time
    have h2 := sum_kernelLaw_two (ℓ := ℓ) (r := r) hW s f (fun _ ↦ 1) (m := 1) one_pos (by omega)
    have h3 : (Matrix.diagonal fun _ : V → X ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
    have h4 : Matrix.diagonal f * Matrix.diagonal f = Matrix.diagonal f := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      funext h
      simp only [hf]
      split_ifs <;> simp
    rw [pow_zero, Matrix.mul_one, h4, Nat.sub_zero]
    rw [h3, Matrix.mul_one, Matrix.mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)] at h2
    rw [← h2]
    refine sum_congr rfl fun g _ ↦ ?_
    rw [Nat.cast_zero]
    congr 1
    simp only [hf]
    split_ifs <;> simp
  · exact (sum_kernelLaw_two hW s f f hm0 (hm.trans_lt hrR)).symm

/-- The histories shifted in time. -/
def shift (s : ZMod (2 * ℓ * r)) : (V × ZMod (2 * ℓ * r) → X) ≃ (V × ZMod (2 * ℓ * r) → X) where
  toFun g i := g (i.1, i.2 + s)
  invFun g i := g (i.1, i.2 - s)
  left_inv g := by simp
  right_inv g := by simp

theorem conf_shift (s t : ZMod (2 * ℓ * r)) (g : V × ZMod (2 * ℓ * r) → X) :
    conf (shift s g) t = conf g (t + s) := rfl

theorem kernelLaw_shift (s : V → X → X → ℝ) (W : (V → X) → ℝ) (t₀ : ZMod (2 * ℓ * r))
    (g : V × ZMod (2 * ℓ * r) → X) : kernelLaw s W (shift t₀ g) = kernelLaw s W g := by
  rw [kernelLaw_eq_prod, kernelLaw_eq_prod]
  refine Fintype.prod_equiv (Equiv.addRight t₀) _ _ fun t ↦ ?_
  rw [conf_shift, conf_shift, add_right_comm]
  rfl

/-- **The law is invariant under shifts of the time.** -/
theorem eventWeight_kernelLaw_shift (s : V → X → X → ℝ) (W : (V → X) → ℝ)
    (Q : (V → X) → (V → X) → Prop) (t₀ t : ZMod (2 * ℓ * r)) :
    eventWeight (kernelLaw s W) {g : V × ZMod (2 * ℓ * r) → X | Q (conf g t₀) (conf g t)} =
      eventWeight (kernelLaw s W) {g | Q (conf g 0) (conf g (t - t₀))} := by
  classical
  rw [eventWeight, eventWeight]
  refine Fintype.sum_equiv (shift t₀) _ _ fun g ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, conf_shift, kernelLaw_shift, zero_add,
    sub_add_cancel]

omit [Fintype V] [Fintype X] in
/-- One event at two times. -/
theorem eventWeight_and_not [Fintype V] [Fintype X] (ρ : (V × ZMod (2 * ℓ * r) → X) → ℝ)
    (Q : (V → X) → Prop) (t : ZMod (2 * ℓ * r)) :
    eventWeight ρ {g : V × ZMod (2 * ℓ * r) → X | Q (conf g 0) ∧ ¬ Q (conf g t)} =
      eventWeight ρ {g : V × ZMod (2 * ℓ * r) → X | Q (conf g 0)} -
        eventWeight ρ {g : V × ZMod (2 * ℓ * r) → X | Q (conf g 0) ∧ Q (conf g t)} := by
  classical
  rw [eventWeight, eventWeight, eventWeight, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases h1 : Q (conf g 0) <;> by_cases h2 : Q (conf g t) <;> simp [h1, h2]

/-- **From the beginnings of the slabs to all times**, for a family of events. -/
theorem kernel_event_not_le_two {ι : Type*} {C : ℝ} (hs0 : ∀ e a b, 0 ≤ s e a b)
    (hs : IsPosRate s) (hW : ∀ h, 0 < W h) (Q : ι → (V → X) → Prop)
    (h : ∀ (i i' : ι) (n n' : ZMod (2 * ℓ)),
      eventWeight (kernelLaw s W) {g : V × ZMod (2 * ℓ * r) → X |
        Q i (conf g (slabStart ℓ r n)) ∧ ¬ Q i' (conf g (slabStart ℓ r n'))} ≤ C)
    (i i' : ι) (t t' : ZMod (2 * ℓ * r)) :
    eventWeight (kernelLaw s W) {g : V × ZMod (2 * ℓ * r) → X |
      Q i (conf g t) ∧ ¬ Q i' (conf g t')} ≤ 2 * C := by
  classical
  have hρ : ∀ g : V × ZMod (2 * ℓ * r) → X, 0 ≤ kernelLaw s W g := kernelLaw_nonneg hs0 hW
  rw [eventWeight_kernelLaw_shift s W (fun h h' ↦ Q i h ∧ ¬ Q i' h') t t']
  obtain ⟨n, j, hj, hn⟩ := exists_slab (t' - t)
  rw [hn]
  have h1 := h i i' 0 n
  simp only [map_zero] at h1
  -- one event within a slab
  have h2 : eventWeight (kernelLaw s W) {g : V × ZMod (2 * ℓ * r) → X |
      Q i' (conf g (slabStart ℓ r n)) ∧ ¬ Q i' (conf g (slabStart ℓ r n + (j : ℕ)))} ≤ C := by
    rw [eventWeight_kernelLaw_shift s W (fun h h' ↦ Q i' h ∧ ¬ Q i' h'), add_sub_cancel_left,
      eventWeight_and_not]
    have h3 := h i' i' 0 1
    simp only [map_zero, slabStart_one] at h3
    rw [eventWeight_and_not] at h3
    have h4 := kernel_event_two_le (ℓ := ℓ) (r := r) hs hW (Q i') hj.le
    have h5 : ∀ t : ZMod (2 * ℓ * r), eventWeight (kernelLaw s W)
        {g : V × ZMod (2 * ℓ * r) → X | Q i' (conf g 0) ∧ Q i' (conf g t)} =
          ∑ g : V × ZMod (2 * ℓ * r) → X, kernelLaw s W g *
            (if Q i' (conf g 0) ∧ Q i' (conf g t) then 1 else 0) := fun t ↦ by
      rw [eventWeight]
      refine sum_congr rfl fun g _ ↦ ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
    rw [h5] at h3 ⊢
    linarith
  calc _ ≤ eventWeight (kernelLaw s W)
        ({g : V × ZMod (2 * ℓ * r) → X | Q i (conf g 0) ∧ ¬ Q i' (conf g (slabStart ℓ r n))} ∪
          {g | Q i' (conf g (slabStart ℓ r n)) ∧
            ¬ Q i' (conf g (slabStart ℓ r n + (j : ℕ)))}) := by
        refine eventWeight_mono hρ fun g hg ↦ ?_
        by_cases h3 : Q i' (conf g (slabStart ℓ r n))
        · exact .inr ⟨h3, hg.2⟩
        · exact .inl ⟨hg.1, h3⟩
    _ ≤ _ := (eventWeight_union_le hρ _ _).trans (by linarith)

/-! ### The rate of the total weight -/

/-- The total weight of the histories as a trace. -/
theorem sum_kernelLaw_eq_trace (hW : ∀ h, 0 < W h) (s : V → X → X → ℝ) :
    ∑ g : V × ZMod (2 * ℓ * r) → X, kernelLaw s W g = (symKernel s W ^ (2 * ℓ * r)).trace := by
  have hR : 1 < 2 * ℓ * r := by
    have h1 := NeZero.pos ℓ
    have h2 := NeZero.pos r
    nlinarith
  have h1 := sum_kernelLaw_two (ℓ := ℓ) (r := r) hW s (fun _ ↦ 1) (fun _ ↦ 1) one_pos hR
  have h3 : (Matrix.diagonal fun _ : V → X ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
  rw [h3, Matrix.one_mul, Matrix.mul_one, ← pow_add, Nat.add_sub_cancel' hR.le] at h1
  rw [← h1]
  simp

/-- The matrix of a step is a step of the operator `Σ_e a e K_e + U`. -/
theorem symKernel_mulVec {a : V → ℝ} {K : V → X → X → ℝ} {U : (V → X) → ℝ} {t : ℝ}
    (φ : (V → X) → ℝ) (h : V → X) :
    (symKernel (fun e x y ↦ t * (a e * K e x y)) fun h ↦ Real.exp (t * U h)).mulVec
      (fun h' ↦ (√(Real.exp (t * U h')))⁻¹ * φ h') h =
        (√(Real.exp (t * U h)))⁻¹ * KernelRates.step a K U t φ h := by
  have hs : ∀ h, √(Real.exp (t * U h)) ≠ 0 := fun h ↦ (Real.sqrt_pos.2 (Real.exp_pos _)).ne'
  have h1 : Real.exp (t * U h) = √(Real.exp (t * U h)) * √(Real.exp (t * U h)) :=
    (Real.mul_self_sqrt (Real.exp_pos _).le).symm
  have h3 : ∀ y, (√(Real.exp (t * U h)))⁻¹ * (Real.exp (t * U h) * y) =
      √(Real.exp (t * U h)) * y := fun y ↦ by
    rw [← mul_assoc, (inv_mul_eq_iff_eq_mul₀ (hs h)).2 h1]
  rw [KernelRates.step, h3, Matrix.mulVec, dotProduct, mul_sum]
  refine sum_congr rfl fun h' _ ↦ ?_
  rw [symKernel, Matrix.mul_diagonal, Matrix.diagonal_mul, kernelMatrix, Matrix.of_apply]
  have h2 := hs h'
  field_simp

/-- **The rate of the total weight at a fixed size**, for short steps. -/
theorem eventually_log_sum_kernel [Nonempty X] {a : V → ℝ} (ha : ∀ e, 0 ≤ a e)
    {K : V → X → X → ℝ} (hK0 : ∀ e x y, 0 ≤ K e x y) (hK : ∀ e x y, K e x y = K e y x)
    (hK1 : ∀ e x, ∑ y, K e x y = 1) {U : (V → X) → ℝ}
    {l ε : ℝ} {φ : (V → X) → ℝ} (hφ : KernelRates.IsTop a K U l φ) (hε : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, ∀ [NeZero r], |Real.log (∑ g : V × ZMod (2 * ℓ * r) → X,
      kernelLaw (fun e x y ↦ (r : ℝ)⁻¹ * (a e * K e x y))
        (fun h ↦ Real.exp ((r : ℝ)⁻¹ * U h)) g) - 2 * ℓ * l| ≤
          ε + Real.log (Fintype.card (V → X)) := by
  have hℓ : (0 : ℝ) < ℓ := Nat.cast_pos.2 (NeZero.pos ℓ)
  set ε' := ε / (2 * ℓ) with hε'
  have h0 : 0 < ε' := by positivity
  have hinv := tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 := hinv.eventually (KernelRates.eventually_step hφ h0)
  filter_upwards [h1, eventually_gt_atTop 0,
    hinv.eventually (eventually_isPosRate ha hK0 hK hK1)] with r h2 hr hpos _
  simp only [comp_apply] at h2 hpos
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.2 hr
  set t := (r : ℝ)⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hr0
  have hz : ∀ e x y, 0 ≤ t * (a e * K e x y) := fun e x y ↦
    mul_nonneg ht0.le (mul_nonneg (ha e) (hK0 e x y))
  have hW : ∀ h, 0 < Real.exp (t * U h) := fun h ↦ Real.exp_pos _
  rw [sum_kernelLaw_eq_trace hW]
  set S := symKernel (fun e x y ↦ t * (a e * K e x y)) fun h ↦ Real.exp (t * U h) with hS
  set Φ : (V → X) → ℝ := fun h' ↦ (√(Real.exp (t * U h')))⁻¹ * φ h' with hΦ
  have hsq : ∀ h, 0 < (√(Real.exp (t * U h)))⁻¹ := fun h ↦ inv_pos.2 (Real.sqrt_pos.2 (hW h))
  have hΦ0 : ∀ h, 0 < Φ h := fun h ↦ mul_pos (hsq h) (hφ.pos h)
  have hc : (0 : ℝ) < Fintype.card (V → X) := Nat.cast_pos.2 Fintype.card_pos
  have hexp : ∀ y : ℝ, Real.exp (t * y) ^ (2 * ℓ * r) = Real.exp (2 * ℓ * y) := fun y ↦ by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    rw [ht]
    field_simp
  have h3 := PositiveEigenvector.trace_pow_le (S := S) (Φ := Φ)
    (ρ := Real.exp (t * (l + ε'))) (symKernel_nonneg hz _) hΦ0 (Real.exp_pos _).le
    (fun h ↦ by
      rw [hΦ, hS, symKernel_mulVec, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h2 h).2 (hsq h).le) (2 * ℓ * r)
  have h4 := PositiveEigenvector.le_trace_pow (S := S) (Φ := Φ)
    (ρ := Real.exp (t * (l - ε'))) (symKernel_nonneg hz _) (symKernel_posSemidef hpos _)
    hΦ0 (Real.exp_pos _).le
    (fun h ↦ by
      rw [hΦ, hS, symKernel_mulVec, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h2 h).1 (hsq h).le) (2 * ℓ * r)
  rw [hexp] at h3 h4
  have htr : 0 < (S ^ (2 * ℓ * r)).trace :=
    (mul_pos_iff_of_pos_left hc).1 ((Real.exp_pos _).trans_le h4)
  have h5 := Real.log_le_log htr h3
  have h6 := Real.log_le_log (Real.exp_pos _) h4
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at h5
  rw [Real.log_mul hc.ne' htr.ne', Real.log_exp] at h6
  have h7 : 2 * ℓ * ε' = ε := by rw [hε']; field_simp
  rw [abs_le]
  constructor <;> nlinarith

end LGT.CircleLaw

end
