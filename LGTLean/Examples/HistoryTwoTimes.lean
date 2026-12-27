/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.HistoryCoexistence
import LGTLean.Net.TwoTimes
import Mathlib.Algebra.Order.Star.Real

/-!
# The density of the flat plaquettes is nearly zero or nearly one

The closed histories of `LGTLean/Examples/HistoryChessboard.lean`, for a finite group `G` of large
order, abelian or not.

* `LGT.HistoryCells.sum_flat_two_le`: the correlation of one plaquette at two times decreases with
  their distance, up to a slab. The matrix of a step is similar to a positive semidefinite one
  (`LGT.HistoryCells.symStep_posSemidef`), and `LGT.TwoTimes.trace_le` applies.
* `LGT.HistoryCells.flat_excited_le_two`: so a flat plaquette and an excited one, at **any** two
  steps in time, have together at most twice the weight that is possible at the beginnings of slabs.
* `LGT.HistoryCells.sum_density_le_of_large`: **the density `y` of the flat plaquettes in space and
  time satisfies `⟨y (1 - y)⟩ ≤ C u`, `u` a small power of `|G|⁻¹`, uniformly in the size of the
  torus, in the magnetic coupling above a bound, and in the number of the steps.** So `y` is nearly
  zero or nearly one.

This is the hypothesis of `LGT.PressureJump.exists_jump` for the partition functions in discrete
time. No limit of small steps is taken here.
-/

open Finset Function

noncomputable section

namespace LGT.HistoryCells

open GroupElement

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {ℓ r : ℕ} [NeZero ℓ] [NeZero r]

/-- The configurations of the links in space. -/
abbrev Conf (G : Type*) (ℓ : ℕ) : Type _ := (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool → G

/-! ### The matrix of a step -/

/-- The factor of the links for one step. -/
def linkMatrix (G : Type*) [DecidableEq G] (ℓ : ℕ) [NeZero ℓ] (x : ℝ) :
    Matrix (Conf G ℓ) (Conf G ℓ) ℝ :=
  Matrix.of fun h h' ↦ ∏ e, (x + if h' e = h e then 1 else 0)

theorem linkMatrix_mul (x y : ℝ) : linkMatrix G ℓ x * linkMatrix G ℓ y =
    linkMatrix G ℓ (x + y + Fintype.card G * x * y) := by
  ext h h'
  rw [Matrix.mul_apply]
  simp only [linkMatrix, Matrix.of_apply, ← prod_mul_distrib]
  have h1 := (prod_univ_sum (fun _ : (ZMod (2 * ℓ) × ZMod (2 * ℓ)) × Bool ↦ (univ : Finset G))
    fun e a ↦ (x + if a = h e then 1 else 0) * (y + if h' e = a then 1 else 0)).symm
  rw [Fintype.piFinset_univ] at h1
  rw [h1]
  refine prod_congr rfl fun e _ ↦ ?_
  simp only [add_mul, mul_add, sum_add_distrib, ite_mul, one_mul, zero_mul, mul_ite, mul_one,
    mul_zero, sum_ite_eq', sum_ite_eq, sum_const, card_univ, nsmul_eq_mul, mem_univ, ite_true]
  ring

theorem linkMatrix_isHermitian (x : ℝ) : (linkMatrix G ℓ x).IsHermitian := by
  ext h h'
  rw [Matrix.conjTranspose_apply, star_trivial]
  exact prod_congr rfl fun e _ ↦ by simp only [@eq_comm G (h e)]

theorem linkMatrix_posSemidef {x : ℝ} (hx : 0 ≤ x) : (linkMatrix G ℓ x).PosSemidef := by
  set q : ℝ := (Fintype.card G : ℝ) with hq
  have hq0 : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  set y := (√(1 + q * x) - 1) / q with hy
  have h1 : y + y + q * y * y = x := by
    have h2 : √(1 + q * x) ^ 2 = 1 + q * x := Real.sq_sqrt (by positivity)
    rw [hy]
    field_simp
    linear_combination h2
  rw [← h1, ← linkMatrix_mul]
  have h2 := Matrix.posSemidef_conjTranspose_mul_self (linkMatrix G ℓ y)
  rwa [(linkMatrix_isHermitian y).eq] at h2

open scoped Classical in
/-- The number of the flat plaquettes. -/
def flatCount (h : Conf G ℓ) : ℕ := #(univ.filter fun p ↦ Flat p h)

/-- The matrix of a step. -/
def stepMatrix (G : Type*) [Group G] [Fintype G] [DecidableEq G] (ℓ : ℕ) [NeZero ℓ]
    (x w : ℝ) :
    Matrix (Conf G ℓ) (Conf G ℓ) ℝ :=
  Matrix.diagonal (fun h : Conf G ℓ ↦ w ^ (4 * flatCount h)) * linkMatrix G ℓ x

/-- The symmetric matrix of a step. -/
def symStep (G : Type*) [Group G] [Fintype G] [DecidableEq G] (ℓ : ℕ) [NeZero ℓ]
    (x w : ℝ) :
    Matrix (Conf G ℓ) (Conf G ℓ) ℝ :=
  Matrix.diagonal (fun h : Conf G ℓ ↦ w ^ (2 * flatCount h)) * linkMatrix G ℓ x *
    Matrix.diagonal fun h : Conf G ℓ ↦ w ^ (2 * flatCount h)

theorem symStep_posSemidef {x : ℝ} (hx : 0 ≤ x) (w : ℝ) : (symStep G ℓ x w).PosSemidef := by
  have h1 := (linkMatrix_posSemidef (G := G) (ℓ := ℓ) hx).mul_mul_conjTranspose_same
    (Matrix.diagonal fun h : Conf G ℓ ↦ w ^ (2 * flatCount h))
  rwa [Matrix.diagonal_conjTranspose, star_trivial] at h1

theorem stepMatrix_pow_mul (x w : ℝ) (m : ℕ) :
    stepMatrix G ℓ x w ^ m * Matrix.diagonal (fun h : Conf G ℓ ↦ w ^ (2 * flatCount h)) =
      Matrix.diagonal (fun h : Conf G ℓ ↦ w ^ (2 * flatCount h)) * symStep G ℓ x w ^ m := by
  set β : Matrix (Conf G ℓ) (Conf G ℓ) ℝ :=
    Matrix.diagonal fun h : Conf G ℓ ↦ w ^ (2 * flatCount h) with hβ
  have h1 : stepMatrix G ℓ x w * β = β * symStep G ℓ x w := by
    have h2 : (Matrix.diagonal fun h : Conf G ℓ ↦ w ^ (4 * flatCount h)) = β * β := by
      rw [hβ, Matrix.diagonal_mul_diagonal]
      congr 1
      funext h
      rw [← pow_add]
      ring_nf
    simp only [stepMatrix, symStep, h2, ← hβ, Matrix.mul_assoc]
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', Matrix.mul_assoc, ih, ← Matrix.mul_assoc, h1, Matrix.mul_assoc,
      ← pow_succ']

/-- The trace with two diagonal matrices, by the symmetric matrix. -/
theorem trace_stepMatrix_eq {w : ℝ} (hw : 0 < w) (x : ℝ) (f f' : Conf G ℓ → ℝ) (m k : ℕ) :
    (Matrix.diagonal f * stepMatrix G ℓ x w ^ m * Matrix.diagonal f' *
      stepMatrix G ℓ x w ^ k).trace =
    (Matrix.diagonal f * symStep G ℓ x w ^ m * Matrix.diagonal f' * symStep G ℓ x w ^ k).trace := by
  set β : Matrix (Conf G ℓ) (Conf G ℓ) ℝ :=
    Matrix.diagonal fun h : Conf G ℓ ↦ w ^ (2 * flatCount h) with hβ
  set γ : Matrix (Conf G ℓ) (Conf G ℓ) ℝ := Matrix.diagonal fun h : Conf G ℓ ↦
    (w ^ (2 * flatCount h))⁻¹ with hγ
  have h1 : β * γ = 1 := by
    rw [hβ, hγ, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext h
    exact mul_inv_cancel₀ (pow_pos hw _).ne'
  have h2 : γ * β = 1 := by rw [← h1, hβ, hγ, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]; congr 1; funext h; exact mul_comm _ _
  have h3 : ∀ m, stepMatrix G ℓ x w ^ m = β * symStep G ℓ x w ^ m * γ := fun m ↦ by
    rw [← stepMatrix_pow_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  have h4 : ∀ f : Conf G ℓ → ℝ, γ * Matrix.diagonal f * β = Matrix.diagonal f := fun f ↦ by
    have h5 : γ * Matrix.diagonal f = Matrix.diagonal f * γ := by
      rw [hγ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext h
      exact mul_comm _ _
    rw [h5, Matrix.mul_assoc, h2, Matrix.mul_one]
  rw [h3, h3]
  calc _ = (Matrix.diagonal f * β * symStep G ℓ x w ^ m * (γ * Matrix.diagonal f' * β) *
        symStep G ℓ x w ^ k * γ).trace := by simp only [Matrix.mul_assoc]
    _ = ((γ * Matrix.diagonal f * β) * symStep G ℓ x w ^ m * Matrix.diagonal f' *
        symStep G ℓ x w ^ k).trace := by
        rw [h4, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h4]

/-! ### Histories as paths of configurations -/

/-- The histories as closed paths of configurations. -/
def pathEquiv : (Site ℓ r → G) ≃ (ZMod (2 * ℓ * r) → Conf G ℓ) where
  toFun g t := conf g t
  invFun h i := h i.2 i.1
  left_inv _ := rfl
  right_inv _ := rfl

theorem circleWeight_eq_prod (x w : ℝ) (g : Site ℓ r → G) : circleWeight x w g =
    ∏ t, stepMatrix G ℓ x w (conf g t) (conf g (t + 1)) := by
  rw [circleWeight]
  refine prod_congr rfl fun t _ ↦ ?_
  rw [stepMatrix, Matrix.diagonal_mul, mul_comm]
  rfl

/-- **The correlation of two functions at two times.** -/
theorem sum_circleWeight_two {w : ℝ} (hw : 0 < w) (x : ℝ) (f f' : Conf G ℓ → ℝ) {m : ℕ}
    (hm0 : 0 < m) (hm : m < 2 * ℓ * r) :
    ∑ g : Site ℓ r → G, circleWeight x w g * (f (conf g 0) * f' (conf g (m : ZMod (2 * ℓ * r)))) =
      (Matrix.diagonal f * symStep G ℓ x w ^ m * Matrix.diagonal f' *
        symStep G ℓ x w ^ (2 * ℓ * r - m)).trace := by
  rw [← trace_stepMatrix_eq hw, ← TwoTimes.sum_circle_eq_trace _ _ _ hm0 hm]
  refine Fintype.sum_equiv pathEquiv _ _ fun g ↦ ?_
  rw [circleWeight_eq_prod, mul_comm]
  rfl

theorem r_lt : r < 2 * ℓ * r := by
  have h1 := NeZero.pos ℓ
  have h2 := NeZero.pos r
  nlinarith

theorem two_r_le : 2 * r ≤ 2 * ℓ * r := Nat.mul_le_mul_right r (by have := NeZero.pos ℓ; omega)

open scoped Classical in
/-- **The correlation of one plaquette at two times decreases with the time.** -/
theorem sum_flat_two_le {x w : ℝ} (hx : 0 ≤ x) (hw : 0 < w) (p : ZMod (2 * ℓ) × ZMod (2 * ℓ))
    {m : ℕ} (hm : m ≤ r) :
    ∑ g : Site ℓ r → G, circleWeight x w g * (if Flat p (conf g 0) ∧
        Flat p (conf g (r : ZMod (2 * ℓ * r))) then 1 else 0) ≤
      ∑ g : Site ℓ r → G, circleWeight x w g * (if Flat p (conf g 0) ∧
        Flat p (conf g (m : ZMod (2 * ℓ * r))) then 1 else 0) := by
  set f : Conf G ℓ → ℝ := fun h ↦ if Flat p h then 1 else 0 with hf
  have hff : ∀ h h' : Conf G ℓ, (if Flat p h ∧ Flat p h' then (1 : ℝ) else 0) = f h * f h' :=
    fun h h' ↦ by
      by_cases h1 : Flat p h <;> by_cases h2 : Flat p h' <;> simp [hf, h1, h2]
  have hr0 : 0 < r := NeZero.pos r
  have hrR := r_lt (ℓ := ℓ) (r := r)
  have hR := two_r_le (ℓ := ℓ) (r := r)
  simp only [hff]
  have hQ : (Matrix.diagonal f).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose, star_trivial]
  have h1 := TwoTimes.trace_le (symStep_posSemidef (G := G) (ℓ := ℓ) hx w) hQ hm
    (R := 2 * ℓ * r) (by omega)
  rw [sum_circleWeight_two hw x f f hr0 hrR]
  refine h1.trans (le_of_eq ?_)
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · -- the same time
    have h2 := sum_circleWeight_two (G := G) (ℓ := ℓ) (r := r) hw x f (fun _ ↦ 1) (m := 1)
      one_pos (by omega)
    have h3 : (Matrix.diagonal fun _ : Conf G ℓ ↦ (1 : ℝ)) = 1 := Matrix.diagonal_one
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
  · exact (sum_circleWeight_two hw x f f hm0 (hm.trans_lt hrR)).symm

/-- The histories shifted in time. -/
def shift (s : ZMod (2 * ℓ * r)) : (Site ℓ r → G) ≃ (Site ℓ r → G) where
  toFun g i := g (i.1, i.2 + s)
  invFun g i := g (i.1, i.2 - s)
  left_inv g := by simp
  right_inv g := by simp

theorem conf_shift (s t : ZMod (2 * ℓ * r)) (g : Site ℓ r → G) :
    conf (shift s g) t = conf g (t + s) := rfl

theorem circleWeight_shift (x w : ℝ) (s : ZMod (2 * ℓ * r)) (g : Site ℓ r → G) :
    circleWeight x w (shift s g) = circleWeight x w g := by
  rw [circleWeight_eq_prod, circleWeight_eq_prod]
  refine Fintype.prod_equiv (Equiv.addRight s) _ _ fun t ↦ ?_
  rw [conf_shift, conf_shift, add_right_comm]
  rfl

/-- **The law is invariant under shifts of the time.** -/
theorem eventWeight_shift (x w : ℝ) (Q : Conf G ℓ → Conf G ℓ → Prop) (s t : ZMod (2 * ℓ * r)) :
    eventWeight (circleWeight (G := G) x w) {g | Q (conf g s) (conf g t)} =
      eventWeight (circleWeight (G := G) x w) {g | Q (conf g 0) (conf g (t - s))} := by
  classical
  rw [eventWeight, eventWeight]
  refine Fintype.sum_equiv (shift s) _ _ fun g ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, conf_shift, circleWeight_shift, zero_add,
    sub_add_cancel]

theorem exists_slab (t : ZMod (2 * ℓ * r)) :
    ∃ (n : ZMod (2 * ℓ)) (j : ℕ), j < r ∧ t = slabStart ℓ r n + (j : ℕ) := by
  refine ⟨((t.val / r : ℕ) : ZMod (2 * ℓ)), t.val % r, Nat.mod_lt _ (NeZero.pos r), ?_⟩
  have h1 := congrArg (Nat.cast : ℕ → ZMod (2 * ℓ * r)) (Nat.div_add_mod' t.val r)
  rw [ZMod.natCast_zmod_val] at h1
  rw [slabStart_natCast, ← Nat.cast_mul, ← Nat.cast_add]
  exact h1.symm

theorem slice_zero (g : Site ℓ r → G) (n : ZMod (2 * ℓ)) :
    slice g n 0 = conf g (slabStart ℓ r n) := by
  funext e
  simp [slice, conf]

/-- The events for one plaquette at two times. -/
theorem eventWeight_flat_not (x w : ℝ) (p : ZMod (2 * ℓ) × ZMod (2 * ℓ)) (t : ZMod (2 * ℓ * r)) :
    eventWeight (circleWeight (G := G) (ℓ := ℓ) (r := r) x w)
        {g | Flat p (conf g 0) ∧ ¬ Flat p (conf g t)} =
      eventWeight (circleWeight (G := G) (ℓ := ℓ) (r := r) x w) {g | Flat p (conf g 0)} -
        eventWeight (circleWeight (G := G) (ℓ := ℓ) (r := r) x w)
          {g | Flat p (conf g 0) ∧ Flat p (conf g t)} := by
  classical
  rw [eventWeight, eventWeight, eventWeight, ← sum_sub_distrib]
  refine sum_congr rfl fun g _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  by_cases h1 : Flat p (conf g 0) <;> by_cases h2 : Flat p (conf g t) <;> simp [h1, h2]

/-- **A flat and an excited plaquette at any two times**: twice the bound for the beginnings of the
slabs. -/
theorem flat_excited_le_two {x w K : ℝ} (hx : 0 ≤ x) (hw : 0 < w)
    (h : ∀ (p p' : ZMod (2 * ℓ) × ZMod (2 * ℓ)) (n n' : ZMod (2 * ℓ)),
      eventWeight (circleWeight (G := G) (ℓ := ℓ) (r := r) x w)
        {g | Flat p (slice g n 0) ∧ ¬ Flat p' (slice g n' 0)} ≤ K)
    (p p' : ZMod (2 * ℓ) × ZMod (2 * ℓ)) (s s' : ZMod (2 * ℓ * r)) :
    eventWeight (circleWeight (G := G) (ℓ := ℓ) (r := r) x w)
      {g | Flat p (conf g s) ∧ ¬ Flat p' (conf g s')} ≤ 2 * K := by
  classical
  have hρ : ∀ g : Site ℓ r → G, 0 ≤ circleWeight x w g := circleWeight_nonneg hx hw.le
  rw [eventWeight_shift x w (fun h h' ↦ Flat p h ∧ ¬ Flat p' h') s s']
  obtain ⟨n, j, hj, hn⟩ := exists_slab (s' - s)
  rw [hn]
  have h1 := h p p' 0 n
  simp only [slice_zero, map_zero] at h1
  -- one plaquette within a slab
  have h2 : eventWeight (circleWeight (G := G) (ℓ := ℓ) (r := r) x w)
      {g | Flat p' (conf g (slabStart ℓ r n)) ∧ ¬ Flat p' (conf g (slabStart ℓ r n + (j : ℕ)))} ≤
        K := by
    rw [eventWeight_shift x w (fun h h' ↦ Flat p' h ∧ ¬ Flat p' h'), add_sub_cancel_left,
      eventWeight_flat_not]
    have h3 := h p' p' 0 1
    simp only [slice_zero, map_zero, slabStart_one] at h3
    rw [eventWeight_flat_not] at h3
    have h4 := sum_flat_two_le (G := G) (ℓ := ℓ) (r := r) hx hw p' hj.le
    have h5 : ∀ t : ZMod (2 * ℓ * r), eventWeight (circleWeight (G := G) x w)
        {g | Flat p' (conf g 0) ∧ Flat p' (conf g t)} = ∑ g : Site ℓ r → G, circleWeight x w g *
          (if Flat p' (conf g 0) ∧ Flat p' (conf g t) then 1 else 0) := fun t ↦ by
      rw [eventWeight]
      refine sum_congr rfl fun g _ ↦ ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero]
    rw [h5] at h3 ⊢
    linarith
  calc _ ≤ eventWeight (circleWeight (G := G) (ℓ := ℓ) (r := r) x w)
        ({g | Flat p (conf g 0) ∧ ¬ Flat p' (conf g (slabStart ℓ r n))} ∪
          {g | Flat p' (conf g (slabStart ℓ r n)) ∧
            ¬ Flat p' (conf g (slabStart ℓ r n + (j : ℕ)))}) := by
        refine eventWeight_mono hρ fun g hg ↦ ?_
        by_cases h3 : Flat p' (conf g (slabStart ℓ r n))
        · exact .inr ⟨h3, hg.2⟩
        · exact .inl ⟨hg.1, h3⟩
    _ ≤ _ := (eventWeight_union_le hρ _ _).trans (by linarith)

/-! ### The density -/

/-- The density of the flat plaquettes in space and time. -/
def flatDensity (g : Site ℓ r → G) : ℝ :=
  (∑ t : ZMod (2 * ℓ * r), (flatCount (conf g t) : ℝ)) /
    Fintype.card (ZMod (2 * ℓ * r) × (ZMod (2 * ℓ) × ZMod (2 * ℓ)))

theorem flatDensity_mem (g : Site ℓ r → G) : flatDensity g ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  refine ⟨by unfold flatDensity; positivity, div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)⟩
  have h1 : ∀ t : ZMod (2 * ℓ * r), (flatCount (conf g t) : ℝ) ≤
      Fintype.card (ZMod (2 * ℓ) × ZMod (2 * ℓ)) := fun t ↦ by
    exact_mod_cast card_le_univ _
  refine (sum_le_sum fun t _ ↦ h1 t).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod (ZMod (2 * ℓ * r))]
  push_cast
  rfl

/-- **The density is nearly zero or nearly one.** -/
theorem sum_density_le {x w K : ℝ}
    (h : ∀ (p p' : ZMod (2 * ℓ) × ZMod (2 * ℓ)) (s s' : ZMod (2 * ℓ * r)),
      eventWeight (circleWeight (G := G) (ℓ := ℓ) (r := r) x w)
        {g | Flat p (conf g s) ∧ ¬ Flat p' (conf g s')} ≤ K) :
    ∑ g : Site ℓ r → G, circleWeight x w g * (flatDensity g * (1 - flatDensity g)) ≤ K := by
  classical
  set B := ZMod (2 * ℓ * r) × (ZMod (2 * ℓ) × ZMod (2 * ℓ)) with hB
  set n : ℝ := (Fintype.card B : ℝ) with hn
  have hn0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  set f : (Site ℓ r → G) → B → ℝ := fun g b ↦ if Flat b.2 (conf g b.1) then 1 else 0 with hf
  have h1 : ∀ g, flatDensity g = (∑ b, f g b) / n := fun g ↦ by
    rw [flatDensity, Fintype.sum_prod_type]
    congr 1
    refine sum_congr rfl fun t _ ↦ ?_
    rw [flatCount]
    simp [hf]
  have h2 : ∀ g, 1 - flatDensity g = (∑ b, (1 - f g b)) / n := fun g ↦ by
    rw [h1, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← hn, sub_div,
      div_self hn0.ne']
  have h3 : ∑ g : Site ℓ r → G, circleWeight x w g * (flatDensity g * (1 - flatDensity g)) =
      (∑ b, ∑ b', ∑ g : Site ℓ r → G, circleWeight x w g * (f g b * (1 - f g b'))) / n ^ 2 := by
    rw [eq_div_iff (by positivity), sum_mul]
    have h4 : ∀ g : Site ℓ r → G, circleWeight x w g * (flatDensity g * (1 - flatDensity g)) *
        n ^ 2 = ∑ b, ∑ b', circleWeight x w g * (f g b * (1 - f g b')) := fun g ↦ by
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
        by_cases h5 : Flat b.2 (conf g b.1) <;> by_cases h6 : Flat b'.2 (conf g b'.1) <;>
          simp [h5, h6]
    _ = _ := by
        simp only [sum_const, card_univ, nsmul_eq_mul, ← hn]
        ring

/-- **The density of the flat plaquettes is nearly zero or nearly one** for a gauge group of large
order. Let `t ^ 224 = |G|` be large, `L = 2 ℓ ≥ 464`, the electric coupling of a slab `4 log |G|`,
and the magnetic one `4 β ≥ 4 log |G|`. If `24 / t ≤ u ^ 4` and `32 e u ≤ 1`, then
`⟨y (1 - y)⟩ ≤ 2 (768 e + 2) u` for the density `y`, uniformly in `L`, `β` and the number `r` of
the steps in a slab. -/
theorem sum_density_le_of_large {t β u : ℝ} (ht : 1 ≤ t) (hq : t ^ 224 = Fintype.card G)
    (hlog : 4928 * Real.log (t ^ 4) ≤ t ^ 4) (hℓ : 464 ≤ 2 * ℓ)
    (hr : 4 * Real.log (Fintype.card G) ≤ r) (hβ : Real.log (Fintype.card G) ≤ β) (hu0 : 0 ≤ u)
    (hu : 32 * Real.exp 1 * u ≤ 1) (htu : 24 / t ≤ u ^ 4) {x w : ℝ}
    (hx : x = 4 * Real.log (Fintype.card G) / (r * Fintype.card G)) (hw : w = Real.exp (β / r)) :
    ∑ g : Site ℓ r → G, circleWeight x w g * (flatDensity g * (1 - flatDensity g)) ≤
      2 * ((768 * Real.exp 1 + 2) * u * ∑ g : Site ℓ r → G, circleWeight x w g) := by
  classical
  have ht0 : 0 < t := one_pos.trans_le ht
  have hq1 : (1 : ℝ) ≤ Fintype.card G := by rw [← hq]; exact one_le_pow₀ ht
  have hx0 : 0 ≤ x := by
    rw [hx]
    have := Real.log_nonneg hq1
    positivity
  have hw0 : 0 < w := by rw [hw]; exact Real.exp_pos _
  have hz0 : closedSum G r x w (fun _ : Fin 3 → ZMod (2 * ℓ) ↦ false) =
      ∑ g : Site ℓ r → G, circleWeight x w g := by
    rw [closedSum_eq hx0]
    simp
  have hz : 0 < ∑ g : Site ℓ r → G, circleWeight x w g := by
    rw [← hz0]
    refine lt_of_lt_of_le ?_ (le_closedSum_false (G := G) (ℓ := ℓ) (r := r) hx0 (by
      rw [hw]
      exact Real.one_le_exp (div_nonneg ((Real.log_nonneg hq1).trans hβ) (Nat.cast_nonneg _))))
    exact pow_pos (lt_max_of_lt_left (by positivity)) _
  have h1 := closedSum_true_le_pow (G := G) (ℓ := ℓ) (r := r) ht hq hlog hℓ hr hβ
  rw [← hx, ← hw] at h1
  have h2 : ∀ A : Finset (Fin 3 → ZMod (2 * ℓ)), closedSum G r x w (fun b ↦ decide (b ∈ A)) ≤
      (∑ g : Site ℓ r → G, circleWeight x w g) * (u ^ 4) ^ #A := fun A ↦ by
    have h3 := closedSum_le_pow_mul (by positivity) h1 A
    rw [hz0] at h3
    refine h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) htu _) hz.le)
  exact sum_density_le (flat_excited_le_two hx0 hw0
    (flat_excited_le hx0 hw0.le hu0 hu hz h2))

end LGT.HistoryCells

end
