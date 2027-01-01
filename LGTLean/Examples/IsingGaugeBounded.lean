/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingGaugePlane

/-!
# Static charges with a bounded energy in the `ℤ₂` gauge theory at zero temperature

`H = a Σ_e (1 - Θ_e) + β Σ_p (tr U_p + h.c.)`, `a > 0`, `β < 0`, with the Gauss law on the torus
`(ℤ/L)²`. Let `E₀` be the lowest energy without charges and `E_{xy}` that with static charges at
`x ≠ y`.

* **The finite criterion** (`LGT.GroupElement.HasFiniteCriterion`): for infinitely many time steps
  there is a set `S` of points in space and time, in a box with a fixed side in space and a fixed
  time, for which the sum of the correlations of the dual spins from a point of `S` to the links
  that leave `S`, with the couplings of these links, is at most `1/2`.
* If it holds, there is `C` such that `E_{xy} - E₀ ≤ C` for every `L` and all positions of the
  charges (`LGT.GroupElement.HasFiniteCriterion.hasBoundedEnergy`).

*Proof.* The criterion gives exponential decay of the correlations of the dual spins, with rates
that do not depend on the time step (`LGT.Ising.pair_le_prod`). Then the reversed signs on a
straight path cost at most a constant times the time (`LGT.Ising.exp_mul_le_seam`): the coupling in
space is of the order of the time step `ε`, a link of the seam at a distance `n` from the charges
contributes at most `ε e^{-c n}`, and there are `1/ε` of them per unit of time. Charges that are
not on a line are joined by a path with one corner, by the second inequality of Griffiths. Small
tori are treated separately (`LGT.GroupElement.exp_mul_le_signed`).

For the classical gauge theory in three dimensions the corresponding statement, the perimeter law
in the whole deconfined phase, is part of Theorem `thm:LGM_sharp` of arXiv:2509.02850v3; the
argument with random clusters is the one given there, here in the limit of continuous time.
-/

open Finset Filter
open scoped TensorProduct Topology

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

namespace GroupElement

open Ising YangMills

local notation "ℤ₂" => Multiplicative (ZMod 2)

/-! ### The couplings of one time step -/

theorem spaceCoupling_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ spaceCoupling s := by
  have h1 : Real.exp (-(2 * s)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have h2 := Real.exp_pos (-(2 * s))
  exact div_nonneg (by linarith) (by linarith)

theorem spaceCoupling_lt_one (s : ℝ) : spaceCoupling s < 1 := by
  have h2 := Real.exp_pos (-(2 * s))
  rw [spaceCoupling, div_lt_one (by linarith)]
  linarith

theorem timeCoupling_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ timeCoupling r := by
  have h1 := Real.tanh_lt_one r
  have h2 := tanh_nonneg hr
  exact div_nonneg (by linarith) (by linarith)

theorem tanh_pos {r : ℝ} (hr : 0 < r) : 0 < Real.tanh r := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.2 hr) (Real.cosh_pos r)

theorem timeCoupling_lt_one {r : ℝ} (hr : 0 < r) : timeCoupling r < 1 := by
  have h2 := tanh_pos hr
  rw [timeCoupling, div_lt_one (by linarith)]
  linarith

theorem openWeight_spaceCoupling (s : ℝ) :
    openWeight (spaceCoupling s) = Real.exp (2 * s) - 1 := by
  have h2 := Real.exp_pos (-(2 * s))
  have h3 : Real.exp (2 * s) * Real.exp (-(2 * s)) = 1 := by rw [← Real.exp_add]; simp
  have h4 : 1 - spaceCoupling s = 2 * Real.exp (-(2 * s)) / (1 + Real.exp (-(2 * s))) := by
    rw [spaceCoupling]
    field_simp
    ring
  have h5 : (1 + Real.exp (-(2 * s))) ≠ 0 := by positivity
  rw [openWeight, h4, spaceCoupling, div_eq_iff (by positivity)]
  field_simp
  linear_combination -h3

/-- The couplings of the dual spins with the time step `1/(m + 1)`. -/
def stepPlane (a β : ℝ) (m : ℕ) : Option (Fin 2) → ℝ :=
  planeCoupling (a / (m + 1)) (-(2 * β) / (m + 1))

theorem stepPlane_nonneg {a β : ℝ} (ha : 0 ≤ a) (hβ : β ≤ 0) (m : ℕ) (i : Option (Fin 2)) :
    0 ≤ stepPlane a β m i := by
  rcases i with - | i
  · exact timeCoupling_nonneg (div_nonneg (by linarith) (by positivity))
  · exact spaceCoupling_nonneg (by positivity)

theorem stepPlane_lt_one {a β : ℝ} (hβ : β < 0) (m : ℕ) (i : Option (Fin 2)) :
    stepPlane a β m i < 1 := by
  rcases i with - | i
  · exact timeCoupling_lt_one (div_pos (by linarith) (by positivity))
  · exact spaceCoupling_lt_one _

/-- **The finite criterion**: for infinitely many time steps `1/(m + 1)` there is a set of vertices
in a box with sides that do not depend on `m`, `M + 1` in space and the time `R + 1`, for which the
sum of the correlations of the dual spins to the boundary is at most `1/2`. -/
def HasFiniteCriterion (a β : ℝ) : Prop :=
  ∃ M R : ℕ, ∃ᶠ m : ℕ in atTop, ∃ S : Finset (Box (sides (M + 1) ((R + 1) * (m + 1)))),
    Disjoint S (walls _) ∧ ∃ x₀ ∈ S, exitWeight _ (stepPlane a β m) S x₀ ≤ 1 / 2

/-! ### The cost of a straight path -/

/-- The square root of the rate of decay. -/
def halfRate (m : ℕ) : ℝ := Real.exp (-(Real.log 2 / (3 * (m + 1)) / 2))

theorem halfRate_sq (m : ℕ) : halfRate m ^ 2 = Ising.decayRate (Option (Fin 2)) m := by
  rw [halfRate, Ising.decayRate, ← Real.exp_natCast_mul]
  congr 1
  simp only [Fintype.card_option, Fintype.card_fin]
  push_cast
  ring

theorem halfRate_lt_one (m : ℕ) : halfRate m < 1 := by
  have : 0 < Real.log 2 := Real.log_pos one_lt_two
  exact Real.exp_lt_one_iff.2 (neg_lt_zero.2 (by positivity))

theorem two_div_le (m : ℕ) : 2 / (1 - halfRate m) ≤ 2 + 12 / Real.log 2 * (m + 1) := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set y := Real.log 2 / (3 * ((m : ℝ) + 1)) / 2 with hy
  have hy0 : 0 < y := by positivity
  have h1 : halfRate m ≤ 1 / (1 + y) := by
    rw [halfRate, Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp y])
  have h2 : y / (1 + y) ≤ 1 - halfRate m := by
    have h3 : y / (1 + y) = 1 - 1 / (1 + y) := by field_simp; ring
    rw [h3]
    linarith
  have h3 : 0 < y / (1 + y) := by positivity
  refine (div_le_div_of_nonneg_left zero_le_two h3 h2).trans (le_of_eq ?_)
  have h4 : 2 / (y / (1 + y)) = 2 + 2 / y := by field_simp; ring
  rw [h4, hy]
  congr 1
  field_simp
  ring

/-- `e^{2a/(m+1)} - 1 ≤ 2a e^{2a}/(m+1)`. -/
theorem openWeight_step_le {a : ℝ} (ha : 0 ≤ a) (m : ℕ) :
    openWeight (spaceCoupling (a / (m + 1))) ≤ 2 * a * Real.exp (2 * a) / (m + 1) := by
  have hm : (0 : ℝ) < m + 1 := by positivity
  rw [openWeight_spaceCoupling]
  set y := 2 * (a / ((m : ℝ) + 1)) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 2 * a := by
    rw [hy]
    refine mul_le_mul_of_nonneg_left (div_le_self ha ?_) zero_le_two
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h1 : Real.exp y - 1 ≤ y * Real.exp y := by
    have h2 := Real.add_one_le_exp (-y)
    have h3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos y]
  refine h1.trans ?_
  have h2 : y * Real.exp y ≤ y * Real.exp (2 * a) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hy1) hy0
  refine h2.trans (le_of_eq ?_)
  rw [hy]
  ring

theorem erase_erase_some (μ : Fin 2) :
    ((univ : Finset (Option (Fin 2))).erase (some (μ + 1))).erase (some μ) = {none} := by
  revert μ
  decide

/-- **A straight path costs a bounded amount per unit of time**, uniformly in its length, the side
of the torus and the time step. -/
theorem exists_straight_ge {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (M R : ℕ) :
    ∃ (C : ℝ) (m₀ : ℕ), 0 ≤ C ∧ ∀ m, m₀ ≤ m →
      (∃ S : Finset (Box (sides (M + 1) ((R + 1) * (m + 1)))), Disjoint S (walls _) ∧
        ∃ x₀ ∈ S, exitWeight _ (stepPlane a β m) S x₀ ≤ 1 / 2) →
      ∀ (L N : ℕ) [NeZero L] [NeZero N], M + 1 ≤ L → (R + 1) * (m + 1) ≤ N →
        ∀ (μ : Fin 2) (r : ℕ) (x : Box (sides L N)), r + 1 < L →
          Real.exp (-(C / (m + 1) * N)) *
            ∑ σ, Ising.weight (bsrc _) (bdst _) (dirCoupling (sides L N) (stepPlane a β m)) σ ≤
          ∑ σ, coupledWeight (fun e ↦ symmDiff {bsrc _ e} {bdst _ e})
            (fun e ↦ sgnR (seamSign (some μ) (some (μ + 1)) x r e) *
              dirCoupling (sides L N) (stepPlane a β m) e) σ := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := 2 * a * Real.exp (2 * a) with hA
  have hA0 : 0 ≤ A := by positivity
  set Q : ℝ := 2 / (1 - halfRate (M + 1)) with hQ
  have hκ1 := halfRate_lt_one (M + 1)
  have hQ0 : 0 ≤ Q := div_nonneg zero_le_two (by linarith)
  set B : ℝ := 2 + 12 / Real.log 2 * (R + 2) with hB
  have hB0 : 0 ≤ B := by positivity
  set c : ℝ := 48 * A ^ 2 * B * Q ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨4 / (1 - halfRate (M + 1)) * c, ⌈2 * c⌉₊,
    mul_nonneg (div_nonneg (by norm_num) (by linarith)) hc0, fun m hm hS L N _ _ hML hRN μ r x hr ↦
      ?_⟩
  obtain ⟨S, hS, x₀, hx₀, hexit⟩ := hS
  have hk : (0 : ℝ) < m + 1 := by positivity
  set t := stepPlane a β m with ht
  have ht0 := stepPlane_nonneg ha hβ.le m
  have ht1 := stepPlane_lt_one (a := a) hβ m
  set κ : Option (Fin 2) → ℝ := fun i ↦ halfRate (sides (M + 1) ((R + 1) * (m + 1)) i) with hκ
  have hdec : ∀ y z : Box (sides L N), mean (bsrc _) (bdst _) (dirCoupling (sides L N) t)
      (pairSpin y z) ≤ 2 * ∏ i, (κ i ^ torusDist (y i) (z i)) ^ 2 := fun y z ↦ by
    have h1 := pair_le_prod (L := sides L N) ht0 (fun i ↦ (ht1 i).le) (fun i ↦ by
      rcases i with - | i
      · exact hRN
      · exact hML) hS hx₀ hexit y z
    have h2 : (fun σ : Box (sides L N) → ℤˣ ↦ spin {y} σ * spin {z} σ) = pairSpin y z :=
      funext fun σ ↦ by simp [spin, pairSpin]
    rw [h2] at h1
    refine h1.trans_eq (congrArg _ (prod_congr rfl fun i _ ↦ ?_))
    rw [← pow_mul, mul_comm (torusDist _ _) 2, pow_mul, hκ, halfRate_sq]
  have hopen : ∀ i : Fin 2, openWeight (t (some i)) ≤ A / (m + 1) := fun _ ↦
    openWeight_step_le ha m
  have hopen0 : ∀ i, 0 ≤ openWeight (t i) := fun i ↦ openWeight_nonneg (ht0 i) (ht1 i)
  have hnone : 2 / (1 - κ none) ≤ B * (m + 1) := by
    refine (two_div_le _).trans ?_
    change 2 + 12 / Real.log 2 * (((R + 1) * (m + 1) : ℕ) + 1 : ℝ) ≤ _
    have h1 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h2 : (0 : ℝ) ≤ 12 / Real.log 2 := by positivity
    have h3 : (((R + 1) * (m + 1) : ℕ) + 1 : ℝ) ≤ (R + 2) * (m + 1) := by
      push_cast
      nlinarith
    have h4 := mul_le_mul_of_nonneg_left h3 h2
    rw [hB]
    nlinarith
  have hnone0 : 0 ≤ 2 / (1 - κ none) := by
    have h1 : κ none < 1 := halfRate_lt_one _
    exact div_nonneg zero_le_two (by linarith)
  have hprod : ∏ i, 2 / (1 - κ i) = 2 / (1 - κ none) * Q ^ 2 := by
    rw [Fintype.prod_option, Fin.prod_univ_two, sq]
    rfl
  have hX : openWeight (t (some (μ + 1))) * ((openWeight (t (some μ)) +
      openWeight (t (some (μ + 1)))) * (4 * Fintype.card (Option (Fin 2)) *
        (2 * ∏ i, 2 / (1 - κ i)))) ≤ c / (m + 1) := by
    rw [hprod]
    have h1 : openWeight (t (some μ)) + openWeight (t (some (μ + 1))) ≤ 2 * (A / (m + 1)) := by
      linarith [hopen μ, hopen (μ + 1)]
    have h2 : (4 * (Fintype.card (Option (Fin 2)) : ℝ) * (2 * (2 / (1 - κ none) * Q ^ 2))) ≤
        24 * (B * (m + 1) * Q ^ 2) := by
      have h3 : (Fintype.card (Option (Fin 2)) : ℝ) = 3 := by
        simp only [Fintype.card_option, Fintype.card_fin]
        norm_num
      rw [h3]
      have h4 := mul_le_mul_of_nonneg_right hnone (sq_nonneg Q)
      linarith
    calc _ ≤ A / (m + 1) * (2 * (A / (m + 1)) * (24 * (B * (m + 1) * Q ^ 2))) := by
          refine mul_le_mul (hopen _) (mul_le_mul h1 h2 ?_ (by positivity)) ?_ (by positivity)
          · positivity
          · exact mul_nonneg (add_nonneg (hopen0 _) (hopen0 _)) (by positivity)
      _ = _ := by
        rw [hc]
        field_simp
        ring
  have hX1 : c / ((m : ℝ) + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ hk]
    have h1 : 2 * c ≤ m := (Nat.le_ceil _).trans (Nat.cast_le.2 hm)
    linarith
  have hne : ∀ μ : Fin 2, (some μ : Option (Fin 2)) ≠ some (μ + 1) := by decide
  have hmain := exp_mul_le_seam (L := sides L N) (hne μ) (r := r) (by
    change r < L
    omega) (by exact hr) x ht0 ht1 (C := 2) (κ := κ) (κ' := halfRate (M + 1)) zero_le_two
    (fun i ↦ (Real.exp_pos _).le) (fun i ↦ halfRate_lt_one _) le_rfl le_rfl hκ1 hdec hX hX1
  rw [erase_erase_some, prod_singleton] at hmain
  refine le_trans (le_of_eq ?_) hmain
  congr 2
  change -(_ / _ * (N : ℝ)) = -(_ * _ * (N : ℝ))
  ring

/-- Every seam costs at most the sum of its couplings, whatever the correlations are. -/
theorem exp_mul_le_signed {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (m L N : ℕ) [NeZero L] [NeZero N]
    (J : Box (sides L N) × Option (Fin 2) → ℤˣ) (hJ : ∀ v, J (v, none) = 1) :
    Real.exp (-(6 * a * L ^ 2 / (m + 1) * N)) *
      ∑ σ, Ising.weight (bsrc _) (bdst _) (dirCoupling (sides L N) (stepPlane a β m)) σ ≤
    ∑ σ, coupledWeight (fun e ↦ symmDiff {bsrc _ e} {bdst _ e})
      (fun e ↦ sgnR (J e) * dirCoupling (sides L N) (stepPlane a β m) e) σ := by
  have hk : (0 : ℝ) < m + 1 := by positivity
  set s : ℝ := a / (m + 1) with hs
  have hs0 : 0 ≤ s := by positivity
  set q := Real.exp (-(2 * s)) with hq
  have hq0 : 0 < q := Real.exp_pos _
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ht0 := stepPlane_nonneg ha hβ.le m
  have ht1 := stepPlane_lt_one (a := a) hβ m
  have hone : ∀ e σ, q * (1 + dirCoupling (sides L N) (stepPlane a β m) e *
      spin (symmDiff {bsrc _ e} {bdst _ e}) σ) ≤
        1 + sgnR (J e) * dirCoupling (sides L N) (stepPlane a β m) e *
          spin (symmDiff {bsrc _ e} {bdst _ e}) σ := fun ⟨v, i⟩ σ ↦ by
    have h0 := ht0 i
    have h1 := ht1 i
    set z := spin (symmDiff {bsrc _ (v, i)} {bdst _ (v, i)}) σ
    change q * (1 + stepPlane a β m i * z) ≤ 1 + sgnR (J (v, i)) * stepPlane a β m i * z
    have hz : z = 1 ∨ z = -1 := spin_eq _ _
    have hpos : 0 ≤ 1 + stepPlane a β m i * z := by rcases hz with h | h <;> rw [h] <;> linarith
    rcases sgnR_eq (J (v, i)) with h | h
    · rw [h, one_mul]
      exact mul_le_of_le_one_left hpos hq1
    · rcases i with - | i
      · rw [hJ] at h
        exact absurd h (by simp [sgnR]; norm_num)
      · have h2 : stepPlane a β m (some i) * (1 + q) = 1 - q :=
          div_mul_cancel₀ _ (by positivity)
        rw [h]
        set u := stepPlane a β m (some i)
        rcases hz with h3 | h3 <;> rw [h3] <;> nlinarith
  have hcard : (Fintype.card (Box (sides L N) × Option (Fin 2)) : ℝ) = 3 * (L ^ 2 * N) := by
    have h1 : Fintype.card (Box (sides L N)) = N * L ^ 2 := by
      rw [Fintype.card_pi, Fintype.prod_option, Fin.prod_univ_two, sq]
      simp only [ZMod.card]
      rfl
    rw [Fintype.card_prod, h1]
    simp only [Fintype.card_option, Fintype.card_fin]
    push_cast
    ring
  have hexp : Real.exp (-(6 * a * L ^ 2 / (m + 1) * N)) =
      ∏ _e : Box (sides L N) × Option (Fin 2), q := by
    rw [prod_const, card_univ, hq, ← Real.exp_natCast_mul, hcard, hs]
    congr 1
    ring
  rw [hexp, mul_sum]
  refine sum_le_sum fun σ _ ↦ ?_
  rw [Ising.weight, coupledWeight, coupledWeight, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun e _ ↦ mul_nonneg hq0.le ?_) fun e _ ↦ hone e σ
  have h0 := ht0 e.2
  have h1 := ht1 e.2
  change 0 ≤ 1 + stepPlane a β m e.2 * _
  rcases spin_eq (symmDiff {bsrc _ e} {bdst _ e}) σ with h | h <;> rw [h] <;> linarith

/-! ### The energies of two charges -/

/-- The couplings with `(T + 1)(m + 1)` time steps at the inverse temperature `T + 1`. -/
theorem planeCoupling_eq (a β : ℝ) (T m : ℕ) :
    planeCoupling (((T * (m + 1) + m + 1 : ℕ) : ℝ)⁻¹ * (((T : ℝ) + 1) * a))
      (((T * (m + 1) + m + 1 : ℕ) : ℝ)⁻¹ * (2 * -(((T : ℝ) + 1) * β))) = stepPlane a β m := by
  have h1 : ((T * (m + 1) + m + 1 : ℕ) : ℝ) = (T + 1) * (m + 1) := by push_cast; ring
  have h2 : (T : ℝ) + 1 ≠ 0 := by positivity
  have h3 : (m : ℝ) + 1 ≠ 0 := by positivity
  rw [h1, stepPlane]
  congr 1 <;> field_simp

/-- **Two charges on a line**, for the partition functions at the inverse temperature `T + 1`. The
constant `C` does not depend on the torus, the charges and `T`. -/
theorem exists_line_ge {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0) (h : HasFiniteCriterion a β) :
    ∃ (C : ℝ) (R : ℕ), 0 ≤ C ∧ ∀ (L : ℕ) [NeZero L] {x y : Fin 2 → ZMod L} (μ : Fin 2), x ≠ y →
      x (μ + 1) = y (μ + 1) → ∀ {J₀ J : Type} [Fintype J₀] [Fintype J]
        {φ₀ : J₀ → (⨂[ℂ] _ : Fin 2 → ZMod L, ℂ) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))}
        {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
          (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
        IsTorusEnergies L 2 (cyclicCharge 2) (cyclicWeight 2) a β φ₀ ω₀ →
        IsTorusPairEnergies L 2 (cyclicCharge 2) (cyclicWeight 2) a β x y φ ω →
        ∀ T : ℕ, R ≤ T → Real.exp (-(C * (T + 1))) * ∑ i, Real.exp (-((T + 1) * ω₀ i)) ≤
          2 ^ (Fintype.card ((Fin 2 → ZMod L) × Fin 2) + 2 * Fintype.card (PlaneSquare L)) *
            ∑ j, Real.exp (-((T + 1) * ω j)) := by
  obtain ⟨M, R, hfreq⟩ := h
  obtain ⟨C₁, m₀, hC₁, hstr⟩ := exists_straight_ge ha hβ M R
  set L₀ := max (M + 1) 3 with hL₀
  refine ⟨max C₁ (6 * a * L₀ ^ 2), R, le_max_of_le_left hC₁, fun L _ x y μ hxy hline J₀ J _ _
    φ₀ φ ω₀ ω h₀ h₁ T hT ↦ ?_⟩
  set C := max C₁ (6 * a * L₀ ^ 2) with hC
  -- a straight path
  obtain ⟨u, r, hr, hrL, hγ⟩ : ∃ (u : Fin 2 → ZMod L) (r : ℕ), r ≤ L ∧ (L₀ ≤ L → r + 1 < L) ∧
      linkBoundary (hypercubicTorus L 2) (straight u μ r) = pairCharge x y := by
    have h2 : ∀ x y : Fin 2 → ZMod L, x (μ + 1) = y (μ + 1) →
        x + Pi.single μ (((y μ - x μ).val : ℕ) : ZMod L) = y := fun x y h ↦ by
      funext j
      have h5 : ∀ j μ : Fin 2, j = μ ∨ j = μ + 1 := by decide
      have hne : ∀ μ : Fin 2, μ + 1 ≠ μ := by decide
      rcases h5 j μ with rfl | rfl
      · rw [Pi.add_apply, Pi.single_eq_same, ZMod.natCast_zmod_val]
        ring
      · rw [Pi.add_apply, Pi.single_eq_of_ne (hne μ), add_zero, h]
    have h3 := ZMod.val_lt (y μ - x μ)
    by_cases h4 : (y μ - x μ).val + 1 < L
    · refine ⟨x, (y μ - x μ).val, h3.le, fun _ ↦ h4, ?_⟩
      rw [linkBoundary_straight x μ h3.le, h2 x y hline]
    · refine ⟨y, (x μ - y μ).val, (ZMod.val_lt _).le, fun hL ↦ ?_, ?_⟩
      · have h5 : (y μ - x μ).val = L - 1 := by omega
        have h6 : x μ - y μ = 1 := by
          have h7 := ZMod.natCast_zmod_val (y μ - x μ)
          rw [h5, Nat.cast_sub NeZero.one_le, ZMod.natCast_self] at h7
          push_cast at h7
          linear_combination h7
        have h8 : 3 ≤ L := (le_max_right _ _).trans hL
        have h9 : (1 : ZMod L).val = 1 := by
          have h10 := ZMod.val_natCast_of_lt (n := L) (a := 1) (by omega)
          rwa [Nat.cast_one] at h10
        rw [h6, h9]
        omega
      · rw [linkBoundary_straight y μ (ZMod.val_lt _).le, h2 y x hline.symm, pairCharge,
          pairCharge, add_comm]
  have hT0 : (0 : ℝ) < T + 1 := by positivity
  refine le_sum_exp_pair (A := squareLinks L) sgn_holonomy_square linkBoundary_square hxy h₀ h₁
    (by positivity) (mul_nonpos_of_nonneg_of_nonpos hT0.le hβ.le) hγ (Real.exp_pos _).le ?_
  have hn : Tendsto (fun m : ℕ ↦ T * (m + 1) + m) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_add_left m _) tendsto_id
  refine hn.frequently ((hfreq.and_eventually (eventually_ge_atTop m₀)).mono fun m hm ↦ ?_)
  obtain ⟨hS, hm⟩ := hm
  rw [dualSum_plane_zero, dualSum_straight, planeCoupling_eq]
  set N := T * (m + 1) + m + 1 with hN
  have hNr : (N : ℝ) = (T + 1) * (m + 1) := by rw [hN]; push_cast; ring
  have hk : (0 : ℝ) < m + 1 := by positivity
  have hW : 0 ≤ ∑ σ, Ising.weight (bsrc _) (bdst _)
      (dirCoupling (sides L N) (stepPlane a β m)) σ :=
    sum_nonneg fun σ _ ↦ weight_nonneg
      (fun e : Box (sides L N) × _ ↦ stepPlane_nonneg ha hβ.le m e.2)
      (fun e : Box (sides L N) × _ ↦ (stepPlane_lt_one hβ m e.2).le) σ
  have hred : ∀ c, c ≤ C → Real.exp (-(C * (T + 1))) ≤ Real.exp (-(c / (m + 1) * N)) :=
    fun c hc ↦ by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [hNr, div_mul_eq_mul_div, div_le_iff₀ hk]
      nlinarith [mul_le_mul_of_nonneg_right hc (mul_pos hT0 hk).le]
  rcases le_or_gt L₀ L with hL | hL
  · refine (mul_le_mul_of_nonneg_right (hred C₁ (le_max_left _ _)) hW).trans ?_
    refine hstr m hm hS L N ((le_max_left _ _).trans hL) ?_ μ r _ (hrL hL)
    have h2 : (R + 1) * (m + 1) ≤ (T + 1) * (m + 1) := Nat.mul_le_mul_right _ (by omega)
    have h3 : (T + 1) * (m + 1) = N := by rw [hN]; ring
    omega
  · have h2 : 6 * a * (L : ℝ) ^ 2 ≤ C := by
      refine le_trans ?_ (le_max_right _ _)
      have h3 : (L : ℝ) ^ 2 ≤ (L₀ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.2 hL.le) 2
      nlinarith
    refine (mul_le_mul_of_nonneg_right (hred _ h2) hW).trans ?_
    exact exp_mul_le_signed ha hβ m L N _ fun v ↦ ite_eq_right fun h ↦ by simp at h

/-- **Two static charges have a bounded energy**: there is `C` such that `E_{xy} - E₀ ≤ C` for the
lowest energies with and without charges, for all tori and all positions of the charges. -/
def HasBoundedEnergy (a β : ℝ) : Prop :=
  ∃ C : ℝ, ∀ (L : ℕ) [NeZero L] {x y : Fin 2 → ZMod L}, x ≠ y →
    ∀ {J₀ J : Type} [Fintype J₀] [Fintype J]
      {φ₀ : J₀ → (⨂[ℂ] _ : Fin 2 → ZMod L, ℂ) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))}
      {φ : J → (⨂[ℂ] v, ((pairColour x y v).Index Unit → ℂ)) ⊗[ℂ]
        (⨂[ℂ] _ : (Fin 2 → ZMod L) × Fin 2, (ℤ₂ →₀ ℂ))} {ω₀ : J₀ → ℝ} {ω : J → ℝ},
      IsTorusEnergies L 2 (cyclicCharge 2) (cyclicWeight 2) a β φ₀ ω₀ →
      IsTorusPairEnergies L 2 (cyclicCharge 2) (cyclicWeight 2) a β x y φ ω →
      ∀ E₀ E₁ : ℝ, IsLeast (Set.range ω₀) E₀ → IsLeast (Set.range ω) E₁ → E₁ - E₀ ≤ C

/-- **The finite criterion gives a bounded energy** at zero temperature, for charges in any
position. -/
theorem HasFiniteCriterion.hasBoundedEnergy {a β : ℝ} (ha : 0 ≤ a) (hβ : β < 0)
    (h : HasFiniteCriterion a β) : HasBoundedEnergy a β := by
  obtain ⟨C, R, hC, hline⟩ := exists_line_ge ha hβ h
  refine ⟨2 * C, fun L _ x y hxy J₀ J _ _ φ₀ φ ω₀ ω h₀ h₁ E₀ E₁ hE₀ hE₁ ↦ ?_⟩
  set K : ℝ := 2 ^ (Fintype.card ((Fin 2 → ZMod L) × Fin 2) + 2 * Fintype.card (PlaneSquare L))
    with hK
  have hK1 : 1 ≤ K := one_le_pow₀ one_le_two
  have key : ∀ T : ℕ, R ≤ T → Real.exp (-(2 * C * (T + 1))) * ∑ i, Real.exp (-((T + 1) * ω₀ i)) ≤
      K ^ 2 * ∑ j, Real.exp (-((T + 1) * ω j)) := fun T hT ↦ by
    have hT0 : (0 : ℝ) < T + 1 := by positivity
    have hZ₀ : 0 < ∑ i, Real.exp (-((T + 1) * ω₀ i)) := by
      obtain ⟨⟨i₀, -⟩, -⟩ := hE₀
      exact sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨i₀, mem_univ _⟩
    have hZ : 0 ≤ ∑ j, Real.exp (-((T + 1) * ω j)) := sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hee : Real.exp (-(2 * C * (T + 1))) =
        Real.exp (-(C * (T + 1))) * Real.exp (-(C * (T + 1))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hdir : ∀ μ : Fin 2, x (μ + 1) = y (μ + 1) →
        Real.exp (-(2 * C * (T + 1))) * ∑ i, Real.exp (-((T + 1) * ω₀ i)) ≤
          K ^ 2 * ∑ j, Real.exp (-((T + 1) * ω j)) := fun μ hμ ↦ by
      have h2 := hline L μ hxy hμ h₀ h₁ T hT
      have h3 : Real.exp (-(2 * C * (T + 1))) ≤ Real.exp (-(C * (T + 1))) :=
        Real.exp_le_exp.2 (by nlinarith)
      refine (mul_le_mul_of_nonneg_right h3 hZ₀.le).trans (h2.trans ?_)
      exact mul_le_mul_of_nonneg_right (by nlinarith) hZ
    by_cases hx1 : x 1 = y 1
    · exact hdir 0 hx1
    by_cases hx0 : x 0 = y 0
    · exact hdir 1 hx0
    -- a corner
    set z : Fin 2 → ZMod L := ![y 0, x 1] with hz
    have hz0 : z 0 = y 0 := rfl
    have hz1 : z 1 = x 1 := rfl
    have hxz : x ≠ z := fun h ↦ hx0 (by rw [← hz0, ← h])
    have hzy : z ≠ y := fun h ↦ hx1 (by rw [← hz1, h])
    obtain ⟨I₁, J₁, _, _, ψ₁, φ₁, η₁, ω₁, -, g₁⟩ := exists_torusEnergies_two 2 L a β x z
    obtain ⟨I₂, J₂, _, _, ψ₂, φ₂, η₂, ω₂, -, g₂⟩ := exists_torusEnergies_two 2 L a β z y
    have e1 := hline L 0 hxz hz1.symm h₀ g₁ T hT
    have e2 := hline L 1 hzy hz0 h₀ g₂ T hT
    have e3 := sum_exp_pair_mul_pair_le (A := squareLinks L) (β₀ := (T : ℝ) + 1)
      sgn_holonomy_square hxy hxz hzy h₀ h₁ g₁ g₂ (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos hT0.le hβ.le)
    rw [← hK] at e1 e2
    have e4 := mul_le_mul e1 e2 (mul_nonneg (Real.exp_pos _).le hZ₀.le)
      (mul_nonneg (by linarith) (sum_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    have e5 := mul_le_mul_of_nonneg_left e3 (sq_nonneg K)
    refine le_of_mul_le_mul_right ?_ hZ₀
    rw [hee]
    linarith
  refine sub_le_of_frequently hE₀ hE₁ (M := K ^ 2) (by positivity) ?_
  have hT : Tendsto (fun T : ℕ ↦ (T : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact hT.frequently (((eventually_ge_atTop R).mono key).frequently)

end GroupElement

end LGT

end
