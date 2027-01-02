/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.Z2Square.LinkCorrelation
import LGTLean.Examples.Z2Square.RareShells
import LGTLean.Net.InnerShells

/-!
# The toric code in two fields: correlations of functions of several cells

The toric code in two fields, `H = κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - s Σ_e Z_e`, is the
limit of small time steps `1/(m + 1)` of a classical model of spins on the links of a cubic
lattice in space and time (`LGTLean/Examples/Z2Square/ClassicalModel.lean`). We consider its
random cluster representation on the three-dimensional torus; plaquettes and links, the cells, are
open or closed.

* `LGT.SpinClusters.abs_covariance_le`: if the mean of `φ`, given all elements outside of `K`,
  changes by at most `δ` with their values, then `|E[φ φ'] - E[φ] E[φ']| ≤ 2 δ E|φ'|` for every
  function `φ'` of the elements outside of `K`.
* `LGT.Z2.exists_influence_le`: **the influence of everything outside of a box of the side of
  about `L` on a function of the cells in a fixed ball in its middle is at most `C e^{-c L}`**
  times a bound for the conditional means of its absolute value, uniformly in the time step.
* `LGT.Z2.exists_cell_covariance_le`: **the covariance of a function of the cells at the time `0`
  in a square of a fixed size and a function of cells at the time `L` is at most `C e^{-c L}`**
  times bounds for the two functions, on the torus with the length `2 L` of the time.

The constants are the same for all `κ` in a bounded interval. The hypotheses hold up to the
critical point, see `LGT.Z2.exists_cellInputs_of_criterion` in
`LGTLean/Examples/Z2Square/StableLocalOrder.lean`.

*Proof.* Shells around the ball that are good decouple it from the torus
(`LGT.CubicCells.abs_mean_sub_mean_le`), bad shells are rare
(`LGT.Z2.exists_rareBadShells_of_isBox`), and the cells of the shells do not notice the surface of
the box (`LGT.Z2.CellDecayWith`).
-/

open Finset LGT.Ising LGT.CubicCells

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT.SpinClusters

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] {S : E → Finset V}
  {p : E → ℝ} (K : Finset E)

/-- Given the elements outside of `K`, a function of them is a constant. -/
theorem mean_outer_mul (φ φ' : Finset E → ℝ) (hφ' : ∀ O O', O \ K = O' \ K → φ' O = φ' O')
    (O : Finset E) : mean S (outerValues K p (O \ K)) (fun A ↦ φ A * φ' A) =
      φ' O * mean S (outerValues K p (O \ K)) φ := by
  rw [← mean_const_mul, mean, mean]
  congr 1
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases h : A \ K = O \ K
  · rw [hφ' A O h, mul_comm (φ A)]
  · rw [weight_outer_eq_zero K sdiff_disjoint h, mul_zero, mul_zero]

/-- **The covariance of a function of the elements in `K` with one of those outside.** -/
theorem abs_covariance_le (hp : ∀ e, 0 ≤ p e) (hp1 : ∀ e, p e ≤ 1) {φ φ' : Finset E → ℝ}
    (hφ' : ∀ O O', O \ K = O' \ K → φ' O = φ' O') {δ : ℝ}
    (h : ∀ η, |mean S (outerValues K p η) φ - mean S (outerValues K p ∅) φ| ≤ δ) :
    |mean S p (fun O ↦ φ O * φ' O) - mean S p φ * mean S p φ'| ≤
      2 * δ * mean S p fun O ↦ |φ' O| := by
  set a := mean S (outerValues K p ∅) φ with ha
  set X : Finset E → ℝ := fun O ↦ mean S (outerValues K p (O \ K)) φ with hX
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (h ∅)
  have habs : ∀ f : Finset E → ℝ, |mean S p f| ≤ mean S p fun O ↦ |f O| := fun f ↦ by
    have h1 := mean_mono (S := S) hp hp1 fun O ↦ le_abs_self (f O)
    have h2 := mean_mono (S := S) (F := fun O ↦ -1 * |f O|) hp hp1 fun O ↦ by
      have := neg_abs_le (f O); linarith
    rw [mean_const_mul] at h2
    exact abs_le.2 ⟨by linarith, h1⟩
  have h1 : mean S p (fun O ↦ φ O * φ' O) - a * mean S p φ' =
      mean S p fun O ↦ φ' O * (X O - a) := by
    rw [mean_eq_outer K hp hp1]
    simp only [mean_outer_mul K φ φ' hφ']
    rw [← mean_const_mul]
    have h2 := mean_add (S := S) (p := p) (fun O ↦ φ' O * (X O - a)) fun O ↦ a * φ' O
    have h3 : (fun O ↦ φ' O * (X O - a) + a * φ' O) = fun O ↦ φ' O * X O :=
      funext fun O ↦ by ring
    rw [h3] at h2
    exact sub_eq_of_eq_add h2
  have h2 : |mean S p φ - a| ≤ δ := by
    have h3 : mean S p φ - a = mean S p fun O ↦ X O - a := by
      rw [mean_eq_outer K hp hp1 φ]
      have h4 := mean_add (S := S) (p := p) (fun O ↦ X O - a) fun _ ↦ a
      simp only [sub_add_cancel, mean_const hp hp1] at h4
      exact sub_eq_of_eq_add h4
    rw [h3]
    refine (habs _).trans ((mean_mono hp hp1 fun O ↦ h (O \ K)).trans (mean_const hp hp1 δ).le)
  have h3 : |mean S p fun O ↦ φ' O * (X O - a)| ≤ δ * mean S p fun O ↦ |φ' O| := by
    rw [← mean_const_mul]
    refine (habs _).trans (mean_mono hp hp1 fun O ↦ ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (h (O \ K)) (abs_nonneg _)
  have h4 : mean S p (fun O ↦ φ O * φ' O) - mean S p φ * mean S p φ' =
      (mean S p fun O ↦ φ' O * (X O - a)) - (mean S p φ - a) * mean S p φ' := by
    rw [← h1]
    ring
  rw [h4]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h5 := mul_le_mul h2 (habs φ') (abs_nonneg _) hδ
  linarith

end LGT.SpinClusters

namespace LGT.Z2

open GroupElement LGT.SpinClusters

variable {L : ℕ} [NeZero L] {n R m : ℕ}

/-! ### The box in the torus -/

/-- A box of half side `R` in units of space and time fits into the torus if `2R + 1 ≤ L` and the
number of time steps is large enough. -/
theorem boxSides_le_time (hRL : 2 * R + 1 ≤ L) (hn : 2 * R * (m + 1) + 1 ≤ n + 1) (j : Fin 3) :
    boxSides R m j + 1 ≤ timeSides L n j := by
  fin_cases j
  exacts [hRL, hRL, hn]

/-- The weight of a cell that is not in the surface is at most `(2κ + b + 2J + s)/(m + 1)`. -/
theorem cellWeight_le {κ b J s : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hs : 0 ≤ s)
    {n : Fin 3 → ℕ} {i : BoxPlaq n ⊕ BoxLink n} (hi : ¬IsBoundaryCell i) :
    cellWeight n (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
      (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)) i ≤
        (2 * κ + b + 2 * J + s) / ((m : ℝ) + 1) := by
  have hy : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  rw [cellWeight, ite_eq_right hi]
  refine (mul_one_sub_le (mul_nonneg hy hκ) (mul_nonneg hy hb) (mul_nonneg hy hJ)
    (mul_nonneg hy hs) i).trans (le_of_eq (by ring))

/-- A sub-box with `k` blocks to each side in the interior has at most `6 (2k + 1)³ (m + 1)` cells.
-/
theorem card_ballCells_le {n : Fin 3 → ℕ} {x : BoxVertex n} {k : ℕ} (hx : IsDeep 2 (m + 1) x k) :
    ((ballCells 2 (m + 1) x k).card : ℝ) ≤ (2 * k + 1) ^ 3 * (6 * ((m : ℝ) + 1)) := by
  classical
  have h1 := sum_ballCells_le (τ := 2) m.succ_pos (c := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    (C₁ := 6 * ((m : ℝ) + 1)) (fun B ↦ by
      rw [sum_const, nsmul_eq_mul, mul_one]
      have h2 := card_blockCells_le (n := n) m.succ_pos B
      calc _ ≤ ((6 * (m + 1) : ℕ) : ℝ) := by
            refine Nat.cast_le.2 (le_trans (le_of_eq ?_) h2)
            congr
        _ = _ := by push_cast; ring) hx
  rw [sum_const, nsmul_eq_mul, mul_one] at h1
  exact h1

/-- **The probability of an inner cell** on the torus with any values outside of the box is between
those with free and with fixed links at the surface of the box. -/
theorem openProb_torus_mem {κ b J s : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hJ : 0 ≤ J) (hs : 0 ≤ s)
    (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j) (o : TorusVertex (timeSides L n))
    (η : Finset ((TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n)))
    {e : BoxPlaq (boxSides R m) ⊕ BoxLink (boxSides R m)} (he : ¬IsBoundaryCell e) :
    openProb (torusSet (timeSides L n)) (outerValues (univ.map (cellPlace hn o))
      (couplingProb (fineCoupling _ _ κ b J s m)) η) (cellPlace hn o e) ∈
      Set.Icc (openProb (boxSet (boxSides R m)) (boxProb (boxSides R m) κ b J s m) e)
        (openProb (boxSet (boxSides R m)) (couplingProb (fixedCoupling (boxSides R m)
          (plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b))
          (linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s)))) e) := by
  have hδ : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hp := plaqCoupling_mem (mul_nonneg hδ hκ) (mul_nonneg hδ hb)
  have hl := linkCoupling_mem (mul_nonneg hδ hJ) (mul_nonneg hδ hs)
  set tp := plaqCoupling (1 / ((m : ℝ) + 1) * κ) (1 / ((m : ℝ) + 1) * b) with htp
  set tl := linkCoupling (1 / ((m : ℝ) + 1) * J) (1 / ((m : ℝ) + 1) * s) with htl
  set t : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) → ℝ :=
    fineCoupling _ _ κ b J s m with ht
  have ht0 : ∀ e, 0 ≤ t e := fun e ↦ by rcases e with p | l; exacts [(hp _).1, (hl _).1]
  have ht1 : ∀ e, t e ≤ 1 := fun e ↦ by rcases e with p | l; exacts [(hp _).2, (hl _).2]
  set T := outerValues (univ.map (cellPlace hn o)) t η with hT
  have hT0 : ∀ e, 0 ≤ T e := outerValues_nonneg _ ht0 η
  have hT1 : ∀ e, T e ≤ 1 := outerValues_le_one _ ht1 η
  have hTj : ∀ e, T (cellPlace hn o e) = freeCoupling (boxSides R m) tp tl e := fun e ↦ by
    rw [hT, outerValues, ite_eq_left (mem_map_of_mem _ (mem_univ e))]
    rcases e with p | l <;> rfl
  have hf0 := freeCoupling_nonneg (n := boxSides R m) (fun k ↦ (hp k).1) (fun i ↦ (hl i).1)
  have hff := freeCoupling_le_fixed (n := boxSides R m) (tp := tp) (fun i ↦ (hl i).2)
  have hf1 := fixedCoupling_le_one (n := boxSides R m) (fun k ↦ (hp k).2) (fun i ↦ (hl i).2)
  have h1 := (isBox hn o).coupledMean_mem_Icc (t := T) hT0 hT1
    (u' := fixedCoupling (boxSides R m) tp tl) (fun e ↦ by rw [hTj]; exact hff e) hf1
    (fun v _ ↦ ⟨.inr v, rfl⟩) (fun e he v hv ↦ by
      refine ⟨.inr v, rfl, ite_eq_left ?_⟩
      rcases e with p | l
      · exact isBoundary_of_mem hn o p he v hv
      · exact (he (.inr v) (congrArg Sum.inr (mem_singleton.1 hv))).elim) (boxSet _ e)
  have h2 : T ∘ cellPlace hn o = freeCoupling (boxSides R m) tp tl := funext hTj
  rw [h2, ← (isBox hn o).map_eq] at h1
  have he1 : fixedCoupling (boxSides R m) tp tl e = freeCoupling (boxSides R m) tp tl e :=
    fixedCoupling_eq he
  have hfac : 0 ≤ freeCoupling (boxSides R m) tp tl e / (1 + freeCoupling (boxSides R m) tp tl e) :=
    div_nonneg (hf0 e) (by linarith [hf0 e])
  rw [outerValues_couplingProb, openProb_eq hT0 hT1, boxProb,
    openProb_eq hf0 fun e ↦ (hff e).trans (hf1 e),
    openProb_eq (fun e ↦ (hf0 e).trans (hff e)) hf1, he1, hTj]
  exact ⟨mul_le_mul_of_nonneg_left (by linarith [h1.1]) hfac,
    mul_le_mul_of_nonneg_left (by linarith [h1.2]) hfac⟩

/-! ### The influence of everything outside of the box -/

/-- `(R + 1)⁴ e^{-θR/2}` is at most a constant, depending on `θ`, times `e^{-θR/4}`. -/
theorem pow_four_mul_exp_le {θ : ℝ} (hθ : 0 < θ) (R : ℕ) :
    ((R : ℝ) + 1) ^ 4 * Real.exp (-(θ / 2 * R)) ≤
      24 * Real.exp (θ / 4) / (θ / 4) ^ 4 * Real.exp (-(θ / 4 * R)) := by
  have h1 := Real.pow_div_factorial_le_exp (θ / 4 * (R + 1)) (by positivity) 4
  have h2 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [h2, div_le_iff₀ (by norm_num), mul_pow, mul_add, mul_one, Real.exp_add] at h1
  have h3 : Real.exp (-(θ / 2 * R)) = Real.exp (-(θ / 4 * R)) * Real.exp (-(θ / 4 * R)) := by
    rw [← Real.exp_add]; ring_nf
  have h4 : Real.exp (θ / 4 * R) * Real.exp (-(θ / 4 * R)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h5 : ((R : ℝ) + 1) ^ 4 ≤ 24 * Real.exp (θ / 4) / (θ / 4) ^ 4 * Real.exp (θ / 4 * R) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  rw [h3, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc _ ≤ 24 * Real.exp (θ / 4) / (θ / 4) ^ 4 * Real.exp (θ / 4 * R) *
        Real.exp (-(θ / 4 * R)) := by gcongr
    _ = _ := by rw [mul_assoc, h4, mul_one]

/-- For `0 < 2k ≤ R` there is a number `N ≤ R` of doublings of `k` with `R/4 ≤ 2^N k ≤ R/2`. -/
theorem exists_shells {R k : ℕ} (hk : 0 < k) (hR : 2 * k ≤ R) :
    ∃ N, 2 * (2 ^ N * k) ≤ R ∧ R ≤ 4 * (2 ^ N * k) ∧ N ≤ R := by
  have h0 : 0 < 2 * k := by omega
  have h1 : R / (2 * k) ≠ 0 := (Nat.div_pos hR h0).ne'
  set N := Nat.log 2 (R / (2 * k)) with hN
  have h2 : 2 ^ N ≤ R / (2 * k) := Nat.pow_log_le_self 2 h1
  have h3 : R / (2 * k) < 2 ^ (N + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h4 : 2 ^ N * (2 * k) ≤ R := (Nat.le_div_iff_mul_le h0).1 h2
  have h5 : R < 2 ^ (N + 1) * (2 * k) := (Nat.div_lt_iff_lt_mul h0).1 h3
  have h6 : 2 ^ (N + 1) * (2 * k) = 4 * (2 ^ N * k) := by ring
  have h7 : 2 ^ N * (2 * k) = 2 * (2 ^ N * k) := by ring
  have h8 : N < 2 ^ N := Nat.lt_two_pow_self
  have h9 : 2 ^ N ≤ 2 ^ N * k := Nat.le_mul_of_pos_right _ hk
  exact ⟨N, by omega, by omega, by omega⟩

/-- If the influence of the boundary on single cells decays at the rate `θ`, the probabilities of
the cells in the inner half of a box of half side `R` change, by the values outside of the box, by
a sum of at most a constant times `(R + 1)³ e^{-θR/2}`. -/
theorem sum_openProb_sub_le {M : Set ℕ} {κ b J h C θ : ℝ} (hκ : 0 ≤ κ) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) (hC : 0 ≤ C) (hθ : 0 < θ) (hcell : CellDecayWith C θ M κ b J h)
    (hm : m ∈ M) {s : ℝ} (hs : s ∈ Set.Ioc 0 h) (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j)
    (o : TorusVertex (timeSides L n))
    (η : Finset ((TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n))) {q : ℕ}
    (hx : IsDeep 2 (m + 1) (boxCenter R m) q) (hqR : (2 * q : ℝ) ≤ R) :
    ∑ e ∈ ballCells 2 (m + 1) (boxCenter R m) q,
      (openProb (torusSet (timeSides L n)) (outerValues (univ.map (cellPlace hn o))
          (couplingProb (fineCoupling _ _ κ b J s m)) η) (cellPlace hn o e) -
        openProb (torusSet (timeSides L n)) (outerValues (univ.map (cellPlace hn o))
          (couplingProb (fineCoupling _ _ κ b J s m)) ∅) (cellPlace hn o e)) ≤
      6 * C * (2 * κ + b + 2 * J + h) * ((R + 1 : ℝ) ^ 3 * Real.exp (-(θ / 2 * R))) := by
  set w := 2 * κ + b + 2 * J + h with hw
  have hw0 : 0 ≤ w := by positivity
  have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  refine (sum_le_card_nsmul _ _ (C * (w / ((m : ℝ) + 1)) * Real.exp (-(θ / 2 * R)))
    fun e he ↦ ?_).trans ?_
  · have hbd := not_isBoundaryCell_of_isDeep hx he
    have h3 := openProb_torus_mem hκ hb hJ hs.1.le hn o η hbd
    have h4 := openProb_torus_mem hκ hb hJ hs.1.le hn o ∅ hbd
    have h5 := hcell m hm s hs (boxSides R m) e
    have h6 : (2 * κ + b + 2 * J + s) / ((m : ℝ) + 1) ≤ w / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_right (by linarith [hs.2]) hm0.le
    have h7 := (cellWeight_le (m := m) hκ hb hJ hs.1.le hbd).trans h6
    have h8 := depth_le_add (τ := 2) (m := m + 1) m.succ_pos (corner_of_mem_cellsIn he)
    have h9 := le_depth_boxCenter R m
    refine ((sub_le_sub h3.2 h4.1).trans h5).trans ?_
    have h10 : Real.exp (-(θ * depth 2 (m + 1) (cellCorner e))) ≤ Real.exp (-(θ / 2 * R)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      have h11 : (R : ℝ) / 2 ≤ depth 2 (m + 1) (cellCorner e) := by linarith
      calc θ / 2 * R = θ * (R / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h11 hθ.le
    exact mul_le_mul (mul_le_mul_of_nonneg_left h7 hC) h10 (Real.exp_pos _).le (by positivity)
  · have hcard := card_ballCells_le hx
    have h3 : (2 * q + 1 : ℝ) ^ 3 ≤ (R + 1) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    have h4 := hcard.trans (mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 6 * ((m : ℝ) + 1)))
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans (le_of_eq ?_)
    field_simp

/-- **The influence of everything outside of a box on a function of the cells in a ball.** Let
shells be good except with exponentially small probability (`RareInnerShellsWith`), and let the
influence of the boundary on single cells decay (`CellDecayWith`). For every sufficiently large
radius `k` there are `C'` and `c' > 0` such that for a box with half side `R ≥ R₀`, in units of
space and of time, embedded in the torus, the conditional mean of a function `F` of the cells in
the ball of radius `k` in its middle, given the cells outside of the box, varies by at most
`B C' e^{-c'R}`, where `B` bounds the conditional means of `|F|` given the cells outside of the
ball. The constants are the same for all `κ ≤ κ₀`. -/
theorem exists_influence_le {κ₀ b J h C₀ c₀ C θ : ℝ} (hκ₀ : 0 ≤ κ₀) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hθ : 0 < θ) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∃ C' c' : ℝ, 0 ≤ C' ∧ 0 < c' ∧ ∃ R₀ : ℕ, ∀ κ ∈ Set.Icc 0 κ₀, ∀ M : Set ℕ,
      RareInnerShellsWith C₀ c₀ M κ b J h → CellDecayWith C θ M κ b J h → ∀ R ≥ R₀,
      ∀ (L : ℕ) [NeZero L], ∀ m ∈ M, ∀ s ∈ Set.Ioc 0 h, ∀ (n : ℕ)
      (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j) (o : TorusVertex (timeSides L n))
      (F : Finset ((TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n)) → ℝ) (B : ℝ),
      (∀ O O', O ∩ (ballCells 2 (m + 1) (boxCenter R m) k).map (cellPlace hn o) =
        O' ∩ (ballCells 2 (m + 1) (boxCenter R m) k).map (cellPlace hn o) → F O = F O') →
      (∀ η, SpinClusters.mean (torusSet (timeSides L n)) (outerValues
        ((ballCells 2 (m + 1) (boxCenter R m) k).map (cellPlace hn o))
          (couplingProb (fineCoupling _ _ κ b J s m)) η) (fun O ↦ |F O|) ≤ B) →
      ∀ η, |SpinClusters.mean (torusSet (timeSides L n)) (outerValues (univ.map (cellPlace hn o))
          (couplingProb (fineCoupling _ _ κ b J s m)) η) F -
        SpinClusters.mean (torusSet (timeSides L n)) (outerValues (univ.map (cellPlace hn o))
          (couplingProb (fineCoupling _ _ κ b J s m)) ∅) F| ≤ B * (C' * Real.exp (-(c' * R))) := by
  obtain ⟨s₀, hprod⟩ := prod_shellBound_le hC₀ hc₀
  refine ⟨max s₀ 1, fun k hk ↦ ?_⟩
  have hks : s₀ ≤ k := (le_max_left _ _).trans hk
  have hk0 : 0 < k := (le_max_right _ _).trans hk
  set w := 2 * κ₀ + b + 2 * J + h with hw
  have hw0 : 0 ≤ w := by positivity
  set A := 6 * C * w * (24 * Real.exp (θ / 4) / (θ / 4) ^ 4) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨2 * (A + Real.exp (c₀ / 2 * k)), min (θ / 4) (c₀ / 8), by positivity,
    lt_min (by linarith) (by linarith), 2 * k,
    fun κ hκ' M hbad hcell R hR L _ m hm s hs n hn o F B hF hB η ↦ ?_⟩
  have hκ : 0 ≤ κ := hκ'.1
  obtain ⟨N, hN1, hN2, hN3⟩ := exists_shells hk0 hR
  set q := 2 ^ N * k with hq
  have hδ : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hp := plaqCoupling_mem (mul_nonneg hδ hκ) (mul_nonneg hδ hb)
  have hl := linkCoupling_mem (mul_nonneg hδ hJ) (mul_nonneg hδ hs.1.le)
  set P : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) → ℝ :=
    couplingProb (fineCoupling _ _ κ b J s m) with hP
  have ht0 : ∀ e : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n),
      0 ≤ fineCoupling _ _ κ b J s m e := fun e ↦ by
    rcases e with p | l; exacts [(hp _).1, (hl _).1]
  have ht1 : ∀ e : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n),
      fineCoupling _ _ κ b J s m e ≤ 1 := fun e ↦ by
    rcases e with p | l; exacts [(hp _).2, (hl _).2]
  have hP0 : ∀ e, 0 ≤ P e := couplingProb_nonneg ht0 ht1
  have hP1 : ∀ e, P e ≤ 1 := couplingProb_le_one ht0 ht1
  have hPj : ∀ e, P (cellPlace hn o e) = boxProb (boxSides R m) κ b J s m e := fun e ↦ by
    rcases e with p | l <;> rfl
  have hqR : (2 * q : ℝ) ≤ R := by exact_mod_cast hN1
  have hq0 : 0 < q := by positivity
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hx : IsDeep 2 (m + 1) (boxCenter R m) q := (lt_depth_iff m.succ_pos).1
    (lt_of_lt_of_le (by linarith) (le_depth_boxCenter R m))
  set Kb := univ.map (cellPlace hn o) with hKb
  have hin : ∀ (ζ : Finset ((TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n))),
      ∀ e ∈ (ballCells 2 (m + 1) (boxCenter R m) q).map (cellPlace hn o),
        outerValues Kb P ζ e = P e := fun ζ e he ↦
    ite_eq_left (map_subset_map.2 (subset_univ _) he)
  have hout : ∀ e, (∀ e', cellPlace hn o e' ≠ e) → ∀ l, linkPlace hn o l ∈ torusSet _ e →
      IsBoundary l := fun e he l hl ↦ by
    rcases e with p | l'
    · exact isBoundary_of_mem hn o p he l hl
    · exact (he (.inr l) (congrArg Sum.inr (mem_singleton.1 hl))).elim
  have key := abs_mean_sub_mean_le (isBox hn o) hout (τ := 2) m.succ_pos hk0 hx (P := P)
    (p := outerValues Kb P ∅) (p' := outerValues Kb P η) hF hP0 hP1 hB
    (ε := fun i ↦ shellBound C₀ c₀ ((2 ^ i * k : ℕ) : ℝ))
    (fun i ↦ shellBound_nonneg hC₀ (Nat.cast_nonneg _)) (fun i ↦ min_le_left _ _)
    (fun i hi ζ ↦ hbad m hm s hs _ _ _ _ _ _ (isBox hn o) P hP0 hP1 hPj _ _
      (Nat.mul_pos (by positivity) hk0) (isDeep_mono (by
        rw [← mul_assoc, ← pow_succ']
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos hi)) hx) ζ)
    (outerValues_nonneg _ hP0 ∅) (outerValues_le_one _ hP1 η)
    (outerValues_mono _ (empty_subset η)) (hin ∅) (hin η)
  have hB0 : 0 ≤ B := (SpinClusters.mean_const (S := torusSet (timeSides L n))
    (outerValues_nonneg _ hP0 ∅) (outerValues_le_one _ hP1 ∅) 0).symm.le.trans
      ((SpinClusters.mean_mono (outerValues_nonneg _ hP0 ∅) (outerValues_le_one _ hP1 ∅)
        fun O ↦ abs_nonneg _).trans (hB ∅))
  -- the shells
  have h1 : ∏ i ∈ range N, shellBound C₀ c₀ ((2 ^ i * k : ℕ) : ℝ) ≤
      Real.exp (c₀ / 2 * k) * Real.exp (-(min (θ / 4) (c₀ / 8) * R)) := by
    have h2 := hprod k hks N
    push_cast
    refine h2.trans ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h3 : (R : ℝ) ≤ 4 * (2 ^ N * k) := by exact_mod_cast hN2
    have h4 := mul_le_mul_of_nonneg_right (min_le_right (θ / 4) (c₀ / 8))
      (Nat.cast_nonneg (α := ℝ) R)
    have h5 := mul_le_mul_of_nonneg_left h3 hc₀.le
    nlinarith
  -- the cells
  have h2 : N * ∑ e ∈ ballCells 2 (m + 1) (boxCenter R m) q,
      (openProb (torusSet (timeSides L n)) (outerValues Kb P η) (cellPlace hn o e) -
        openProb (torusSet (timeSides L n)) (outerValues Kb P ∅) (cellPlace hn o e)) ≤
      A * Real.exp (-(min (θ / 4) (c₀ / 8) * R)) := by
    have h3 := (sum_openProb_sub_le hκ hb hJ hh hC hθ hcell hm hs hn o η hx hqR).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith [hκ'.2] : 2 * κ + b + 2 * J + h ≤ w) (by positivity : 0 ≤ 6 * C))
        (by positivity))
    have hNR : (N : ℝ) ≤ R + 1 := by
      have : (N : ℝ) ≤ R := by exact_mod_cast hN3
      linarith
    have h4 : 0 ≤ 6 * C * w * ((R + 1 : ℝ) ^ 3 * Real.exp (-(θ / 2 * R))) := by positivity
    calc _ ≤ (N : ℝ) * (6 * C * w * ((R + 1 : ℝ) ^ 3 * Real.exp (-(θ / 2 * R)))) :=
          mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
      _ ≤ (R + 1 : ℝ) * (6 * C * w * ((R + 1 : ℝ) ^ 3 * Real.exp (-(θ / 2 * R)))) :=
          mul_le_mul_of_nonneg_right hNR h4
      _ = 6 * C * w * ((R + 1 : ℝ) ^ 4 * Real.exp (-(θ / 2 * R))) := by ring
      _ ≤ 6 * C * w * (24 * Real.exp (θ / 4) / (θ / 4) ^ 4 * Real.exp (-(θ / 4 * R))) :=
          mul_le_mul_of_nonneg_left (pow_four_mul_exp_le hθ R) (by positivity)
      _ = A * Real.exp (-(θ / 4 * R)) := by rw [hA]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) hA0
          exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)
  refine key.trans ?_
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h2 h1) (by linarith : 0 ≤ 2 * B)
  refine h3.trans (le_of_eq ?_)
  ring

/-! ### Two times -/

/-- The corner of a cell of the torus. -/
def torusCorner {N : Fin 3 → ℕ} : (TorusVertex N × Fin 3) ⊕ TorusLink N → TorusVertex N
  | .inl p => p.1
  | .inr l => l.1

/-- The corner of a cell of the box, placed in the torus. -/
theorem torusCorner_cellPlace {N : Fin 3 → ℕ} [∀ j, NeZero (N j)] {n : Fin 3 → ℕ}
    (hn : ∀ j, n j + 1 ≤ N j) (o : TorusVertex N) (e : BoxPlaq n ⊕ BoxLink n) :
    torusCorner (cellPlace hn o e) = place o (cellCorner e) := by
  rcases e with p | l <;> rfl

/-- **One cell of the box for all tori**: the plaquettes and links with their corner at the time
`0`, near a vertex, are in the ball, and their cells in the box do not depend on the torus. -/
theorem exists_common_cell {k : ℕ} (hkR : k < R) {a b : ℕ} (ha : a < k) (hb : b < k)
    (i : Fin 3) :
    (∃ e ∈ ballCells 2 (m + 1) (boxCenter R m) k, ∀ (L : ℕ) [NeZero L] (n : ℕ)
      (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j) (v : ZMod L × ZMod L),
        cellPlace hn (boxOrigin R m v 0) e =
          .inl (atTime (v.1 + (a : ZMod L), v.2 + (b : ZMod L)) 0, i)) ∧
    ∃ e ∈ ballCells 2 (m + 1) (boxCenter R m) k, ∀ (L : ℕ) [NeZero L] (n : ℕ)
      (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j) (v : ZMod L × ZMod L),
        cellPlace hn (boxOrigin R m v 0) e =
          .inr (atTime (v.1 + (a : ZMod L), v.2 + (b : ZMod L)) 0, i) := by
  -- the corner in the box
  have h0 : R + a < 2 * R + 1 := by omega
  have h1 : R + b < 2 * R + 1 := by omega
  have h2 : R * (m + 1) < 2 * R * (m + 1) + 1 := by nlinarith [Nat.zero_le (R * (m + 1))]
  let y : BoxVertex (boxSides R m) := fun j ↦ match j with
    | 0 => ⟨R + a, h0⟩
    | 1 => ⟨R + b, h1⟩
    | 2 => ⟨R * (m + 1), h2⟩
  have hy : ∀ (L : ℕ) [NeZero L] (n : ℕ) (v : ZMod L × ZMod L),
      place (boxOrigin (L := L) (n := n) R m v 0) y =
        atTime (v.1 + (a : ZMod L), v.2 + (b : ZMod L)) 0 := fun L _ n v ↦ by
    funext j
    fin_cases j
    · change v.1 - ((R : ℕ) : ZMod L) + ((R + a : ℕ) : ZMod L) = v.1 + a
      push_cast
      ring
    · change v.2 - ((R : ℕ) : ZMod L) + ((R + b : ℕ) : ZMod L) = v.2 + b
      push_cast
      ring
    · change (0 : ZMod (n + 1)) - ((R * (m + 1) : ℕ) : ZMod (n + 1)) +
        ((R * (m + 1) : ℕ) : ZMod (n + 1)) = 0
      ring
  have hmk : 1 ≤ (m + 1) * k := Nat.mul_pos m.succ_pos (by omega)
  have hmR : (m + 1) * k < R * (m + 1) := by
    rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_right hkR m.succ_pos
  have h2R : 2 * R * (m + 1) = R * (m + 1) + R * (m + 1) := by ring
  have hlo : ∀ j, ballLo 2 (m + 1) (boxCenter R m) k j ≤ (y j : ℕ) := fun j ↦ by
    fin_cases j
    · change R - 1 * k ≤ R + a; omega
    · change R - 1 * k ≤ R + b; omega
    · change R * (m + 1) - (m + 1) * k ≤ R * (m + 1); omega
  have hhi : ∀ j, (y j : ℕ) + 1 ≤ ballHi 2 (m + 1) (boxCenter R m) k j := fun j ↦ by
    fin_cases j
    · change R + a + 1 ≤ R + 1 * k; omega
    · change R + b + 1 ≤ R + 1 * k; omega
    · change R * (m + 1) + 1 ≤ R * (m + 1) + (m + 1) * k; omega
  have hlt : ∀ j, (y j : ℕ) < boxSides R m j := fun j ↦ by
    fin_cases j
    · change R + a < 2 * R; omega
    · change R + b < 2 * R; omega
    · change R * (m + 1) < 2 * R * (m + 1); omega
  refine ⟨⟨.inl ⟨(y, i), hlt _, hlt _⟩, mem_cellsIn_inl.2 fun j ↦ ⟨hlo j, ?_⟩,
      fun L _ n hn v ↦ congrArg Sum.inl (Prod.ext (hy L n v) rfl)⟩,
    .inr ⟨(y, i), hlt _⟩, mem_cellsIn_inr.2 fun j ↦ ⟨hlo j, ?_⟩,
      fun L _ n hn v ↦ congrArg Sum.inr (Prod.ext (hy L n v) rfl)⟩
  all_goals
    refine le_trans (Nat.add_le_add_left ?_ _) (hhi j)
    split_ifs <;> omega

/-- The cells of the torus with their corner at the time `0`, near a vertex, are in the ball. -/
theorem exists_ballCell (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j) {k : ℕ} (hkR : k < R)
    (v : ZMod L × ZMod L) {c : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n)}
    {a b : ℕ} (ha : a < k) (hb : b < k)
    (hc : torusCorner c = atTime (v.1 + (a : ZMod L), v.2 + (b : ZMod L)) 0) :
    ∃ e ∈ ballCells 2 (m + 1) (boxCenter R m) k, cellPlace hn (boxOrigin R m v 0) e = c := by
  rcases c with ⟨x, i⟩ | ⟨x, i⟩
  · obtain ⟨e, he, h⟩ := (exists_common_cell (m := m) hkR ha hb i).1
    exact ⟨e, he, (h L n hn v).trans (congrArg Sum.inl (Prod.ext hc.symm rfl))⟩
  · obtain ⟨e, he, h⟩ := (exists_common_cell (m := m) hkR ha hb i).2
    exact ⟨e, he, (h L n hn v).trans (congrArg Sum.inr (Prod.ext hc.symm rfl))⟩

/-- The cells of the torus with their corner at a time far from `0` are not in the box. -/
theorem notMem_box (hn : ∀ j, boxSides R m j + 1 ≤ timeSides L n j) (v v' : ZMod L × ZMod L)
    {c : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n)} {z : Fin (n + 1)}
    (hz : R * (m + 1) < z) (hz' : z + R * (m + 1) < n + 1) (hc : torusCorner c = atTime v' z) :
    c ∉ univ.map (cellPlace hn (boxOrigin R m v 0)) := fun h ↦ by
  obtain ⟨e, -, rfl⟩ := mem_map.1 h
  rw [torusCorner_cellPlace] at hc
  have h1 := congrFun hc 2
  have h2 : (cellCorner e 2 : ℕ) < 2 * R * (m + 1) + 1 := (cellCorner e 2).isLt
  have h2R : 2 * R * (m + 1) = R * (m + 1) + R * (m + 1) := by ring
  have h3 : (0 : ZMod (n + 1)) - ((R * (m + 1) : ℕ) : ZMod (n + 1)) +
      ((cellCorner e 2 : ℕ) : ZMod (n + 1)) = ((z : ℕ) : ZMod (n + 1)) := by
    refine h1.trans ?_
    exact Fin.ext (Nat.mod_eq_of_lt z.isLt).symm
  have h4 : ((cellCorner e 2 : ℕ) : ZMod (n + 1)) = ((z + R * (m + 1) : ℕ) : ZMod (n + 1)) := by
    rw [Nat.cast_add]
    linear_combination h3
  have h5 := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h4
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hz'] at h5
  omega

/-- **The covariance of functions of the cells at two times.** On the torus with the length `2L`
of the time, under the hypotheses `RareInnerShellsWith` and `CellDecayWith`, let `φ` depend on
cells with their corners at the time `0` in a square of side `r`, and `φ'` on cells with their
corners at the time `L` or one step earlier. Then `|E[φ φ'] - E[φ] E[φ']| ≤ B B' C' e^{-c'L}`,
where `B` bounds the mean of `|φ|` for every law with the given probabilities at the cells of `φ`,
and `B'` the mean of `|φ'|`. The constants depend on `r` and are the same for all `κ ≤ κ₀`. -/
theorem exists_cell_covariance_le {κ₀ b J h C₀ c₀ C θ : ℝ} (hκ₀ : 0 ≤ κ₀) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hh : 0 ≤ h) (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) (hC : 0 ≤ C) (hθ : 0 < θ) (r : ℕ) :
    ∃ C' c' : ℝ, 0 ≤ C' ∧ 0 < c' ∧ ∃ L₀ : ℕ, ∀ κ ∈ Set.Icc 0 κ₀, ∀ M : Set ℕ,
      RareInnerShellsWith C₀ c₀ M κ b J h → CellDecayWith C θ M κ b J h →
      ∀ (L : ℕ) [NeZero L], L₀ ≤ L → ∀ m ∈ M, ∀ s ∈ Set.Ioc 0 h,
      ∀ n : ℕ, n + 1 = 2 * (L * (m + 1)) → ∀ v : ZMod L × ZMod L,
      ∀ (I I' : Finset ((TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n)))
        (φ φ' : Finset ((TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n)) → ℝ)
        (B B' : ℝ),
      (∀ c ∈ I, ∃ a < r, ∃ b < r,
        torusCorner c = atTime (v.1 + (a : ZMod L), v.2 + (b : ZMod L)) 0) →
      (∀ c ∈ I', ∃ v' z, torusCorner c = atTime v' z ∧ L * (m + 1) ≤ z + 1 ∧ z ≤ L * (m + 1)) →
      (∀ O O', O ∩ I = O' ∩ I → φ O = φ O') → (∀ O O', O ∩ I' = O' ∩ I' → φ' O = φ' O') →
      (∀ p, (∀ e, 0 ≤ p e) → (∀ e, p e ≤ 1) →
        (∀ e ∈ I, p e = couplingProb (fineCoupling _ _ κ b J s m) e) →
          SpinClusters.mean (torusSet (timeSides L n)) p (fun O ↦ |φ O|) ≤ B) →
      SpinClusters.mean (torusSet (timeSides L n)) (couplingProb (fineCoupling _ _ κ b J s m))
        (fun O ↦ |φ' O|) ≤ B' →
      |SpinClusters.mean (torusSet (timeSides L n)) (couplingProb (fineCoupling _ _ κ b J s m))
          (fun O ↦ φ O * φ' O) -
        SpinClusters.mean (torusSet (timeSides L n)) (couplingProb (fineCoupling _ _ κ b J s m)) φ *
        SpinClusters.mean (torusSet (timeSides L n)) (couplingProb (fineCoupling _ _ κ b J s m))
          φ'| ≤ B * B' * (C' * Real.exp (-(c' * L))) := by
  obtain ⟨k₀, H⟩ := exists_influence_le hκ₀ hb hJ hh hC₀ hc₀ hC hθ
  obtain ⟨C', c', hC', hc', R₀, H⟩ := H (max k₀ r) (le_max_left _ _)
  set k := max k₀ r with hk
  refine ⟨2 * (C' * Real.exp c'), c' / 2, by positivity, by linarith, 2 * (R₀ + k) + 6,
    fun κ hκ' M hbad hcell L _ hL m hm s hs n hnL v I I' φ φ' B B' hI hI' hφ hφ' hB
      hB' ↦ ?_⟩
  have hκ : 0 ≤ κ := hκ'.1
  set R := (L - 1) / 2 with hR
  have hRL : 2 * R + 1 ≤ L := by omega
  have hLR : L ≤ 2 * R + 2 := by omega
  have hRR : R₀ ≤ R := by omega
  have hkR : k < R := by omega
  have hRL' : R + 2 ≤ L := by omega
  have hmR : R * (m + 1) + 2 * (m + 1) ≤ L * (m + 1) := by
    rw [← add_mul]; exact Nat.mul_le_mul_right _ hRL'
  have hn := boxSides_le_time (L := L) (n := n) (m := m) hRL (by
    have : 2 * R * (m + 1) = 2 * (R * (m + 1)) := by ring
    omega)
  have hδ : 0 ≤ 1 / ((m : ℝ) + 1) := by positivity
  have hp := plaqCoupling_mem (mul_nonneg hδ hκ) (mul_nonneg hδ hb)
  have hl := linkCoupling_mem (mul_nonneg hδ hJ) (mul_nonneg hδ hs.1.le)
  set P : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n) → ℝ :=
    couplingProb (fineCoupling _ _ κ b J s m) with hP
  have ht0 : ∀ e : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n),
      0 ≤ fineCoupling _ _ κ b J s m e := fun e ↦ by
    rcases e with p | l; exacts [(hp _).1, (hl _).1]
  have ht1 : ∀ e : (TorusVertex (timeSides L n) × Fin 3) ⊕ TorusLink (timeSides L n),
      fineCoupling _ _ κ b J s m e ≤ 1 := fun e ↦ by
    rcases e with p | l; exacts [(hp _).2, (hl _).2]
  have hP0 : ∀ e, 0 ≤ P e := couplingProb_nonneg ht0 ht1
  have hP1 : ∀ e, P e ≤ 1 := couplingProb_le_one ht0 ht1
  set o := boxOrigin (n := n) R m v 0 with ho
  set K := (ballCells 2 (m + 1) (boxCenter R m) k).map (cellPlace hn o) with hK
  have hIK : I ⊆ K := fun c hc ↦ by
    obtain ⟨a, ha, b', hb', h1⟩ := hI c hc
    obtain ⟨e, he, h2⟩ := exists_ballCell hn hkR v (ha.trans_le (le_max_right _ _))
      (hb'.trans_le (le_max_right _ _)) h1
    exact mem_map.2 ⟨e, he, h2⟩
  have hI'K : ∀ c ∈ I', c ∉ univ.map (cellPlace hn o) := fun c hc ↦ by
    obtain ⟨v', z, h1, h2, h3⟩ := hI' c hc
    exact notMem_box hn v v' (by omega) (by omega) h1
  have hB0 : 0 ≤ B := (SpinClusters.mean_const (S := torusSet (timeSides L n)) hP0 hP1
    0).symm.le.trans ((SpinClusters.mean_mono hP0 hP1 fun O ↦ abs_nonneg _).trans
      (hB P hP0 hP1 fun _ _ ↦ rfl))
  have h1 := H κ hκ' M hbad hcell R hRR L m hm s hs n hn o φ B (fun O O' hO ↦ hφ O O' (by
    rw [← inter_eq_right.2 hIK, ← inter_assoc, ← inter_assoc]
    exact congrArg (· ∩ I) hO)) fun η ↦ hB _ (outerValues_nonneg _ hP0 η)
      (outerValues_le_one _ hP1 η) fun e he ↦ ite_eq_left (hIK he)
  have h2 := abs_covariance_le (S := torusSet (timeSides L n)) (univ.map (cellPlace hn o)) hP0 hP1
    (φ := φ) (φ' := φ') (fun O O' hO ↦ hφ' O O' (by
      ext e
      have h3 := Finset.ext_iff.1 hO e
      simp only [Finset.mem_sdiff] at h3
      rw [mem_inter, mem_inter]
      refine and_congr_left fun he ↦ ?_
      have h4 := hI'K e he
      exact ⟨fun h5 ↦ (h3.1 ⟨h5, h4⟩).1, fun h5 ↦ (h3.2 ⟨h5, h4⟩).1⟩)) h1
  refine h2.trans ?_
  have h3 : Real.exp (-(c' * R)) ≤ Real.exp c' * Real.exp (-(c' / 2 * L)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h4 : (L : ℝ) ≤ 2 * R + 2 := by exact_mod_cast hLR
    nlinarith
  have h4 : 2 * (B * (C' * Real.exp (-(c' * R)))) ≤
      2 * (B * (C' * (Real.exp c' * Real.exp (-(c' / 2 * L))))) := by gcongr
  refine (mul_le_mul h4 hB' ?_ (by positivity)).trans (le_of_eq (by ring))
  exact (SpinClusters.mean_const (S := torusSet (timeSides L n)) hP0 hP1 0).symm.le.trans
    (SpinClusters.mean_mono hP0 hP1 fun O ↦ abs_nonneg _)

/-! ### The inputs from the pure gauge theory -/

/-- The estimate for the shells holds for a smaller interval of the second field. -/
theorem RareInnerShellsWith.mono {C₀ c₀ : ℝ} {M : Set ℕ} {κ b J h h' : ℝ} (hh : h' ≤ h)
    (H : RareInnerShellsWith C₀ c₀ M κ b J h) : RareInnerShellsWith C₀ c₀ M κ b J h' :=
  fun m hm s hs ↦ H m hm s ⟨hs.1, hs.2.trans hh⟩

/-- The decay of the influence of the boundary holds for a smaller interval of the second field. -/
theorem CellDecayWith.mono {C θ : ℝ} {M : Set ℕ} {κ b J h h' : ℝ} (hh : h' ≤ h)
    (H : CellDecayWith C θ M κ b J h) : CellDecayWith C θ M κ b J h' :=
  fun m hm s hs ↦ H m hm s ⟨hs.1, hs.2.trans hh⟩

end LGT.Z2

end
