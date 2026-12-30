/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.GlueballForm
import LGTLean.Reduction.ParityMatrix

/-!
# Which charge conjugation sector gives the lower second-order bound?

For the general-colour extension of the first band in `mission.yaml`,
write `d = 8 D - 12` for the number of neighbours of a square. Let `P`
be the exchange coefficient for parallel traversals of a common link
and `R` the amplitude for reversing a square. Half the difference of the
odd and even row bounds at second order is `d P - R`.

For five or more colours `R / P = 8 - 26 / (N² + 1)`. Thus the sign
changes when we go from two to three spatial dimensions. Four colours
are exceptional because the alternating square is self-dual.
-/

open Matrix ManyBody LGT.CompactGroup LGT.FluxTail LGT.PatternGap
  LGT.ProductVacuum LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites

variable {N D : ℕ}

/-- Magnitude of a hop between neighbouring squares in a parity block,
with the common factor `x² / a` removed. -/
def parityHopping (N : ℕ) (r : Bool) : ℝ :=
  oppositeExchange N + bandSign r * parallelExchange N

/-- Diagonal coefficient in a parity block, including the reversal
of a square. -/
def parityDiagonal (N D : ℕ) (r : Bool) : ℝ :=
  singleSquareShift N - (8 * D - 12) * (parallelExchange N + oppositeExchange N) +
    bandSign r * orientationShift N

/-- The diagonal coefficient less the sum of absolute hopping amplitudes. -/
def parityLower (N D : ℕ) (r : Bool) : ℝ :=
  parityDiagonal N D r - (8 * D - 12) * parityHopping N r

/-- Parity giving the smaller row bound for `N ≥ 4`, `D ≥ 2`.
The value `true` denotes the odd sector. -/
def lightParity (N D : ℕ) : Bool := decide (D = 2 ∧ 5 ≤ N)

theorem parityHopping_pos (hN : 3 ≤ N) (r : Bool) : 0 < parityHopping N r := by
  have hp := parallelExchange_pos hN
  have ho := parallelExchange_lt_oppositeExchange hN
  cases r <;> simp [parityHopping, bandSign] <;> linarith

theorem orientationShift_eq_exchange (hN : 5 ≤ N) :
    orientationShift N = (8 - 26 / ((N : ℝ) ^ 2 + 1)) * parallelExchange N := by
  have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have h : (0 : ℝ) < N := by linarith
  have h₁ : (0 : ℝ) < (N : ℝ)^2 - 1 := by nlinarith
  have h₂ : (0 : ℝ) < (N : ℝ)^2 + 1 := by positivity
  have h₃ : (0 : ℝ) < 4 * (N : ℝ)^2 - 9 := by nlinarith
  rw [orientationShift, ite_eq_right (by omega), neutralReturn_eq (by omega)]
  simp only [parallelExchange, fundamentalCasimir, Fintype.card_fin]
  field_simp
  ring_nf at h₃ ⊢
  field_simp [h₃.ne']
  ring

theorem parityLower_sub (N D : ℕ) :
    parityLower N D true - parityLower N D false =
      2 * ((8 * D - 12) * parallelExchange N - orientationShift N) := by
  simp [parityLower, parityDiagonal, parityHopping, bandSign]
  ring

theorem parityLower_odd_lt (hN : 5 ≤ N) :
    parityLower N 2 true < parityLower N 2 false := by
  have hn : (5 : ℝ) ≤ N := by exact_mod_cast hN
  have hp := parallelExchange_pos (show 3 ≤ N by omega)
  have hc : 26 / ((N : ℝ) ^ 2 + 1) ≤ 1 :=
    (div_le_one (by positivity)).2 (by nlinarith)
  rw [← sub_neg, parityLower_sub, orientationShift_eq_exchange hN]
  push_cast
  linarith [mul_le_mul_of_nonneg_right hc hp.le]

theorem parityLower_even_lt (hN : 4 ≤ N) (hD : 2 ≤ D) (h : N = 4 ∨ 3 ≤ D) :
    parityLower N D false < parityLower N D true := by
  rw [← sub_pos, parityLower_sub]
  have hp := parallelExchange_pos (show 3 ≤ N by omega)
  rcases eq_or_lt_of_le hN with rfl | hn
  · have hd : (2 : ℝ) ≤ D := by exact_mod_cast hD
    rw [orientationShift_four]
    linarith [mul_le_mul_of_nonneg_right hd hp.le]
  · have hd : (3 : ℝ) ≤ D := by exact_mod_cast h.resolve_left (by omega)
    rw [orientationShift_eq_exchange hn]
    have hc : 0 < 26 / ((N : ℝ) ^ 2 + 1) := by positivity
    linarith [mul_le_mul_of_nonneg_right hd hp.le, mul_pos hc hp]

/-- The selected bound is strictly sharper than that of the other sector. -/
theorem parityLower_light_lt (hN : 4 ≤ N) (hD : 2 ≤ D) :
    parityLower N D (lightParity N D) < parityLower N D (!lightParity N D) := by
  by_cases h : D = 2 ∧ 5 ≤ N
  · rw [lightParity, decide_eq_true h]
    rw [h.1]
    exact parityLower_odd_lt h.2
  · rw [lightParity, decide_eq_false h]
    exact parityLower_even_lt hN hD (by omega)

theorem parityLower_light_le (hN : 4 ≤ N) (hD : 2 ≤ D) (r : Bool) :
    parityLower N D (lightParity N D) ≤ parityLower N D r := by
  by_cases he : r = lightParity N D
  · rw [he]
  have hr : r = (!lightParity N D) := by
    revert he
    cases lightParity N D <;> cases r <;> simp
  rw [hr]
  exact (parityLower_light_lt hN hD).le

variable {L : ℕ}

/-- Two different translates in the same coordinate plane run in
opposite directions on a common link. -/
theorem squareDirection_ne_of_plane_eq {p q : PlaquetteIndex L D} (hpq : p ≠ q)
    (hd : p.2 = q.2) {e : (Fin D → ZMod L) × Fin D}
    (hp : e ∈ (hypercubicSquares L D p).2.links)
    (hq : e ∈ (hypercubicSquares L D q).2.links) :
    squareDirection (p, false) e ≠ squareDirection (q, false) e := by
  intro he
  have h₁ := mem_squareDirection (i := (p, false)) hp
  have h₂ := mem_squareDirection (i := (q, false)) hq
  rw [he] at h₁
  generalize squareDirection (q, false) e = s at h₁ h₂
  obtain ⟨x, i⟩ := p
  obtain ⟨y, j⟩ := q
  change i = j at hd
  subst j
  have hij := i.property.ne
  apply hpq
  obtain ⟨z, a⟩ := e
  simp only [orientedSteps, Bool.false_eq_true, ite_false, hypercubicSquares, hypercubicPlaquette,
    Lattice.Path.steps_forward, Lattice.Path.steps_cast, Lattice.Path.steps_backward,
    Lattice.Path.steps_nil, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h₁ h₂
  cases s <;> simp only [Bool.false_eq_true, Bool.true_eq_false, and_false, and_true, or_false,
    false_or] at h₁ h₂ <;>
    rcases h₁ with ⟨hx, rfl⟩ | ⟨hx, rfl⟩ <;> rcases h₂ with ⟨hy, h⟩ | ⟨hy, h⟩ <;>
    simp_all

/-- The signed coefficient in a parity block is the sum of the
two exchange amplitudes in the even sector and their difference in
the odd sector. -/
def parityExchange (N : ℕ) (r : Bool) (p q : PlaquetteIndex L D) : ℝ :=
  squareExchange N (p, false) (q, false) + bandSign r * squareExchange N (p, false) (q, true)

variable [Fact (1 < L)]

theorem parityExchange_eq_sum (N : ℕ) (r : Bool) (p q : PlaquetteIndex L D) :
    parityExchange N r p q =
      ∑ e ∈ (hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links,
        if squareDirection (p, false) e = squareDirection (q, false) e
        then bandSign r * parityHopping N r else parityHopping N r := by
  rw [parityExchange, squareExchange, squareExchange, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have h := squareDirection_flipLoop (i := (q, false)) (Finset.mem_inter.1 he).2
  change squareDirection (q, true) e = _ at h
  rw [h]
  cases squareDirection (p, false) e <;> cases squareDirection (q, false) e <;>
    cases r <;> simp [parityHopping, bandSign] <;> ring

theorem abs_parityExchange_le (hN : 3 ≤ N) (r : Bool) (p q : PlaquetteIndex L D) :
    |parityExchange N r p q| ≤
      ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links).card *
        parityHopping N r := by
  rw [parityExchange_eq_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ ↦ ?_)
  have hp := parityHopping_pos hN r
  split_ifs
  · rw [abs_mul, abs_of_pos hp, show |bandSign r| = 1 by cases r <;> simp [bandSign]]
    exact le_of_eq (one_mul _)
  · exact (abs_of_pos hp).le

theorem parityExchange_eq_of_plane_eq (N : ℕ) (r : Bool) {p q : PlaquetteIndex L D}
    (hpq : p ≠ q) (hd : p.2 = q.2) :
    parityExchange N r p q =
      ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links).card *
        parityHopping N r := by
  rw [parityExchange_eq_sum, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  exact ite_eq_right (squareDirection_ne_of_plane_eq hpq hd
    (Finset.mem_inter.1 he).1 (Finset.mem_inter.1 he).2)

theorem parityExchange_even (N : ℕ) (p q : PlaquetteIndex L D) :
    parityExchange N false p q =
      ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links).card *
        parityHopping N false := by
  simp [parityExchange_eq_sum, bandSign]

/-- In the lighter sector all the signed hoppings have the same sign.
In particular the bound by absolute row sums is attained. -/
theorem parityExchange_light (N : ℕ) {p q : PlaquetteIndex L D} (hpq : p ≠ q) :
    parityExchange N (lightParity N D) p q =
      ((hypercubicSquares L D p).2.links ∩ (hypercubicSquares L D q).2.links).card *
        parityHopping N (lightParity N D) := by
  by_cases hd : D = 2
  · subst D
    refine parityExchange_eq_of_plane_eq N _ hpq ?_
    have h : ∀ i j : Directions 2, i = j := by decide
    exact h _ _
  · rw [show lightParity N D = false by simp [lightParity, hd], parityExchange_even]

omit [Fact (1 < L)] in
/-- In the plane the parallel amplitude drops out of the lower odd energy. -/
theorem parityLower_square (hN : 5 ≤ N) :
    parityLower N 2 (lightParity N 2) =
      singleSquareShift N - orientationShift N - 8 * oppositeExchange N := by
  simp [parityLower, lightParity, hN, parityDiagonal, parityHopping, bandSign]
  ring

omit [Fact (1 < L)] in
/-- For four colours or at least three spatial dimensions the lower
coefficient is the even row sum. -/
theorem parityLower_of_even (h : N = 4 ∨ 3 ≤ D) :
    parityLower N D (lightParity N D) = singleSquareShift N + orientationShift N -
      2 * (8 * D - 12) * (parallelExchange N + oppositeExchange N) := by
  have he : lightParity N D = false := decide_eq_false (by omega)
  simp [he, parityLower, parityDiagonal, parityHopping, bandSign]
  ring

omit [Fact (1 < L)] in
theorem parityLower_five_square :
    parityLower 5 2 (lightParity 5 2) = -(895 / 9408) := by
  rw [parityLower_square (by decide), orientationShift_eq_exchange (by decide),
    singleSquareShift_eq (by decide)]
  norm_num [oppositeExchange, parallelExchange, fundamentalCasimir]

omit [Fact (1 < L)] in
theorem parityLower_five_cubic :
    parityLower 5 3 (lightParity 5 3) = -(17195 / 122304) := by
  rw [parityLower_of_even (by decide), orientationShift_eq_exchange (by decide),
    singleSquareShift_eq (by decide)]
  norm_num [oppositeExchange, parallelExchange, fundamentalCasimir]

end LGT.YangMills
