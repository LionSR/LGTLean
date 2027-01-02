/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.StableBoxes
import LGTLean.Examples.AbelianPressure
import LGTLean.Net.AxisPressure

/-!
# The two traces at the ends of a path across the transition

Let `G` be a finite abelian group of order `q`, and `H = a ∑_e (1 - P_e) + b ∑_p (1 - Q_p)` the
Hamiltonian of its pure gauge theory on a square torus of side `2 ℓ`, with the projections `P_e`
on zero electric flux and `Q_p` on trivial holonomy. The dual description is a Potts model with
spins in the dual group; its trace with a spatial twist `γ` and a twist `k` in time is
`twistedTrace (2 ℓ) γ k a b`, and `spinTrace` is the trace without twists. In discrete time with
`r` steps per unit, the Potts model is a sum over random sets `O` of open bonds of the space-time
torus (`SpaceTime.prob`). Let `P_M(a, b) = M⁻³ log tr e^{M S}` be the pressure of the Potts matrix
`S` on the torus of side `M` (`cellPressure`).

Consider a path of couplings `(a e^t, b)`, `l ≤ t ≤ r`, which crosses the transition at `t = 0`.
`CriticalPath G a b l r` says that `a > 0`, `l < 0 < r` and `a e^r < b`, and that on all large tori
of even side `FreeSide` holds for `t < 0` (long open paths are improbable, and all twisted traces
nearly agree with the untwisted one) and `WiredSide` for `t > 0` (long chains of closed bonds are
improbable, and the nontrivially twisted traces are small compared with the untwisted one). Let
`b ≥ 1` and `a e^r ≥ 1`, and let `P(t)` be the limit of the pressure, continuous at `t = 0`. With
`M = 2 j` and a nontrivial twist, for all large `j` and up to the error `e^{-M / 256}`:

* `e^{-M³ P(l)} · twistedTrace = 1` at `t = l`;
* `e^{-M³ P(r)} · (spinTrace - twistedTrace) = q` at `t = r`.

On the coordinate axes the traces are explicit. The increment of the pressure from an axis to an
end of the path is nearly the same for two sizes of the torus, since it is the integral of an
expectation value that is determined locally. Letting the larger size tend to infinity gives the
difference from the limiting pressure.

## Main results

* `LGT.AbelianPotts.eventually_boundaries`: the two values, together with the comparisons needed
  in `LGTLean/Examples/CriticalBoundaries.lean`.
* `LGT.HistoryCells.FreeSide.increment`, `LGT.HistoryCells.WiredSide.increment`: the increments
  from the axes.
-/

open Filter Topology Set

noncomputable section

namespace LGT.HistoryCells

open SpaceTime AbelianPotts

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {j k : ℕ} [NeZero j] [NeZero k]
  {a b : ℝ}

/-- Suppose `FreeSide` at `a`, `b` on the tori of sides `2 j ≤ 2 k`, `j ≥ 128`. The increments of
the pressure from `(0, b)` to `(a, b)` for the two sides differ by at most
`72 a localError q (2 j)`. -/
theorem FreeSide.increment (H : FreeSide G j a b) (H' : FreeSide G k a b)
    (ha : 0 < a) (hb : 0 < b) (hj : 128 ≤ j) (hjk : j ≤ k) :
    |(cellPressure (Dual G) (2 * j) a b - cellPressure (Dual G) (2 * j) 0 b) -
      (cellPressure (Dual G) (2 * k) a b - cellPressure (Dual G) (2 * k) 0 b)| ≤
      a * (2 * (36 * localError (Fintype.card G) (2 * j))) := by
  let R := comparisonRadius (2 * j)
  have hR : 3 < R := by unfold R comparisonRadius; omega
  have h₁ : 2 * (R + 1) < 2 * j := by unfold R comparisonRadius; omega
  refine electric_increment_le ha hb hR h₁ (by omega) fun t ht ↦ ?_
  exact ⟨H.near hb (by omega) le_rfl ht.1 ht.2.le (by exact le_of_eq (by ring)),
    H'.near hb (by omega) (by omega) ht.1 ht.2.le (le_of_eq (by ring))⟩

/-- Suppose `WiredSide` at `a`, `b` on the tori of sides `2 j ≤ 2 k`, `j ≥ 128`. The increments of
the pressure from `(a, 0)` to `(a, b)` for the two sides differ by at most
`27 b localError q (2 j)`. -/
theorem WiredSide.increment [Nontrivial (Dual G)] (H : WiredSide G j a b)
    (H' : WiredSide G k a b) (ha : 0 < a) (hb : 0 < b) (hj : 128 ≤ j) (hjk : j ≤ k) :
    |(cellPressure (Dual G) (2 * j) a b - cellPressure (Dual G) (2 * j) a 0) -
      (cellPressure (Dual G) (2 * k) a b - cellPressure (Dual G) (2 * k) a 0)| ≤
      b * (27 * localError (Fintype.card G) (2 * j)) := by
  have hj' : 2 * (longChain (2 * j) + 1) + 7 ≤ 2 * j := by unfold longChain; omega
  refine magnetic_increment_le ha hb (localError_pos _ _).le hj' (by omega) ?_
  rw [card_dual]
  filter_upwards [H.1, H'.1] with m hm hm' inst
  exact ⟨hm _ le_rfl, hm' _ (by omega)⟩

end LGT.HistoryCells

namespace LGT.AbelianPotts

open SpaceTime HistoryCells

variable {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
  {a b a₀ b₀ p p₀ z C l r : ℝ}

private theorem abs_phase_aux {Z z x y T τ ε : ℝ} (hZ : 0 < Z) (hz : 0 < z)
    (h : |Real.log Z - x - Real.log z| ≤ y) (hy : y ≤ 1)
    (hT : |T / Z - 1| ≤ τ) (hε : 2 * z * y + 3 * z * τ ≤ ε) :
    |Real.exp (-x) * T - z| ≤ ε := by
  let u := Real.exp (-x) * Z
  have hu : |u - z| ≤ 2 * z * y := by
    have he := Real.abs_exp_sub_one_le (h.trans hy)
    rw [Real.exp_sub, Real.exp_log hz, sub_eq_add_neg (Real.log Z), Real.exp_add, Real.exp_log hZ,
      mul_comm Z, div_sub' hz.ne', mul_one, abs_div, abs_of_pos hz, div_le_iff₀ hz] at he
    rw [← sub_eq_add_neg] at he
    unfold u
    linarith only [he, mul_le_mul_of_nonneg_left h hz.le]
  have hu' : u ≤ 3 * z := by
    linarith only [(abs_le.mp hu).2, mul_le_mul_of_nonneg_left hy hz.le]
  refine (abs_sub_le _ u _).trans ((add_le_add ?_ hu).trans (by rwa [add_comm]))
  have h1 : Real.exp (-x) * T - u = u * (T / Z - 1) := by unfold u; field_simp
  rw [h1, abs_mul, abs_of_pos (show 0 < u by unfold u; positivity)]
  exact mul_le_mul hu' hT (abs_nonneg _) (by positivity)

/-- A pressure limit and an estimate on pressure *increments* propagate
the constant term of the axis to any phase exhausting the untwisted trace. -/
private theorem eventually_transport (h : AxisEstimate (Dual G) a₀ b₀ p₀ z) (hz : 0 < z)
    (hp : Tendsto (fun n : ℕ ↦ cellPressure (Dual G) (2 * (n + 1)) a b) atTop (𝓝 p))
    (hinc : ∀ᶠ j : ℕ in atTop, ∀ [NeZero j], ∀ᶠ n : ℕ in atTop,
      |(cellPressure (Dual G) (2 * j) a b - cellPressure (Dual G) (2 * j) a₀ b₀) -
        (cellPressure (Dual G) (2 * (n + 1)) a b - cellPressure (Dual G) (2 * (n + 1)) a₀ b₀)| ≤
        C * Real.exp (-((2 * j : ℕ) : ℝ) / 64)) :
    ∀ᶠ j : ℕ in atTop, ∀ [NeZero j], ∀ T : ℝ,
      |T / spinTrace G (2 * j) a b - 1| ≤ Real.exp (-((2 * j : ℕ) : ℝ) / 64) →
      |Real.exp (-(((2 * j : ℕ) : ℝ) ^ 3) * p) * T - z| ≤
        Real.exp (-((2 * j : ℕ) : ℝ) / 256) := by
  have ht := hp.sub (h.tendsto (L := fun n : ℕ ↦ 2 * (n + 1))
    (tendsto_two_mul.comp (tendsto_add_atTop_nat 1)))
  filter_upwards [hinc, tendsto_two_mul.eventually h, tendsto_two_mul.eventually
      (eventually_exp_div_le (by norm_num : (0 : ℝ) < 64) (by norm_num : (64 : ℝ) < 128) (C + 1) 3),
    tendsto_two_mul.eventually (eventually_exp_const_le (by norm_num : (0 : ℝ) < 128)
      (by norm_num : (128 : ℝ) < 256) (5 * z)),
    eventually_ge_atTop 1] with j hj h₀ h₁ h₂ hj' inst T hT
  let M := 2 * j
  let x := (M : ℝ)
  let τ := Real.exp (-x / 64)
  let y := Real.exp (-x / 128)
  have hx : 1 ≤ x := by unfold x; exact_mod_cast (show 1 ≤ M by unfold M; omega)
  have hτ : 0 < τ := Real.exp_pos _
  have hτ' : τ ≤ y := Real.exp_le_exp.mpr (by linarith only [hx])
  have hy : y ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hx])
  have h3 : |(cellPressure (Dual G) M a b - cellPressure (Dual G) M a₀ b₀) - (p - p₀)| ≤ C * τ :=
    le_of_tendsto ((ht.const_sub _).abs) hj
  have hZ : 0 < spinTrace G M a b := trace_exp_pottsMatrix_pos _ _ _ _
  rw [neg_mul]
  refine abs_phase_aux hZ hz ?_ hy hT (le_trans ?_ h₂)
  swap
  · linarith only [mul_le_mul_of_nonneg_left hτ' hz.le]
  have h4 : x ^ 3 * cellPressure (Dual G) M a b = Real.log (spinTrace G M a b) := by
    rw [cellPressure, twistedTrace_one, mul_div_cancel₀ _ (by exact pow_ne_zero 3 (by linarith))]
  rw [← h4]
  have h5 : (C + 1) * x ^ 3 * τ ≤ y := h₁
  have h6 : τ ≤ x ^ 3 * τ := le_mul_of_one_le_left hτ.le (one_le_pow₀ hx)
  have h7 : |x ^ 3 * (cellPressure (Dual G) M a₀ b₀ - p₀) - Real.log z| ≤ τ := h₀
  have h8 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ x ^ 3 by positivity)
  rw [← abs_of_nonneg (show 0 ≤ x ^ 3 by positivity), ← abs_mul,
      abs_of_nonneg (show 0 ≤ x ^ 3 by positivity)] at h8
  change |x ^ 3 * _ - x ^ 3 * p - Real.log z| ≤ y
  rw [abs_le]
  constructor <;> linarith only [h5, h6, (abs_le.mp h7).1, (abs_le.mp h7).2,
    (abs_le.mp h8).1, (abs_le.mp h8).2]

/-- Let `(a e^t, b)`, `l ≤ t ≤ r`, be a critical path with `b ≥ 1` and `a e^r ≥ 1`, and suppose that
the pressure converges for every `t` to a limit `P t`, continuous at `t = 0`. For all large `j` and
all nontrivial twists, the data `BoundaryData` on the torus of side `2 j` hold with both errors
`e^{-2 j / 256}`. -/
theorem eventually_boundaries [Nontrivial (Dual G)] (H : CriticalPath G a b l r)
    (h1 : 1 ≤ b) (h2 : 1 ≤ a * Real.exp r) {P : ℝ → ℝ} (hc : ContinuousAt P 0)
    (hp : ∀ t, Tendsto (fun n : ℕ ↦
      cellPressure (Dual G) (2 * (n + 1)) (a * Real.exp t) b) atTop (𝓝 (P t))) :
    ∀ᶠ j : ℕ in atTop, ∀ [NeZero j], ∀ (γ : Fin 2 → Dual G) (k : Dual G), γ ≠ 1 ∨ k ≠ 1 →
      BoundaryData G (2 * j) γ k a b l r (Real.exp (-((2 * j : ℕ) : ℝ) / 256))
        (Real.exp (-((2 * j : ℕ) : ℝ) / 256)) P := by
  have ha := H.pos
  have hb : 0 < b := zero_lt_one.trans_le h1
  have hf := H.free l ⟨le_rfl, H.left⟩
  have hw := H.wired r ⟨H.right, le_rfl⟩
  let C := 1 + 4 * (Fintype.card G : ℝ) ^ 3 * 750
  have hf' := eventually_transport (axisEstimate_site (Dual G) h1) zero_lt_one
    (hp l) (C := a * Real.exp l * (2 * (36 * C))) (by
      filter_upwards [hf, eventually_ge_atTop 128] with j h hj inst
      filter_upwards [(tendsto_add_atTop_nat 1).eventually hf, eventually_ge_atTop j] with n hn hle
      exact (FreeSide.increment h hn (by positivity) hb hj (by omega)).trans_eq
        (by unfold localError C; ring))
  have haxis := axisEstimate_bond (Dual G) h2
  rw [card_dual] at haxis
  have hw' := eventually_transport haxis (by positivity) (hp r) (C := b * (27 * C)) (by
    filter_upwards [hw, eventually_ge_atTop 128] with j h hj inst
    filter_upwards [(tendsto_add_atTop_nat 1).eventually hw, eventually_ge_atTop j] with n hn hle
    exact (WiredSide.increment h hn (by positivity) hb hj (by omega)).trans_eq
      (by unfold localError C; ring))
  filter_upwards [hf, hw, hf', hw', eventually_ge_atTop 128,
    tendsto_two_mul.eventually (eventually_exp_const_le (by norm_num : (0 : ℝ) < 64)
      (by norm_num : (64 : ℝ) < 256) (162 * b * C))] with j hF hW hF' hW' hj h inst γ k hγ
  refine ⟨hc, fun t _ ↦ hp t, H.stableBoxes (by omega) ?_, hF' _ ?_, hW' _ ?_⟩
  · simpa only [localError, C, mul_assoc] using h
  · have ht := phaseTrace_nonneg (2 * j) γ k false ha hb l
    simp only [phaseTrace, Bool.false_eq_true, ite_false, twistedTrace_one] at ht
    have hZ : 0 < spinTrace G (2 * j) (a * Real.exp l) b := trace_exp_pottsMatrix_pos _ _ _ _
    simp only [phaseTrace, ite_true]
    rw [abs_sub_comm, abs_of_nonneg
      (sub_nonneg.mpr (div_le_one_of_le₀ (sub_nonneg.mp ht) hZ.le))]
    exact hF.2 γ k
  · have ht := phaseTrace_nonneg (2 * j) γ k true ha hb r
    simp only [phaseTrace, ite_true] at ht
    have hZ : 0 < spinTrace G (2 * j) (a * Real.exp r) b := trace_exp_pottsMatrix_pos _ _ _ _
    simp only [phaseTrace, Bool.false_eq_true, ite_false, twistedTrace_one]
    rw [sub_div, div_self hZ.ne',
      sub_right_comm, sub_self, zero_sub, abs_neg, abs_of_nonneg (div_nonneg ht hZ.le)]
    exact hW.2 γ k hγ

end LGT.AbelianPotts

end
