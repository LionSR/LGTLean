/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.FlowComparison
import LGTLean.Net.ProductFormula.InterlacedEvolution
import LGTLean.Net.SchriefferWolff.ConjugationStep

/-!
# An observable under a sequence of evolutions

Let `W = e^{-iH_{N-1}} ⋯ e^{-iH_0}` with self-adjoint elements `H_n` of a C*-algebra. For every
element `O`, with `P_n = Σ_{l<n} [H_l, O]` (`ManyBody.norm_conjIsometry_stepProd_sub_le`),
`‖W* O W - O‖ ≤ ‖P_N‖ + Σ_{n<N} (‖[H_n, P_{n+1}]‖ + ‖[H_n, [H_n, O]]‖ / 2)`.
If the commutators `[H_l, O]` cancel over a few steps, then the change of `O` is of the second order
in the `H_n`, and only the commutators with the parts of `H_n` that do not commute with the `P_n`
enter: for local terms neither the volume nor the norms of the parts that commute with `O` do.

*Proof.* The bound is a telescoping sum for the observable `O - i P_n`, whose second summand, a
corrector, cancels the first order (`ManyBody.norm_conjIsometry_stepProd_sub_le_of_corrector`).

This file mentions no gauge theory and belongs in QICLean.
-/

open Finset NormedSpace LGT.PeriodicAverage

namespace ManyBody

variable {A : Type*} [CStarAlgebra A]

/-! ### Correctors -/

/-- **The observable with a corrector.** Let `W_n = E_{n-1} ⋯ E_0` be a product of unitaries, let
`O_n` be a sequence of elements of a C*-algebra, and let `Y_n` be any sequence, the corrector. Then
`‖W_N* O_N W_N - O_0‖ ≤ ‖Y_N‖ + ‖Y_0‖ + Σ_{n<N} ‖E_n* (O_{n+1} + Y_{n+1}) E_n - (O_n + Y_n)‖`. -/
theorem norm_conjIsometry_stepProd_sub_le_of_corrector (E : ℕ → unitary A) (O Y : ℕ → A) (N : ℕ) :
    ‖conjIsometry (stepProd E N) (O N) - O 0‖ ≤ ‖Y N‖ + ‖Y 0‖ +
      ∑ n ∈ range N, ‖conjIsometry (E n) (O (n + 1) + Y (n + 1)) - (O n + Y n)‖ := by
  have h1 : ‖conjIsometry (stepProd E N) (O N + Y N) - (O 0 + Y 0)‖ ≤
      ∑ n ∈ range N, ‖conjIsometry (E n) (O (n + 1) + Y (n + 1)) - (O n + Y n)‖ := by
    induction N with
    | zero => simp [conjIsometry_apply]
    | succ N ih =>
      rw [sum_range_succ, stepProd_succ, conjIsometry_mul_apply]
      have h2 : conjIsometry (stepProd E N) (conjIsometry (E N) (O (N + 1) + Y (N + 1))) -
          (O 0 + Y 0) = (conjIsometry (stepProd E N) (O N + Y N) - (O 0 + Y 0)) +
            conjIsometry (stepProd E N)
              (conjIsometry (E N) (O (N + 1) + Y (N + 1)) - (O N + Y N)) := by
        rw [map_sub]; abel
      rw [h2]
      refine (norm_add_le _ _).trans (add_le_add ih ?_)
      rw [LinearIsometryEquiv.norm_map]
  have h2 : conjIsometry (stepProd E N) (O N) - O 0 =
      (conjIsometry (stepProd E N) (O N + Y N) - (O 0 + Y 0)) -
        conjIsometry (stepProd E N) (Y N) + Y 0 := by
    rw [map_add]; abel
  rw [h2]
  refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) le_rfl).trans ?_)
  rw [LinearIsometryEquiv.norm_map]
  linarith

/-! ### Many steps -/

/-- **An observable under a sequence of evolutions.** Let `E_n = e^{-iH_n}` with self-adjoint
elements `H_n` of a C*-algebra, and `W = E_{N-1} ⋯ E_0`. For every element `O`, with the partial
sums `P_n = Σ_{l<n} [H_l, O]`, `‖W* O W - O‖ ≤ ‖P_N‖ + Σ_{n<N} (‖[H_n, P_{n+1}]‖ + ‖[H_n, [H_n, O]]‖
/ 2)`. Parts of the `H_n` that commute with `O` enter only through their commutators with the other
parts. -/
theorem norm_conjIsometry_stepProd_sub_le {H : ℕ → A} (hH : ∀ n, IsSelfAdjoint (H n))
    {E : ℕ → unitary A} (hE : ∀ n, (E n : A) = exp ((-1 : ℝ) • (Complex.I • H n))) (O : A) (N : ℕ) :
    ‖conjIsometry (stepProd E N) O - O‖ ≤ ‖∑ l ∈ range N, ⁅H l, O⁆‖ +
      ∑ n ∈ range N, (‖⁅H n, ∑ l ∈ range (n + 1), ⁅H l, O⁆⁆‖ + ‖⁅H n, ⁅H n, O⁆⁆‖ / 2) := by
  have hflow : ∀ n X, conjIsometry (E n) X = flow (H n) 1 X := fun n X ↦ by
    let _ : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
    have h1 : star (E n : A) = exp ((1 : ℝ) • (Complex.I • H n)) := by
      rw [hE, star_exp, star_smul, star_smul, (hH n).star_eq]
      simp
    rw [conjIsometry_apply, h1, hE, flow]
  set P : ℕ → A := fun n ↦ ∑ l ∈ range n, ⁅H l, O⁆ with hP
  have h := norm_conjIsometry_stepProd_sub_le_of_corrector E (fun _ ↦ O)
    (fun n ↦ -(Complex.I • P n)) N
  have h0 : P 0 = 0 := by simp [hP]
  simp only [norm_neg, norm_smul, Complex.norm_I, one_mul, h0, norm_zero, add_zero] at h
  refine h.trans (add_le_add le_rfl (sum_le_sum fun n _ ↦ ?_))
  have h1 : conjIsometry (E n) (O + -(Complex.I • P (n + 1))) - (O + -(Complex.I • P n)) =
      (flow (H n) 1 O - O - (1 : ℝ) • (Complex.I • ⁅H n, O⁆)) -
        Complex.I • (flow (H n) 1 (P (n + 1)) - P (n + 1)) := by
    have h2 : P (n + 1) = P n + ⁅H n, O⁆ := sum_range_succ _ _
    rw [map_add, map_neg, map_smul, hflow, hflow, one_smul, smul_sub]
    nth_rewrite 3 [h2]
    rw [smul_add]
    abel
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Complex.norm_I, one_mul, add_comm]
  refine add_le_add ((norm_flow_sub_le _ 1 (hH n)).trans_eq (by rw [abs_one, one_mul])) ?_
  have h3 : star (Complex.I • H n) = -(Complex.I • H n) := by
    rw [star_smul, (hH n).star_eq, Complex.star_def, Complex.conj_I, neg_smul]
  have h4 := norm_flow_sub_sub_le h3 O zero_le_one
  have h5 : -Complex.I • Complex.I • H n = H n := by rw [smul_smul]; simp
  simp only [h5, smul_lie', norm_smul, Complex.norm_I, one_mul] at h4
  rw [show ⁅H n, Complex.I • ⁅H n, O⁆⁆ = Complex.I • ⁅H n, ⁅H n, O⁆⁆ by
    rw [Ring.lie_def (H n), Ring.lie_def (H n) ⁅H n, O⁆, mul_smul_comm, smul_mul_assoc, smul_sub],
    norm_smul, Complex.norm_I, one_mul] at h4
  exact h4.trans_eq (by ring)

end ManyBody
