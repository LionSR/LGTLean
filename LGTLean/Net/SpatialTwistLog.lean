/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TwistRatio
import LGTLean.Net.OrderedGibbs
import LGTLean.Net.PottsSiteMeans

/-!
# The dependence of a twisted Potts trace on the coupling

For the quantum Potts model on the `M × M` torus with the couplings `a` of the bonds and `b` of the
sites and spatial twists `γ`, let `Z_γ(a, b) = tr e^{M H_γ}` with the Potts matrix `H_γ`, and let
`R(b) = Z_γ(a, b) / Z_1(a, b)` be the ratio of the traces with and without twist
(`LGT.SpaceTime.twistRatio M γ 1 a b`). Then for all `b` and `c`

`|log Z_γ(a, c) - log Z_γ(a, b)| ≤ |c - b| M³` and `log R(c) - log R(b) ≤ 2 |c - b| M³`.

The term with the coefficient `b` is a sum over the `M²` sites of averages over one spin, each with
a thermal mean of modulus at most one, and the Peierls–Bogoliubov inequality compares the traces at
two couplings. Hence `R` can only change from one given value to another over an interval of `b`
with a length of at least order `M⁻³`.

## Main results

* `LGT.SpaceTime.log_twistRatio_sub_le`: the second inequality.
-/

open Matrix Finset
open scoped Matrix.Norms.Operator

noncomputable section

namespace LGT.SpaceTime

open PottsTrace TraceSpectrum

variable {M : ℕ} [NeZero M] {K : Type*} [CommGroup K] [Fintype K] [DecidableEq K]
    {a b c : ℝ} {γ : Fin 2 → K}

private theorem abs_siteMean_le (M : ℕ) [NeZero M] (γ : Fin 2 → K) (a b : ℝ) :
    |perturbedMean (a • bondMatrix (M := M) γ) (siteSum (Fin 2 → ZMod M) K) M b| ≤
      (M : ℝ) ^ 2 := by
  let X := Fin 2 → ZMod M
  let H := pottsMatrix (M := M) γ a b
  let N := NormedSpace.exp (((M : ℝ) / 2) • H)
  have ht : Hᵀ = H := by simpa using (isHermitian_pottsMatrix (M := M) γ a b).eq
  have hNt : Nᵀ = N := by unfold N; rw [← exp_transpose, transpose_smul, ht]
  have hNN : N * Nᵀ = NormedSpace.exp ((M : ℝ) • H) := by
    rw [hNt]
    unfold N
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
  have hN : 0 < (N * Nᵀ).trace := by rw [hNN]; exact trace_exp_pottsMatrix_pos _ _ _ _
  change |(siteSum X K * NormedSpace.exp ((M : ℝ) • H)).trace /
    (NormedSpace.exp ((M : ℝ) • H)).trace| ≤ _
  rw [← hNN, siteSum_eq_sum_shift, Matrix.sum_mul, trace_sum, abs_div, abs_of_pos hN,
    div_le_iff₀ hN]
  have hq : (0 : ℝ) < Fintype.card K := by positivity
  have hcard : (Fintype.card X : ℝ) = (M : ℝ) ^ 2 := by
    simp [X, ZMod.card]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum
    (g := fun _ ↦ (N * Nᵀ).trace) fun v _ ↦ ?_).trans_eq ?_)
  swap
  · simp only [sum_const, card_univ, nsmul_eq_mul, hcard]
  rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Matrix.sum_mul, trace_sum, abs_mul,
    abs_of_pos (inv_pos.mpr hq)]
  refine (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun g _ ↦ abs_trace_shiftOperator_mul_le (fun _ ↦ zero_le_one)
      (fun _ ↦ le_rfl) _ N)) (inv_pos.mpr hq).le).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hq.ne']

private theorem log_trace_le (M : ℕ) [NeZero M] (γ : Fin 2 → K) (a b c : ℝ) :
    Real.log (NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) γ a c)).trace -
      Real.log (NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) γ a b)).trace ≤
        |c - b| * (M : ℝ) ^ 3 := by
  have ht := log_trace_tangent ((isHermitian_bondMatrix (M := M) γ).smul (IsSelfAdjoint.all a))
    isHermitian_siteSum M c b
  have hs := abs_siteMean_le M γ a c
  let z := perturbedMean (a • bondMatrix (M := M) γ) (siteSum (Fin 2 → ZMod M) K) M c
  have hp : (c - b) * (M * z) ≤ |c - b| * (M : ℝ) ^ 3 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul, Nat.abs_cast, pow_succ, mul_comm ((M : ℝ) ^ 2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by positivity)) (abs_nonneg _)
  unfold z at hp
  unfold pottsMatrix
  linarith only [ht, hp]

/-- Without a temporal twist the ratio is `tr e^{M H_γ} / tr e^{M H_1}`. -/
theorem spatial_twistRatio_eq (M : ℕ) [NeZero M] (γ : Fin 2 → K) (a b : ℝ) :
    twistRatio M γ 1 a b =
      (NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) γ a b)).trace /
      (NormedSpace.exp ((M : ℝ) • pottsMatrix (M := M) (1 : Fin 2 → K) a b)).trace := by
  have h : shiftOperator (fun _ ↦ 1) (fun _ : Fin 2 → ZMod M ↦ (1 : K)) = 1 := by
    ext x y
    simp [shiftOperator, Matrix.one_apply, show (fun _ : Fin 2 → ZMod M ↦ (1 : K)) = 1 from rfl]
  rw [twistRatio, twistedTrace, h, one_mul]

/-- For spatial twists `γ` and couplings `b`, `c` of the sites, the ratio `R` of the traces with and
without twist satisfies `log R(c) - log R(b) ≤ 2 |c - b| M³`. -/
theorem log_twistRatio_sub_le (M : ℕ) [NeZero M] (γ : Fin 2 → K) (a b c : ℝ) :
    Real.log (twistRatio M γ 1 a c) - Real.log (twistRatio M γ 1 a b) ≤
      2 * |c - b| * (M : ℝ) ^ 3 := by
  rw [spatial_twistRatio_eq, spatial_twistRatio_eq,
    Real.log_div (trace_exp_pottsMatrix_pos _ _ _ _).ne' (trace_exp_pottsMatrix_pos _ _ _ _).ne',
    Real.log_div (trace_exp_pottsMatrix_pos _ _ _ _).ne' (trace_exp_pottsMatrix_pos _ _ _ _).ne']
  have hu := log_trace_le M (1 : Fin 2 → K) a c b
  rw [abs_sub_comm] at hu
  linarith only [hu, log_trace_le M γ a b c]

end LGT.SpaceTime

end
