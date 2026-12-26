/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import QICLean.Algebra.Hermitian.OrthogonalProjection
import QICLean.Analysis.ClusterExpansion.Factorization
import QICLean.Analysis.ClusterExpansion.Temperature
import QICLean.Analysis.Isometry.CoisometricCompression
import QICLean.Analysis.Isometry.FramePerturbation
import QICLean.Analysis.TraceNorm.RectangularTraceNormAlgebra

/-!
# The truncated cluster expansion relative to a conserved projection

Let `H = Σ_k h_k` be a sum of Hermitian matrices, and let `P` be an orthogonal projection that
commutes with every `h_k`. The thermal state of the system restricted to the range of `P` is
`P e^{-βH} / Tr (P e^{-βH})`. M. B. Hastings, arXiv:cond-mat/0508554, approximates `e^{-βH}` by a
power `ρ_l(β/n)^n` of the truncated cluster expansion, with an error which is small relative to
`Tr e^{-βH}`. This is not enough for the restricted system: `Tr (P e^{-βH})` may be smaller than
`Tr e^{-βH}` by a factor which is exponential in the volume, as it is for the projection to the
solutions of Gauss' law in a gauge theory.

**The remedy.** The bound of the error holds for arbitrary Hermitian matrices of bounded norm whose
adjacency graph has a bounded degree; no locality enters. Let `W` be an isometry onto the range of
`P`. As `P` commutes with the `h_k`, the compressions `W† h_k W` generate the restricted system, and
compression commutes with sums, products and exponentials. Hence `P ρ_l(β/n)^n` is the truncated
expansion for the compressed terms, and its distance to `P e^{-βH}` is small relative to
`Tr (P e^{-βH})`.

## Main definitions

* `projectedGibbsState` — the thermal state `P e^{-βH} / Tr (P e^{-βH})`.

## Main results

* `projectedGibbsState_eq_mul_mul_conjTranspose` — partial isometries that intertwine two
  Hamiltonians map the thermal states to each other.
* `ClusterExpansion.truncatedExp_mul_of_mul_eq` — the truncated expansion commutes with a matrix
  that intertwines the terms.
* `ClusterExpansion.rectangularTraceNorm_projected_sub_le` — the error of `P ρ_l(β/n)^n`, normalized
  to trace one, in trace norm.
* `ClusterExpansion.sum_largeConnected_pow_card_le` — the sum over the clusters with more than `l`
  terms which bounds the error is at most `N 2^{-l}` if `β/n` is small enough.

The bound of the error for one system is Hastings'. That it holds relative to the partition function
of the range of a conserved projection is the library's own remark. The statements mention no gauge
theory; the file moves to QICLean.
-/

open Finset Matrix SimpleGraph
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

noncomputable section

/-! ### The thermal state of a restricted system -/

section Gibbs

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- **The thermal state restricted to the range of a projection** `P` that commutes with the
Hamiltonian `H`: `P e^{-βH} / Tr (P e^{-βH})`. For `P = 1` it is the Gibbs state. -/
def projectedGibbsState (P H : Matrix ι ι ℂ) (β : ℝ) : Matrix ι ι ℂ :=
  (P * NormedSpace.exp (-(β • H))).trace⁻¹ • (P * NormedSpace.exp (-(β • H)))

/-- **Two descriptions of one restricted system have the same thermal state.** Let `W` be a partial
isometry from the range of the projection `P = W† W` to the range of `P' = W W†` which intertwines
the Hermitian Hamiltonians `H` and `H'` up to a constant. Then `W` maps the thermal state of `H` on
the range of `P` to that of `H'` on the range of `P'`: the constant drops out. -/
theorem projectedGibbsState_eq_mul_mul_conjTranspose {W : Matrix ι' ι ℂ} {P H : Matrix ι ι ℂ}
    {P' H' : Matrix ι' ι' ℂ} (hP : Wᴴ * W = P) (hP' : W * Wᴴ = P') (hWP : W * P = W)
    (hH : H.IsHermitian) (hH' : H'.IsHermitian) {c : ℝ}
    (h : H' * W = W * (H + (c : ℂ) • (1 : Matrix ι ι ℂ))) (β : ℝ) :
    projectedGibbsState P' H' β = W * projectedGibbsState P H β * Wᴴ := by
  have hA : (H + (c : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian := by
    refine hH.add ?_
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  -- the constant
  have h1 : NormedSpace.exp (-(β • (H + (c : ℂ) • (1 : Matrix ι ι ℂ)))) =
      Complex.exp (-(β * c)) • NormedSpace.exp (-(β • H)) := by
    have h2 : -(β • (H + (c : ℂ) • (1 : Matrix ι ι ℂ))) =
        -(β • H) + algebraMap ℂ (Matrix ι ι ℂ) (-(β * c)) := by
      rw [Algebra.algebraMap_eq_smul_one, neg_smul, smul_add, neg_add, mul_smul]
      rfl
    have h3 : Commute (-(β • H)) (algebraMap ℂ (Matrix ι ι ℂ) (-(β * c))) :=
      (Algebra.commutes _ _).symm
    rw [h2, Matrix.exp_add_of_commute _ _ h3, Complex.exp_eq_exp_ℂ,
      ← NormedSpace.algebraMap_exp_comm, ← Algebra.commutes, ← Algebra.smul_def]
  -- the exponentials are intertwined
  have h2 : NormedSpace.exp (-(β • H')) * W =
      W * NormedSpace.exp (-(β • (H + (c : ℂ) • (1 : Matrix ι ι ℂ)))) :=
    (mul_exp_eq_exp_mul_of_mul_eq W _ _ (by
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, h])).symm
  have h3 : P' * NormedSpace.exp (-(β • H')) =
      Complex.exp (-(β * c)) • (W * (P * NormedSpace.exp (-(β • H))) * Wᴴ) := by
    have h4 := congrArg conjTranspose h2
    rw [conjTranspose_mul, conjTranspose_mul, (hA.smul (IsSelfAdjoint.all β)).neg.exp.eq,
      (hH'.smul (IsSelfAdjoint.all β)).neg.exp.eq] at h4
    rw [← hP', Matrix.mul_assoc, h4, h1, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc W P,
      hWP, Matrix.mul_assoc]
  have h4 : (W * (P * NormedSpace.exp (-(β • H))) * Wᴴ).trace =
      (P * NormedSpace.exp (-(β • H))).trace := by
    rw [trace_mul_cycle, hP, ← Matrix.mul_assoc]
    nth_rw 1 [← hP]
    rw [Matrix.mul_assoc Wᴴ, hWP, hP]
  rw [projectedGibbsState, projectedGibbsState, h3, trace_smul, h4, smul_eq_mul, mul_inv, smul_smul,
    mul_right_comm, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul, Matrix.mul_smul,
    Matrix.smul_mul]

end Gibbs

namespace ClusterExpansion

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Intertwiners -/

section Intertwiner

variable {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (G : SimpleGraph κ) [DecidableRel G.Adj]
  (large : Finset κ → Prop) {h : κ → Matrix ι ι ℂ} {h' : κ → Matrix ι' ι' ℂ} {W : Matrix ι ι' ℂ}

omit [Fintype κ] [DecidableEq κ] in
theorem exp_neg_smul_sum_mul_of_mul_eq (hW : ∀ k, h k * W = W * h' k) (D : Finset κ) (β : ℝ) :
    NormedSpace.exp (-(β • ∑ k ∈ D, h k)) * W = W * NormedSpace.exp (-(β • ∑ k ∈ D, h' k)) := by
  refine (mul_exp_eq_exp_mul_of_mul_eq W _ _ ?_).symm
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum,
    Matrix.sum_mul]
  exact congrArg _ (congrArg _ (Finset.sum_congr rfl fun k _ ↦ (hW k).symm))

/-- **The truncated expansion commutes with intertwiners**: if `h_k W = W h'_k` for every `k`, then
`ρ_l(β) W = W ρ'_l(β)` for the truncated expansions of the two families. -/
theorem truncatedExp_mul_of_mul_eq (hW : ∀ k, h k * W = W * h' k) (β : ℝ) :
    truncatedExp G large h β * W = W * truncatedExp G large h' β := by
  classical
  rw [truncatedExp_eq_sum_clusterOp, truncatedExp_eq_sum_clusterOp, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [clusterOp, clusterOp, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, exp_neg_smul_sum_mul_of_mul_eq hW]

theorem pow_mul_of_mul_eq {A : Matrix ι ι ℂ} {A' : Matrix ι' ι' ℂ} (h : A * W = W * A') (n : ℕ) :
    A ^ n * W = W * A' ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Matrix.mul_assoc, h, ← Matrix.mul_assoc, ih, Matrix.mul_assoc,
      ← pow_succ]

end Intertwiner

omit [DecidableEq ι] in
/-- An orthogonal projection is `W W†` for an isometry `W` from a coordinate space. -/
theorem _root_.IsOrthogonalProjection.exists_isometry_eq {P : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjection P) :
    ∃ (r : ℕ) (W : Matrix ι (Fin r) ℂ), Wᴴ * W = 1 ∧ W * Wᴴ = P := by
  let e := Fintype.equivFin ι
  have h1 : IsOrthogonalProjection (P.submatrix e.symm e.symm) :=
    ⟨hP.1.submatrix _, by rw [submatrix_mul_equiv, hP.2]⟩
  obtain ⟨r, W, hW, hW'⟩ := h1.exists_range_isometry
  refine ⟨r, W.submatrix e id, ?_, ?_⟩
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hW, submatrix_one _ Function.injective_id]
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hW',
      submatrix_submatrix]
    simp

/-! ### The error relative to the restricted partition function -/

section Error

variable (G : SimpleGraph κ) [DecidableRel G.Adj] (large : Finset κ → Prop)

/-- **The error of the truncated expansion relative to a conserved projection.** Let the Hermitian
matrices `h_k` have norm at most `J`, and let the orthogonal projection `P ≠ 0` commute with all of
them. If the exponential bound of Hastings, arXiv:cond-mat/0508554v3, lines 1334–1347, for the
truncated expansion with `n` factors is at most `ε < 1`, then `P ρ_l(β/n)^n`, normalized to trace
one, is within `2 ε` of the thermal state `P e^{-βH} / Tr (P e^{-βH})` of the restricted system in
trace norm. -/
theorem rectangularTraceNorm_projected_sub_le {h : κ → Matrix ι ι ℂ}
    (hh : ∀ k, (h k).IsHermitian) {J : ℝ} (hJ : ∀ k, ‖h k‖ ≤ J) {P : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjection P) (hP0 : P ≠ 0) (hcomm : ∀ k, Commute P (h k)) {β : ℝ}
    (hβ : 0 ≤ β) {S : ℝ}
    (hS : ∀ C ∈ largeConnected G large, ((#C : ℝ) + #(boundary G C)) ≤ S * #C) {n : ℕ}
    (hn : 0 < n) (hn2 : Even n) {ε : ℝ} (hε : ε < 1)
    (hy : Real.exp (n * ∑ C ∈ largeConnected G large,
      ((Real.exp (β / n * J) - 1) * Real.exp (S * J * (β / n))) ^ #C) - 1 ≤ ε) :
    (P * truncatedExp G large h (β / n) ^ n).PosSemidef ∧
      (P * truncatedExp G large h (β / n) ^ n).trace ≠ 0 ∧
      rectangularTraceNorm (projectedGibbsState P (∑ k, h k) β -
        (P * truncatedExp G large h (β / n) ^ n).trace⁻¹ •
          (P * truncatedExp G large h (β / n) ^ n)) ≤ 2 * ε := by
  obtain ⟨r, W, hW, rfl⟩ := hP.exists_isometry_eq
  -- the compressed terms
  let h' (k : κ) : Matrix (Fin r) (Fin r) ℂ := Wᴴ * h k * W
  have hint (k : κ) : h k * W = W * h' k := by
    calc h k * W = h k * (W * Wᴴ) * W := by rw [← Matrix.mul_assoc, Matrix.mul_assoc _ Wᴴ, hW,
          Matrix.mul_one]
      _ = W * Wᴴ * h k * W := by rw [(hcomm k).eq]
      _ = W * h' k := by simp only [h', Matrix.mul_assoc]
  have hh' (k : κ) : (h' k).IsHermitian := isHermitian_conjTranspose_mul_mul W (hh k)
  have hW1 : ‖W‖ ≤ 1 := l2_opNorm_le_one_of_conjTranspose_mul_self_eq_one hW
  have hJ' (k : κ) : ‖h' k‖ ≤ J := by
    have hJ0 : 0 ≤ J := (norm_nonneg _).trans (hJ k)
    calc ‖h' k‖ ≤ ‖Wᴴ‖ * ‖h k‖ * ‖W‖ := (l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * J * 1 := by
          rw [l2_opNorm_conjTranspose]
          gcongr
          exact hJ k
      _ = J := by ring
  -- both operators come from the compressed system
  have key {A : Matrix ι ι ℂ} {A' : Matrix (Fin r) (Fin r) ℂ} (hA : A * W = W * A')
      (hA' : A.IsHermitian) (hA'' : A'.IsHermitian) : W * Wᴴ * A = W * A' * Wᴴ := by
    have h1 := congrArg conjTranspose hA
    rw [conjTranspose_mul, conjTranspose_mul, hA'.eq, hA''.eq] at h1
    rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc]
  have hH' : (∑ k, h' k).IsHermitian :=
    (isSelfAdjoint_sum _ fun k _ ↦ (hh' k).isSelfAdjoint).isHermitian
  have hH : (∑ k, h k).IsHermitian :=
    (isSelfAdjoint_sum _ fun k _ ↦ (hh k).isSelfAdjoint).isHermitian
  have hexp : W * Wᴴ * NormedSpace.exp (-(β • ∑ k, h k)) =
      W * NormedSpace.exp (-(β • ∑ k, h' k)) * Wᴴ :=
    key (exp_neg_smul_sum_mul_of_mul_eq hint univ β)
      (hH.smul (IsSelfAdjoint.all β)).neg.exp (hH'.smul (IsSelfAdjoint.all β)).neg.exp
  have htr : W * Wᴴ * truncatedExp G large h (β / n) ^ n =
      W * truncatedExp G large h' (β / n) ^ n * Wᴴ :=
    key (pow_mul_of_mul_eq (truncatedExp_mul_of_mul_eq G large hint _) n)
      ((isHermitian_truncatedExp G large hh _).pow n)
      ((isHermitian_truncatedExp G large hh' _).pow n)
  have htrace (A : Matrix (Fin r) (Fin r) ℂ) : (W * A * Wᴴ).trace = A.trace := by
    rw [trace_mul_cycle, hW, Matrix.one_mul]
  have hr : Nonempty (Fin r) := by
    rcases isEmpty_or_nonempty (Fin r) with h1 | h1
    · refine absurd ?_ hP0
      ext i j
      simp [Matrix.mul_apply]
    · exact h1
  -- the error of the compressed system
  have hA : (-(β • ∑ k, h' k)).IsHermitian := (hH'.smul (IsSelfAdjoint.all β)).neg
  have hρ : 0 < (NormedSpace.exp (-(β • ∑ k, h' k))).trace.re := by
    rw [hA.re_trace_exp_eq_sum]
    exact Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
  have hερ : 0 ≤ ε := by
    refine le_trans (sub_nonneg.2 (Real.one_le_exp (mul_nonneg n.cast_nonneg
      (sum_nonneg fun C _ ↦ ?_)))) hy
    rcases C.eq_empty_or_nonempty with rfl | ⟨k, -⟩
    · simp
    · have hJ0 : 0 ≤ J := (norm_nonneg _).trans (hJ k)
      exact pow_nonneg (mul_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
        (Real.exp_pos _).le) _
  have h1 := re_trace_sqrt_sub_le_of_forall_norm_trace_mul_sub_le hερ hρ.le
    (σ := truncatedExp G large h' (β / n) ^ n) fun O ↦ by
      rw [← Matrix.trace_sub, ← Matrix.mul_sub]
      refine (norm_trace_mul_exp_sub_truncatedExp_pow_le G large hH' rfl hh' hJ' O hβ hS
        hn).trans ?_
      rw [mul_comm ε]
      gcongr
  have hρP : (NormedSpace.exp (-(β • ∑ k, h' k))).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp hA.isSelfAdjoint.exp_nonneg
  have hσP := posSemidef_truncatedExp_pow G large hh' (β / n) hn2
  rw [projectedGibbsState, hexp, htr, htrace, htrace]
  refine ⟨hσP.mul_mul_conjTranspose_same W, trace_ne_zero_of_re_trace_sqrt_sub_le hρ hε h1, ?_⟩
  have h2 := re_trace_sqrt_normalized_sub_le hρP hσP hρ hε h1
  have h3 (a b : ℂ) (A B : Matrix (Fin r) (Fin r) ℂ) :
      a • (W * A * Wᴴ) - b • (W * B * Wᴴ) = W * (a • A - b • B) * Wᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.smul_mul]
  rw [h3, rectangularTraceNorm_isometry_sandwich _ W W hW hW, rectangularTraceNorm_eq_re_trace_abs]
  exact h2

variable {Δ : ℕ}

omit [DecidableEq κ] in
/-- The clusters with more than `l` terms contribute at most `N 2^{-l}` to the bound of the error,
where `N` is the number of the terms, if the weight `y` of one term is at most `1 / (2 x)` with
`x = max 1 Δ²`, the constant of the count of the connected sets of terms. -/
theorem sum_largeConnected_pow_card_le (hΔ : ∀ k, G.degree k ≤ Δ) (l : ℕ) {y : ℝ} (hy : 0 ≤ y)
    (hxy : (max 1 (Δ ^ 2) : ℕ) * y ≤ 1 / 2) :
    ∑ C ∈ largeConnected G (fun C ↦ l < #C), y ^ #C ≤ Fintype.card κ * (1 / 2) ^ l := by
  classical
  have hcount (k : ℕ) : (#{C ∈ largeConnected G (fun C ↦ l < #C) | #C = k} : ℝ) ≤
      Fintype.card κ * ((max 1 (Δ ^ 2) : ℕ) : ℝ) ^ k := by
    have h1 : #{C ∈ largeConnected G (fun C ↦ l < #C) | #C = k} ≤
        Fintype.card κ * (max 1 (Δ ^ 2)) ^ k := by
      refine le_trans (card_le_card fun C hC ↦ ?_) (card_connected_induce_le_exponential G hΔ k)
      obtain ⟨hC, hCk⟩ := mem_filter.1 hC
      exact mem_filter.2 ⟨mem_univ _, hCk, ((mem_largeConnected G).1 hC).1⟩
    exact_mod_cast h1
  refine (sum_pow_le_of_card_le (fun C hC ↦ ((mem_largeConnected G).1 hC).2) hcount
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hy (by linarith)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have h0 : 0 ≤ ((max 1 (Δ ^ 2) : ℕ) : ℝ) * y := mul_nonneg (Nat.cast_nonneg _) hy
  exact (pow_succ_div_one_sub_le h0 hxy l).trans (pow_le_pow_left₀ h0 hxy l)

/-- **An explicit high temperature.** If `12 (Δ + 1)² a ≤ 1`, where `a` is the product of the
inverse temperature and of the norm of a term, then the weight `y = (e^a - 1) e^{(Δ + 1) a}` of one
term satisfies `max 1 Δ² · y ≤ 1/2`. -/
theorem max_mul_exp_sub_one_mul_exp_le {a : ℝ} (ha : 0 ≤ a) (h : 12 * ((Δ : ℝ) + 1) ^ 2 * a ≤ 1) :
    ((max 1 (Δ ^ 2) : ℕ) : ℝ) * ((Real.exp a - 1) * Real.exp ((Δ + 1) * a)) ≤ 1 / 2 := by
  have hΔ0 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg _
  have h1 : (1 : ℝ) ≤ (Δ + 1) ^ 2 := by nlinarith
  have hx : ((max 1 (Δ ^ 2) : ℕ) : ℝ) ≤ (Δ + 1) ^ 2 := by
    push_cast
    exact max_le h1 (by nlinarith)
  have ha1 : a ≤ 1 := by nlinarith
  have h2 : Real.exp a - 1 ≤ 2 * a := by
    have := (abs_le.1 (Real.abs_exp_sub_one_le (abs_le.2 ⟨by linarith, ha1⟩))).2
    rwa [abs_of_nonneg ha] at this
  have h3 : Real.exp ((Δ + 1) * a) ≤ 3 := by
    refine (Real.exp_le_exp.2 (?_ : (Δ + 1) * a ≤ 1)).trans
      (Real.exp_one_lt_three.le)
    nlinarith [mul_nonneg hΔ0 ha, mul_nonneg (mul_nonneg hΔ0 hΔ0) ha]
  have h4 : 0 ≤ Real.exp a - 1 := sub_nonneg.2 (Real.one_le_exp ha)
  calc _ ≤ ((Δ : ℝ) + 1) ^ 2 * (2 * a * 3) := by gcongr
    _ ≤ 1 / 2 := by linarith

/-- **The error of the truncated expansion relative to a conserved projection, explicitly.** Let
the `N` Hermitian terms `h_k` have norm at most `J`, let each of them be adjacent to at most `Δ`
others, and let the orthogonal projection `P ≠ 0` commute with all of them. If the even number `n`
of factors is at least `12 (Δ + 1)² J β`, and `4 n N ≤ ε 2^l` with `ε ≤ 1`, then `P ρ_l(β/n)^n`,
normalized to trace one, is within `ε` of the thermal state `P e^{-βH} / Tr (P e^{-βH})` in trace
norm. The clusters retained in `ρ_l` are those with at most `l` terms. -/
theorem rectangularTraceNorm_projected_sub_le_of_le (hΔ : ∀ k, G.degree k ≤ Δ)
    {h : κ → Matrix ι ι ℂ} (hh : ∀ k, (h k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ k, ‖h k‖ ≤ J) {P : Matrix ι ι ℂ} (hP : IsOrthogonalProjection P) (hP0 : P ≠ 0)
    (hcomm : ∀ k, Commute P (h k)) {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n) (hn2 : Even n)
    (hnβ : 12 * ((Δ : ℝ) + 1) ^ 2 * J * β ≤ n) {l : ℕ} {ε : ℝ} (hε : ε ≤ 1)
    (hl : 4 * n * Fintype.card κ ≤ ε * 2 ^ l) :
    (P * truncatedExp G (fun C ↦ l < #C) h (β / n) ^ n).PosSemidef ∧
      (P * truncatedExp G (fun C ↦ l < #C) h (β / n) ^ n).trace ≠ 0 ∧
      rectangularTraceNorm (projectedGibbsState P (∑ k, h k) β -
        (P * truncatedExp G (fun C ↦ l < #C) h (β / n) ^ n).trace⁻¹ •
          (P * truncatedExp G (fun C ↦ l < #C) h (β / n) ^ n)) ≤ ε := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have ha : 0 ≤ β / n * J := by positivity
  have h1 : ((max 1 (Δ ^ 2) : ℕ) : ℝ) * ((Real.exp (β / n * J) - 1) *
      Real.exp ((Δ + 1) * J * (β / n))) ≤ 1 / 2 := by
    have h2 := max_mul_exp_sub_one_mul_exp_le (Δ := Δ) ha (by
      rw [← mul_div_right_comm, ← mul_div_assoc, div_le_one hn0]
      linarith)
    rwa [show ((Δ : ℝ) + 1) * J * (β / n) = (Δ + 1) * (β / n * J) by ring]
  have h2 := sum_largeConnected_pow_card_le G hΔ l (mul_nonneg
    (sub_nonneg.2 (Real.one_le_exp ha)) (Real.exp_pos _).le) h1
  have h3 : n * (Fintype.card κ * (1 / 2 : ℝ) ^ l) ≤ ε / 4 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, ← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have h4 : (n : ℝ) * ∑ C ∈ largeConnected G (fun C ↦ l < #C), ((Real.exp (β / n * J) - 1) *
      Real.exp ((Δ + 1) * J * (β / n))) ^ #C ≤ ε / 4 :=
    (mul_le_mul_of_nonneg_left h2 hn0.le).trans h3
  have h5 : 0 ≤ (n : ℝ) * ∑ C ∈ largeConnected G (fun C ↦ l < #C), ((Real.exp (β / n * J) - 1) *
      Real.exp ((Δ + 1) * J * (β / n))) ^ #C :=
    mul_nonneg hn0.le (sum_nonneg fun C _ ↦ pow_nonneg (mul_nonneg
      (sub_nonneg.2 (Real.one_le_exp ha)) (Real.exp_pos _).le) _)
  have h6 := rectangularTraceNorm_projected_sub_le G (fun C ↦ l < #C) hh hJ hP hP0 hcomm hβ
    (S := Δ + 1) (fun C _ ↦ by exact_mod_cast card_add_card_boundary_le G hΔ C) hn hn2
    (ε := ε / 2) (by linarith) (by
      have h7 := (abs_le.1 (Real.abs_exp_sub_one_le (abs_le.2 ⟨by linarith, by linarith⟩ :
        |(n : ℝ) * ∑ C ∈ largeConnected G (fun C ↦ l < #C), ((Real.exp (β / n * J) - 1) *
          Real.exp ((Δ + 1) * J * (β / n))) ^ #C| ≤ 1))).2
      rw [abs_of_nonneg h5] at h7
      linarith)
  exact ⟨h6.1, h6.2.1, h6.2.2.trans_eq (by ring)⟩

end Error

end ClusterExpansion
