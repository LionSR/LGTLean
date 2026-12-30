/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.BlockCount
import LGTLean.Models.DualWeights.ForwardNetwork
import LGTLean.Models.DualWeights.WilsonBounds

/-!
# Absolute convergence with symmetric group labels

Regard the two forward links of each trace as endpoints of one edge.
The sum of the squares of the Frobenius norms at each link is exactly the
dimension of its tensor power. The graph Cauchy–Schwarz inequality then
costs at most `2N` per plaquette copy, including the sum over *all* labels
of arXiv:1811.02817, equation `final_form`. In Wilson units `t = β/(2N)`
this gives a bound uniform in rank.
-/

open MeasureTheory Finset Matrix PermutationRepresentation
open LGT.DualWeights.ForwardNetwork

noncomputable section

namespace LGT.DualWeights

variable {N d L : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem tensor_column_unit {T : Type} [Fintype T] [DecidableEq T] (U : T → SU N)
    (j : T → Fin N) :
    let v := fun x : T → Fin N ↦ ∏ s, (U s : Matrix (Fin N) (Fin N) ℂ) (x s) (j s)
    star v ⬝ᵥ v = 1 := by
  have h (s : T) : ∑ i, star ((U s : Matrix (Fin N) (Fin N) ℂ) i (j s)) *
      (U s : Matrix (Fin N) (Fin N) ℂ) i (j s) = 1 := by
    have hU : (U s : Matrix (Fin N) (Fin N) ℂ)ᴴ * (U s : Matrix _ _ ℂ) = 1 := (U s).property.1.1
    simpa only [Matrix.mul_apply, conjTranspose_apply, one_apply_eq] using congrFun
      (congrFun hU (j s)) (j s)
  have he := congrArg (fun a : T → ℂ ↦ ∏ s, a s) (funext h)
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ, prod_const_one] at he
  simpa only [dotProduct, Pi.star_apply, star_prod, ← prod_mul_distrib] using he

private theorem columns {T : Type} [Fintype T] [DecidableEq T] (U : T → SU N) (j : T → Fin N) :
    (∑ r : Block (Equiv.Perm T), ∑ i : T → Fin N,
      ‖∑ π : Equiv.Perm T, r.val.coeff π * ∏ s, entry (U s) (i (π s)) (j s)‖ ^ 2) = 1 := by
  let φ : Equiv.Perm T →* Equiv.Perm (T → Fin N) :=
    { toFun := fun π ↦ Equiv.arrowCongr π (Equiv.refl _)
      map_one' := by ext; rfl
      map_mul' := by intros; ext; rfl }
  have h := sum_norm_sq_central φ (fun r : Block (Equiv.Perm T) ↦ r.val)
    (fun r ↦ r.property.commute) (fun r ↦ r.property.idem) (sum_block _)
    (fun x : T → Fin N ↦ ∏ s, entry (U s) (x s) (j s))
  simp only [groupAlgebraRep_eq_sum, sum_mulVec, smul_mulVec, permOp_mulVec, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul] at h
  exact h.trans (congrArg Complex.re (tensor_column_unit U j))

private theorem frobenius (f : ι → Oriented d L) (U : Link d L → SU N) (e : Link d L) :
    (∑ r : Block (Equiv.Perm (Forward f e)), ∑ x, ‖tensor f U e r.val x‖ ^ 2) =
      (N : ℝ) ^ Fintype.card (Forward f e) := by
  let T := Forward f e
  let E : (T → Colors N) ≃ (T → Fin N) × (T → Fin N) :=
    (Equiv.piCongrRight fun s : T ↦ if first s.val.2 then Equiv.refl _
      else Equiv.prodComm _ _).trans (Equiv.arrowProdEquivProdArrow T _ _)
  have hE (x : T → Colors N) (s : T) :
      ((E x).1 s, (E x).2 s) = atEnd s.val.2 (x s) := by
    change (if first s.val.2 then Equiv.refl (Colors N) else Equiv.prodComm _ _) (x s) = _
    unfold atEnd
    split <;> rfl
  let V (s : T) := segment U (f s.val.1) (first s.val.2)
  have h (r : Block (Equiv.Perm T)) :
      (∑ x, ‖tensor f U e r.val x‖ ^ 2) = ∑ j : T → Fin N, ∑ i : T → Fin N,
        ‖∑ π : Equiv.Perm T, r.val.coeff π * ∏ s, entry (V s) (i (π s)) (j s)‖ ^ 2 := by
    rw [sum_comm (f := fun (j i : T → Fin N) ↦
      ‖∑ π : Equiv.Perm T, r.val.coeff π * ∏ s, entry (V s) (i (π s)) (j s)‖ ^ 2),
      ← Fintype.sum_prod_type', ← E.sum_comp]
    simp only [tensor, ← hE, V]
    rfl
  rw [sum_congr rfl (fun r _ ↦ h r), sum_comm]
  rw [sum_congr rfl (fun j _ ↦ columns V j)]
  simp only [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, mul_one, T]

private theorem link_bound (f : ι → Oriented d L) (U : Link d L → SU N) (e : Link d L) :
    (∑ r : Block (Equiv.Perm (Forward f e)), Real.sqrt (∑ x, ‖tensor f U e r.val x‖ ^ 2)) ≤
      Real.sqrt ((2 * (N : ℝ)) ^ Fintype.card (Forward f e)) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ
    (fun _ : Block (Equiv.Perm (Forward f e)) ↦ (1 : ℝ))
    (fun r ↦ Real.sqrt (∑ x, ‖tensor f U e r.val x‖ ^ 2))
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), frobenius] at h
  refine h.trans ?_
  rw [mul_pow, Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  exact_mod_cast (card_blocks_perm_le (Forward f e)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le _ _))

variable [NeZero L]

/-- A rank-linear cost per copy, uniform in the number of strands per link. -/
theorem sum_norm_resolvedIntegrand_le (f : ι → Oriented d L) (U : Link d L → SU N) :
    ∑ r : ∀ e, Block (Equiv.Perm (Forward f e)),
      ‖resolvedIntegrand f (fun e ↦ (r e).val) (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ))‖ ≤
      (2 * (N : ℝ)) ^ Fintype.card ι := by
  have h (r : ∀ e, Block (Equiv.Perm (Forward f e))) :
      ‖resolvedIntegrand f (fun e ↦ (r e).val) (fun e ↦ (U e : Matrix (Fin N) (Fin N) ℂ))‖ ≤
        ∏ e, Real.sqrt (∑ x, ‖tensor f U e (r e).val x‖ ^ 2) := by
    rw [resolvedIntegrand_eq]
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_prod]
    exact (le_abs_self _).trans (GraphCauchySchwarz.abs_sum_prod_le _ (twoEnds f)
      (fun e x ↦ ‖tensor f U e (r e).val x‖))
  have hp := prod_le_prod₀ (s := univ)
    (fun e _ ↦ sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) (fun e _ ↦ link_bound f U e)
  rw [prod_univ_sum, Fintype.piFinset_univ, ← Real.sqrt_prod _ (by intros; positivity),
    prod_pow_eq_pow_sum] at hp
  refine (sum_le_sum fun r _ ↦ h r).trans (hp.trans_eq ?_)
  have hc : ∑ e, Fintype.card (Forward f e) = Fintype.card ι * 2 := by
    simpa only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_bool] using
      Fintype.card_congr (ends f).symm
  rw [hc, pow_mul, Real.sqrt_sq (by positivity)]

/-- A uniform bound independent of the number of partitions per link. -/
theorem sum_norm_resolvedWeight_le (N : ℕ) (n nbar : Plaquette d L → ℕ) :
    ∑ r : Labels n nbar, ‖resolvedWeight N n nbar r‖ ≤
      (2 * (N : ℝ)) ^ Fintype.card (Copies n nbar) := by
  unfold resolvedWeight
  have hi := fun (r : Labels n nbar) (_ : r ∈ univ) ↦
    (integrable_resolvedIntegrand (N := N) n nbar r).norm
  refine (sum_le_sum fun _ _ ↦ norm_integral_le_integral_norm _).trans ?_
  rw [← integral_finsetSum _ hi]
  refine (integral_mono (integrable_finsetSum _ hi) (integrable_const _)
    (fun U ↦ sum_norm_resolvedIntegrand_le _ U)).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

/-- Link labels of an oriented occupation function. -/
abbrev labelsOf (n : Occupations d L) := Labels (fun p ↦ n (p, true)) (fun p ↦ n (p, false))

/-- `resolvedWeight` in oriented notation. -/
abbrev resolved (N : ℕ) (n : Occupations d L) (r : labelsOf n) :=
  resolvedWeight N (fun p ↦ n (p, true)) (fun p ↦ n (p, false)) r

/-- The cardinality of the set of copies is the total occupation number. -/
theorem card_copies (n : Occupations d L) :
    Fintype.card (Copies (fun p ↦ n (p, true)) (fun p ↦ n (p, false))) = ∑ q, n q := by
  refine (Fintype.card_sigma (α := fun q : Oriented d L ↦
    Fin (if q.2 then n (q.1, true) else n (q.1, false)))).trans ?_
  exact sum_congr rfl fun ⟨p, b⟩ _ ↦ by cases b <;> simp

theorem sum_norm_resolved_le (N : ℕ) (t : ℝ) (n : Occupations d L) :
    ∑ r, ‖(taylor t n : ℂ) * resolved N n r‖ ≤ taylor (|t| * (2 * N)) n := by
  simp only [norm_mul, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_norm_resolvedWeight_le _ _ _) (norm_nonneg _)).trans_eq ?_
  rw [card_copies, ← prod_pow_eq_pow_sum, Complex.norm_real, taylor, norm_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun q _ ↦ ?_
  rw [norm_div, norm_pow, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤
    (n q).factorial), div_mul_eq_mul_div, mul_pow |t|]

theorem summable_norm_resolved (N d L : ℕ) [NeZero L] (t : ℝ) :
    Summable (fun n : Occupations d L ↦ ∑ r, ‖(taylor t n : ℂ) * resolved N n r‖) :=
  Summable.of_nonneg_of_le (fun _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _)
    (sum_norm_resolved_le N t) (summable_taylor _)

/-- Absolute values taken before summing the block labels, after the link integrals. -/
def resolvedAbsolutePartition (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  ∑' n : Occupations d L, ∑ r, ‖(taylor t n : ℂ) * resolved N n r‖

/-- Average sign (or phase) with all symmetric group labels retained. -/
def resolvedAverageSign (N d L : ℕ) [NeZero L] (t : ℝ) : ℝ :=
  partition N t (∅ : Finset (Plaquette d L)) / resolvedAbsolutePartition N d L t

theorem absolutePartition_le_resolved (N d L : ℕ) [NeZero L] (t : ℝ) :
    absolutePartition N d L t ≤ resolvedAbsolutePartition N d L t := by
  refine Summable.tsum_le_tsum ?_ (hasSum_weight N d L t).summable.norm
    (summable_norm_resolved N d L t)
  intro n
  rw [← sum_resolvedWeight, mul_sum]
  exact norm_sum_le _ _

theorem resolvedAverageSign_pos (N d L : ℕ) [NeZero L] (t : ℝ) :
    0 < resolvedAverageSign N d L t :=
  div_pos (partition_pos _ _ _) (((partition_pos _ _ _).trans_le
    (partition_le_absolutePartition N d L t)).trans_le (absolutePartition_le_resolved _ _ _ _))

/-- Summing the labels before taking absolute values can only improve the average sign. -/
theorem resolvedAverageSign_le (N d L : ℕ) [NeZero L] (t : ℝ) :
    resolvedAverageSign N d L t ≤ averageSign N d L t :=
  div_le_div_of_nonneg_left (partition_pos _ _ _).le
    ((partition_pos _ _ _).trans_le (partition_le_absolutePartition N d L t))
    (absolutePartition_le_resolved _ _ _ _)

theorem resolvedAbsolutePartition_le (N d L : ℕ) [NeZero L] {t : ℝ} (ht : 0 ≤ t) :
    resolvedAbsolutePartition N d L t ≤
      Real.exp (4 * t * N) ^ Fintype.card (Plaquette d L) := by
  have hu := Summable.tsum_le_tsum (sum_norm_resolved_le N t)
    (summable_norm_resolved N d L t) (summable_taylor _)
  rw [tsum_taylor, abs_of_nonneg ht,
    show 2 * (t * (2 * N)) = 4 * t * N by ring] at hu
  exact hu

/-- **A reverse bound uniform in rank.** At Wilson coupling `β = 2Nt`, even
with all labels the sign is bounded below by `exp(-2β #plaquettes)`. -/
theorem exp_le_resolvedAverageSign (hN : 2 ≤ N) (d : ℕ) (hL : 2 ≤ L) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-(4 * t * N)) ^ Fintype.card (Plaquette d L) ≤
      resolvedAverageSign N d L t := by
  have hp := ((partition_pos _ _ _).trans_le (partition_le_absolutePartition N d L t)).trans_le
    (absolutePartition_le_resolved _ _ _ _)
  rw [resolvedAverageSign, le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left (resolvedAbsolutePartition_le N d L ht)
    (by positivity)).trans ?_
  rw [← mul_pow, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_pow]
  exact one_le_partition hN hL t

end LGT.DualWeights
