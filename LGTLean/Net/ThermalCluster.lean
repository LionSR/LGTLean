/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import QICLean.Algebra.Combinatorics.ConnectedSetCount
import QICLean.Analysis.ClusterExpansion.Temperature
import QICLean.Entropy.Relative.LiebTraceExponential

/-!
# The cluster expansion of a Gibbs state with energies of the sites that are not bounded

Let `H` be a Hermitian matrix, `h_k` Hermitian matrices with `‖h_k‖ ≤ J`, and `G` a graph on the
labels `k`. In applications `H = u + ∑_k h_k` with energies `u` of the single sites, and two labels
are adjacent if `h_k` and `h_{k'}` act on a common site. Hastings' truncated operator keeps in
`e^{-tH}` the words in the `h_k` without large clusters. In QICLean
(`ClusterExpansion.truncatedExp`) it is defined for `H = ∑_k h_k`, so that all terms of `H` have to
be bounded. By inclusion and exclusion it is a sum of `ClusterExpansion.clusterPart`, in which `H`
is arbitrary, and this is the definition here (`ClusterExpansion.truncatedGibbs`).

**The error does not depend on the norm of `H`, only on that of the terms `h_k`**
(`ClusterExpansion.norm_trace_mul_exp_sub_truncatedGibbs_pow_le`). No commutation relation is used;
the graph enters through the number of connected sets of labels. With clusters of at most `l` labels
and `n` factors at the inverse temperature `β / n`, `N` the number of the labels,

`‖e^{-βH} - ρ_l(β/n)^n‖₁ ≤ (exp(n N 2^{-l}) - 1) tr e^{-βH}`

if `β/n` is small in terms of `J` and the degree of the graph
(`ClusterExpansion.norm_trace_mul_exp_sub_truncatedGibbs_pow_le_two_pow`).

**On a subspace** (`ClusterExpansion.norm_trace_mul_proj_mul_exp_sub_truncatedGibbs_pow_le`): if a
projection `P` commutes with `H` and all `h_k`, the same holds for `P e^{-βH}` and
`P ρ_l(β/n)^n`, relative to `tr (P e^{-βH})`. The projection onto the gauge-invariant states is the
case in mind; `tr (P e^{-βH})` can be much smaller than `tr e^{-βH}`.

**The normalized states** (`ClusterExpansion.exists_traceNorm_gibbs_sub_truncatedGibbs_le`): for an
even number `n` of factors with `β/n ≤ τ₀`, `τ₀` a function of `J` and the degree only, the Gibbs
state on the subspace is within `ε` in trace norm of the positive matrix `P ρ_l(β/n)^n`, normalized,
if `4 n N 2^{-l} ≤ ε`.

The proof of the first bound is that of
`ClusterExpansion.norm_trace_mul_exp_sub_truncatedExp_pow_le` in QICLean, after M. B. Hastings,
arXiv:cond-mat/0508554v3, with the other definition. This file mentions no gauge theory and belongs
in QICLean.

**Not here:** that `ρ_l` is a tensor network, which does use that the `h_k` are local and that `H` is
a sum of energies of the sites and of the `h_k`: `LGTLean/Net/ThermalNetwork.lean`.
-/

open Finset Matrix SimpleGraph
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace ClusterExpansion

private theorem prod_ofFn_smul {𝕜 R : Type*} [CommSemiring 𝕜] [Semiring R] [Algebra 𝕜 R]
    {N : ℕ} (c : Fin N → 𝕜) (A : Fin N → R) :
    (List.ofFn fun n : Fin N ↦ c n • A n).prod =
      (∏ n : Fin N, c n) • (List.ofFn A).prod := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [List.ofFn_succ, List.prod_cons, ih (fun n ↦ c n.succ) (fun n ↦ A n.succ),
        smul_mul_smul_comm, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]


variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (G : SimpleGraph κ) [DecidableRel G.Adj] (large : Finset κ → Prop)

open Classical in
/-- **The truncated Gibbs operator** `ρ_l(t) = ∑_U (-1)^{|U|} ρ(t, U)`, over the admissible families
`U` of large connected sets of labels, for a Hermitian matrix `H` that need not be the sum of the
`h_k`. The term of the empty family is `e^{-tH}`. -/
def truncatedGibbs (H : Matrix ι ι ℂ) (h : κ → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  ∑ U ∈ (largeConnected G large).powerset with IsAdmissible G U,
    (-1 : ℂ) ^ #U • clusterPart H h (U.biUnion (boundary G)) (U.biUnion id) t

/-- For `H = ∑_k h_k` this is the truncated operator of QICLean. -/
theorem truncatedGibbs_eq_truncatedExp {H : Matrix ι ι ℂ} {h : κ → Matrix ι ι ℂ}
    (hH : H = ∑ k, h k) (t : ℝ) : truncatedGibbs G large H h t = truncatedExp G large h t :=
  (truncatedExp_eq_sum G large hH t).symm

theorem isHermitian_truncatedGibbs {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    {h : κ → Matrix ι ι ℂ} (hh : ∀ k, (h k).IsHermitian) (t : ℝ) :
    (truncatedGibbs G large H h t).IsHermitian := by
  refine (isSelfAdjoint_sum _ fun U _ ↦ ?_).isHermitian
  have h1 : IsSelfAdjoint ((-1 : ℂ) ^ #U) := by simp [IsSelfAdjoint]
  exact h1.smul (isHermitian_clusterPart hH (fun k _ ↦ hh k) t).isSelfAdjoint

/-- **The error at every temperature.** Let `H` be Hermitian, with any norm, and let the terms
`h_k` be Hermitian with `‖h_k‖ ≤ J`. Let `β ≥ 0` and `n > 0`, and let every large connected set `C`
have `n_C + n_{∂C} ≤ S n_C`. Then for every `O`

`|tr (O (e^{-βH} - ρ_l(β/n)^n))| ≤ ‖O‖ (exp(n ∑_C y^{n_C}) - 1) tr e^{-βH}`,

the sum over the large connected sets, with `y = (e^{Jβ/n} - 1) e^{SJβ/n}`. -/
theorem norm_trace_mul_exp_sub_truncatedGibbs_pow_le {H : Matrix ι ι ℂ} (hHerm : H.IsHermitian)
    {h : κ → Matrix ι ι ℂ} (hh : ∀ k, (h k).IsHermitian) {J : ℝ}
    (hJ : ∀ k, ‖h k‖ ≤ J) (O : Matrix ι ι ℂ) {β : ℝ} (hβ : 0 ≤ β) {S : ℝ}
    (hS : ∀ C ∈ largeConnected G large, ((#C : ℝ) + #(boundary G C)) ≤ S * #C)
    {n : ℕ} (hn : 0 < n) :
    ‖(O * (NormedSpace.exp (-(β • H)) - truncatedGibbs G large H h (β / n) ^ n)).trace‖ ≤
      ‖O‖ * (Real.exp (n * ∑ C ∈ largeConnected G large,
          ((Real.exp (β / n * J) - 1) * Real.exp (S * J * (β / n))) ^ #C) - 1) *
        (NormedSpace.exp (-(β • H))).trace.re := by
  classical
  set T := largeConnected G large
  set 𝒜 : Finset (Finset (Finset κ)) := {U ∈ T.powerset | IsAdmissible G U} with h𝒜
  set y := (Real.exp (β / n * J) - 1) * Real.exp (S * J * (β / n))
  set Z := (NormedSpace.exp (-(β • H))).trace.re
  set cp : Finset (Finset κ) → Matrix ι ι ℂ :=
    fun U ↦ clusterPart H h (U.biUnion (boundary G)) (U.biUnion id) (β / n)
  set f : Finset (Finset κ) → ℝ := fun U ↦ ∏ C ∈ U, y ^ #C with hf
  set term : (Fin n → Finset (Finset κ)) → Matrix ι ι ℂ :=
    fun w ↦ (List.ofFn fun j ↦ (-1 : ℂ) ^ #(w j) • cp (w j)).prod with hterm_def
  set W := Fintype.piFinset fun _ : Fin n ↦ 𝒜 with hW
  set w₀ : Fin n → Finset (Finset κ) := fun _ ↦ ∅ with hw₀_def
  have hZ : 0 ≤ Z := (hHerm.smul (IsSelfAdjoint.all β)).neg.re_trace_exp_nonneg
  have hmem : ∀ U ∈ 𝒜, U ⊆ T ∧ IsAdmissible G U := fun U hU ↦ by
    simpa only [h𝒜, mem_filter, mem_powerset] using hU
  have hconn : ∀ U ∈ 𝒜, ∀ C ∈ U, (G.induce (C : Set κ)).Connected := fun U hU C hC ↦
    ((mem_largeConnected G).1 ((hmem U hU).1 hC)).1
  have hw₀ : w₀ ∈ W := Fintype.mem_piFinset.2 fun _ ↦ by
    change (∅ : Finset (Finset κ)) ∈ 𝒜
    exact mem_filter.2 ⟨empty_mem_powerset _, by simp [IsAdmissible]⟩
  -- The thermal factor `e^{-βH} = (e^{-βH/n})^n` is the word of empty families.
  have hexp : NormedSpace.exp (-(β • H)) = term w₀ := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hsmul : -(β • H) = n • -((β / n) • H) := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_neg, smul_smul, mul_div_cancel₀ _ hn']
    rw [hsmul, Matrix.exp_nsmul, ← clusterPart_empty_empty H h]
    simp [term, hw₀_def, cp, List.ofFn_const, List.prod_replicate]
  -- The `n`-th power of the truncated factor as a sum over words of admissible families.
  have hpow : truncatedGibbs G large H h (β / n) ^ n = ∑ w ∈ W, term w := by
    rw [truncatedGibbs, sum_pow_eq_sum_words]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext w
    simp [W, h𝒜, T, Fintype.mem_piFinset]
  have hdiff : NormedSpace.exp (-(β • H)) - truncatedGibbs G large H h (β / n) ^ n =
      -∑ w ∈ W.erase w₀, term w := by
    rw [hpow, ← add_sum_erase W _ hw₀, hexp]
    abel
  -- The weights `y^{n_C}` are nonnegative: `J ≥ 0` as soon as `C` is nonempty.
  have hy0 : ∀ C : Finset κ, 0 ≤ y ^ #C := fun C ↦ by
    rcases C.eq_empty_or_nonempty with hC | ⟨k, -⟩
    · simp [hC]
    · have hJ0 : 0 ≤ J := (norm_nonneg _).trans (hJ k)
      have hβn : 0 ≤ β / n := div_nonneg hβ n.cast_nonneg
      exact pow_nonneg (mul_nonneg (sub_nonneg.2 (Real.one_le_exp (mul_nonneg hβn hJ0)))
        (Real.exp_pos _).le) _
  -- The bound of one word.
  have hterm : ∀ w ∈ W, ‖(O * term w).trace‖ ≤ ‖O‖ * (∏ j, f (w j)) * Z := by
    intro w hw
    have hwA : ∀ j, w j ∈ 𝒜 := Fintype.mem_piFinset.1 hw
    simp only [hterm_def]
    rw [prod_ofFn_smul, Matrix.mul_smul, trace_smul, norm_smul, norm_prod]
    simp only [norm_pow, norm_neg, norm_one, one_pow, prod_const_one, one_mul]
    refine (norm_trace_mul_list_prod_clusterPart_le_pow hHerm hn
      (B := fun j ↦ (w j).biUnion (boundary G)) (C := fun j ↦ (w j).biUnion id)
      (fun _ k _ ↦ hh k) (fun _ k _ ↦ hJ k) O hβ fun j ↦
        card_add_card_biUnion_boundary_le G (hmem _ (hwA j)).2 (hconn _ (hwA j))
          fun C hC ↦ hS C ((hmem _ (hwA j)).1 hC)).trans_eq ?_
    rw [sum_congr rfl fun j _ ↦ card_biUnion_of_admissible G (hmem _ (hwA j)).2 (hconn _ (hwA j))]
    simp only [hf, prod_pow_eq_pow_sum]
    rfl
  -- Summing over the words.
  have hf0 : 0 ≤ ∑ U ∈ 𝒜, f U := sum_nonneg fun U _ ↦ prod_nonneg fun C _ ↦ hy0 C
  have hsum : ∑ U ∈ 𝒜, f U ≤ Real.exp (∑ C ∈ T, y ^ #C) :=
    sum_prod_le_exp_of_subset_powerset (filter_subset _ _) fun C _ ↦ hy0 C
  have hwords : ∑ w ∈ W.erase w₀, ∏ j, f (w j) = (∑ U ∈ 𝒜, f U) ^ n - 1 := by
    have h1 : (∑ U ∈ 𝒜, f U) ^ n = ∑ w ∈ W, ∏ j, f (w j) := by
      rw [hW]
      exact sum_pow' 𝒜 f n
    rw [h1, ← add_sum_erase W _ hw₀]
    simp [hw₀_def, hf]
  rw [hdiff, Matrix.mul_neg, trace_neg, norm_neg, Finset.mul_sum, trace_sum]
  calc ‖∑ w ∈ W.erase w₀, (O * term w).trace‖
      ≤ ∑ w ∈ W.erase w₀, ‖O‖ * (∏ j, f (w j)) * Z :=
        (norm_sum_le _ _).trans (sum_le_sum fun w hw ↦ hterm w (mem_of_mem_erase hw))
    _ = ‖O‖ * ((∑ U ∈ 𝒜, f U) ^ n - 1) * Z := by
        rw [← sum_mul, ← mul_sum, hwords]
    _ ≤ ‖O‖ * (Real.exp (n * ∑ C ∈ T, y ^ #C) - 1) * Z := by
        gcongr
        rw [Real.exp_natCast_mul]
        exact pow_le_pow_left₀ hf0 hsum n

/-- **The error for clusters of at most `l` labels.** Let the degrees of the graph be at most `Δ`,
`x = max(1, Δ²)`, and let `β/n` be so small that `x (e^{Jβ/n} - 1) e^{(Δ + 1)Jβ/n} ≤ 1/2`. Then

`|tr (O (e^{-βH} - ρ_l(β/n)^n))| ≤ ‖O‖ (exp(n N 2^{-l}) - 1) tr e^{-βH}`,

with `N` the number of the labels. The norm of `H` does not enter. -/
theorem norm_trace_mul_exp_sub_truncatedGibbs_pow_le_two_pow {Δ : ℕ} (hΔ : ∀ k, G.degree k ≤ Δ)
    (l : ℕ) {H : Matrix ι ι ℂ} (hHerm : H.IsHermitian) {h : κ → Matrix ι ι ℂ}
    (hh : ∀ k, (h k).IsHermitian) {J : ℝ} (hJ0 : 0 ≤ J) (hJ : ∀ k, ‖h k‖ ≤ J)
    (O : Matrix ι ι ℂ) {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n)
    (hy : ((max 1 (Δ ^ 2) : ℕ) : ℝ) *
      ((Real.exp (β / n * J) - 1) * Real.exp (((Δ : ℝ) + 1) * J * (β / n))) ≤ 1 / 2) :
    ‖(O * (NormedSpace.exp (-(β • H)) - truncatedGibbs G (l < #·) H h (β / n) ^ n)).trace‖ ≤
      ‖O‖ * (Real.exp (n * (Fintype.card κ * (1 / 2) ^ l)) - 1) *
        (NormedSpace.exp (-(β • H))).trace.re := by
  classical
  refine (norm_trace_mul_exp_sub_truncatedGibbs_pow_le G (l < #·) hHerm hh hJ O hβ
    (S := (Δ : ℝ) + 1) (fun C _ ↦ by exact_mod_cast card_add_card_boundary_le G hΔ C) hn).trans ?_
  set y := (Real.exp (β / n * J) - 1) * Real.exp (((Δ : ℝ) + 1) * J * (β / n))
  set x : ℝ := ((max 1 (Δ ^ 2) : ℕ) : ℝ)
  have hZ := (hHerm.smul (IsSelfAdjoint.all β)).neg.re_trace_exp_nonneg
  have hy0 : 0 ≤ y := mul_nonneg (sub_nonneg.2 (Real.one_le_exp (by positivity)))
    (Real.exp_pos _).le
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hcount : ∀ k, (#{C ∈ largeConnected G (l < #·) | #C = k} : ℝ) ≤ Fintype.card κ * x ^ k := by
    intro k
    have h1 : #{C ∈ largeConnected G (l < #·) | #C = k} ≤
        #{S : Finset κ | #S = k ∧ (G.induce (S : Set κ)).Connected} :=
      card_le_card fun C hC ↦ by
        rw [mem_filter, mem_largeConnected] at hC
        exact mem_filter.2 ⟨mem_univ _, hC.2, hC.1.1⟩
    have h2 := h1.trans (card_connected_induce_le_exponential G hΔ k)
    calc _ ≤ ((Fintype.card κ * max 1 (Δ ^ 2) ^ k : ℕ) : ℝ) := by exact_mod_cast h2
      _ = _ := by rw [Nat.cast_mul, Nat.cast_pow]
  gcongr
  calc ∑ C ∈ largeConnected G (l < #·), y ^ #C
      ≤ Fintype.card κ * ((x * y) ^ (l + 1) / (1 - x * y)) :=
        sum_pow_le_of_card_le (fun C hC ↦ ((mem_largeConnected G).1 hC).2) hcount
          (Nat.cast_nonneg _) hx0 hy0 (by linarith)
    _ ≤ Fintype.card κ * (x * y) ^ l := by
        gcongr
        exact pow_succ_div_one_sub_le (mul_nonneg hx0 hy0) hy l
    _ ≤ Fintype.card κ * (1 / 2) ^ l := by
        gcongr

/-! ### The Gibbs state on a subspace -/

section Subspace

variable {r : Type*} [Fintype r] [DecidableEq r]

/-- **An intertwiner of two matrices intertwines their exponentials.** -/
theorem mul_exp_of_mul_eq {W : Matrix r ι ℂ} {A : Matrix ι ι ℂ} {A' : Matrix r r ℂ}
    (h : W * A = A' * W) : W * NormedSpace.exp A = NormedSpace.exp A' * W := by
  have hpow : ∀ n : ℕ, W * A ^ n = A' ^ n * W := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul]
    | succ n ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
        ← pow_succ]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A).map
    (AddMonoidHom.mk' (fun X : Matrix ι ι ℂ ↦ W * X) fun X Y ↦ Matrix.mul_add W X Y)
    (by change Continuous fun X : Matrix ι ι ℂ ↦ W * X; fun_prop)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A').map
    (AddMonoidHom.mk' (fun X : Matrix r r ℂ ↦ X * W) fun X Y ↦ Matrix.add_mul X Y W)
    (by change Continuous fun X : Matrix r r ℂ ↦ X * W; fun_prop)
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  change W * ((n.factorial : ℂ)⁻¹ • A ^ n) = ((n.factorial : ℂ)⁻¹ • A' ^ n) * W
  rw [Matrix.mul_smul, Matrix.smul_mul, hpow]

/-- An intertwiner of the Hamiltonians and of the terms intertwines the truncated Gibbs
operators. -/
theorem mul_truncatedGibbs_of_mul_eq {W : Matrix r ι ℂ} {H : Matrix ι ι ℂ} {H' : Matrix r r ℂ}
    {h : κ → Matrix ι ι ℂ} {h' : κ → Matrix r r ℂ} (hH : W * H = H' * W)
    (hh : ∀ k, W * h k = h' k * W) (t : ℝ) :
    W * truncatedGibbs G large H h t = truncatedGibbs G large H' h' t * W := by
  have hs : ∀ T : Finset κ, W * ∑ k ∈ T, h k = (∑ k ∈ T, h' k) * W := fun T ↦ by
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact sum_congr rfl fun k _ ↦ hh k
  unfold truncatedGibbs clusterPart
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun U _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine sum_congr rfl fun D _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  refine mul_exp_of_mul_eq ?_
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hH, hs, hs]

/-- A projection is `V V†` with an isometry `V`. -/
theorem exists_isometry_mul_conjTranspose_eq {P : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (hP2 : P * P = P) : ∃ (S : Finset ι) (V : Matrix ι S ℂ), Vᴴ * V = 1 ∧ V * Vᴴ = P := by
  classical
  set U : Matrix ι ι ℂ := (hP.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : Uᴴ * U = 1 := Unitary.star_mul_self_of_mem hP.eigenvectorUnitary.property
  have hspec : P = U * diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) * Uᴴ := by
    have h1 := hP.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h1
    exact h1
  have hev : ∀ i, hP.eigenvalues i = 0 ∨ hP.eigenvalues i = 1 := by
    have h1 : diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) = Uᴴ * P * U := by
      conv_rhs => rw [hspec]
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul, Matrix.mul_assoc, hUU,
        Matrix.mul_one]
    have hUU' : U * Uᴴ = 1 := Unitary.mul_star_self_of_mem hP.eigenvectorUnitary.property
    have h2 : diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) *
        diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) =
          diagonal (fun i ↦ (hP.eigenvalues i : ℂ)) := by
      rw [h1]
      calc Uᴴ * P * U * (Uᴴ * P * U) = Uᴴ * P * (U * Uᴴ) * P * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (P * P) * U := by rw [hUU', Matrix.mul_one, Matrix.mul_assoc Uᴴ]
        _ = _ := by rw [hP2]
    intro i
    rw [diagonal_mul_diagonal, diagonal_eq_diagonal_iff] at h2
    have h3 : hP.eigenvalues i * hP.eigenvalues i = hP.eigenvalues i := by exact_mod_cast h2 i
    rcases mul_eq_zero.1 (show hP.eigenvalues i * (hP.eigenvalues i - 1) = 0 by linarith) with h | h
    exacts [.inl h, .inr (by linarith)]
  set S : Finset ι := univ.filter fun i ↦ hP.eigenvalues i = 1 with hS
  clear_value U
  refine ⟨S, Matrix.of fun i k ↦ U i k.val, ?_, ?_⟩
  · ext i j
    have h1 := congrFun (congrFun hUU i.val) j.val
    rw [Matrix.mul_apply] at h1 ⊢
    refine h1.trans ?_
    simp only [Matrix.one_apply, Subtype.ext_iff]
  · conv_rhs => rw [hspec]
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [mul_diagonal, conjTranspose_apply, of_apply]
    rw [sum_coe_sort S fun k ↦ U i k * star (U j k)]
    rw [hS, sum_filter]
    refine sum_congr rfl fun k _ ↦ ?_
    rcases hev k with h | h <;> simp [h]

/-- **The error on a subspace.** Let the projection `P` commute with `H` and with all `h_k`. Under
the conditions of `ClusterExpansion.norm_trace_mul_exp_sub_truncatedGibbs_pow_le_two_pow`

`|tr (O P (e^{-βH} - ρ_l(β/n)^n))| ≤ ‖O‖ (exp(n N 2^{-l}) - 1) tr (P e^{-βH})`.

The error is relative to the partition function **on the subspace**, which can be much smaller than
`tr e^{-βH}`. -/
theorem norm_trace_mul_proj_mul_exp_sub_truncatedGibbs_pow_le {Δ : ℕ}
    (hΔ : ∀ k, G.degree k ≤ Δ) (l : ℕ) {H P : Matrix ι ι ℂ} (hHerm : H.IsHermitian)
    (hP : P.IsHermitian) (hP2 : P * P = P) {h : κ → Matrix ι ι ℂ} (hh : ∀ k, (h k).IsHermitian)
    (hPH : Commute P H) (hPh : ∀ k, Commute P (h k)) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ k, ‖h k‖ ≤ J) (O : Matrix ι ι ℂ) {β : ℝ} (hβ : 0 ≤ β) {n : ℕ} (hn : 0 < n)
    (hy : ((max 1 (Δ ^ 2) : ℕ) : ℝ) *
      ((Real.exp (β / n * J) - 1) * Real.exp (((Δ : ℝ) + 1) * J * (β / n))) ≤ 1 / 2) :
    ‖(O * (P * (NormedSpace.exp (-(β • H)) -
        truncatedGibbs G (l < #·) H h (β / n) ^ n))).trace‖ ≤
      ‖O‖ * (Real.exp (n * (Fintype.card κ * (1 / 2) ^ l)) - 1) *
        (P * NormedSpace.exp (-(β • H))).trace.re := by
  classical
  obtain ⟨S, V, hV, hVP⟩ := exists_isometry_mul_conjTranspose_eq hP hP2
  have hV1 : ‖V‖ ≤ 1 := by
    have h1 : ‖V‖ * ‖V‖ = ‖Vᴴ * V‖ := (l2_opNorm_conjTranspose_mul_self V).symm
    rw [hV] at h1
    have h2 : ‖(1 : Matrix S S ℂ)‖ ≤ 1 := IsStarProjection.norm_le _ (IsStarProjection.one _)
    nlinarith [norm_nonneg V]
  have hV1' : ‖Vᴴ‖ ≤ 1 := by rwa [l2_opNorm_conjTranspose]
  have hcomp : ∀ A : Matrix ι ι ℂ, ‖Vᴴ * A * V‖ ≤ ‖A‖ := fun A ↦ by
    calc _ ≤ ‖Vᴴ‖ * ‖A‖ * ‖V‖ := (l2_opNorm_mul _ _).trans
          (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖A‖ * 1 := by gcongr
      _ = _ := by ring
  -- the compression to the subspace
  have hint : ∀ {A : Matrix ι ι ℂ}, Commute P A → Vᴴ * A = Vᴴ * A * V * Vᴴ := fun {A} hA ↦ by
    calc Vᴴ * A = Vᴴ * V * Vᴴ * A := by rw [hV, Matrix.one_mul]
      _ = Vᴴ * (P * A) := by rw [← hVP]; simp only [Matrix.mul_assoc]
      _ = Vᴴ * (A * P) := by rw [hA.eq]
      _ = _ := by rw [← hVP]; simp only [Matrix.mul_assoc]
  have hherm : ∀ {A : Matrix ι ι ℂ}, A.IsHermitian → (Vᴴ * A * V).IsHermitian := fun hA ↦
    isHermitian_conjTranspose_mul_mul V hA
  set H' := Vᴴ * H * V with hH'
  set h' : κ → Matrix S S ℂ := fun k ↦ Vᴴ * h k * V with hh'
  have hexp : Vᴴ * NormedSpace.exp (-(β • H)) = NormedSpace.exp (-(β • H')) * Vᴴ :=
    mul_exp_of_mul_eq (by
      rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul, hint hPH])
  have htr := mul_truncatedGibbs_of_mul_eq G (l < #·) (W := Vᴴ) (h' := h') (hint hPH)
    (fun k ↦ hint (hPh k)) (β / n)
  have hpow : ∀ m : ℕ, Vᴴ * truncatedGibbs G (l < #·) H h (β / n) ^ m =
      truncatedGibbs G (l < #·) H' h' (β / n) ^ m * Vᴴ := fun m ↦ by
    induction m with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul]
    | succ m ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, htr, ← Matrix.mul_assoc,
        ← pow_succ]
  have h1 := norm_trace_mul_exp_sub_truncatedGibbs_pow_le_two_pow G hΔ l (hherm hHerm)
    (fun k ↦ hherm (hh k)) hJ0 (fun k ↦ (hcomp _).trans (hJ k)) (Vᴴ * O * V) hβ hn hy
  have hZ : (P * NormedSpace.exp (-(β • H))).trace = (NormedSpace.exp (-(β • H'))).trace := by
    rw [← hVP, Matrix.mul_assoc, hexp, trace_mul_comm, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hL : (O * (P * (NormedSpace.exp (-(β • H)) -
        truncatedGibbs G (l < #·) H h (β / n) ^ n))).trace =
      (Vᴴ * O * V * (NormedSpace.exp (-(β • H')) -
        truncatedGibbs G (l < #·) H' h' (β / n) ^ n)).trace := by
    rw [← hVP, Matrix.mul_assoc V, Matrix.mul_sub, hexp, hpow, ← Matrix.sub_mul,
      ← Matrix.mul_assoc V, ← Matrix.mul_assoc O, trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hL, hZ]
  refine h1.trans ?_
  have h2 : 0 ≤ (NormedSpace.exp (-(β • H'))).trace.re :=
    ((hherm hHerm).smul (IsSelfAdjoint.all β)).neg.re_trace_exp_nonneg
  have h3 : 0 ≤ Real.exp (n * (Fintype.card κ * (1 / 2 : ℝ) ^ l)) - 1 :=
    sub_nonneg.2 (Real.one_le_exp (by positivity))
  gcongr
  exact hcomp O

/-- **The Gibbs state on a subspace is near an even power of a truncated operator, in trace norm.**
For every `J ≥ 0` and `Δ` there is `τ₀ > 0` with the following property. Let `H` be a Hermitian
matrix of any size and norm, `h_k` Hermitian matrices with `‖h_k‖ ≤ J`, with `N` labels `k` and a
graph on the labels with degrees at most `Δ`, and let `P` be a projection that commutes with `H` and
all `h_k`. Let `β ≥ 0` and `0 < ε ≤ 1`, let `n > 0` be even with `β/n ≤ τ₀`, and let `l` be so large
that `4 n N 2^{-l} ≤ ε`. Then `σ = P ρ_l(β/n)^n`, with the truncated operator `ρ_l`
(`ClusterExpansion.truncatedGibbs`) for clusters of at most `l` labels, is positive semidefinite and

`‖P e^{-βH} / tr (P e^{-βH}) - σ / tr σ‖₁ ≤ ε`

if `tr (P e^{-βH}) > 0`.

`τ₀` does not depend on `H`, on its norm, on `N` or on `β`. So `n` may be chosen of the order
`1 + β` and `l` of the order `log(n N/ε)`. -/
theorem exists_traceNorm_gibbs_sub_truncatedGibbs_le (J : ℝ) (hJ0 : 0 ≤ J) (Δ : ℕ) :
    ∃ τ₀ > 0, ∀ {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
      (G : SimpleGraph κ) [DecidableRel G.Adj], (∀ k, G.degree k ≤ Δ) →
      ∀ {H P : Matrix ι ι ℂ}, H.IsHermitian → P.IsHermitian → P * P = P →
      ∀ {h : κ → Matrix ι ι ℂ}, (∀ k, (h k).IsHermitian) → Commute P H →
      (∀ k, Commute P (h k)) → (∀ k, ‖h k‖ ≤ J) →
      ∀ {β ε : ℝ}, 0 ≤ β → 0 < ε → ε ≤ 1 → ∀ {n l : ℕ}, 0 < n → Even n → β / n ≤ τ₀ →
      4 * (n * (Fintype.card κ * (1 / 2) ^ l)) ≤ ε →
      0 < (P * NormedSpace.exp (-(β • H))).trace.re →
      let ρ := P * NormedSpace.exp (-(β • H))
      let σ := P * truncatedGibbs G (l < #·) H h (β / n) ^ n
      σ.PosSemidef ∧ 0 < σ.trace.re ∧ traceNorm (ρ.trace⁻¹ • ρ - σ.trace⁻¹ • σ) ≤ ε := by
  obtain ⟨τ₀, hτ₀, hτ⟩ := exists_percolation_temperature J ((Δ : ℝ) + 1) ((max 1 (Δ ^ 2) : ℕ) : ℝ)
  refine ⟨τ₀, hτ₀, ?_⟩
  intro ι κ _ _ _ _ G _ hΔ H P hH hP hP2 h hh hPH hPh hJ β ε hβ hε hε1 n l hn heven hβn hl hZ ρ σ
  classical
  have hβn0 : 0 ≤ β / n := by positivity
  have hy := hτ (β / n) hβn0 hβn
  rw [show J * (β / n) = β / n * J by ring] at hy
  set K := truncatedGibbs G (l < #·) H h (β / n) with hK
  have hKH : K.IsHermitian := isHermitian_truncatedGibbs G _ hH hh _
  -- the projection commutes with the exponential and with the truncated operator
  have hPK : Commute P K :=
    mul_truncatedGibbs_of_mul_eq G (l < #·) (W := P) (H' := H) (h' := h) hPH.eq
      (fun k ↦ (hPh k).eq) (β / n)
  have hPe : Commute P (NormedSpace.exp (-(β • H))) :=
    mul_exp_of_mul_eq (by rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
      hPH.eq])
  -- a projection times a positive semidefinite matrix that commutes with it
  have hpos : ∀ {A : Matrix ι ι ℂ}, A.PosSemidef → Commute P A → (P * A).PosSemidef :=
    fun {A} hA hPA ↦ by
      have h1 := hA.mul_mul_conjTranspose_same P
      rwa [hP.eq, Matrix.mul_assoc, ← hPA.eq, ← Matrix.mul_assoc, hP2] at h1
  have hσ : σ.PosSemidef := hpos (posSemidef_pow_of_even hKH heven) (hPK.pow_right n)
  have hX : (-(β • H)).IsHermitian := (hH.smul (IsSelfAdjoint.all β)).neg
  have hρ : ρ.PosSemidef := hpos hX.posDef_exp.posSemidef hPe
  have hx0 : 0 ≤ (n : ℝ) * (Fintype.card κ * (1 / 2) ^ l) := by positivity
  have hexp : Real.exp (n * (Fintype.card κ * (1 / 2 : ℝ) ^ l)) - 1 ≤ ε / 2 := by
    have h1 := Real.abs_exp_sub_one_le (x := n * (Fintype.card κ * (1 / 2 : ℝ) ^ l))
      (by rw [abs_of_nonneg hx0]; linarith)
    rw [abs_of_nonneg hx0] at h1
    linarith [le_abs_self (Real.exp (n * (Fintype.card κ * (1 / 2 : ℝ) ^ l)) - 1)]
  have hdiff := re_trace_sqrt_sub_le_of_forall_norm_trace_mul_sub_le (ρ := ρ) (σ := σ)
    (ε := ε / 2) (by positivity) hZ.le fun O ↦ by
      have h1 := norm_trace_mul_proj_mul_exp_sub_truncatedGibbs_pow_le G hΔ l hH hP hP2 hh hPH hPh
        hJ0 hJ O hβ hn hy
      rw [Matrix.mul_sub, Matrix.mul_sub, trace_sub] at h1
      refine h1.trans ?_
      rw [mul_comm (ε / 2)]
      gcongr
  refine ⟨hσ, re_trace_pos_of_re_trace_sqrt_sub_le hZ (by linarith) hdiff, ?_⟩
  have h2 := re_trace_sqrt_normalized_sub_le hρ hσ hZ (by linarith) hdiff
  rw [traceNorm_eq_re_trace_abs]
  exact h2.trans (by linarith)

end Subspace

end ClusterExpansion

end
