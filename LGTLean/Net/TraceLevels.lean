/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.TraceSpectrum

/-!
# Low levels from the traces at three times

`A`, `B` are real symmetric matrices, `⟨B⟩_{u,s} = tr (B e^{u (A + s B)}) / tr e^{u (A + s B)}`.

* `Matrix.IsHermitian.trace_exp_add_le` — Klein's inequality for the exponential:
  `tr e^X + tr ((Y - X) e^X) ≤ tr e^Y`.
* `LGT.TraceSpectrum.exists_card_eq_of_powerSums` — if `y_i ≥ 0` and the sums of `y_i`, `y_i²`,
  `y_i³` are within `δ ≤ 1/100` of the integer `n`, then exactly `n` of the `y_i` are close to one,
  `(1 - y_i)² ≤ 8 δ`, and all others are at most `16 δ`.
* `LGT.TraceSpectrum.abs_log_trace_sub_le` — if `⟨B⟩_{kT,s}` and `⟨B⟩_{T,s}` differ by at most `ε`
  for all `s ∈ [0, λ]`, the change of `log tr e^{kT (A + s B)}` from `s = 0` to `s = λ` is `k` times
  that at the time `T`, up to `k T λ ε`.
* `LGT.TraceSpectrum.exists_levels_of_mean` — together: if `A` has `n` levels at the top, seen in
  the traces at the times `T`, `2T`, `3T`, then so has `A + λ B`.

The last one reduces the stability of a group of levels, with a uniform gap, to one estimate: that
the mean of the perturbation in a finite volume depends little on the length of the time. No bound
of the perturbation by the energy is used.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset Filter Matrix
open scoped Topology Matrix.Norms.Operator

noncomputable section

namespace Matrix.IsHermitian

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The exponential in the eigenbasis. -/
theorem exp_eq_conj {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    NormedSpace.exp A = (hA.eigenvectorUnitary : Matrix n n ℝ) *
      diagonal (fun i ↦ Real.exp (hA.eigenvalues i)) *
        star (hA.eigenvectorUnitary : Matrix n n ℝ) := by
  set U : (Matrix n n ℝ)ˣ := Unitary.toUnits hA.eigenvectorUnitary with hU
  have h1 : A = U * diagonal hA.eigenvalues * (U⁻¹ : (Matrix n n ℝ)ˣ) := hA.spectral_theorem
  conv_lhs => rw [h1]
  rw [Matrix.exp_units_conj, Matrix.exp_diagonal]
  have h2 : NormedSpace.exp hA.eigenvalues = fun i ↦ Real.exp (hA.eigenvalues i) := by
    funext i
    rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  rw [h2]
  rfl

/-- The trace of a product of two matrices that are diagonal in two orthonormal bases. -/
theorem trace_conj_mul_conj (U W : Matrix n n ℝ) (f g : n → ℝ) :
    ((W * diagonal g * star W) * (U * diagonal f * star U)).trace =
      ∑ i, ∑ j, ((star U * W) i j) ^ 2 * (f i * g j) := by
  have h1 : ((W * diagonal g * star W) * (U * diagonal f * star U)).trace =
      ((star U * W) * diagonal g * (star W * U) * diagonal f).trace := by
    rw [show (W * diagonal g * star W) * (U * diagonal f * star U) =
      (W * diagonal g * star W * U * diagonal f) * star U by simp only [mul_assoc],
      trace_mul_comm]
    simp only [mul_assoc]
  have h2 : star W * U = (star U * W)ᵀ := by
    rw [transpose_mul, star_eq_conjTranspose, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial,
      transpose_transpose]
  rw [h1, h2, trace]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [diag_apply, mul_diagonal, Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_diagonal, transpose_apply]
  ring

/-- **Klein's inequality for the exponential.** -/
theorem trace_exp_add_le {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    (NormedSpace.exp X).trace + ((Y - X) * NormedSpace.exp X).trace ≤
      (NormedSpace.exp Y).trace := by
  set U := (hX.eigenvectorUnitary : Matrix n n ℝ) with hU
  set W := (hY.eigenvectorUnitary : Matrix n n ℝ) with hW
  set p : n → n → ℝ := fun i j ↦ ((star U * W) i j) ^ 2 with hp
  have hUU : U * star U = 1 := Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.property
  have hU' : star U * U = 1 := Unitary.star_mul_self_of_mem hX.eigenvectorUnitary.property
  have hWW : W * star W = 1 := Unitary.mul_star_self_of_mem hY.eigenvectorUnitary.property
  have hd1 : diagonal (fun _ : n ↦ (1 : ℝ)) = 1 := diagonal_one
  have eX : X = U * diagonal hX.eigenvalues * star U := hX.spectral_theorem
  have eY : Y = W * diagonal hY.eigenvalues * star W := hY.spectral_theorem
  have h1 : (NormedSpace.exp X).trace = ∑ i, ∑ j, p i j * Real.exp (hX.eigenvalues i) := by
    have h := trace_conj_mul_conj U W (fun i ↦ Real.exp (hX.eigenvalues i)) fun _ ↦ 1
    rw [hd1, mul_one, hWW, one_mul, ← hX.exp_eq_conj] at h
    simpa only [mul_one] using h
  have h2 : (NormedSpace.exp Y).trace = ∑ i, ∑ j, p i j * Real.exp (hY.eigenvalues j) := by
    have h := trace_conj_mul_conj U W (fun _ ↦ 1) fun j ↦ Real.exp (hY.eigenvalues j)
    rw [hd1, mul_one, hUU, mul_one, ← hY.exp_eq_conj] at h
    simpa only [one_mul] using h
  have h3 : (Y * NormedSpace.exp X).trace =
      ∑ i, ∑ j, p i j * (Real.exp (hX.eigenvalues i) * hY.eigenvalues j) := by
    have h := trace_conj_mul_conj U W (fun i ↦ Real.exp (hX.eigenvalues i)) hY.eigenvalues
    rwa [← hX.exp_eq_conj, ← eY] at h
  have h4 : (X * NormedSpace.exp X).trace =
      ∑ i, ∑ j, p i j * (Real.exp (hX.eigenvalues i) * hX.eigenvalues i) := by
    have h := trace_conj_mul_conj U W
      (fun i ↦ Real.exp (hX.eigenvalues i) * hX.eigenvalues i) fun _ ↦ 1
    rw [hd1, mul_one, hWW, one_mul] at h
    simp only [mul_one] at h
    rw [← h, hX.exp_eq_conj]
    nth_rw 1 [eX]
    rw [show U * diagonal hX.eigenvalues * star U *
        (U * diagonal (fun i ↦ Real.exp (hX.eigenvalues i)) * star U) =
      U * diagonal hX.eigenvalues * (star U * U) *
        diagonal (fun i ↦ Real.exp (hX.eigenvalues i)) * star U by simp only [mul_assoc], hU',
      mul_one, mul_assoc U, diagonal_mul_diagonal]
    simp only [mul_comm]
  rw [sub_mul, trace_sub, h1, h2, h3, h4, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ ↦ ?_
  rw [← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  have h5 := Real.add_one_le_exp (hY.eigenvalues j - hX.eigenvalues i)
  have h6 : Real.exp (hY.eigenvalues j) =
      Real.exp (hX.eigenvalues i) * Real.exp (hY.eigenvalues j - hX.eigenvalues i) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h7 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (hX.eigenvalues i)).le
  have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg ((star U * W) i j))
  rw [h6]
  linear_combination h8

theorem trace_exp_pos [Nonempty n] {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    0 < (NormedSpace.exp A).trace := by
  have h := hA.trace_exp_smul 1
  rw [one_smul] at h
  rw [h]
  exact sum_pos (fun i _ ↦ Real.exp_pos _) univ_nonempty

/-- **The inequality of Peierls and Bogoliubov**: the logarithm of the trace is above its
tangent. -/
theorem mean_le_log_trace_sub [Nonempty n] {X Y : Matrix n n ℝ} (hX : X.IsHermitian)
    (hY : Y.IsHermitian) :
    ((Y - X) * NormedSpace.exp X).trace / (NormedSpace.exp X).trace ≤
      Real.log (NormedSpace.exp Y).trace - Real.log (NormedSpace.exp X).trace := by
  have hx := hX.trace_exp_pos
  have hy := hY.trace_exp_pos
  set c := ((Y - X) * NormedSpace.exp X).trace / (NormedSpace.exp X).trace with hc
  have hcx : c * (NormedSpace.exp X).trace = ((Y - X) * NormedSpace.exp X).trace :=
    div_mul_cancel₀ _ hx.ne'
  have hone : ((-c) • (1 : Matrix n n ℝ)).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial]
  have h1 := trace_exp_add_le hX (hY.add hone)
  have h2 : NormedSpace.exp (Y + (-c) • (1 : Matrix n n ℝ)) =
      Real.exp (-c) • NormedSpace.exp Y := by
    have h3 : NormedSpace.exp ((-c) • (1 : Matrix n n ℝ)) = Real.exp (-c) • 1 := by
      rw [smul_one_eq_diagonal, Matrix.exp_diagonal, smul_one_eq_diagonal]
      congr 1
      funext i
      rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
    rw [Matrix.exp_add_of_commute _ _ ((Commute.one_right Y).smul_right (-c)), h3,
      mul_smul_comm, mul_one]
  rw [h2, trace_smul, show Y + (-c) • (1 : Matrix n n ℝ) - X = (Y - X) - c • 1 by
    rw [neg_smul]; abel, sub_mul, trace_sub, smul_mul_assoc, one_mul, trace_smul, smul_eq_mul,
    smul_eq_mul, hcx, sub_self, add_zero] at h1
  have h3 := Real.log_le_log hx h1
  rw [Real.log_mul (Real.exp_pos _).ne' hy.ne', Real.log_exp] at h3
  linarith

end Matrix.IsHermitian

namespace LGT.TraceSpectrum

/-! ### Two functions with slopes that are close -/

/-- If `F`, `G` lie above their tangents with the slopes `f`, `g`, and `f ≤ g + ε`, then `F` grows
by at most the growth of `G` plus `ε` times the length. -/
theorem sub_le_sub_add_of_slope {F G f g : ℝ → ℝ} {x ε : ℝ} (hx : 0 ≤ x)
    (hF : ∀ s ∈ Set.Icc 0 x, ∀ t ∈ Set.Icc 0 x, F s + (t - s) * f s ≤ F t)
    (hG : ∀ s ∈ Set.Icc 0 x, ∀ t ∈ Set.Icc 0 x, G s + (t - s) * g s ≤ G t)
    (h : ∀ s ∈ Set.Icc 0 x, f s ≤ g s + ε) : F x - F 0 ≤ G x - G 0 + x * ε := by
  have key : ∀ N : ℕ, F x - F 0 ≤ G x - G 0 + x * ε + x * (g x - g 0) / (N + 1) := fun N ↦ by
    have hN : (0 : ℝ) < N + 1 := by positivity
    set d := x / (N + 1) with hd
    have hd0 : 0 ≤ d := by positivity
    have hdN : (N + 1) * d = x := mul_div_cancel₀ x hN.ne'
    have hmem : ∀ j : ℕ, j ≤ N + 1 → (j : ℝ) * d ∈ Set.Icc 0 x := fun j hj ↦ by
      refine ⟨by positivity, ?_⟩
      rw [← hdN]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hd0
    have hind : ∀ j : ℕ, j ≤ N + 1 → F (j * d) - F 0 ≤
        G (j * d) - G 0 + j * d * ε + d * (g (j * d) - g 0) := fun j ↦ by
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have h0 := ih (by omega)
        have m0 := hmem j (by omega)
        have m1 := hmem (j + 1) hj
        have hs : ((j + 1 : ℕ) : ℝ) * d = j * d + d := by push_cast; ring
        have h1 := hF _ m1 _ m0
        have h2 := hG _ m0 _ m1
        have h3 := mul_le_mul_of_nonneg_left (h _ m1) hd0
        rw [hs] at h1 h2 h3 ⊢
        linarith
    have h1 := hind (N + 1) le_rfl
    have h2 : ((N + 1 : ℕ) : ℝ) * d = x := by rw [Nat.cast_succ]; exact hdN
    rw [h2] at h1
    refine h1.trans_eq ?_
    rw [hd]
    ring
  have hlim : Tendsto (fun N : ℕ ↦ G x - G 0 + x * ε + x * (g x - g 0) / ((N : ℝ) + 1)) atTop
      (𝓝 (G x - G 0 + x * ε + 0)) :=
    tendsto_const_nhds.add (by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (x * (g x - g 0))
      rw [mul_zero] at h1
      exact h1.congr fun N ↦ mul_one_div _ _)
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim key

/-! ### Power sums -/

/-- **Counting from three power sums.** -/
theorem exists_card_eq_of_powerSums {ι : Type*} [Fintype ι] {y : ι → ℝ} (hy : ∀ i, 0 ≤ y i)
    {n : ℕ} {δ : ℝ} (hδ : δ ≤ 1 / 100) (h : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → |∑ i, y i ^ k - n| ≤ δ) :
    ∃ S : Finset ι, S.card = n ∧ (∀ i ∈ S, (1 - y i) ^ 2 ≤ 8 * δ) ∧ ∀ i ∉ S, y i ≤ 16 * δ := by
  classical
  have h1 := abs_le.1 (h 1 le_rfl (by norm_num))
  have h2 := abs_le.1 (h 2 (by norm_num) (by norm_num))
  have h3 := abs_le.1 (h 3 (by norm_num) le_rfl)
  simp only [pow_one] at h1
  set z : ι → ℝ := fun i ↦ y i * (1 - y i) ^ 2 with hz
  have hz0 : ∀ i, 0 ≤ z i := fun i ↦ mul_nonneg (hy i) (sq_nonneg _)
  have hzs : ∑ i, z i ≤ 4 * δ := by
    have h4 : ∑ i, z i = ∑ i, y i - 2 * ∑ i, y i ^ 2 + ∑ i, y i ^ 3 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun i _ ↦ by rw [hz]; ring
    rw [h4]
    linarith [h1.2, h2.1, h3.2]
  set S : Finset ι := univ.filter fun i ↦ 1 / 2 < y i with hS
  have hin : ∀ i ∈ S, (1 - y i) ^ 2 ≤ 2 * z i := fun i hi ↦ by
    have h4 : 1 / 2 < y i := (mem_filter.1 hi).2
    have h5 := mul_le_mul_of_nonneg_right h4.le (sq_nonneg (1 - y i))
    rw [hz]
    dsimp only
    linarith
  have hout : ∀ i ∈ Sᶜ, y i ≤ 4 * z i := fun i hi ↦ by
    have h4 : y i ≤ 1 / 2 := by
      by_contra! h5
      exact (mem_compl.1 hi) (mem_filter.2 ⟨mem_univ _, h5⟩)
    have h5 : 1 / 4 ≤ (1 - y i) ^ 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 (hy i)
    rw [hz]
    dsimp only
    linarith
  have hSz : ∑ i ∈ S, z i ≤ 4 * δ := (sum_le_univ_sum_of_nonneg hz0).trans hzs
  have hCz : ∑ i ∈ Sᶜ, z i ≤ 4 * δ := (sum_le_univ_sum_of_nonneg hz0).trans hzs
  refine ⟨S, ?_, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · -- the number
    have a1 : ∑ i ∈ Sᶜ, y i ≤ 16 * δ := by
      refine (sum_le_sum hout).trans ?_
      rw [← mul_sum]
      linarith
    have a1' : 0 ≤ ∑ i ∈ Sᶜ, y i := sum_nonneg fun i _ ↦ hy i
    have a2 : ∑ i ∈ Sᶜ, y i ^ 2 ≤ 16 * δ := by
      refine (sum_le_sum fun i hi ↦ ?_).trans a1
      have h4 : y i ≤ 1 := by
        by_contra! h5
        exact (mem_compl.1 hi) (mem_filter.2 ⟨mem_univ _, by linarith⟩)
      nlinarith [hy i]
    have a2' : 0 ≤ ∑ i ∈ Sᶜ, y i ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
    have a3 : ∑ i ∈ S, (1 - y i) ^ 2 ≤ 8 * δ := by
      refine (sum_le_sum hin).trans ?_
      rw [← mul_sum]
      linarith
    have a3' : 0 ≤ ∑ i ∈ S, (1 - y i) ^ 2 := sum_nonneg fun i _ ↦ sq_nonneg _
    have a4 : (S.card : ℝ) = 2 * ∑ i ∈ S, y i - ∑ i ∈ S, y i ^ 2 + ∑ i ∈ S, (1 - y i) ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib, card_eq_sum_ones]
      push_cast
      exact sum_congr rfl fun i _ ↦ by ring
    have a5 := sum_add_sum_compl S y
    have a6 := sum_add_sum_compl S fun i ↦ y i ^ 2
    have a7 : (S.card : ℝ) < n + 1 := by linarith [h1.2, h2.1]
    have a8 : (n : ℝ) < S.card + 1 := by linarith [h1.1, h2.2]
    have a9 : S.card < n + 1 := by exact_mod_cast a7
    have a10 : n < S.card + 1 := by exact_mod_cast a8
    omega
  · have h4 := single_le_sum (fun j _ ↦ hz0 j) hi
    linarith [hin i hi]
  · have h4 := single_le_sum (fun j _ ↦ hz0 j) (mem_compl.2 hi)
    linarith [hout i (mem_compl.2 hi)]

/-! ### The levels of `A + x B` -/

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The mean of `B` in the state `e^{u (A + s B)}`. -/
def perturbedMean (A B : Matrix n n ℝ) (u s : ℝ) : ℝ :=
  (B * NormedSpace.exp (u • (A + s • B))).trace / (NormedSpace.exp (u • (A + s • B))).trace

omit [Fintype n] [DecidableEq n] in
theorem isHermitian_perturbed {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (s : ℝ) : (A + s • B).IsHermitian :=
  hA.add (hB.smul (IsSelfAdjoint.all s))

/-- The logarithm of the trace lies above its tangents as a function of `s`. -/
theorem log_trace_tangent [Nonempty n] {A B : Matrix n n ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (u s t : ℝ) :
    Real.log (NormedSpace.exp (u • (A + s • B))).trace + (t - s) * (u * perturbedMean A B u s) ≤
      Real.log (NormedSpace.exp (u • (A + t • B))).trace := by
  have hs := (isHermitian_perturbed hA hB s).smul (IsSelfAdjoint.all u)
  have ht := (isHermitian_perturbed hA hB t).smul (IsSelfAdjoint.all u)
  have h1 := hs.mean_le_log_trace_sub ht
  have h2 : u • (A + t • B) - u • (A + s • B) = ((t - s) * u) • B := by module
  rw [h2, smul_mul_assoc, trace_smul, smul_eq_mul, mul_div_assoc] at h1
  rw [perturbedMean]
  linarith

/-- **The change of the trace at two times.** -/
theorem abs_log_trace_sub_le [Nonempty n] {A B : Matrix n n ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {T k x ε : ℝ} (hT : 0 ≤ T) (hk : 0 ≤ k) (hx : 0 ≤ x)
    (h : ∀ s ∈ Set.Icc 0 x, |perturbedMean A B (k * T) s - perturbedMean A B T s| ≤ ε) :
    |(Real.log (NormedSpace.exp ((k * T) • (A + x • B))).trace -
        Real.log (NormedSpace.exp ((k * T) • A)).trace) -
      k * (Real.log (NormedSpace.exp (T • (A + x • B))).trace -
        Real.log (NormedSpace.exp (T • A)).trace)| ≤ k * T * x * ε := by
  set F : ℝ → ℝ := fun s ↦ Real.log (NormedSpace.exp ((k * T) • (A + s • B))).trace with hF
  set G : ℝ → ℝ := fun s ↦ k * Real.log (NormedSpace.exp (T • (A + s • B))).trace with hG
  have hF1 : ∀ s ∈ Set.Icc 0 x, ∀ t ∈ Set.Icc 0 x,
      F s + (t - s) * (k * T * perturbedMean A B (k * T) s) ≤ F t := fun s _ t _ ↦
    log_trace_tangent hA hB _ s t
  have hG1 : ∀ s ∈ Set.Icc 0 x, ∀ t ∈ Set.Icc 0 x,
      G s + (t - s) * (k * T * perturbedMean A B T s) ≤ G t := fun s _ t _ ↦ by
    have h1 := mul_le_mul_of_nonneg_left (log_trace_tangent hA hB T s t) hk
    rw [hG]
    linear_combination h1
  have hkT : 0 ≤ k * T := mul_nonneg hk hT
  have h1 := sub_le_sub_add_of_slope (ε := k * T * ε) hx hF1 hG1 fun s hs ↦ by
    have := mul_le_mul_of_nonneg_left (abs_le.1 (h s hs)).2 hkT
    linarith
  have h2 := sub_le_sub_add_of_slope (ε := k * T * ε) hx hG1 hF1 fun s hs ↦ by
    have := mul_le_mul_of_nonneg_left (abs_le.1 (h s hs)).1 hkT
    linarith
  have hF0 : F 0 = Real.log (NormedSpace.exp ((k * T) • A)).trace := by
    rw [hF]
    simp only [zero_smul, add_zero]
  have hG0 : G 0 = k * Real.log (NormedSpace.exp (T • A)).trace := by
    rw [hG]
    simp only [zero_smul, add_zero]
  rw [hF0, hG0] at h1 h2
  rw [abs_le]
  constructor
  · linear_combination h2
  · linear_combination h1

/-- **The levels at the top survive a perturbation with a mean that depends little on the time.**
The numbers `e^{T (x_i - Λ')}` for the eigenvalues `x_i` of `A + x B` are close to one for exactly
`m` of them and small for all others. The sums of their powers are close to `m`. -/
theorem exists_levels_of_mean [Nonempty n] {A B : Matrix n n ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) {T x ε Λ δ δ' : ℝ} {m : ℕ} (hT : 0 ≤ T) (hx : 0 ≤ x) (hε : 0 ≤ ε)
    (h0 : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
      |∑ i, Real.exp (k * T * (hA.eigenvalues i - Λ)) - m| ≤ δ)
    (h : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ∀ s ∈ Set.Icc 0 x,
      |perturbedMean A B (k * T) s - perturbedMean A B T s| ≤ ε)
    (hδ : δ + (m + δ) * (Real.exp (3 * T * x * ε) - 1) ≤ δ') (hδ' : δ' ≤ 1 / 100) :
    ∃ (Λ' : ℝ) (S : Finset n), S.card = m ∧
      (∀ i ∈ S, (1 - Real.exp (T * (isHermitian_perturbed hA hB x).eigenvalues i - Λ')) ^ 2 ≤
        8 * δ') ∧
      (∀ i ∉ S, Real.exp (T * (isHermitian_perturbed hA hB x).eigenvalues i - Λ') ≤ 16 * δ') ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        |∑ i, Real.exp (T * (isHermitian_perturbed hA hB x).eigenvalues i - Λ') ^ k - m| ≤ δ' := by
  set d := Real.log (NormedSpace.exp (T • (A + x • B))).trace -
    Real.log (NormedSpace.exp (T • A)).trace with hd
  suffices hpow : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → |∑ i, Real.exp (T *
      (isHermitian_perturbed hA hB x).eigenvalues i - (T * Λ + d)) ^ k - m| ≤ δ' by
    obtain ⟨S, h1, h2, h3⟩ :=
      exists_card_eq_of_powerSums (fun i ↦ (Real.exp_pos _).le) hδ' hpow
    exact ⟨T * Λ + d, S, h1, h2, h3, hpow⟩
  intro k hk1 hk3
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk3' : (k : ℝ) ≤ 3 := by exact_mod_cast hk3
  set r := Real.log (NormedSpace.exp ((k * T) • (A + x • B))).trace -
    Real.log (NormedSpace.exp ((k * T) • A)).trace - k * d with hr
  have h1 : |r| ≤ 3 * T * x * ε := (abs_log_trace_sub_le hA hB hT hk0 hx (h k hk1 hk3)).trans
    (by gcongr)
  set Z := ∑ i, Real.exp (k * T * (hA.eigenvalues i - Λ)) with hZ
  have hZ0 : 0 ≤ Z := sum_nonneg fun i _ ↦ (Real.exp_pos _).le
  have hx1 := ((isHermitian_perturbed hA hB x).smul (IsSelfAdjoint.all (k * T))).trace_exp_pos
  have hx0 := (hA.smul (IsSelfAdjoint.all (k * T))).trace_exp_pos
  have h2 : ∑ i, Real.exp (T * (isHermitian_perturbed hA hB x).eigenvalues i - (T * Λ + d)) ^ k =
      Z * Real.exp r := by
    have h3 : (NormedSpace.exp ((k * T) • (A + x • B))).trace =
        (NormedSpace.exp ((k * T) • A)).trace * Real.exp (r + k * d) := by
      rw [hr, sub_add_cancel, Real.exp_sub, Real.exp_log hx1, Real.exp_log hx0,
        mul_div_cancel₀ _ hx0.ne']
    rw [(isHermitian_perturbed hA hB x).trace_exp_smul, hA.trace_exp_smul] at h3
    have h4 : ∑ i, Real.exp (T * (isHermitian_perturbed hA hB x).eigenvalues i -
        (T * Λ + d)) ^ k = Real.exp (-(k * (T * Λ + d))) *
          ∑ i, Real.exp (k * T * (isHermitian_perturbed hA hB x).eigenvalues i) := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    have h5 : Z = Real.exp (-(k * T * Λ)) * ∑ i, Real.exp (k * T * hA.eigenvalues i) := by
      rw [hZ, mul_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [← Real.exp_add]
      congr 1
      ring
    rw [h4, h3, h5]
    have h6 : Real.exp (-(k * (T * Λ + d))) * Real.exp (r + k * d) =
        Real.exp (-(k * T * Λ)) * Real.exp r := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    linear_combination (∑ i, Real.exp (k * T * hA.eigenvalues i)) * h6
  rw [h2]
  have h3 : |Real.exp r - 1| ≤ Real.exp (3 * T * x * ε) - 1 := by
    have h4 := Real.exp_le_exp.2 ((le_abs_self r).trans h1)
    have h5 := Real.exp_le_exp.2 (((neg_le_abs r).trans h1))
    have h6 : 2 ≤ Real.exp r + Real.exp (-r) := by
      linarith [Real.add_one_le_exp r, Real.add_one_le_exp (-r)]
    rw [abs_le]
    constructor <;> linarith
  have h4 := abs_le.1 (h0 k hk1 hk3)
  have h5 : Z * Real.exp r - m = Z * (Real.exp r - 1) + (Z - m) := by ring
  rw [h5]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hZ0]
  have h6 : Z * |Real.exp r - 1| ≤ (m + δ) * (Real.exp (3 * T * x * ε) - 1) :=
    mul_le_mul (by linarith [h4.2]) h3 (abs_nonneg _) (hZ0.trans (by linarith [h4.2]))
  linarith [h0 k hk1 hk3]

end LGT.TraceSpectrum

end
