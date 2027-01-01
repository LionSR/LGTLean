/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.TimeEvolutionFermion.Boost

/-!
# The sign of `det (1 - S₀† U_E)`

For a unitary matrix `S` and `q ≥ 0` the time evolution operator of
`LGTLean/Models/TimeEvolutionFermion/Determinant.lean` is the boost with the blocks

  `C = 1 + (q²/2) w`, `Q = -(i q/2) (S - S†) + (i q p/2) w`, `w = 2 - S - S†`, `p² = 1 + q²`.

For all unitary matrices `S₀` and `S` of size `n` the number
`(-1)^n det S₀ · det (1 - (S₀ ⊗ 1)† H)` is real and nonnegative
(`LGT.TimeEvolutionFermion.exists_det_eq_ofReal`). It is real by the relation `Γ H Γ = H⁻¹`. With an
additional strict factor `E` in front of `H` it does not vanish; it is positive for `S₀ = -1` and
`q = 0`, and the unitary matrices are connected.
-/

open Matrix ComplexConjugate Topology

noncomputable section

namespace LGT

namespace TimeEvolutionFermion

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The diagonal block `C = 1 + (q²/2) (2 - S - S†)`. -/
def evC (q : ℝ) (S : Matrix n n ℂ) : Matrix n n ℂ :=
  1 + ((q : ℂ) ^ 2 / 2) • ((2 : ℂ) • 1 - S - Sᴴ)

/-- The off-diagonal block `Q = -(i q/2) (S - S†) + (i q √(1+q²)/2) (2 - S - S†)`. -/
def evQ (q : ℝ) (S : Matrix n n ℂ) : Matrix n n ℂ :=
  (-(Complex.I * q / 2)) • (S - Sᴴ) +
    (Complex.I * q * (√(1 + q ^ 2) : ℝ) / 2) • ((2 : ℂ) • 1 - S - Sᴴ)

omit [Fintype n] in
theorem evQ_conjTranspose (q : ℝ) (S : Matrix n n ℂ) : (evQ q S)ᴴ =
    (-(Complex.I * q / 2)) • (S - Sᴴ) -
      (Complex.I * q * (√(1 + q ^ 2) : ℝ) / 2) • ((2 : ℂ) • 1 - S - Sᴴ) := by
  simp only [evQ, conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
    conjTranspose_conjTranspose, Complex.star_def, map_neg, map_div₀, map_mul, Complex.conj_I,
    Complex.conj_ofReal, map_ofNat]
  module

section Unitary

variable {S : Matrix n n ℂ} (h1 : S * Sᴴ = 1) (h2 : Sᴴ * S = 1)

include h1 h2

theorem isBoost_ev (q : ℝ) : IsBoost (evC q S) (evQ q S) where
  isHermitian := by
    simp only [evC, conjTranspose_add, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
      conjTranspose_conjTranspose, Complex.star_def, map_div₀, map_pow, Complex.conj_ofReal,
      map_ofNat]
    module
  comm := by
    simp only [evC, evQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul, h1, h2]
    module
  normal := by
    rw [evQ_conjTranspose]
    simp only [evQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul, h1, h2]
    module
  sq_sub := by
    have hp : ((√(1 + q ^ 2) : ℝ) : ℂ) ^ 2 = 1 + q ^ 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
      push_cast
      ring
    rw [evQ_conjTranspose]
    simp only [evC, evQ, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul, h1, h2]
    generalize ((√(1 + q ^ 2) : ℝ) : ℂ) = p at hp
    match_scalars <;> ring_nf <;> simp only [Complex.I_sq, hp] <;> ring
  one_le := by
    refine ⟨((q / √2 : ℝ) : ℂ) • (1 - S), ?_⟩
    have h : ((q / √2 : ℝ) : ℂ) * ((q / √2 : ℝ) : ℂ) = (q : ℂ) ^ 2 / 2 := by
      rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by norm_num)]
      push_cast
      ring
    simp only [evC, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, smul_mul_smul_comm, h, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, h2]
    module

end Unitary

omit [Fintype n] in
theorem continuous_evC (S : Matrix n n ℂ) : Continuous fun q : ℝ ↦ evC q S := by
  unfold evC
  fun_prop

omit [Fintype n] in
theorem continuous_evQ (S : Matrix n n ℂ) : Continuous fun q : ℝ ↦ evQ q S := by
  unfold evQ
  fun_prop

/-- The strict factor `E`. -/
def strictBoost (n : Type*) [DecidableEq n] (s : ℝ) : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  boost ((√(1 + s ^ 2) : ℂ) • 1) ((Complex.I * s) • 1)

omit [Fintype n] in
theorem continuous_strictBoost : Continuous fun s : ℝ ↦ strictBoost n s := by
  unfold strictBoost boost
  refine Continuous.matrix_fromBlocks ?_ ?_ ?_ ?_ <;> fun_prop

/-- The number `(-1)^n det S₀ · det (1 - (S₀ ⊗ 1)† E H)`. -/
def signedDet (s q : ℝ) (S₀ S : Matrix n n ℂ) : ℂ :=
  (-1) ^ Fintype.card n * S₀.det *
    (1 - (double S₀)ᴴ * (strictBoost n s * boost (evC q S) (evQ q S))).det

section Main

variable {S : Matrix n n ℂ} (h1 : S * Sᴴ = 1) (h2 : Sᴴ * S = 1)

include h1 h2

/-- The number is real. -/
theorem conj_signedDet (s q : ℝ) {S₀ : Matrix n n ℂ} (h0 : S₀ * S₀ᴴ = 1) :
    conj (signedDet s q S₀ S) = signedDet s q S₀ S := by
  have hE : IsBoost (n := n) ((√(1 + s ^ 2) : ℂ) • 1) ((Complex.I * s) • 1) := isBoost_strict s
  have hH := isBoost_ev h1 h2 q
  set E := strictBoost n s with hEdef
  set H := boost (evC q S) (evQ q S) with hHdef
  have hEH : (E * H)ᴴ = H * E := by
    rw [conjTranspose_mul, hH.isHermitian_boost, hEdef, strictBoost, hE.isHermitian_boost]
  have hG := grading_mul_self (n := n)
  have hN : grading n * (E * H) * grading n * (E * H)ᴴ = 1 := by
    have e1 : grading n * E * grading n = boost ((√(1 + s ^ 2) : ℂ) • 1) (-((Complex.I * s) • 1)) :=
      grading_boost _ _
    have e2 : grading n * H * grading n = boost (evC q S) (-evQ q S) := grading_boost _ _
    calc grading n * (E * H) * grading n * (E * H)ᴴ =
          grading n * E * (grading n * grading n) * H * grading n * (H * E) := by
          rw [hG, hEH, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (grading n * E * grading n) * ((grading n * H * grading n) * H) * E := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [e1, e2, hH.inv_mul_boost, Matrix.mul_one]
          exact hE.inv_mul_boost
  have hdG : (grading n).det * (grading n).det = 1 := by rw [← det_mul, hG, det_one]
  have hdet : (E * H).det = 1 := by
    rw [det_mul, hH.det_boost, mul_one]
    exact hE.det_boost
  have hd0 : S₀.det * conj S₀.det = 1 := by
    have := congrArg det h0
    rwa [det_mul, det_conjTranspose, det_one] at this
  have hSS : double S₀ * (double S₀)ᴴ = 1 := by
    rw [double_conjTranspose, double_mul, h0, double_one]
  -- `conj D = (det S₀)² D`
  have hD : conj (1 - (double S₀)ᴴ * (E * H)).det =
      S₀.det * S₀.det * (1 - (double S₀)ᴴ * (E * H)).det := by
    have e3 : conj (1 - (double S₀)ᴴ * (E * H)).det = (1 - (E * H)ᴴ * double S₀).det := by
      rw [← Complex.star_def, ← det_conjTranspose, conjTranspose_sub, conjTranspose_one,
        conjTranspose_mul, conjTranspose_conjTranspose]
    have e4 : grading n * (E * H) * grading n * (1 - (E * H)ᴴ * double S₀) =
        grading n * (-(double S₀ * (1 - (double S₀)ᴴ * (E * H)))) * grading n := by
      have e6 : double S₀ * ((double S₀)ᴴ * (E * H)) = E * H := by
        rw [← Matrix.mul_assoc, hSS, Matrix.one_mul]
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc _ (E * H)ᴴ, hN, Matrix.one_mul,
        Matrix.mul_sub (double S₀), Matrix.mul_one, e6, neg_sub, Matrix.mul_sub, Matrix.sub_mul,
        grading_mul_double, Matrix.mul_assoc (double S₀), hG, Matrix.mul_one]
    have e5 := congrArg det e4
    simp only [det_mul, det_neg, Fintype.card_sum, ← two_mul, pow_mul, neg_one_sq, one_pow,
      one_mul, det_double] at e5
    have hdet' : E.det * H.det = 1 := by rw [← det_mul, hdet]
    rw [e3]
    linear_combination e5 - ((1 - (E * H)ᴴ * double S₀).det * ((grading n).det *
      (grading n).det)) * hdet' - ((1 - (E * H)ᴴ * double S₀).det -
        S₀.det * S₀.det * (1 - (double S₀)ᴴ * (E * H)).det) * hdG
  rw [signedDet, map_mul, map_mul, hD, map_pow, map_neg, map_one]
  linear_combination ((-1) ^ Fintype.card n * S₀.det *
    (1 - (double S₀)ᴴ * (E * H)).det) * hd0

/-- With the strict factor the number does not vanish. -/
theorem signedDet_ne_zero {s : ℝ} (hs : 0 < s) {q : ℝ} (hq : 0 ≤ q) {S₀ : Matrix n n ℂ}
    (h0 : S₀ * S₀ᴴ = 1) : signedDet s q S₀ S ≠ 0 := by
  have h0' : S₀ᴴ * S₀ = 1 := mul_eq_one_comm.1 h0
  have hd0 : S₀.det ≠ 0 := fun h ↦ by
    have := congrArg det h0
    rw [det_mul, h, zero_mul, det_one] at this
    exact zero_ne_one this
  refine mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) hd0) fun h ↦ ?_
  obtain ⟨v, hv0, hv⟩ := exists_mulVec_eq_zero_iff.2 h
  refine hv0 (eq_zero_of_double_mulVec_eq (isBoost_ev h1 h2 q)
    (D := ((√(q * √(1 + q ^ 2)) : ℝ) : ℂ) • (1 - S)) (S := S₀) ?_ ?_ ?_ ?_ h0' hs ?_)
  · have h3 : ((√(q * √(1 + q ^ 2)) : ℝ) : ℂ) * ((√(q * √(1 + q ^ 2)) : ℝ) : ℂ) =
        q * (√(1 + q ^ 2) : ℝ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_mul]
    rw [evQ_conjTranspose]
    simp only [evQ, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, Complex.star_def,
      Complex.conj_ofReal, smul_mul_smul_comm, h3, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      Matrix.one_mul, h1]
    match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  · simp only [evC, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_one, Matrix.one_mul, h1, h2]
    module
  · simp only [evQ, conjTranspose_smul, conjTranspose_sub, conjTranspose_one, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_one, Matrix.one_mul, h1, h2]
    module
  · rw [evQ_conjTranspose]
    simp only [conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
      Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc,
      Matrix.mul_one, Matrix.one_mul, h1, h2]
    module
  · rw [sub_mulVec, one_mulVec, sub_eq_zero] at hv
    have hSS : double S₀ * (double S₀)ᴴ = 1 := by
      rw [double_conjTranspose, double_mul, h0, double_one]
    calc double S₀ *ᵥ v = double S₀ *ᵥ (((double S₀)ᴴ * (strictBoost n s *
          boost (evC q S) (evQ q S))) *ᵥ v) := by rw [← hv]
      _ = _ := by rw [mulVec_mulVec, ← Matrix.mul_assoc, hSS, Matrix.one_mul]; rfl

/-- With the strict factor the number is positive. -/
theorem signedDet_re_pos {s : ℝ} (hs : 0 < s) {q : ℝ} (hq : 0 ≤ q) {S₀ : Matrix n n ℂ}
    (h0 : S₀ ∈ unitaryGroup n ℂ) : 0 < (signedDet s q S₀ S).re := by
  obtain ⟨V, θ, hV, hV', rfl⟩ := RepFunctions.exists_eq_conj_diagonal_exp h0
  -- a path of unitary matrices from `-1` to `S₀`
  let P : ℝ → Matrix n n ℂ := fun t ↦
    V * diagonal (fun i ↦ Complex.exp (((Real.pi + t * (θ i - Real.pi) : ℝ) : ℂ) *
      Complex.I)) * Vᴴ
  have hPu : ∀ t, P t * (P t)ᴴ = 1 := fun t ↦ by
    have h3 : diagonal (fun i ↦ Complex.exp (((Real.pi + t * (θ i - Real.pi) : ℝ) : ℂ) *
        Complex.I)) * (diagonal fun i ↦ Complex.exp (((Real.pi + t * (θ i - Real.pi) : ℝ) : ℂ) *
          Complex.I))ᴴ = 1 := by
      rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      rw [Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.norm_exp_ofReal_mul_I]
      simp
    simp only [P, conjTranspose_mul, conjTranspose_conjTranspose]
    calc _ = V * (diagonal (fun i ↦ Complex.exp (((Real.pi + t * (θ i - Real.pi) : ℝ) : ℂ) *
          Complex.I)) * (Vᴴ * V) * (diagonal fun i ↦ Complex.exp
            (((Real.pi + t * (θ i - Real.pi) : ℝ) : ℂ) * Complex.I))ᴴ) * Vᴴ := by
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.mul_one, h3, Matrix.mul_one, hV']
  have hP0 : P 0 = -1 := by
    have : (diagonal fun i : n ↦ Complex.exp (((Real.pi + 0 * (θ i - Real.pi) : ℝ) : ℂ) *
        Complex.I)) = -1 := by
      rw [← diagonal_one, diagonal_neg]
      congr 1
      funext i
      simp [Complex.exp_pi_mul_I]
    simp only [P, this]
    rw [mul_neg, neg_mul, Matrix.mul_one, hV']
  have hP1 : P 1 = V * diagonal (fun i ↦ Complex.exp (θ i * Complex.I)) * Vᴴ := by
    simp [P]
  have hPc : Continuous P := by
    refine (continuous_const.matrix_mul (Continuous.matrix_diagonal ?_)).matrix_mul
      continuous_const
    fun_prop
  let f : ℝ → ℝ := fun t ↦ (signedDet s (t * q) (P t) S).re
  have hfc : Continuous f := by
    refine Complex.continuous_re.comp ((continuous_const.mul hPc.matrix_det).mul
      (Continuous.matrix_det (continuous_const.sub (Continuous.matrix_mul ?_
        (continuous_const.matrix_mul ?_)))))
    · exact (Continuous.matrix_fromBlocks hPc continuous_const continuous_const
        hPc).matrix_conjTranspose
    · have e1 := (continuous_evC S).comp (continuous_mul_const q)
      have e2 := (continuous_evQ S).comp (continuous_mul_const q)
      exact Continuous.matrix_fromBlocks e1 e2 e2.matrix_conjTranspose e1
  have hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≠ 0 := fun t ht hft ↦ by
    refine signedDet_ne_zero h1 h2 hs (mul_nonneg ht.1 hq) (hPu t) (Complex.ext hft ?_)
    exact Complex.conj_eq_iff_im.1 (conj_signedDet h1 h2 s (t * q) (hPu t))
  have hf0 : 0 < f 0 := by
    have h4 : boost (evC 0 S) (evQ 0 S) = 1 := by
      simp [boost, evC, evQ, fromBlocks_one]
    have h5 : (1 : Matrix (n ⊕ n) (n ⊕ n) ℂ) - (double (-1 : Matrix n n ℂ))ᴴ * strictBoost n s =
        fromBlocks ((1 + √(1 + s ^ 2) : ℂ) • 1) ((Complex.I * s) • 1)
          (diagonal fun _ ↦ -(Complex.I * s)) (diagonal fun _ ↦ (1 + √(1 + s ^ 2) : ℂ)) := by
      have h6 : double (-1 : Matrix n n ℂ) = -1 := by
        rw [double, ← fromBlocks_one, fromBlocks_neg, neg_zero]
      rw [h6, conjTranspose_neg, conjTranspose_one, neg_mul, Matrix.one_mul, sub_neg_eq_add,
        strictBoost, boost, ← fromBlocks_one, fromBlocks_add]
      congr 1
      · module
      · simp
      · ext i j
        by_cases hij : i = j <;> simp [hij, diagonal]
      · ext i j
        by_cases hij : i = j <;> simp [hij, diagonal]
    have h7 : (signedDet s (0 * q) (P 0) S) =
        (((2 + 2 * √(1 + s ^ 2)) ^ Fintype.card n : ℝ) : ℂ) := by
      rw [signedDet, zero_mul, h4, Matrix.mul_one, hP0, h5, MirrorFermion.det_fromBlocks_diagonal,
        det_neg, det_one, mul_one, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      have h8 : ((1 + √(1 + s ^ 2) : ℂ) • (1 : Matrix n n ℂ)) *
          (diagonal fun _ ↦ (1 + √(1 + s ^ 2) : ℂ)) - ((Complex.I * s) • (1 : Matrix n n ℂ)) *
            (diagonal fun _ ↦ -(Complex.I * s)) =
          (2 + 2 * √(1 + s ^ 2) : ℂ) • (1 : Matrix n n ℂ) := by
        have h9 : (√(1 + s ^ 2) : ℂ) * √(1 + s ^ 2) = 1 + s ^ 2 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
          push_cast
          ring
        ext i j
        by_cases hij : i = j
        · subst hij
          simp
          linear_combination h9 + (s : ℂ) ^ 2 * Complex.I_sq
        · simp [hij]
      rw [h8, det_smul, det_one, mul_one]
      push_cast
      rfl
    simp only [f, h7, Complex.ofReal_re]
    positivity
  have hf1 : 0 < f 1 := by
    by_contra hneg
    obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc' zero_le_one hfc.continuousOn
      ⟨not_lt.1 hneg, hf0.le⟩
    exact hf t ht ht0
  simpa only [f, hP1, one_mul] using hf1

/-- **`(-1)^n det S₀ · det (1 - (S₀ ⊗ 1)† H)` is real and nonnegative** for all unitary matrices
`S₀` and `S` of size `n`, where `H` is the boost defined by `S` and `q ≥ 0`. -/
theorem exists_det_eq_ofReal {q : ℝ} (hq : 0 ≤ q) {S₀ : Matrix n n ℂ}
    (h0 : S₀ ∈ unitaryGroup n ℂ) : ∃ r : ℝ, 0 ≤ r ∧
      (-1) ^ Fintype.card n * S₀.det *
        (1 - (double S₀)ᴴ * boost (evC q S) (evQ q S)).det = r := by
  have h3 : signedDet 0 q S₀ S = (-1) ^ Fintype.card n * S₀.det *
      (1 - (double S₀)ᴴ * boost (evC q S) (evQ q S)).det := by
    have : strictBoost n 0 = 1 := by simp [strictBoost, boost, fromBlocks_one]
    rw [signedDet, this, Matrix.one_mul]
  have hc : Continuous fun s : ℝ ↦ (signedDet s q S₀ S).re := by
    refine Complex.continuous_re.comp (continuous_const.mul (Continuous.matrix_det
      (continuous_const.sub (continuous_const.matrix_mul
        (continuous_strictBoost.matrix_mul continuous_const)))))
  have h4 : 0 ≤ (signedDet 0 q S₀ S).re := by
    refine ge_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds : Filter.Tendsto _
      (𝓝[>] (0 : ℝ)) _) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (signedDet_re_pos h1 h2 hs hq h0).le
  refine ⟨_, h4, ?_⟩
  rw [← h3]
  exact (Complex.conj_eq_iff_re.1 (conj_signedDet h1 h2 0 q (mem_unitaryGroup_iff.1 h0))).symm

end Main

end TimeEvolutionFermion

end LGT

end
