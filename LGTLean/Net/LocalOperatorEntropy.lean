/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.BranchEntropy
import LGTLean.Net.SuperpositionEntropy
import QICLean.ManyBody.Entropy.RegionEntropyInequalities
import QICLean.ManyBody.Sites.CutMatrix

/-!
# The entropy of a region after a nearly local operator

Let `χ` be a unit vector of a system of sites with `q` states each, and `K` an operator that is
within `τ_l` of an operator on the ball of radius `l` about a point, for every `l`. If the ball of
radius `l` has at most `c (l + 1)²` sites and `τ` decays faster than a power, then

`S(R; K χ) ≤ C (S(R; χ) + 1)` for every region `R`,

with `C` a function of the bounds only (`LGT.LocalOperatorEntropy.weighted_apply_le`). The entropy
on the left is `S - η` of the vector that is not normalized, `p` times the entropy of the normalized
vector with `p = ‖K χ‖²`; see `LGT.SiteEntropy.weightedEntropy`.

*Proof.* An operator `D` on a set `S` of sites changes the entropy of `R` by at most a factor
`‖D‖²` and `2 |S| log q` (`LGT.LocalOperatorEntropy.weighted_le_of_mem_supportedOperators`): outside
of `S` the reduced state is multiplied by at most `‖D‖²`, and the sites of `S` have entropy at most
`|S| log q`. Apply this to `K = ∑_r D_r`, with `D_r` on the ball of radius `r`, and to the entropy
of a sum of vectors of decreasing norms.

The file mentions no gauge theory and belongs in QICLean.
-/

open Matrix ManyBody
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace LGT

namespace SiteEntropy

variable {m n J : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Fintype J]
  [DecidableEq J]

/-- `-x log x ≤ 2 √x`. -/
theorem negMulLog_le_two_mul_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.negMulLog x ≤ 2 * √x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have hs : 0 < √x := Real.sqrt_pos.2 hx
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.2 hs)
  rw [Real.log_inv, Real.log_sqrt hx.le] at h1
  have h2 : -Real.log x ≤ 2 * (√x)⁻¹ := by linarith
  have h3 := mul_le_mul_of_nonneg_left h2 hx.le
  have h4 : x * (2 * (√x)⁻¹) = 2 * √x := by
    field_simp
    rw [Real.sq_sqrt hx.le]
  rw [h4] at h3
  rw [Real.negMulLog]
  linarith

/-- **The weighted entropy of a sum of vectors with weights.** For `w_j > 0` with sum at most one,
`S(∑_j M_j) ≤ ∑_j w_j⁻¹ S(M_j) + 2 ∑_j √(p_j / w_j) + (∑_j p_j / w_j)²`, `p_j` the squares of the
norms, for weighted entropies. -/
theorem weightedEntropy_sum_le_of_weights {w : J → ℝ} (hw : ∀ j, 0 < w j) (hw1 : ∑ j, w j ≤ 1)
    (M : J → Matrix m n ℂ) :
    weightedEntropy (∑ j, M j) ≤ ∑ j, (w j)⁻¹ * weightedEntropy (M j) +
      (2 * ∑ j, √((w j)⁻¹ * (M j * (M j)ᴴ).trace.re) +
        (∑ j, (w j)⁻¹ * (M j * (M j)ᴴ).trace.re) ^ 2) := by
  have hsq : ∀ j, √(w j) ≠ 0 := fun j ↦ (Real.sqrt_pos.2 (hw j)).ne'
  have h1 : ∑ j, M j = ∑ j, ((√(w j) : ℝ) : ℂ) • (((√(w j))⁻¹ : ℝ) : ℂ) • M j :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ (hsq j), Complex.ofReal_one, one_smul]
  have hz : ∑ j, ‖((√(w j) : ℝ) : ℂ)‖ ^ 2 ≤ 1 := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)) hw1
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw j).le]
  have h2 := weightedEntropy_sum_smul_le_add hz fun j ↦ (((√(w j))⁻¹ : ℝ) : ℂ) • M j
  rw [← h1] at h2
  have hn : ∀ j, ‖(((√(w j))⁻¹ : ℝ) : ℂ)‖ ^ 2 = (w j)⁻¹ := fun j ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow, Real.sq_sqrt (hw j).le]
  have h3 : ∀ j, ((((√(w j))⁻¹ : ℝ) : ℂ) • M j * ((((√(w j))⁻¹ : ℝ) : ℂ) • M j)ᴴ).trace.re =
      (w j)⁻¹ * (M j * (M j)ᴴ).trace.re := fun j ↦ by
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul,
      Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hn, smul_eq_mul,
      Complex.re_ofReal_mul]
  simp only [weightedEntropy_smul_complex, hn, h3] at h2
  have h4 : ∀ j, 0 ≤ (w j)⁻¹ * (M j * (M j)ᴴ).trace.re := fun j ↦
    mul_nonneg (inv_pos.2 (hw j)).le
      (Complex.le_def.1 (posSemidef_self_mul_conjTranspose (M j)).trace_nonneg).1
  set X := ∑ j, (w j)⁻¹ * (M j * (M j)ᴴ).trace.re with hX
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun j _ ↦ h4 j
  have h5 : ∑ j, Real.negMulLog ((w j)⁻¹ * (M j * (M j)ᴴ).trace.re) ≤
      2 * ∑ j, √((w j)⁻¹ * (M j * (M j)ᴴ).trace.re) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ negMulLog_le_two_mul_sqrt (h4 j)
  have h6 : -Real.negMulLog X ≤ X ^ 2 := by
    rw [Real.negMulLog]
    have h7 : Real.log X ≤ X := (Real.log_le_self hX0)
    nlinarith
  linarith

end SiteEntropy

namespace LocalOperatorEntropy

open SiteEntropy

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

local notation "𝓢" => EuclideanSpace ℂ (V → Fin q)

/-- The weighted entropy of the region `R` in the vector `y`: `‖y‖²` times the entropy of the
normalized vector. -/
def weighted (y : 𝓢) (R : Finset V) : ℝ :=
  weightedEntropy (cutMatrix (X := fun _ : V ↦ Fin q) R (WithLp.ofLp y))

theorem trace_cutMatrix (y : 𝓢) (R : Finset V) :
    (cutMatrix (X := fun _ : V ↦ Fin q) R (WithLp.ofLp y) *
      (cutMatrix (X := fun _ : V ↦ Fin q) R (WithLp.ofLp y))ᴴ).trace = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
  refine (congrArg Matrix.trace (regionState_eq_cutMatrix_mul_conjTranspose y R).symm).trans ?_
  rw [trace_regionState]

theorem weighted_eq (y : 𝓢) (R : Finset V) :
    weighted y R = regionEntropy y R - Real.negMulLog (‖y‖ ^ 2) := by
  rw [weighted, weightedEntropy, trace_cutMatrix, Complex.ofReal_re, regionEntropy,
    vonNeumannEntropy_congr (regionState_eq_cutMatrix_mul_conjTranspose y R)
      (regionState_isHermitian R y) (isHermitian_mul_conjTranspose_self _)]

theorem weighted_of_norm_eq_one {y : 𝓢} (hy : ‖y‖ = 1) (R : Finset V) :
    weighted y R = regionEntropy y R := by
  rw [weighted_eq, hy]
  simp

theorem weighted_compl (y : 𝓢) (R : Finset V) : weighted y Rᶜ = weighted y R := by
  rw [weighted_eq, weighted_eq, regionEntropy_compl]

theorem weighted_smul (c : ℂ) (y : 𝓢) (R : Finset V) :
    weighted (c • y) R = ‖c‖ ^ 2 * weighted y R := by
  rw [weighted, weighted, ← weightedEntropy_smul_complex]
  congr 1

/-- A vector is its norm times a unit vector. -/
theorem weighted_eq_mul {y : 𝓢} (hy : y ≠ 0) :
    ∃ y' : 𝓢, ‖y'‖ = 1 ∧ y = ((‖y‖ : ℝ) : ℂ) • y' ∧
      ∀ R, weighted y R = ‖y‖ ^ 2 * regionEntropy y' R := by
  have h0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have h1 : y = ((‖y‖ : ℝ) : ℂ) • (((‖y‖⁻¹ : ℝ) : ℂ) • y) := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one, one_smul]
  have h2 : ‖((‖y‖⁻¹ : ℝ) : ℂ) • y‖ = 1 := by
    rw [norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  refine ⟨_, h2, h1, fun R ↦ ?_⟩
  conv_lhs => rw [h1]
  rw [weighted_smul, weighted_of_norm_eq_one h2, Complex.norm_real, norm_norm]

theorem weighted_zero (R : Finset V) : weighted (0 : 𝓢) R = 0 := by
  have h := weighted_smul 0 (0 : 𝓢) R
  rwa [zero_smul, norm_zero, zero_pow two_ne_zero, zero_mul] at h

/-- **An operator away from the region** multiplies the weighted entropy by at most `d²`, `d` a
bound of its norm. -/
theorem weighted_le_of_disjoint (hq : 1 ≤ q) {S R : Finset V} (hSR : Disjoint S R)
    {D : Matrix (V → Fin q) (V → Fin q) ℂ} (hD : D ∈ supportedOperators (fun _ : V ↦ Fin q) S)
    {d : ℝ} (hd : 0 < d) (hDd : ‖D‖ ≤ d) (y : 𝓢) :
    weighted (toEuclideanLin D y) R ≤ d ^ 2 * weighted y R := by
  have : NeZero q := ⟨by omega⟩
  have hS : S ⊆ Rᶜ := fun x hx ↦ Finset.mem_compl.2 (Finset.disjoint_left.1 hSR hx)
  obtain ⟨K, rfl⟩ := exists_eq_place_of_mem_supportedOperators (supportedOperators_mono hS hD)
  rw [norm_place] at hDd
  rw [← weighted_compl, ← weighted_compl y]
  have h1 : cutMatrix (X := fun _ : V ↦ Fin q) Rᶜ
      (WithLp.ofLp (toEuclideanLin (place Rᶜ K) y)) =
      (d : ℂ) • (((d⁻¹ : ℝ) : ℂ) • K * cutMatrix Rᶜ (WithLp.ofLp y)) := by
    rw [Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hd.ne',
      Complex.ofReal_one, one_smul]
    exact cutMatrix_place_mulVec K _
  rw [weighted, h1, weightedEntropy_smul_complex, Complex.norm_real, Real.norm_of_nonneg hd.le]
  refine mul_le_mul_of_nonneg_left (weightedEntropy_mul_left_le _ ?_) (sq_nonneg d)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    inv_mul_le_iff₀ hd, mul_one]
  exact hDd

/-- **An operator on `S`** changes the entropy of a region by at most a factor `d²` and
`2 |S| log q`. -/
theorem weighted_le_of_mem_supportedOperators (hq : 1 ≤ q) {S : Finset V} (R : Finset V)
    {D : Matrix (V → Fin q) (V → Fin q) ℂ} (hD : D ∈ supportedOperators (fun _ : V ↦ Fin q) S)
    {d : ℝ} (hd : 0 < d) (hDd : ‖D‖ ≤ d) {χ : 𝓢} (hχ : ‖χ‖ = 1) :
    weighted (toEuclideanLin D χ) R ≤
      d ^ 2 * (regionEntropy χ R + 2 * (S.card * Real.log q)) := by
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hS0 := regionEntropy_nonneg hχ R
  by_cases hy : toEuclideanLin D χ = 0
  · rw [hy, weighted_zero]
    positivity
  obtain ⟨y', hy', -, hw⟩ := weighted_eq_mul hy
  have hsplit : R \ S ∪ R ∩ S = R := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  have hdisj : Disjoint (R \ S) (R ∩ S) := by
    rw [Finset.disjoint_left]
    exact fun x hx hx' ↦ (Finset.mem_sdiff.1 hx).2 (Finset.mem_inter.1 hx').2
  have hcard : ((R ∩ S).card : ℝ) * Real.log q ≤ S.card * Real.log q :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right)
      hlog
  -- the entropies of `R` and `R \ S`
  have h1 := regionEntropy_union_le _ y' hy' (R \ S) (R ∩ S) hdisj
  have h2 := regionEntropy_le_card_mul_log hy' (R ∩ S)
  have h3 := regionEntropy_le_union_add _ hχ hdisj
  have h4 := regionEntropy_le_card_mul_log hχ (R ∩ S)
  rw [hsplit] at h1 h3
  have h5 := weighted_le_of_disjoint hq (Finset.disjoint_sdiff (s := S) (t := R)) hD hd hDd χ
  rw [weighted_of_norm_eq_one hχ, hw] at h5
  have hn : ‖toEuclideanLin D χ‖ ^ 2 ≤ d ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (l2_opNorm_mulVec D χ).trans ?_
    rw [hχ, mul_one]
    exact hDd
  rw [hw]
  have h6 : ‖toEuclideanLin D χ‖ ^ 2 * regionEntropy y' R ≤
      ‖toEuclideanLin D χ‖ ^ 2 * regionEntropy y' (R \ S) +
        ‖toEuclideanLin D χ‖ ^ 2 * (S.card * Real.log q) := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  have h7 : ‖toEuclideanLin D χ‖ ^ 2 * (S.card * Real.log q) ≤
      d ^ 2 * (S.card * Real.log q) := mul_le_mul_of_nonneg_right hn (by positivity)
  have h8 : d ^ 2 * regionEntropy χ (R \ S) ≤
      d ^ 2 * (regionEntropy χ R + S.card * Real.log q) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
  linarith

/-- The weights `1/((r+1)(r+2))` have sum at most one. -/
theorem sum_inv_mul_le_one (N : ℕ) :
    ∑ r : Fin N, (((r : ℝ) + 1) * ((r : ℝ) + 2))⁻¹ ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range fun r : ℕ ↦ (((r : ℝ) + 1) * ((r : ℝ) + 2))⁻¹]
  have h : ∀ N : ℕ, ∑ r ∈ Finset.range N, (((r : ℝ) + 1) * ((r : ℝ) + 2))⁻¹ =
      1 - 1 / ((N : ℝ) + 1) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp
      ring
  rw [h]
  have : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
  linarith

/-- **The entropy of a region after a nearly local operator.** Let `K = ∑_{r < N} D_r` with `D_r`
on a set `B r` of at most `2 (r + 1)²` sites and `‖D_r‖ ≤ d_r ≤ b`, and let
`∑_r (r + 2)⁴ d_r ≤ T` for all partial sums. Then for every unit vector `χ` and every region `R`

`S(R; K χ) ≤ b T (S(R; χ) + 4 log q) + 2 T + (b T)²`,

`S(R; K χ)` the weighted entropy. -/
theorem weighted_sum_le (hq : 1 ≤ q) (R : Finset V) {N : ℕ} {B : ℕ → Finset V}
    (hB : ∀ r, ((B r).card : ℝ) ≤ 2 * ((r : ℝ) + 1) ^ 2)
    {D : ℕ → Matrix (V → Fin q) (V → Fin q) ℂ}
    (hD : ∀ r, D r ∈ supportedOperators (fun _ : V ↦ Fin q) (B r)) {d : ℕ → ℝ}
    (hd : ∀ r, 0 < d r) (hDd : ∀ r, ‖D r‖ ≤ d r) {b T : ℝ} (hb : ∀ r, d r ≤ b)
    (hT : ∑ r ∈ Finset.range N, ((r : ℝ) + 2) ^ 4 * d r ≤ T) {χ : 𝓢} (hχ : ‖χ‖ = 1) :
    weighted (toEuclideanLin (∑ r ∈ Finset.range N, D r) χ) R ≤
      b * T * (regionEntropy χ R + 4 * Real.log q) + (2 * T + (b * T) ^ 2) := by
  have hlog : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hS0 := regionEntropy_nonneg hχ R
  have hb0 : 0 < b := (hd 0).trans_le (hb 0)
  set w : Fin N → ℝ := fun r ↦ (((r : ℝ) + 1) * ((r : ℝ) + 2))⁻¹ with hw
  have hw0 : ∀ r, 0 < w r := fun r ↦ by positivity
  have hwi : ∀ r, (w r)⁻¹ = ((r : ℝ) + 1) * ((r : ℝ) + 2) := fun r ↦ inv_inv _
  have hwle : ∀ r : Fin N, (w r)⁻¹ ≤ ((r : ℝ) + 2) ^ 2 := fun r ↦ by
    rw [hwi]
    have : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    nlinarith
  set M : Fin N → Matrix _ _ ℂ := fun r ↦
    cutMatrix (X := fun _ : V ↦ Fin q) R (WithLp.ofLp (toEuclideanLin (D r) χ)) with hM
  have h1 := weightedEntropy_sum_le_of_weights hw0 (sum_inv_mul_le_one N) M
  have h2 : cutMatrix (X := fun _ : V ↦ Fin q) R
      (WithLp.ofLp (toEuclideanLin (∑ r ∈ Finset.range N, D r) χ)) = ∑ r, M r := by
    rw [← Fin.sum_univ_eq_sum_range (fun r ↦ D r), map_sum, LinearMap.sum_apply]
    ext a c
    simp [hM, Matrix.sum_apply, cutMatrix_apply]
  rw [weighted, h2]
  refine h1.trans ?_
  have htr : ∀ r, (M r * (M r)ᴴ).trace.re ≤ d r ^ 2 := fun r ↦ by
    rw [hM, trace_cutMatrix, Complex.ofReal_re]
    refine pow_le_pow_left₀ (norm_nonneg _) ((l2_opNorm_mulVec _ _).trans ?_) 2
    change ‖D r‖ * ‖χ‖ ≤ d r
    rw [hχ, mul_one]
    exact hDd r
  have hT' : ∑ r : Fin N, ((r : ℝ) + 2) ^ 4 * d r ≤ T := by
    rwa [Fin.sum_univ_eq_sum_range fun r : ℕ ↦ ((r : ℝ) + 2) ^ 4 * d r]
  have hdb : ∀ r : Fin N, d r ^ 2 ≤ b * d r := fun r ↦ by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hb r) (hd r).le
  have hpow : ∀ r : Fin N, ((r : ℝ) + 2) ^ 2 ≤ ((r : ℝ) + 2) ^ 4 := fun r ↦
    pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg (r : ℕ) : (0 : ℝ) ≤ (r : ℕ))]) (by norm_num)
  -- the entropies
  have h3 : ∑ r, (w r)⁻¹ * weightedEntropy (M r) ≤
      b * T * (regionEntropy χ R + 4 * Real.log q) := by
    calc ∑ r, (w r)⁻¹ * weightedEntropy (M r)
        ≤ ∑ r : Fin N, b * (((r : ℝ) + 2) ^ 4 * d r) *
            (regionEntropy χ R + 4 * Real.log q) := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          have h4 := weighted_le_of_mem_supportedOperators hq R (hD r) (hd r) (hDd r) hχ
          have hr0 : (0 : ℝ) ≤ (r : ℕ) := Nat.cast_nonneg _
          have h5 : regionEntropy χ R + 2 * ((B r).card * Real.log q) ≤
              ((r : ℝ) + 2) ^ 2 * (regionEntropy χ R + 4 * Real.log q) := by
            have h6 := mul_le_mul_of_nonneg_right (hB r) hlog
            have h7 : (1 : ℝ) ≤ ((r : ℝ) + 2) ^ 2 := by nlinarith
            have h8 : ((r : ℝ) + 1) ^ 2 ≤ ((r : ℝ) + 2) ^ 2 := by nlinarith
            have h9 := mul_le_mul_of_nonneg_right h7 hS0
            have h10 := mul_le_mul_of_nonneg_right h8 hlog
            linarith
          have h6 : weightedEntropy (M r) ≤ b * d r *
              (((r : ℝ) + 2) ^ 2 * (regionEntropy χ R + 4 * Real.log q)) :=
            h4.trans (mul_le_mul (hdb r) h5 (by positivity) (by have := (hd r).le; positivity))
          have h7 : 0 ≤ b * d r * (((r : ℝ) + 2) ^ 2 *
              (regionEntropy χ R + 4 * Real.log q)) := by
            have := (hd r).le
            positivity
          calc (w r)⁻¹ * weightedEntropy (M r) ≤ (w r)⁻¹ * (b * d r *
                (((r : ℝ) + 2) ^ 2 * (regionEntropy χ R + 4 * Real.log q))) :=
                mul_le_mul_of_nonneg_left h6 (inv_pos.2 (hw0 r)).le
            _ ≤ ((r : ℝ) + 2) ^ 2 * (b * d r *
                (((r : ℝ) + 2) ^ 2 * (regionEntropy χ R + 4 * Real.log q))) :=
                mul_le_mul_of_nonneg_right (hwle r) h7
            _ = _ := by ring
      _ = b * (∑ r : Fin N, ((r : ℝ) + 2) ^ 4 * d r) *
            (regionEntropy χ R + 4 * Real.log q) := by rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ _ := by gcongr
  -- the weights
  have h4 : ∑ r, √((w r)⁻¹ * (M r * (M r)ᴴ).trace.re) ≤ T := by
    refine le_trans (Finset.sum_le_sum fun r _ ↦ ?_) hT'
    have hr0 : (0 : ℝ) ≤ (r : ℕ) := Nat.cast_nonneg _
    have h5 : (w r)⁻¹ * (M r * (M r)ᴴ).trace.re ≤ (((r : ℝ) + 2) ^ 4 * d r) ^ 2 := by
      refine (mul_le_mul (hwle r) (htr r)
        (Complex.le_def.1 (posSemidef_self_mul_conjTranspose (M r)).trace_nonneg).1
        (by positivity)).trans ?_
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by linarith) (by norm_num)
    have := (hd r).le
    exact (Real.sqrt_le_sqrt h5).trans_eq (Real.sqrt_sq (by positivity))
  have h5 : ∑ r, (w r)⁻¹ * (M r * (M r)ᴴ).trace.re ≤ b * T := by
    refine le_trans (Finset.sum_le_sum fun r _ ↦ ?_)
      (((Finset.mul_sum _ _ _).symm.le).trans (mul_le_mul_of_nonneg_left hT' hb0.le))
    have hr0 : (0 : ℝ) ≤ (r : ℕ) := Nat.cast_nonneg _
    have h6 := mul_le_mul (hwle r) ((htr r).trans (hdb r))
      (Complex.le_def.1 (posSemidef_self_mul_conjTranspose (M r)).trace_nonneg).1 (by positivity)
    refine h6.trans ?_
    have h7 := mul_le_mul_of_nonneg_right (hpow r) (mul_nonneg hb0.le (hd r).le)
    calc _ ≤ _ := h7
      _ = _ := by ring
  have h6 : 0 ≤ ∑ r, (w r)⁻¹ * (M r * (M r)ᴴ).trace.re := Finset.sum_nonneg fun r _ ↦
    mul_nonneg (inv_pos.2 (hw0 r)).le
      (Complex.le_def.1 (posSemidef_self_mul_conjTranspose (M r)).trace_nonneg).1
  have h7 := pow_le_pow_left₀ h6 h5 2
  linarith

end LocalOperatorEntropy

end LGT

end
