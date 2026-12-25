/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.SecondOrderResonance

/-!
# A sector with a separate spectrum is protected for all times

Let `H_V = H₀ + E + V N` be Hermitian matrices as in `LGTLean.Net.Leakage.SecondOrderResonance`: `N`
is diagonal and commutes with `H₀`, and `E` has no element between equal values of `N`. Let `K` be
the space of the common eigenvectors, with given eigenvalues, of some symmetries of `H₀`, `E` and
`N`. Suppose that inside `K` and the kernel of `N` the spectrum of `H₀` on a target sector is
disjoint from the spectrum on the rest. Then the evolution leaves the target sector by `O(1 / V)` only, **for all
times**: there is no resonance in any order.

The condition is used in the form of a polynomial `b(x) = Π_l (x - c_l)` with real roots, such that
`b(H₀)` maps the vectors of `K` with `N v = 0` into the kernel of a matrix `M`, which measures the
violation, and such that the initial state is `ψ = b(H₀) χ` for such a vector `χ`: the roots are
the energies outside the target sector. Then `‖M e^{-itH_V} ψ‖ ≤ C / V` for all `t` and all `V ≥ 1`
(`ManyBody.exists_forall_norm_mulVec_exp_le`).

The proof uses exactly conserved quantities. The resolvent `R_V = (H_V - i)⁻¹` converges to
`R_∞ = Π₀ (H₀ - i)⁻¹`, where `Π₀` is the projection onto the kernel of `N`, with an error
`O(1 / V)`.
The function `F(X) = X Π_l (1 + (i - c_l) X)` satisfies `F(R_∞) = b(H₀) (H₀ - i)^{-(m+1)} Π₀`, while
`F(R_V)` commutes with `H_V`.

This file mentions no gauge theory and belongs in QICLean.

## Main results

* `ManyBody.exists_norm_resolvent_sub_le` — the convergence of the resolvent.
* `ManyBody.exists_forall_norm_mulVec_exp_le`.
-/

open LGT LGT.PeriodicAverage Matrix NormedSpace WithLp
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace ManyBody

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem norm_one_le' : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp

/-! ### The resolvent of a Hermitian matrix at `i` -/

/-- `H - i`. -/
def subI (H : Matrix ι ι ℂ) : Matrix ι ι ℂ := H - Complex.I • 1

/-- `‖v‖ ≤ ‖(H - i) v‖` for a Hermitian matrix. -/
theorem norm_le_norm_subI_mulVec {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (v : ι → ℂ) :
    ‖toLp 2 v‖ ≤ ‖toLp 2 (subI H *ᵥ v)‖ := by
  have h1 : subI H *ᵥ v = H *ᵥ v - Complex.I • v := by
    rw [subI, sub_mulVec, smul_mulVec, one_mulVec]
  have h2 : (inner ℂ (toLp 2 v) (toLp 2 (H *ᵥ v))).im = 0 := by
    have h3 : inner ℂ (toLp 2 v) (toLp 2 (H *ᵥ v)) = star v ⬝ᵥ H *ᵥ v := by
      rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    have h4 : star (star v ⬝ᵥ H *ᵥ v) = star v ⬝ᵥ H *ᵥ v := by
      conv_rhs => rw [star_dotProduct_mulVec_of_isHermitian hH]
      rw [star_dotProduct, star_star, dotProduct_comm]
    rw [h3]
    exact Complex.conj_eq_iff_im.mp h4
  have h5 : ‖toLp 2 v‖ * ‖toLp 2 v‖ ≤ ‖toLp 2 v‖ * ‖toLp 2 (subI H *ᵥ v)‖ := by
    refine le_trans ?_ (norm_inner_le_norm (𝕜 := ℂ) (toLp 2 v) (toLp 2 (subI H *ᵥ v)))
    refine le_trans ?_ (Complex.abs_im_le_norm _)
    rw [h1, toLp_sub, toLp_smul, inner_sub_right, inner_smul_right, Complex.sub_im, h2,
      inner_self_eq_norm_sq_to_K]
    have h6 : (Complex.I * ((‖toLp 2 v‖ : ℂ)) ^ 2).im = ‖toLp 2 v‖ * ‖toLp 2 v‖ := by
      rw [← Complex.ofReal_pow, Complex.I_mul_im, Complex.ofReal_re, pow_two]
    change _ ≤ |0 - (Complex.I * ((‖toLp 2 v‖ : ℂ)) ^ 2).im|
    rw [h6, zero_sub, abs_neg]
    exact le_abs_self _
  rcases (norm_nonneg (toLp 2 v)).eq_or_lt with h | h
  · rw [← h]
    exact norm_nonneg _
  · exact le_of_mul_le_mul_left h5 h

theorem isUnit_subI {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : IsUnit (subI H) := by
  rw [← mulVec_injective_iff_isUnit]
  intro v w h
  have h1 : subI H *ᵥ (v - w) = 0 := by
    rw [mulVec_sub]
    exact sub_eq_zero.mpr h
  have h2 := norm_le_norm_subI_mulVec hH (v - w)
  rw [h1, toLp_zero, norm_zero] at h2
  have h3 : toLp 2 (v - w) = 0 := norm_le_zero_iff.mp h2
  exact sub_eq_zero.mp (congrArg ofLp h3)

/-- The resolvent `(H - i)⁻¹`. -/
def resolventI (H : Matrix ι ι ℂ) : Matrix ι ι ℂ := (subI H)⁻¹

theorem subI_mul_resolventI {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    subI H * resolventI H = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_subI hH))

theorem resolventI_mul_subI {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    resolventI H * subI H = 1 :=
  Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_subI hH))

theorem norm_resolventI_le {H : Matrix ι ι ℂ} (hH : H.IsHermitian) : ‖resolventI H‖ ≤ 1 := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
  have h := norm_le_norm_subI_mulVec hH (resolventI H *ᵥ ofLp v)
  rw [mulVec_mulVec, subI_mul_resolventI hH, one_mulVec] at h
  rw [one_mul]
  exact h

theorem commute_resolventI {H S : Matrix ι ι ℂ} (hH : H.IsHermitian) (h : Commute S H) :
    Commute S (resolventI H) := by
  have h1 : Commute S (subI H) := h.sub_right ((Commute.one_right S).smul_right _)
  calc S * resolventI H = resolventI H * subI H * (S * resolventI H) := by
        rw [resolventI_mul_subI hH, one_mul]
    _ = resolventI H * (S * subI H) * resolventI H := by rw [h1.eq]; simp only [mul_assoc]
    _ = resolventI H * S * (subI H * resolventI H) := by simp only [mul_assoc]
    _ = _ := by rw [subI_mul_resolventI hH, mul_one]

/-! ### The convergence of the resolvent -/

/-- The projection onto the kernel of the diagonal matrix of `n`. -/
def kernelProj (n : ι → ℝ) : Matrix ι ι ℂ := diagonal fun a ↦ if n a = 0 then 1 else 0

variable {n : ι → ℝ} {H₀ E : Matrix ι ι ℂ}

theorem commute_kernelProj {S : Matrix ι ι ℂ} (h : Commute (diagonalReal n) S) :
    Commute (kernelProj n) S := by
  rw [commute_iff_eq]
  ext a b
  rw [kernelProj, diagonal_mul, mul_diagonal]
  by_cases hab : n a = n b
  · rw [hab, mul_comm]
  · rw [commute_diagonalReal_iff.mp h a b hab, mul_zero, zero_mul]

theorem kernelProj_mul_self (n : ι → ℝ) : kernelProj n * kernelProj n = kernelProj n := by
  rw [kernelProj, diagonal_mul_diagonal]
  congr 1
  funext a
  split_ifs <;> simp

theorem diagonalReal_mul_kernelProj (n : ι → ℝ) : diagonalReal n * kernelProj n = 0 := by
  rw [kernelProj, diagonalReal, diagonal_mul_diagonal, ← diagonal_zero]
  congr 1
  funext a
  split_ifs with h <;> simp [h]

theorem kernelProj_mulVec {v : ι → ℂ} (hv : diagonalReal n *ᵥ v = 0) : kernelProj n *ᵥ v = v := by
  ext a
  have h := congrFun hv a
  rw [diagonalReal, mulVec_diagonal, Pi.zero_apply] at h
  rw [kernelProj, mulVec_diagonal]
  split_ifs with h1
  · rw [one_mul]
  · rw [(mul_eq_zero.mp h).resolve_left (by exact_mod_cast h1), mul_zero]

/-- **The convergence of the resolvent**: `‖(H_V - i)⁻¹ - Π₀ (H₀ - i)⁻¹‖ ≤ C / V`. -/
theorem exists_norm_resolvent_sub_le (hH₀ : H₀.IsHermitian) (hN : Commute (diagonalReal n) H₀)
    (hE : E.IsHermitian) (hE0 : levelPart n E = 0) :
    ∃ C, 0 ≤ C ∧ ∀ V : ℝ, 1 ≤ V →
      ‖resolventI (H₀ + E + V • diagonalReal n) - kernelProj n * resolventI H₀‖ ≤ C * V⁻¹ := by
  set R := kernelProj n * resolventI H₀ with hR
  set N' : Matrix ι ι ℂ := diagonalReal fun a ↦ (n a)⁻¹ with hN'
  set Z := N' * (1 - E * R) with hZ
  refine ⟨‖Z‖ + ‖(H₀ + E - Complex.I • 1) * Z‖, by positivity, fun V hV ↦ ?_⟩
  have hV0 : 0 < V := one_pos.trans_le hV
  set H := H₀ + E + V • diagonalReal n with hHdef
  have hH : H.IsHermitian := (hH₀.add hE).add (by
    rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_diagonalReal n).eq, star_trivial])
  have h1 : diagonalReal n * N' = 1 - kernelProj n := by
    rw [hN', diagonalReal, diagonalReal, diagonal_mul_diagonal, kernelProj, ← diagonal_one,
      diagonal_sub]
    congr 1
    funext a
    by_cases h : n a = 0
    · simp [h]
    · have : (n a : ℂ) ≠ 0 := by exact_mod_cast h
      simp [h, this]
  have h2 : kernelProj n * E * kernelProj n = 0 := by
    ext a b
    rw [kernelProj, mul_diagonal, diagonal_mul, Matrix.zero_apply]
    by_cases ha : n a = 0 <;> by_cases hb : n b = 0
    · have h := congrFun (congrFun hE0 a) b
      rw [levelPart, of_apply, ite_eq_left (ha.trans hb.symm)] at h
      simp [h]
    all_goals simp [ha, hb]
  have h3 : diagonalReal n * Z = 1 - kernelProj n - E * R := by
    have h4 : kernelProj n * (E * R) = 0 := by
      rw [hR, ← mul_assoc, ← mul_assoc, h2, zero_mul]
    rw [hZ, ← mul_assoc, h1, sub_mul, one_mul, mul_sub, mul_one, h4]
    abel
  have h5 : subI H₀ * R = kernelProj n := by
    have h6 : Commute (kernelProj n) (subI H₀) :=
      (commute_kernelProj hN).sub_right ((Commute.one_right _).smul_right _)
    rw [hR, ← mul_assoc, ← h6.eq, mul_assoc, subI_mul_resolventI hH₀, mul_one]
  have h7 : diagonalReal n * R = 0 := by
    rw [hR, ← mul_assoc, diagonalReal_mul_kernelProj, zero_mul]
  have h8 : subI H * (R + V⁻¹ • Z) = 1 + V⁻¹ • ((H₀ + E - Complex.I • 1) * Z) := by
    have h9 : subI H = subI H₀ + E + V • diagonalReal n := by
      rw [subI, subI, hHdef]
      abel
    have h10 : subI H₀ + E = H₀ + E - Complex.I • 1 := by
      rw [subI]
      abel
    calc _ = subI H₀ * R + E * R + V • (diagonalReal n * R) +
          ((V * V⁻¹) • (diagonalReal n * Z) + V⁻¹ • ((subI H₀ + E) * Z)) := by
          rw [h9, mul_add, add_mul, add_mul, smul_mul_assoc, mul_smul_comm, add_mul (subI H₀ + E),
            smul_add, smul_mul_assoc, smul_smul, mul_comm V⁻¹ V]
          abel
      _ = _ := by
          rw [h5, h7, h3, mul_inv_cancel₀ hV0.ne', one_smul, smul_zero, h10]
          abel
  have h11 : resolventI H - R =
      V⁻¹ • Z - resolventI H * (V⁻¹ • ((H₀ + E - Complex.I • 1) * Z)) := by
    have h12 := congrArg (resolventI H * ·) h8
    rw [← mul_assoc, resolventI_mul_subI hH, one_mul, mul_add, mul_one] at h12
    rw [sub_eq_sub_iff_add_eq_add, ← h12]
    abel
  rw [h11]
  refine (norm_sub_le _ _).trans ?_
  have h13 : ‖resolventI H * (V⁻¹ • ((H₀ + E - Complex.I • 1) * Z))‖ ≤
      V⁻¹ * ‖(H₀ + E - Complex.I • 1) * Z‖ := by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV0.le)]
    exact mul_le_of_le_one_left (by positivity) (norm_resolventI_le hH)
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hV0.le)]
  linarith

/-! ### Functions of the resolvent -/

/-- `Π_l (H - c_l)`. -/
def rootProd (H : Matrix ι ι ℂ) : List ℝ → Matrix ι ι ℂ
  | [] => 1
  | c :: l => (H - (c : ℂ) • 1) * rootProd H l

/-- `F(X) = Π_l (1 + (i - c_l) X) · X`. -/
def resolventPoly (X : Matrix ι ι ℂ) : List ℝ → Matrix ι ι ℂ
  | [] => X
  | c :: l => (1 + (Complex.I - c) • X) * resolventPoly X l

private theorem exists_lipschitz (l : List ℝ) : ∃ C, 0 ≤ C ∧ ∀ X Y : Matrix ι ι ℂ, ‖X‖ ≤ 1 →
    ‖Y‖ ≤ 1 → ‖resolventPoly X l‖ ≤ C ∧ ‖resolventPoly X l - resolventPoly Y l‖ ≤ C * ‖X - Y‖ := by
  induction l with
  | nil => exact ⟨1, zero_le_one, fun X Y hX _ ↦ ⟨hX, by simp [resolventPoly]⟩⟩
  | cons c l ih =>
    obtain ⟨C, hC, h⟩ := ih
    set k := ‖Complex.I - c‖
    refine ⟨(1 + 2 * k) * C, by positivity, fun X Y hX hY ↦ ?_⟩
    obtain ⟨h1, h2⟩ := h X Y hX hY
    have h3 : ∀ {X : Matrix ι ι ℂ}, ‖X‖ ≤ 1 → ‖1 + (Complex.I - c) • X‖ ≤ 1 + k := fun hX ↦ by
      refine (norm_add_le _ _).trans (add_le_add norm_one_le' ?_)
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) hX
    constructor
    · refine (norm_mul_le _ _).trans ?_
      calc _ ≤ (1 + k) * C := mul_le_mul (h3 hX) h1 (norm_nonneg _) (by positivity)
        _ ≤ _ := by nlinarith [mul_nonneg (norm_nonneg (Complex.I - c)) hC]
    · have h4 : resolventPoly X (c :: l) - resolventPoly Y (c :: l) =
          (1 + (Complex.I - c) • Y) * (resolventPoly X l - resolventPoly Y l) +
            ((Complex.I - c) • (X - Y)) * resolventPoly X l := by
        simp only [resolventPoly, smul_sub]
        noncomm_ring
      rw [h4]
      have h5 : ‖(1 + (Complex.I - c) • Y) * (resolventPoly X l - resolventPoly Y l)‖ ≤
          (1 + k) * (C * ‖X - Y‖) :=
        (norm_mul_le _ _).trans (mul_le_mul (h3 hY) h2 (norm_nonneg _) (by positivity))
      have h6 : ‖((Complex.I - c) • (X - Y)) * resolventPoly X l‖ ≤ k * ‖X - Y‖ * C := by
        refine (norm_mul_le _ _).trans ?_
        rw [norm_smul]
        gcongr
      refine (norm_add_le _ _).trans ((add_le_add h5 h6).trans_eq ?_)
      ring

/-- `F(Π₀ (H₀ - i)⁻¹) = Π_l (H₀ - c_l) · (H₀ - i)^{-(m+1)} Π₀`. -/
private theorem resolventPoly_kernelProj (hH₀ : H₀.IsHermitian)
    (hN : Commute (diagonalReal n) H₀) (l : List ℝ) :
    resolventPoly (kernelProj n * resolventI H₀) l =
      rootProd H₀ l * (resolventI H₀ ^ (l.length + 1) * kernelProj n) := by
  have hker : Commute (kernelProj n) (resolventI H₀) :=
    commute_resolventI hH₀ (commute_kernelProj hN)
  have hH : Commute H₀ (resolventI H₀) := commute_resolventI hH₀ (Commute.refl _)
  have hroot : ∀ (l : List ℝ) {S : Matrix ι ι ℂ}, Commute H₀ S → Commute (rootProd H₀ l) S := by
    intro l S hS
    induction l with
    | nil => exact Commute.one_left _
    | cons c l ih => exact (hS.sub_left ((Commute.one_left S).smul_left _)).mul_left ih
  induction l with
  | nil => rw [resolventPoly, rootProd, one_mul, List.length_nil, zero_add, pow_one, hker.eq]
  | cons c l ih =>
    have h1 : 1 + (Complex.I - c) • resolventI H₀ = (H₀ - (c : ℂ) • 1) * resolventI H₀ := by
      have h2 : H₀ - (c : ℂ) • 1 = subI H₀ + (Complex.I - c) • 1 := by
        rw [subI, sub_smul]
        abel
      rw [h2, add_mul, subI_mul_resolventI hH₀, smul_mul_assoc, one_mul]
    have h3 : (kernelProj n) * (rootProd H₀ l * (resolventI H₀ ^ (l.length + 1) * kernelProj n)) =
        rootProd H₀ l * (resolventI H₀ ^ (l.length + 1) * kernelProj n) := by
      rw [← mul_assoc, ← (hroot l (commute_kernelProj hN).symm).eq, mul_assoc,
        ← mul_assoc _ (_ ^ _), (hker.pow_right _).eq, mul_assoc (_ ^ _), kernelProj_mul_self]
    rw [resolventPoly, ih, add_mul, one_mul, smul_mul_assoc]
    set A := rootProd H₀ l * (resolventI H₀ ^ (l.length + 1) * kernelProj n) with hA
    calc A + (Complex.I - c) • (kernelProj n * resolventI H₀ * A) =
        (1 + (Complex.I - c) • resolventI H₀) * A := by
          rw [hker.eq, mul_assoc, h3, add_mul, one_mul, smul_mul_assoc]
      _ = _ := by
          rw [h1, hA, rootProd, List.length_cons, pow_succ' _ (l.length + 1)]
          simp only [mul_assoc]
          rw [← mul_assoc (resolventI H₀) (rootProd H₀ l), ← (hroot l hH).eq]
          simp only [mul_assoc]

/-- **A sector with a separate spectrum is protected for all times.** Let the matrices `S_i` commute
with `H₀`, `E` and the diagonal matrix `N`, and let `K` be the space of the `v` with
`S_i v = k_i v`. Suppose that `M Π_l (H₀ - c_l) v = 0` for all `v ∈ K` with `N v = 0`. If
`ψ = Π_l (H₀ - c_l) χ` with `χ ∈ K`, `N χ = 0`, then `‖M e^{-it(H₀ + E + V N)} ψ‖ ≤ C / V` for all
`V ≥ 1` and **all** `t`. -/
theorem exists_forall_norm_mulVec_exp_le (hH₀ : H₀.IsHermitian)
    (hN : Commute (diagonalReal n) H₀) (hE : E.IsHermitian) (hE0 : levelPart n E = 0)
    {κ : Type*} {S : κ → Matrix ι ι ℂ} {k : κ → ℂ} (hSH : ∀ i, Commute (S i) H₀)
    (hSE : ∀ i, Commute (S i) E) (hSN : ∀ i, Commute (S i) (diagonalReal n)) {l : List ℝ}
    {M : Matrix ι ι ℂ} (hM : ∀ v : ι → ℂ, (∀ i, S i *ᵥ v = k i • v) → diagonalReal n *ᵥ v = 0 →
      M *ᵥ (rootProd H₀ l *ᵥ v) = 0)
    {χ : ι → ℂ} (hχS : ∀ i, S i *ᵥ χ = k i • χ) (hχN : diagonalReal n *ᵥ χ = 0) :
    ∃ C, 0 ≤ C ∧ ∀ V : ℝ, 1 ≤ V → ∀ t : ℝ,
      ‖toLp 2 (M *ᵥ (exp ((-t) • (Complex.I • (H₀ + E + V • diagonalReal n))) *ᵥ
        (rootProd H₀ l *ᵥ χ)))‖ ≤ C * V⁻¹ := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_resolvent_sub_le hH₀ hN hE hE0
  obtain ⟨C₂, hC₂, h2⟩ := exists_lipschitz (ι := ι) l
  set R := kernelProj n * resolventI H₀ with hR
  have hRn : ‖R‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ?_
    have h3 : ‖kernelProj n‖ ≤ 1 := by
      rw [kernelProj, l2_opNorm_diagonal]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a ↦ ?_
      split_ifs <;> simp
    nlinarith [norm_resolventI_le hH₀, norm_nonneg (kernelProj n), norm_nonneg (resolventI H₀)]
  -- the vector whose image under `F(R)` is the initial state
  set χ' := subI H₀ ^ (l.length + 1) *ᵥ χ with hχ'
  have hsub : ∀ {S : Matrix ι ι ℂ}, Commute S H₀ → Commute S (subI H₀) := fun h ↦
    h.sub_right ((Commute.one_right _).smul_right _)
  have hχ'S : ∀ i, S i *ᵥ χ' = k i • χ' := fun i ↦ by
    rw [hχ', mulVec_mulVec, ((hsub (hSH i)).pow_right _).eq, ← mulVec_mulVec, hχS, mulVec_smul]
  have hχ'N : diagonalReal n *ᵥ χ' = 0 := by
    rw [hχ', mulVec_mulVec, ((hsub hN).pow_right _).eq, ← mulVec_mulVec, hχN, mulVec_zero]
  have hF := resolventPoly_kernelProj hH₀ hN l
  have hψ : resolventPoly R l *ᵥ χ' = rootProd H₀ l *ᵥ χ := by
    have h3 : resolventI H₀ ^ (l.length + 1) * subI H₀ ^ (l.length + 1) = 1 := by
      have h4 : Commute (resolventI H₀) (subI H₀) := by
        rw [commute_iff_eq, resolventI_mul_subI hH₀, subI_mul_resolventI hH₀]
      rw [← h4.mul_pow, resolventI_mul_subI hH₀, one_pow]
    rw [hF, ← mulVec_mulVec, ← mulVec_mulVec, kernelProj_mulVec hχ'N, hχ',
      mulVec_mulVec χ (resolventI H₀ ^ _), h3, one_mulVec]
  refine ⟨2 * ‖M‖ * (C₂ * C₁) * ‖toLp 2 χ'‖, by positivity, fun V hV t ↦ ?_⟩
  set H := H₀ + E + V • diagonalReal n with hHdef
  have hH : H.IsHermitian := (hH₀.add hE).add (by
    rw [Matrix.IsHermitian, conjTranspose_smul, (isHermitian_diagonalReal n).eq, star_trivial])
  set U := exp ((-t) • (Complex.I • H)) with hU
  have hUu : U ∈ unitary (Matrix ι ι ℂ) := exp_smul_I_smul_mem_unitary hH (-t)
  have hUc : ∀ {S : Matrix ι ι ℂ}, Commute S H → Commute S U := fun h ↦
    ((h.smul_right Complex.I).smul_right (-t)).exp_right
  -- `F` of the resolvent of `H` is conserved
  set Q := resolventPoly (resolventI H) l with hQ
  have hQU : Commute Q U := by
    have h3 : Commute (resolventI H) U :=
      (commute_resolventI hH (hUc (Commute.refl H)).symm).symm
    have h4 : ∀ l, Commute (resolventPoly (resolventI H) l) U := fun l ↦ by
      induction l with
      | nil => exact h3
      | cons c l ih => exact ((Commute.one_left U).add_left (h3.smul_left _)).mul_left ih
    exact h4 l
  have hD : ‖Q - resolventPoly R l‖ ≤ C₂ * (C₁ * V⁻¹) :=
    ((h2 _ _ (norm_resolventI_le hH) hRn).2).trans (by gcongr; exact h1 V hV)
  -- the violation vanishes for `F(R)`
  have hzero : M *ᵥ (resolventPoly R l *ᵥ (U *ᵥ χ')) = 0 := by
    rw [hF, ← mulVec_mulVec]
    have hSK : ∀ i, Commute (S i) (kernelProj n) := fun i ↦ (commute_kernelProj (hSN i).symm).symm
    refine hM _ (fun i ↦ ?_) ?_
    · have h3 : Commute (S i) (resolventI H₀ ^ (l.length + 1) * kernelProj n) :=
        ((commute_resolventI hH₀ (hSH i)).pow_right _).mul_right (hSK i)
      have h4 : Commute (S i) U := hUc (((hSH i).add_right (hSE i)).add_right
        ((hSN i).smul_right V))
      rw [mulVec_mulVec, h3.eq, ← mulVec_mulVec, mulVec_mulVec χ' (S i), h4.eq,
        ← mulVec_mulVec χ' U, hχ'S, mulVec_smul, mulVec_smul]
    · have h3 : Commute (diagonalReal n) (resolventI H₀ ^ (l.length + 1)) :=
        (commute_resolventI hH₀ hN).pow_right _
      rw [mulVec_mulVec, ← mul_assoc, h3.eq, mul_assoc, diagonalReal_mul_kernelProj, mul_zero,
        zero_mulVec]
  have hsplit : M *ᵥ (U *ᵥ (rootProd H₀ l *ᵥ χ)) =
      M *ᵥ ((Q - resolventPoly R l) *ᵥ (U *ᵥ χ')) -
        M *ᵥ (U *ᵥ ((Q - resolventPoly R l) *ᵥ χ')) := by
    rw [← hψ, sub_mulVec, sub_mulVec, mulVec_sub, hzero, mulVec_mulVec _ Q U, hQU.eq, mulVec_sub,
      mulVec_sub, ← mulVec_mulVec]
    abel
  have h5 : ∀ v : ι → ℂ, ‖toLp 2 ((Q - resolventPoly R l) *ᵥ v)‖ ≤ C₂ * (C₁ * V⁻¹) * ‖toLp 2 v‖ :=
    fun v ↦ (norm_toLp_mulVec_le _ _).trans (by gcongr)
  have h6 : ‖toLp 2 (U *ᵥ χ')‖ = ‖toLp 2 χ'‖ := norm_toLp_mulVec_of_mem_unitary hUu _
  rw [hsplit, toLp_sub]
  refine (norm_sub_le _ _).trans ?_
  have h7 : ‖toLp 2 (M *ᵥ ((Q - resolventPoly R l) *ᵥ (U *ᵥ χ')))‖ ≤
      ‖M‖ * (C₂ * (C₁ * V⁻¹) * ‖toLp 2 χ'‖) := by
    refine (norm_toLp_mulVec_le _ _).trans (by gcongr; exact (h5 _).trans_eq (by rw [h6]))
  have h8 : ‖toLp 2 (M *ᵥ (U *ᵥ ((Q - resolventPoly R l) *ᵥ χ')))‖ ≤
      ‖M‖ * (C₂ * (C₁ * V⁻¹) * ‖toLp 2 χ'‖) := by
    refine (norm_toLp_mulVec_le _ _).trans ?_
    rw [norm_toLp_mulVec_of_mem_unitary hUu]
    gcongr
    exact h5 _
  refine (add_le_add h7 h8).trans_eq ?_
  ring

end ManyBody

end
