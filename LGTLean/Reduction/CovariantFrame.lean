/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.BandFrame
import LGTLean.Reduction.FiniteTerm

/-!
# Orthonormalization that keeps the symmetry and the decay

Let `Φ_i` be an orthonormal family with a finite index set on which `ρ` is a metric, and let
`f_j = ∑_i A_{ij} Φ_i` be vectors that are close to it,
`|A_{ij} - δ_{ij}| ≤ η e^{-κ ρ(i, j)}`. Then the vectors `Φ'_j = ∑_i f_i (G^{-1/2})_{ij}`, with the
Gram matrix `G` of the `f_i`, are an orthonormal basis of the same space, `Φ'_j = ∑_i V_{ij} Φ_i`
with a unitary matrix `V`, and (`LGT.exists_covariant_frame`)

* every isometry that permutes the `f_i` up to a common phase permutes the `Φ'_i` in the same
  way;
* if `|t_{ij} - ε δ_{ij}| ≤ K e^{-κ ρ(i, j)}`, then
  `|(V* t V)_{ij} - ε δ_{ij}| ≤ 2 N K e^{-κ ρ(i, j) / 2}`, where `N` bounds the sums
  `∑_j e^{-κ ρ(i, j) / 2}`.

To separate the second order, take a matrix `B` approximating `t - ε` with error `M` in the
same estimate. The matrix `V* t V - t - (B V - V B)` has a bound of order
`η² K + η M` with the slower decay rate. Thus the commutator accounts for the change of the
quadratic term if `η` and `K` are first order and `M` is second order.

The bounds do not depend on the number of the indices. The root of the Gram matrix is found from
the fixed point equation of `LGT.exists_inverse_root`, and the decay is expressed by the norms of
the conjugates with `e^{κ ρ(i, ·) / 2}`.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail LGT.ProductVacuum LGT.PatternGap
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

/-! ### Matrices as operators -/

section MatOp

variable {ι : Type*} [Fintype ι]

/-- The operator of a matrix with a finite index set. -/
def matOp (M : Matrix ι ι ℂ) : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) :=
  ∑ i, ∑ j, M i j • (innerSL ℂ (ketL2 j)).smulRight (ketL2 i)

theorem matOp_apply (M : Matrix ι ι ℂ) (ψ : ℓ²(ι, ℂ)) (i : ι) :
    matOp M ψ i = ∑ j, M i j * ψ j := by
  classical
  have h1 : matOp M ψ = ∑ i, ∑ j, M i j • (ψ j • ketL2 i) := by
    simp only [matOp, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    change M i j • (⟪ketL2 j, ψ⟫_ℂ • ketL2 i) = _
    rw [inner_ketL2]
  rw [h1, lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change M i j * (ψ j * ketL2 i i) = _
    rw [ketL2_apply, ite_eq_left rfl, mul_one]
  · intro i' _ hi
    rw [lp.coeFn_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change M i' j * (ψ j * ketL2 i' i) = 0
    rw [ketL2_apply, ite_eq_right hi.symm, mul_zero, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

theorem matOp_ketL2_apply (M : Matrix ι ι ℂ) (i j : ι) : matOp M (ketL2 j) i = M i j := by
  classical
  rw [matOp_apply, Finset.sum_eq_single j]
  · rw [ketL2_apply, ite_eq_left rfl, mul_one]
  · intro k _ hk
    rw [ketL2_apply, ite_eq_right hk, mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The matrix of an operator. -/
def kernelMatrix (A : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) : Matrix ι ι ℂ := Matrix.of fun i j ↦ A (ketL2 j) i

theorem matOp_kernelMatrix (A : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) : matOp (kernelMatrix A) = A :=
  ext_ketL2_apply fun x y ↦ matOp_ketL2_apply _ x y

theorem kernelMatrix_matOp (M : Matrix ι ι ℂ) : kernelMatrix (matOp M) = M :=
  Matrix.ext fun i j ↦ matOp_ketL2_apply M i j

theorem kernelMatrix_mul (A B : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) :
    kernelMatrix (A * B) = kernelMatrix A * kernelMatrix B := by
  ext i j
  change A (B (ketL2 j)) i = ∑ k, A (ketL2 k) i * B (ketL2 j) k
  conv_lhs => rw [← matOp_kernelMatrix A, matOp_apply]
  rfl

omit [Fintype ι] in
theorem kernelMatrix_star (A : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) :
    kernelMatrix (star A) = (kernelMatrix A).conjTranspose :=
  Matrix.ext fun i j ↦ star_ketL2_apply A i j

omit [Fintype ι] in
theorem kernelMatrix_one [DecidableEq ι] : kernelMatrix (1 : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) = 1 := by
  ext i j
  change ketL2 j i = _
  rw [ketL2_apply, Matrix.one_apply]
  congr

/-- **The test of Schur**: a bound of the rows and the columns bounds the norm. -/
theorem norm_matOp_le {M : Matrix ι ι ℂ} {N : ℝ} (hN : 0 ≤ N) (hrow : ∀ i, ∑ j, ‖M i j‖ ≤ N)
    (hcol : ∀ j, ∑ i, ‖M i j‖ ≤ N) : ‖matOp M‖ ≤ N := by
  refine norm_le_of_norm_inner_le hN fun φ ψ ↦ ?_
  have hsq : ∀ χ : ℓ²(ι, ℂ), ∑ i, ‖χ i‖ ^ 2 = ‖χ‖ ^ 2 := fun χ ↦ by
    rw [← tsum_norm_sq, tsum_fintype]
  have h1 : ⟪φ, matOp M ψ⟫_ℂ = ∑ i, ∑ j, (M i j * ψ j) * star (φ i) := by
    rw [lp.inner_eq_tsum, tsum_fintype]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply, matOp_apply, Finset.sum_mul]
    rfl
  rw [h1]
  calc _ ≤ ∑ i, ∑ j, (‖M i j‖ * ‖φ i‖ ^ 2 / 2 + ‖M i j‖ * ‖ψ j‖ ^ 2 / 2) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun j _ ↦ ?_))
        rw [norm_mul, norm_mul, norm_star]
        nlinarith [mul_nonneg (norm_nonneg (M i j)) (sq_nonneg (‖φ i‖ - ‖ψ j‖))]
    _ = ∑ i, (∑ j, ‖M i j‖) * ‖φ i‖ ^ 2 / 2 + ∑ j, (∑ i, ‖M i j‖) * ‖ψ j‖ ^ 2 / 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_div]
        rw [Finset.sum_comm (f := fun i j ↦ ‖M i j‖ * ‖ψ j‖ ^ 2 / 2)]
    _ ≤ ∑ i, N * ‖φ i‖ ^ 2 / 2 + ∑ j, N * ‖ψ j‖ ^ 2 / 2 := by
        refine add_le_add (Finset.sum_le_sum fun i _ ↦ ?_) (Finset.sum_le_sum fun j _ ↦ ?_)
        · gcongr; exact hrow i
        · gcongr; exact hcol j
    _ = N * ((‖φ‖ ^ 2 + ‖ψ‖ ^ 2) / 2) := by
        rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, hsq, hsq]
        ring

end MatOp

/-! ### The frame -/

section Frame

variable {ι : Type*} [Fintype ι] {ρ : ι → ι → ℝ} {κ N : ℝ}

/-- The bound of a function of the distance from an index. -/
private theorem abs_weight_le (hρ0 : ∀ i j, 0 ≤ ρ i j) (hκ : 0 ≤ κ) (i j : ι) :
    |κ / 2 * ρ i j| ≤ κ / 2 * ∑ k, ρ i k := by
  rw [abs_of_nonneg (mul_nonneg (by linarith) (hρ0 i j))]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun k ↦ ρ i k)
    (fun k _ ↦ hρ0 i k) (Finset.mem_univ j)) (by linarith)

/-- **The conjugates of a matrix that decays** with the rate `κ`, by the weights
`e^{± κ ρ(i, ·) / 2}`, are bounded by `N c`, where `N` bounds the sums of `e^{-κ ρ / 2}`. -/
theorem norm_expConj_matOp_le (hρs : ∀ i j, ρ i j = ρ j i) (hN0 : 0 ≤ N)
    (hN : ∀ i, ∑ j, Real.exp (-(κ / 2 * ρ i j)) ≤ N) {M : Matrix ι ι ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hM : ∀ i j, ‖M i j‖ ≤ c * Real.exp (-(κ * ρ i j))) {F : ι → ℝ} {m : ℝ}
    (hF : ∀ j, |F j| ≤ m) (hFρ : ∀ j k, F j - F k ≤ κ / 2 * ρ j k) :
    ‖expConj F m hF (matOp M)‖ ≤ N * c := by
  rw [← matOp_kernelMatrix (expConj F m hF (matOp M))]
  have h1 : ∀ i j, ‖kernelMatrix (expConj F m hF (matOp M)) i j‖ ≤
      Real.exp (-(κ / 2 * ρ i j)) * c := fun i j ↦ by
    change ‖expConj F m hF (matOp M) (ketL2 j) i‖ ≤ _
    rw [expConj_ketL2_apply, matOp_ketL2_apply, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc _ ≤ Real.exp (κ / 2 * ρ i j) * (c * Real.exp (-(κ * ρ i j))) :=
          mul_le_mul (Real.exp_le_exp.2 (hFρ i j)) (hM i j) (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (κ / 2 * ρ i j + -(κ * ρ i j)) * c := by rw [Real.exp_add]; ring
      _ = _ := by congr 2; ring
  refine norm_matOp_le (mul_nonneg hN0 hc) (fun i ↦ ?_) fun j ↦ ?_
  · refine (Finset.sum_le_sum fun j _ ↦ h1 i j).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hN i) hc
  · refine (Finset.sum_le_sum fun i _ ↦ h1 i j).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) (hN j)) hc
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hρs]

omit [Fintype ι] in
/-- **The root of an operator inherits its symmetry under a permutation**: a point with the last
property in `LGT.exists_inverse_root` for an operator `g` with a symmetric matrix. -/
theorem submatrix_kernelMatrix_eq_of_rootMap [Finite ι] {g u : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)} {r : ℝ}
    {π : Equiv.Perm ι} (hginv : (kernelMatrix g).submatrix π π = kernelMatrix g)
    (huM : ∀ M : Set (ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)), IsClosed M → 0 ∈ M →
      (∀ u ∈ M, ‖u‖ ≤ r → rootMap g u ∈ M) → u ∈ M) :
    (kernelMatrix u).submatrix π π = kernelMatrix u := by
  classical
  have _ := Fintype.ofFinite ι
  refine huM {u | (kernelMatrix u).submatrix π π = kernelMatrix u} ?_ ?_ fun u hu _ ↦ ?_
  · have h1 : {u : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) | (kernelMatrix u).submatrix π π = kernelMatrix u} =
        ⋂ i, ⋂ j, {u | ⟪ketL2 (π i), u (ketL2 (π j))⟫_ℂ = ⟪ketL2 i, u (ketL2 j)⟫_ℂ} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, inner_ketL2]
      exact ⟨fun h i j ↦ congrFun (congrFun h i) j, fun h ↦ Matrix.ext h⟩
    rw [h1]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (by fun_prop) (by fun_prop)
  · ext i j; rfl
  · have hu' : (kernelMatrix u).submatrix π π = kernelMatrix u := hu
    have hadd : ∀ B B' : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ),
        kernelMatrix (B + B') = kernelMatrix B + kernelMatrix B' := fun _ _ ↦ rfl
    have hmul : ∀ {B B' : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)},
        (kernelMatrix B).submatrix π π = kernelMatrix B →
        (kernelMatrix B').submatrix π π = kernelMatrix B' →
          (kernelMatrix (B * B')).submatrix π π = kernelMatrix (B * B') := fun {B B'} h h' ↦ by
      rw [kernelMatrix_mul, ← Matrix.submatrix_mul_equiv _ _ _ π, h, h']
    have hu3 : (kernelMatrix (1 + u)).submatrix π π = kernelMatrix (1 + u) := by
      rw [hadd, kernelMatrix_one, Matrix.submatrix_add, Pi.add_apply, Pi.add_apply, hu']
      simp
    have h1 := hmul hu' hu'
    have h2 := hmul hginv (hmul hu3 hu3)
    change (kernelMatrix ((-(1 / 2) : ℂ) • (u * u + g * ((1 + u) * (1 + u))))).submatrix π π = _
    ext i j
    change -(1 / 2) * ((kernelMatrix (u * u)).submatrix π π i j +
      (kernelMatrix (g * ((1 + u) * (1 + u)))).submatrix π π i j) = _
    rw [h1, h2]
    rfl

omit [Fintype ι] in
/-- **The root of an operator with a real matrix has a real matrix**: a point with the last property
in `LGT.exists_inverse_root` for an operator `g` with a real matrix. -/
theorem im_kernelMatrix_eq_zero_of_rootMap [Finite ι] {g u : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)} {r : ℝ}
    (hg : ∀ i j, (kernelMatrix g i j).im = 0)
    (huM : ∀ M : Set (ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)), IsClosed M → 0 ∈ M →
      (∀ u ∈ M, ‖u‖ ≤ r → rootMap g u ∈ M) → u ∈ M) (i j : ι) : (kernelMatrix u i j).im = 0 := by
  classical
  have _ := Fintype.ofFinite ι
  refine huM {u | ∀ i j, (kernelMatrix u i j).im = 0} ?_ (fun i j ↦ rfl) (fun u hu _ ↦ ?_) i j
  · have h1 : {u : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ) | ∀ i j, (kernelMatrix u i j).im = 0} =
        ⋂ i, ⋂ j, {u | (⟪ketL2 i, u (ketL2 j)⟫_ℂ).im = 0} := by
      ext u
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, inner_ketL2]
      rfl
    rw [h1]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      isClosed_eq (Complex.continuous_im.comp (by fun_prop)) (by fun_prop)
  · have hmul : ∀ {B B' : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)}, (∀ i j, (kernelMatrix B i j).im = 0) →
        (∀ i j, (kernelMatrix B' i j).im = 0) → ∀ i j, (kernelMatrix (B * B') i j).im = 0 :=
      fun {B B'} h h' i j ↦ by
        rw [kernelMatrix_mul, Matrix.mul_apply, Complex.im_sum]
        exact Finset.sum_eq_zero fun k _ ↦ by rw [Complex.mul_im, h, h', mul_zero, zero_mul,
          add_zero]
    have hu' : ∀ i j, (kernelMatrix u i j).im = 0 := hu
    have hu3 : ∀ i j, (kernelMatrix (1 + u) i j).im = 0 := fun i j ↦ by
      have h1 : kernelMatrix (1 + u) i j = (1 : Matrix ι ι ℂ) i j + kernelMatrix u i j := by
        rw [← kernelMatrix_one]; rfl
      rw [h1, Complex.add_im, hu', Matrix.one_apply]
      split_ifs <;> simp
    intro i j
    have h1 := hmul hu' hu' i j
    have h2 := hmul hg (hmul hu3 hu3) i j
    have h3 : kernelMatrix (rootMap g u) i j = ((-(1 / 2) : ℝ) : ℂ) * (kernelMatrix (u * u) i j +
        kernelMatrix (g * ((1 + u) * (1 + u))) i j) := by
      push_cast
      rfl
    rw [h3, Complex.im_ofReal_mul, Complex.add_im, h1, h2, add_zero, mul_zero]

/-- The difference of a matrix from a multiple of the identity, as an operator. -/
theorem matOp_sub_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (ε : ℂ) :
    matOp B - ε • 1 = matOp (Matrix.of fun i j ↦ B i j - if i = j then ε else 0) :=
  ext_ketL2_apply fun i j ↦ by
    change matOp B (ketL2 j) i - ε * ketL2 j i = _
    rw [matOp_ketL2_apply, matOp_ketL2_apply, Matrix.of_apply, ketL2_apply]
    split_ifs <;> simp

/-- **The decay in a new frame**: for an isometry `T` that is close to the identity in the norms
with weights, the matrix `T* t T` decays, and it is close to `t`. -/
private theorem commutator_norm_bound {R : Type*} [NormedRing R] {a b : R} {A B : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a * b - b * a‖ ≤ 2 * A * B := by
  have ha' := (norm_nonneg _).trans ha
  have hb' := (norm_nonneg _).trans hb
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul ha hb (norm_nonneg _) ha')) ((norm_mul_le _ _).trans
    (mul_le_mul hb ha (norm_nonneg _) hb'))).trans_eq ?_)
  ring

private theorem decay_of_frame [DecidableEq ι] (hρ : ∀ i, ρ i i = 0) (hρ0 : ∀ i j, 0 ≤ ρ i j)
    (hρs : ∀ i j, ρ i j = ρ j i) (hρt : ∀ i j k, ρ i k ≤ ρ i j + ρ j k) (hκ : 0 ≤ κ) (hN0 : 0 ≤ N)
    (hN : ∀ i, ∑ j, Real.exp (-(κ / 2 * ρ i j)) ≤ N) {η : ℝ} (hη : 0 ≤ η) (hNη : N * η ≤ 1 / 40)
    {T : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)} (hTT : star T * T = 1)
    (hT1 : ∀ {F : ι → ℝ} {m : ℝ} (hF : ∀ j, |F j| ≤ m),
      (∀ j k, F j - F k ≤ κ / 2 * ρ j k) → ‖expConj F m hF (T - 1)‖ ≤ 6 * (N * η))
    {t : Matrix ι ι ℂ} {ε : ℂ} {K : ℝ} (hK : 0 ≤ K)
    (ht : ∀ i j, ‖t i j - if i = j then ε else 0‖ ≤ K * Real.exp (-(κ * ρ i j))) (i j : ι) :
    ‖((kernelMatrix T).conjTranspose * t * kernelMatrix T) i j - if i = j then ε else 0‖ ≤
        2 * (N * K) * Real.exp (-(κ / 2 * ρ i j)) ∧
      ‖((kernelMatrix T).conjTranspose * t * kernelMatrix T) i j - t i j‖ ≤
        14 * (N * η * (N * K)) * Real.exp (-(κ / 2 * ρ i j)) ∧
      ∀ (B : Matrix ι ι ℂ) (M : ℝ), 0 ≤ M →
        (∀ i j, ‖t i j - (if i = j then ε else 0) - B i j‖ ≤ M * Real.exp (-(κ * ρ i j))) →
        ‖((kernelMatrix T).conjTranspose * t * kernelMatrix T) i j - t i j -
          (B * kernelMatrix T - (kernelMatrix T) * B) i j‖ ≤
          (6 * (N * η) * (2 * (N * K) * (6 * (N * η))) + 2 * (N * M) * (6 * (N * η))) *
            Real.exp (-(κ / 2 * ρ i j)) := by
  have hone : ‖(1 : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hdiag := matOp_sub_smul_one (ι := ι)
  have hneg : ∀ {F : ι → ℝ}, (∀ j k, F j - F k ≤ κ / 2 * ρ j k) →
      ∀ j k, -F j - -F k ≤ κ / 2 * ρ j k := fun h j k ↦ by
    rw [hρs]
    linarith [h k j]
  let F : ι → ℝ := fun k ↦ -(κ / 2 * ρ i k)
  have hF : ∀ k, |F k| ≤ κ / 2 * ∑ k, ρ i k := fun k ↦ by
    rw [abs_neg]
    exact abs_weight_le hρ0 hκ i k
  have hFρ : ∀ j k, F j - F k ≤ κ / 2 * ρ j k := fun j k ↦ by
    change -(κ / 2 * ρ i j) - -(κ / 2 * ρ i k) ≤ _
    have := mul_le_mul_of_nonneg_left (hρt i j k) (by linarith : 0 ≤ κ / 2)
    linarith
  set τ := matOp t with hτ
  set D := star T * (τ - ε • 1) * T with hD
  have h2 : ((kernelMatrix T).conjTranspose * t * kernelMatrix T) i j - (if i = j then ε else 0) =
      D (ketL2 j) i := by
    have h3 : D = star T * τ * T - ε • 1 := by
      rw [hD, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, hTT]
    have h4 : kernelMatrix (star T * τ * T) =
        (kernelMatrix T).conjTranspose * t * kernelMatrix T := by
      rw [kernelMatrix_mul, kernelMatrix_mul, kernelMatrix_star, hτ, kernelMatrix_matOp]
    rw [← h4, h3]
    change _ = (star T * τ * T) (ketL2 j) i - ε * ketL2 j i
    rw [ketL2_apply]
    split_ifs <;> simp [kernelMatrix]
  have hTF : ∀ {F : ι → ℝ} {m : ℝ} (hF : ∀ j, |F j| ≤ m),
      (∀ j k, F j - F k ≤ κ / 2 * ρ j k) → ‖expConj F m hF T‖ ≤ 23 / 20 := fun {F m} hF hFρ ↦ by
    have h3 : expConj F m hF T = expConj F m hF (T - 1) + 1 := by
      rw [map_sub, map_one, sub_add_cancel]
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    linarith [hT1 hF hFρ]
  have hXn : ‖expConj F _ hF (τ - ε • 1)‖ ≤ N * K := by
    rw [hτ, hdiag]
    exact norm_expConj_matOp_le hρs hN0 hN hK ht hF hFρ
  have hNK : 0 ≤ N * K := by positivity
  have hDn : ‖expConj F _ hF D‖ ≤ 2 * (N * K) := by
    rw [hD, map_mul, map_mul]
    refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul
      ((norm_star_expConj hF _).le.trans (hTF _ (hneg hFρ))) hXn (norm_nonneg _) (by norm_num)))
        (hTF hF hFρ) (norm_nonneg _) (by positivity)).trans ?_)
    linarith
  have hDn' : ‖expConj F _ hF (D - (τ - ε • 1))‖ ≤ 14 * (N * η * (N * K)) := by
    have h3 : D - (τ - ε • 1) =
        star (T - 1) * (τ - ε • 1) * T + (τ - ε • 1) * (T - 1) := by
      rw [hD, star_sub, star_one]
      generalize τ - ε • 1 = X
      noncomm_ring
    rw [h3, map_add, map_mul, map_mul, map_mul]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul ((norm_star_expConj hF _).le.trans
        (hT1 _ (hneg hFρ))) hXn (norm_nonneg _) (by positivity))) (hTF hF hFρ) (norm_nonneg _)
          (by positivity))) ((norm_mul_le _ _).trans (mul_le_mul hXn (hT1 hF hFρ)
            (norm_nonneg _) hNK))).trans ?_)
    have h4 : 0 ≤ N * η * (N * K) := by positivity
    linarith
  -- from the conjugates to the matrix elements
  have hel : ∀ (D : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) (r : ℝ), ‖expConj F _ hF D‖ ≤ r →
      ‖D (ketL2 j) i‖ ≤ r * Real.exp (-(κ / 2 * ρ i j)) := fun D r hDr ↦ by
    have h5 : D (ketL2 j) i = (Real.exp (-(κ / 2 * ρ i j)) : ℂ) *
        expConj F _ hF D (ketL2 j) i := by
      rw [expConj_ketL2_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
      have h6 : -(κ / 2 * ρ i j) + (F i - F j) = 0 := by
        change -(κ / 2 * ρ i j) + (-(κ / 2 * ρ i i) - -(κ / 2 * ρ i j)) = 0
        rw [hρ]
        ring
      rw [h6, Real.exp_zero, Complex.ofReal_one, one_mul]
    have h7 : ‖expConj F _ hF D (ketL2 j) i‖ ≤ r := by
      rw [← inner_ketL2]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [LocalCutoff.norm_ketL2_eq_one, one_mul]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [LocalCutoff.norm_ketL2_eq_one, mul_one]
      exact hDr
    rw [h5, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
  have h3 : (τ - ε • 1) (ketL2 j) i = t i j - if i = j then ε else 0 := by
    rw [hτ, hdiag, matOp_ketL2_apply, Matrix.of_apply]
  refine ⟨h2 ▸ hel D _ hDn, ?_, ?_⟩
  · have h4 : ((kernelMatrix T).conjTranspose * t * kernelMatrix T) i j - t i j =
        (D - (τ - ε • 1)) (ketL2 j) i := by
      change _ = D (ketL2 j) i - (τ - ε • 1) (ketL2 j) i
      rw [← h2, h3]
      ring
    rw [h4]
    exact hel _ _ hDn'
  intro B M hM hB
  set X := τ - ε • 1 with hX
  set Y := matOp B with hY
  have hXY : ‖expConj F _ hF (X - Y)‖ ≤ N * M := by
    have hxy : X - Y = matOp (Matrix.of fun i j ↦
        t i j - (if i = j then ε else 0) - B i j) := by
      rw [← matOp_kernelMatrix (X - Y)]
      congr 1
      ext k l
      change X (ketL2 l) k - Y (ketL2 l) k = _
      rw [hX, hτ, hdiag, matOp_ketL2_apply, hY, matOp_ketL2_apply]
      rfl
    rw [hxy]
    exact norm_expConj_matOp_le hρs hN0 hN hM hB hF hFρ
  have h4 : ((kernelMatrix T).conjTranspose * t * kernelMatrix T) i j - t i j -
      (B * kernelMatrix T - kernelMatrix T * B) i j =
      (D - X - (Y * T - T * Y)) (ketL2 j) i := by
    have h5 : kernelMatrix (Y * T) = B * kernelMatrix T := by
      rw [kernelMatrix_mul, hY, kernelMatrix_matOp]
    have h6 : kernelMatrix (T * Y) = kernelMatrix T * B := by
      rw [kernelMatrix_mul, hY, kernelMatrix_matOp]
    rw [Matrix.sub_apply, ← h5, ← h6]
    change _ = D (ketL2 j) i - (τ - ε • 1) (ketL2 j) i -
      (kernelMatrix (Y * T) i j - kernelMatrix (T * Y) i j)
    rw [← h2, h3]
    ring
  rw [h4]
  apply hel
  have hid : D - X - (Y * T - T * Y) =
      star (T - 1) * (X * (T - 1) - (T - 1) * X) +
      ((X - Y) * (T - 1) - (T - 1) * (X - Y)) := by
    change star T * X * T - X - _ = _
    rw [star_sub, star_one]
    calc
      _ = star T * X * T - (star T * T) * X - (Y * T - T * Y) := by rw [hTT, one_mul]
      _ = _ := by noncomm_ring
  rw [hid, map_add, map_sub, map_mul, map_sub, map_mul, map_mul, map_mul, map_mul]
  have h5 := hT1 hF hFρ
  have h6 := (norm_star_expConj hF (T - 1)).le.trans (hT1 _ (hneg hFρ))
  refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul h6 (commutator_norm_bound hXn h5) (norm_nonneg _) (by positivity)))
    (commutator_norm_bound hXY h5))

/-- **Orthonormalization that keeps the symmetry and the decay.** Let `ρ ≥ 0` be symmetric with
`ρ i i = 0` and the triangle inequality, let `∑_j e^{-κ ρ(i, j) / 2} ≤ N`, let the `Φ_i` be
orthonormal, and let `f_j = ∑_i A_{ij} Φ_i` with `|A_{ij} - δ_{ij}| ≤ η e^{-κ ρ(i, j)}`,
`N η ≤ 1/40`. There is a unitary matrix `V` such that the vectors `Φ'_j = ∑_i V_{ij} Φ_i` have the
following properties.

* If a linear isometry `S` maps `f_j` to `z f_{π j}` for all `j`, with a permutation `π` and
  `|z| = 1`, then it maps `Φ'_j` to `z Φ'_{π j}`.
* If `|t_{ij} - ε δ_{ij}| ≤ K e^{-κ ρ(i, j)}`, then
  `|(V* t V)_{ij} - ε δ_{ij}| ≤ 2 N K e^{-κ ρ(i, j) / 2}` and
  `|(V* t V)_{ij} - t_{ij}| ≤ 14 N η N K e^{-κ ρ(i, j) / 2}`. -/
theorem exists_covariant_frame [DecidableEq ι] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (hρ : ∀ i, ρ i i = 0) (hρ0 : ∀ i j, 0 ≤ ρ i j)
    (hρs : ∀ i j, ρ i j = ρ j i) (hρt : ∀ i j k, ρ i k ≤ ρ i j + ρ j k) (hκ : 0 ≤ κ) (hN0 : 0 ≤ N)
    (hN : ∀ i, ∑ j, Real.exp (-(κ / 2 * ρ i j)) ≤ N) {Φ f : ι → H} (hΦ : Orthonormal ℂ Φ)
    {A : Matrix ι ι ℂ} (hf : ∀ j, f j = ∑ i, A i j • Φ i) {η : ℝ} (hη : 0 ≤ η)
    (hA : ∀ i j, ‖A i j - if i = j then 1 else 0‖ ≤ η * Real.exp (-(κ * ρ i j)))
    (hNη : N * η ≤ 1 / 40) :
    ∃ V ∈ Matrix.unitaryGroup ι ℂ,
      (∀ (S : H →ₗ[ℂ] H) (π : Equiv.Perm ι) (z : ℂ), (∀ x y, ⟪S x, S y⟫_ℂ = ⟪x, y⟫_ℂ) → ‖z‖ = 1 →
        (∀ j, S (f j) = z • f (π j)) →
        ∀ j, S (∑ i, V i j • Φ i) = z • ∑ i, V i (π j) • Φ i) ∧
      (∀ (t : Matrix ι ι ℂ) (ε : ℂ) (K : ℝ), 0 ≤ K →
        (∀ i j, ‖t i j - if i = j then ε else 0‖ ≤ K * Real.exp (-(κ * ρ i j))) →
        ∀ i j, ‖(V.conjTranspose * t * V) i j - if i = j then ε else 0‖ ≤
            2 * (N * K) * Real.exp (-(κ / 2 * ρ i j)) ∧
          ‖(V.conjTranspose * t * V) i j - t i j‖ ≤
            14 * (N * η * (N * K)) * Real.exp (-(κ / 2 * ρ i j)) ∧
          ∀ (B : Matrix ι ι ℂ) (M : ℝ), 0 ≤ M →
            (∀ i j, ‖t i j - (if i = j then ε else 0) - B i j‖ ≤ M * Real.exp (-(κ * ρ i j))) →
            ‖(V.conjTranspose * t * V) i j - t i j - (B * V - V * B) i j‖ ≤
              (6 * (N * η) * (2 * (N * K) * (6 * (N * η))) + 2 * (N * M) * (6 * (N * η))) *
                Real.exp (-(κ / 2 * ρ i j))) ∧
      ∀ (C : H →ₗ⋆[ℂ] H) (z : ℂ), (∀ x y, ⟪C x, C y⟫_ℂ = ⟪y, x⟫_ℂ) → ‖z‖ = 1 →
        (∀ j, C (f j) = z • f j) → ∀ j, C (∑ i, V i j • Φ i) = z • ∑ i, V i j • Φ i := by
  have hdiag := matOp_sub_smul_one (ι := ι)
  have hone : ‖(1 : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  set a := matOp A with ha
  set g := star a * a - 1 with hg
  have hag : star a * a = 1 + g := by rw [hg]; abel
  -- the conjugates with weights that are bounded by the distance
  have hdiff : ∀ {F : ι → ℝ} {m : ℝ} (hF : ∀ j, |F j| ≤ m),
      (∀ j k, F j - F k ≤ κ / 2 * ρ j k) → ‖expConj F m hF (a - 1)‖ ≤ N * η := fun hF hFρ ↦ by
    have h1 := hdiag A 1
    rw [one_smul] at h1
    rw [ha, h1]
    exact norm_expConj_matOp_le hρs hN0 hN hη hA hF hFρ
  have hneg : ∀ {F : ι → ℝ}, (∀ j k, F j - F k ≤ κ / 2 * ρ j k) →
      ∀ j k, -F j - -F k ≤ κ / 2 * ρ j k := fun h j k ↦ by
    rw [hρs]
    linarith [h k j]
  have ha1 : ∀ {F : ι → ℝ} {m : ℝ} (hF : ∀ j, |F j| ≤ m),
      (∀ j k, F j - F k ≤ κ / 2 * ρ j k) → ‖expConj F m hF a‖ ≤ 41 / 40 := fun {F m} hF hFρ ↦ by
    have h1 : expConj F m hF a = expConj F m hF (a - 1) + 1 := by
      rw [map_sub, map_one, sub_add_cancel]
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    linarith [hdiff hF hFρ]
  have hgF : ∀ {F : ι → ℝ} {m : ℝ} (hF : ∀ j, |F j| ≤ m),
      (∀ j k, F j - F k ≤ κ / 2 * ρ j k) → ‖expConj F m hF g‖ ≤ 81 / 40 * (N * η) :=
    fun {F m} hF hFρ ↦ by
    have h1 : g = star (a - 1) * a + (a - 1) := by
      rw [hg, star_sub, star_one, sub_mul, one_mul]
      abel
    rw [h1, map_add, map_mul]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans (mul_le_mul
      ((norm_star_expConj hF _).le.trans (hdiff _ (hneg hFρ))) (ha1 hF hFρ) (norm_nonneg _)
        (by positivity))) (hdiff hF hFρ)).trans (le_of_eq (by ring)))
  have hγ : 81 / 40 * (N * η) ≤ 1 / 16 := by linarith
  have hg0 : ‖g‖ ≤ 1 / 16 := by
    refine le_trans ?_ hγ
    have h1 := hgF (F := fun _ ↦ 0) (m := 0) (fun _ ↦ abs_zero.le) fun j k ↦ by
      rw [sub_zero]
      exact mul_nonneg (by linarith) (hρ0 j k)
    rwa [expConj_zero] at h1
  have hgs : star g = g := by rw [hg, star_sub, star_mul, star_star, star_one]
  obtain ⟨u, hu1, hu2, -, huM⟩ := exists_inverse_root hone hg0 le_rfl
  have hus : star u = u := star_eq_of_rootMap hgs huM
  set v := 1 + u with hv
  have hvs : star v = v := by rw [hv, star_add, star_one, hus]
  have hvg : v * (1 + g) = (1 + g) * v := by
    have h1 : Commute g u := hu2
    exact ((Commute.one_left (1 + u)).add_left ((Commute.one_right g).add_right h1)).eq.symm
  set T := a * v with hT
  have hTT : star T * T = 1 := by
    calc _ = v * (star a * a) * v := by rw [hT, star_mul, hvs]; simp only [mul_assoc]
      _ = 1 := by rw [hag, hvg, mul_assoc]; exact hu1
  have hTM : (kernelMatrix T).conjTranspose * kernelMatrix T = 1 := by
    rw [← kernelMatrix_star, ← kernelMatrix_mul, hTT, kernelMatrix_one]
  -- the vectors in terms of the `f_i`
  have hΦf : ∀ j, ∑ i, kernelMatrix T i j • Φ i = ∑ k, kernelMatrix v k j • f k := fun j ↦ by
    simp only [hT, kernelMatrix_mul, ha, kernelMatrix_matOp, Matrix.mul_apply, hf, Finset.smul_sum,
      Finset.sum_smul, smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm]
  have hTF1 : ∀ {F : ι → ℝ} {m : ℝ} (hF : ∀ j, |F j| ≤ m),
      (∀ j k, F j - F k ≤ κ / 2 * ρ j k) → ‖expConj F m hF (T - 1)‖ ≤ 6 * (N * η) :=
    fun {F m} hF hFρ ↦ by
      have hαs : ∀ (z : ℂ) B, expConj F m hF (z • B) = z • expConj F m hF B := fun z B ↦ by
        rw [expConj_eq, expConj_eq, mul_smul_comm, smul_mul_assoc]
      have hγ0 : 0 ≤ 2 * (81 / 40 * (N * η)) := by positivity
      have hαu : ‖expConj F m hF u‖ ≤ 2 * (81 / 40 * (N * η)) := by
        refine huM {u | ‖expConj F m hF u‖ ≤ 2 * (81 / 40 * (N * η))}
          (isClosed_le (continuous_expConj hF).norm continuous_const)
          (by rw [Set.mem_ofPred_eq, map_zero, norm_zero]; exact hγ0) fun u hu _ ↦ ?_
        have h4 : expConj F m hF (rootMap g u) =
            rootMap (expConj F m hF g) (expConj F m hF u) := by
          simp only [rootMap, hαs, map_mul, map_add, map_one]
        change ‖expConj F m hF (rootMap g u)‖ ≤ _
        rw [h4]
        exact norm_rootMap_le hone (hgF hF hFρ) hγ hu
      have h5 : T - 1 = (a - 1) + a * u := by
        rw [hT, hv]
        noncomm_ring
      rw [h5, map_add, map_mul]
      refine (norm_add_le _ _).trans ((add_le_add (hdiff hF hFρ) ((norm_mul_le _ _).trans
        (mul_le_mul (ha1 hF hFρ) hαu (norm_nonneg _) (by norm_num)))).trans ?_)
      have : 0 ≤ N * η := by positivity
      linarith
  have hgram : ∀ i j, kernelMatrix (1 + g) i j = ⟪f i, f j⟫_ℂ := fun i j ↦ by
    rw [← hag, kernelMatrix_mul, kernelMatrix_star, ha, kernelMatrix_matOp, Matrix.mul_apply,
      hf, hf, sum_inner]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, hΦ.inner_right_fintype]
    rfl
  have hone' : ∀ (B : ℓ²(ι, ℂ) →L[ℂ] ℓ²(ι, ℂ)) i j,
      kernelMatrix (1 + B) i j = (1 : Matrix ι ι ℂ) i j + kernelMatrix B i j :=
    fun B i j ↦ by rw [← kernelMatrix_one]; rfl
  have hone0 : ∀ i j, ((1 : Matrix ι ι ℂ) i j).im = 0 := fun i j ↦ by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨kernelMatrix T, Matrix.mem_unitaryGroup_iff'.2 hTM, fun S π z hS hz hSf j ↦ ?_,
    fun t ε K hK ht i j ↦ ?_, fun C z hC hz hCf j ↦ ?_⟩
  · -- the Gram matrix is invariant
    have hginv : (kernelMatrix g).submatrix π π = kernelMatrix g := by
      have h1 : ∀ i j, kernelMatrix (1 + g) (π i) (π j) = kernelMatrix (1 + g) i j := fun i j ↦ by
        rw [hgram, hgram, ← hS (f i), hSf, hSf, inner_smul_left, inner_smul_right, ← mul_assoc,
          Complex.conj_mul', hz]
        simp
      ext i j
      have h2 := h1 i j
      have h3 : ∀ i j, kernelMatrix (1 + g) i j = (1 : Matrix ι ι ℂ) i j + kernelMatrix g i j :=
        fun i j ↦ by rw [← kernelMatrix_one]; rfl
      rw [h3, h3, Matrix.one_apply, Matrix.one_apply] at h2
      simp only [π.injective.eq_iff] at h2
      exact add_left_cancel h2
    have huinv := submatrix_kernelMatrix_eq_of_rootMap hginv huM
    have hvinv : ∀ i j, kernelMatrix v (π i) (π j) = kernelMatrix v i j := fun i j ↦ by
      have h3 : ∀ i j, kernelMatrix v i j = (1 : Matrix ι ι ℂ) i j + kernelMatrix u i j :=
        fun i j ↦ by rw [← kernelMatrix_one]; rfl
      rw [h3, h3, Matrix.one_apply, Matrix.one_apply]
      simp only [π.injective.eq_iff]
      exact congrArg _ (congrFun (congrFun huinv i) j)
    rw [hΦf, hΦf, map_sum, Finset.smul_sum,
      ← Equiv.sum_comp π fun k ↦ z • kernelMatrix v k (π j) • f k]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hSf, hvinv, smul_comm]
  · exact decay_of_frame hρ hρ0 hρs hρt hκ hN0 hN hη hNη hTT hTF1 hK ht i j
  · -- the Gram matrix is real
    have hgr : ∀ i j, (kernelMatrix g i j).im = 0 := fun i j ↦ by
      have h1 : ⟪f j, f i⟫_ℂ = ⟪f i, f j⟫_ℂ := by
        rw [← hC (f i), hCf, hCf, inner_smul_left, inner_smul_right, ← mul_assoc,
          Complex.conj_mul', hz]
        simp
      have h2 := congrArg Complex.im (hone' g i j)
      rw [hgram, Complex.add_im, hone0, zero_add] at h2
      rw [← h2]
      rw [← inner_conj_symm] at h1
      exact Complex.conj_eq_iff_im.1 h1
    have hur := im_kernelMatrix_eq_zero_of_rootMap hgr huM
    have hvr : ∀ i j, starRingEnd ℂ (kernelMatrix v i j) = kernelMatrix v i j := fun i j ↦ by
      rw [Complex.conj_eq_iff_im, hv, hone', Complex.add_im, hone0, hur, add_zero]
    rw [hΦf, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smulₛₗ, hCf, hvr, smul_comm]

end Frame

end LGT

end
