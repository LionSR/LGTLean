/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SimpleTopEigenvalue

/-!
# Reflecting a wave function of two subsystems

Let `X` be a finite set, the configurations of each of two subsystems, and regard a real function
`M(x, y)` on `X × X` as a wave function. There are symmetric functions `P` and `Q` on `X × X` such
that `P Pᵀ = M Mᵀ` and `Q Qᵀ = Mᵀ M`, which means that `P` has the same reduced state as `M` on
the first subsystem and `Q` the same as `M` on the second; further, for every real function `s` on
`X` and every real `t`,

`∑ P(x,y)² (s(x) - s(y))² + ∑ Q(x,y)² (s(x) - s(y))² ≤ 2 ∑ M(x,y)² (s(x) - s(y) - t)²`.

One takes the positive square roots `P = (M Mᵀ)^{1/2}` and `Q = (Mᵀ M)^{1/2}`. Writing `M = Fᵀ G`
with `F Fᵀ = G Gᵀ`, one has `P = Fᵀ F` and `Q = Gᵀ G`, and the inequality is an instance of the
matrix Cauchy–Schwarz inequality. The matrix `M` may be singular.

## Main definitions

* `LGT.Winding.ReflectedPair`: the properties of `P` and `Q`.

## Main results

* `LGT.Winding.exists_reflectedPair`: existence of `P` and `Q`.
-/

open Matrix Finset

noncomputable section

namespace LGT.Winding

variable {X : Type*} [Fintype X]

private def pairRows (F G : X → X → ℝ) (x y : X) := ∑ i, F i x * G i y

private theorem factor (M : X → X → ℝ) :
    ∃ F G : X → X → ℝ, M = pairRows F G ∧
      ∀ i j, ∑ y, F i y * F j y = ∑ y, G i y * G j y := by
  classical
  let A : Matrix X X ℝ := .of M
  have B : (A * Aᵀ).IsHermitian := by
    change (A * Aᵀ)ᴴ = A * Aᵀ
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  let u := B.eigenfunction
  let v (i y) := ∑ x, M x y * u i x
  have hv (i j) : ∑ y, v i y * v j y =
      B.eigenvalues i * (if i = j then 1 else 0) := by
    have h₁ (x) : ∑ y, v i y * M x y = B.eigenvalues i * u i x := by
      have h := congrFun (B.mulVec_eigenfunction i) x
      rw [← mulVec_mulVec] at h
      rw [sum_congr rfl fun y _ ↦ mul_comm _ (M x y)]
      exact h
    calc
      _ = ∑ x, (∑ y, v i y * M x y) * u j x := by
        simp only [v, mul_sum, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦
          sum_congr rfl fun z _ ↦ by ring
      _ = _ := by
        simp_rw [h₁, mul_assoc]
        rw [← mul_sum, B.sum_eigenfunction_mul]
  have hpos (i) : 0 ≤ B.eigenvalues i := by
    have h := hv i i
    rw [ite_eq_left rfl, mul_one] at h
    rw [← h]
    exact sum_nonneg fun _ _ ↦ mul_self_nonneg _
  let t (i) := √(√(B.eigenvalues i))
  have ht (i) : t i ^ 2 * t i ^ 2 = B.eigenvalues i := by
    unfold t
    rw [Real.sq_sqrt (Real.sqrt_nonneg _), Real.mul_self_sqrt (hpos i)]
  let F (i x) := t i * u i x
  let G (i y) := v i y / t i
  refine ⟨F, G, ?_, ?_⟩
  · have hFG (i x y) : F i x * G i y = u i x * v i y := by
      by_cases h : t i = 0
      · have hv' := hv i i
        rw [← ht, h, zero_pow (by decide), zero_mul, zero_mul] at hv'
        have hv₀ := (sum_eq_zero_iff_of_nonneg fun z _ ↦ mul_self_nonneg (v i z)).mp
          hv' y (mem_univ _)
        simp [F, G, h, mul_self_eq_zero.mp hv₀]
      unfold F G
      field_simp
    funext x y
    rw [pairRows, sum_congr rfl fun i _ ↦ hFG i x y]
    simp only [v, mul_sum]
    rw [sum_comm]
    have h₁ (z) : ∑ i, u i x * (M z y * u i z) = M z y * (if x = z then 1 else 0) := by
      simp_rw [mul_left_comm (u _ x) (M z y)]
      rw [← mul_sum, B.sum_eigenfunction_mul']
    simp [h₁]
  intro i j
  unfold F G
  rw [sum_congr rfl (fun y _ ↦ mul_mul_mul_comm (t i) (u i y) (t j) (u j y)),
    ← mul_sum, B.sum_eigenfunction_mul]
  simp_rw [div_mul_div_comm]
  rw [← sum_div, hv]
  split_ifs with h
  · subst j
    rw [← ht]
    by_cases h : t i = 0
    · simp [h]
    field_simp
  simp

private theorem pairRows_marginal {F G : X → X → ℝ}
    (h : ∀ i j, ∑ y, F i y * F j y = ∑ y, G i y * G j y) (D : X → X → ℝ)
    (x x' : X) :
    ∑ y, pairRows D F x y * pairRows D F x' y =
      ∑ y, pairRows D G x y * pairRows D G x' y := by
  have hh (A : X → X → ℝ) :
      ∑ y, pairRows D A x y * pairRows D A x' y =
      ∑ i, ∑ j, (D i x * D j x') * ∑ y, A i y * A j y := by
    simp only [pairRows, sum_mul_sum]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun y _ ↦ by ring
  simp_rw [hh, h]

private theorem pairRows_cross (F G : X → X → ℝ) (a b : X → ℝ) :
    ∑ x, ∑ y, pairRows F G x y ^ 2 * (a x * b y) =
      ∑ i, ∑ j, (∑ x, F i x * F j x * a x) * (∑ y, G i y * G j y * b y) := by
  simp only [pairRows, sq, sum_mul_sum]
  simp only [sum_mul]
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring

/-- The functions `P` and `Q` are symmetric, `P` has the same reduced state as `M` on the first
factor and `Q` the same as `M` on the second, and for every observable `s` and shift `t` the sum
of the mean squares of `s(x) - s(y)` in `P` and `Q` is at most twice the mean square of
`s(x) - s(y) - t` in `M`. -/
structure ReflectedPair (M P Q : X → X → ℝ) : Prop where
  /-- The function `P` is symmetric. -/
  left_symm (x y) : P x y = P y x
  /-- The function `Q` is symmetric. -/
  right_symm (x y) : Q x y = Q y x
  /-- `P Pᵀ = M Mᵀ`: the reduced states on the first factor agree. -/
  left (x x') : ∑ y, P x y * P x' y = ∑ y, M x y * M x' y
  /-- `Q Qᵀ = Mᵀ M`: the reduced state of `Q` is that of `M` on the second factor. -/
  right (y y') : ∑ x, Q y x * Q y' x = ∑ x, M x y * M x y'
  /-- The mean squares of `s(x) - s(y)` in `P` and `Q` add up to at most twice that of
  `s(x) - s(y) - t` in `M`. -/
  bond (s : X → ℝ) (t : ℝ) :
    (∑ x, ∑ y, P x y ^ 2 * (s x - s y) ^ 2) +
      (∑ x, ∑ y, Q x y ^ 2 * (s x - s y) ^ 2) ≤
        2 * ∑ x, ∑ y, M x y ^ 2 * (s x - s y - t) ^ 2

private theorem bond_expand (M : X → X → ℝ) (a b : X → ℝ) :
    ∑ x, ∑ y, M x y ^ 2 * (a x - b y) ^ 2 =
      (∑ x, (∑ y, M x y * M x y) * a x ^ 2) +
      (∑ y, (∑ x, M x y * M x y) * b y ^ 2) -
      2 * ∑ x, ∑ y, M x y ^ 2 * (a x * b y) := by
  conv_rhs =>
    lhs
    rhs
    simp only [sum_mul]
    rw [sum_comm]
  simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by ring

/-- Every real function `M` on `X × X`, without any condition of positivity or invertibility, has
a pair `P`, `Q` with the properties `ReflectedPair`. The inequality for a bond is the real
diagonal specialization of arXiv:1507.03079v1, Theorem 2.1, equation `KLSorig` (section2.tex,
lines 16–30). Take c = M and the diagonal entries of B and A to be s − t/2 and s + t/2,
respectively. Only the upper bound on the mixed trace is needed. -/
theorem exists_reflectedPair (M : X → X → ℝ) : ∃ P Q, ReflectedPair M P Q := by
  obtain ⟨F, G, rfl, h⟩ := factor M
  have swap (U V : X → X → ℝ) (x y) : pairRows U V x y = pairRows V U y x :=
    sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hl := pairRows_marginal h F
  have hr (y y') : ∑ x, pairRows G G y x * pairRows G G y' x =
      ∑ x, pairRows F G x y * pairRows F G x y' := by
    simp_rw [swap F G]
    exact (pairRows_marginal h G y y').symm
  refine ⟨_, _, swap F F, swap G G, hl, hr, ?_⟩
  intro s t
  let a (x) := s x - t / 2
  let b (y) := s y + t / 2
  have lea (x y) : s x - s y = a x - a y := by unfold a; ring
  have leb (x y) : s x - s y = b x - b y := by unfold b; ring
  have lec (x y) : s x - s y - t = a x - b y := by unfold a b; ring
  conv_lhs =>
    lhs
    simp only [lea]
  conv_lhs =>
    rhs
    simp only [leb]
  simp_rw [lec, bond_expand]
  have swap₁ (U : X → X → ℝ) (y) : ∑ x, pairRows U U x y * pairRows U U x y =
      ∑ x, pairRows U U y x * pairRows U U y x :=
    sum_congr rfl fun x _ ↦ by rw [swap U U x y]
  conv_lhs =>
    lhs
    lhs
    rhs
    enter [2, y]
    rw [swap₁ F]
  conv_lhs =>
    rhs
    lhs
    rhs
    enter [2, y]
    rw [swap₁ G]
  simp_rw [hl, hr, pairRows_cross]
  have hsq := sum_nonneg (s := univ) (fun i _ ↦ sum_nonneg (s := univ) (fun j _ ↦
    sq_nonneg ((∑ x, F i x * F j x * a x) - ∑ y, G i y * G j y * b y)))
  simp only [sub_sq, sum_sub_distrib, sum_add_distrib, mul_assoc (2 : ℝ), ← mul_sum] at hsq
  simp only [sq] at hsq
  linarith only [hsq]

end LGT.Winding
