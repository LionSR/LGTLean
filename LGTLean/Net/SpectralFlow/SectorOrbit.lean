/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.SpectralFlow.Correctability
import QICLean.ManyBody.Hamiltonian.GaussianFilterLocality

/-!
# An exactly correctable subspace from sector symmetries

Suppose configurations carry a group-valued label. If the label tests and a full family of
unitary label shifts commute with the Hamiltonian, every nonempty eigenspace contains an
orthonormal orbit on which the common commutant has scalar compression. No formula for the
eigenvectors, spectral gap, or count of all states in the eigenspace is needed.

This belongs with correctability of matrix subspaces in QICLean once the interface settles.
-/

open Matrix LGT
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace ManyBody.SpectralFlow

variable {n ι : Type*} [Fintype n] [DecidableEq n] [DecidableEq ι]

/-- The diagonal test of a label in the configuration basis. -/
def labelTest (q : n → ι) (a : ι) : Matrix n n ℂ := diagonal fun x ↦ if q x = a then 1 else 0

theorem labelTest_projection (q : n → ι) (a : ι) : IsStarProjection (labelTest q a) := by
  constructor
  · rw [IsIdempotentElem, labelTest, diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  · rw [IsSelfAdjoint, labelTest, star_eq_conjTranspose, diagonal_conjTranspose]
    congr 1
    funext i
    simp

theorem labelTest_mul_eq_zero (q : n → ι) {a b : ι} (hab : a ≠ b) :
    labelTest q a * labelTest q b = 0 := by
  rw [labelTest, labelTest, diagonal_mul_diagonal]
  have he (x : n) : (if q x = a then (1 : ℂ) else 0) * (if q x = b then 1 else 0) = 0 := by
    by_cases hx : q x = a
    · simp [hx, hab]
    · simp [hx]
  simp only [he, diagonal_zero]

variable {H : Matrix n n ℂ} {e : ℝ} {q : n → ι}

/-- Select a normalized eigenvector of definite label in any nonempty eigenspace. -/
theorem exists_definite_label (hQ : ∀ a, Commute H (labelTest q a))
    {x : EuclideanSpace ℂ n} (hx : x ∈ groundSpace H e) (hne : x ≠ 0) :
    ∃ (a : ι) (y : EuclideanSpace ℂ n), y ∈ groundSpace H e ∧ ‖y‖ = 1 ∧
      toEuclideanLin (labelTest q a) y = y := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! he
    exact hne (by ext i; exact he i)
  let z := toEuclideanLin (labelTest q (q i)) x
  have hz : z ≠ 0 := by
    intro he
    have h := congrArg (fun y : EuclideanSpace ℂ n ↦ y i) he
    change (labelTest q (q i) *ᵥ x.ofLp) i = 0 at h
    rw [labelTest, mulVec_diagonal, ite_eq_left rfl, one_mul] at h
    exact hi h
  refine ⟨q i, ‖z‖⁻¹ • z, ?_, ?_, ?_⟩
  · rw [← Complex.coe_smul]
    exact (groundSpace H e).smul_mem _ (mem_groundSpace_apply_of_commute (hQ _) hx)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]
  · rw [← Complex.coe_smul, map_smul]
    unfold z
    rw [← toEuclideanLin_mul_apply, (labelTest_projection q _).isIdempotentElem.eq]

variable [Group ι] {W : ι → Matrix n n ℂ}

/-- A nonidentity shift carries a unit vector to an orthogonal sector at the same energy. -/
theorem exists_orthogonal_shift (hQ : ∀ a, Commute H (labelTest q a))
    {Y : Matrix n n ℂ} (hY : Commute H Y) {i : ι} (hi : i ≠ 1)
    (hshift : ∀ a, labelTest q (i * a) * Y = Y * labelTest q a)
    {x : EuclideanSpace ℂ n} (hx : x ∈ groundSpace H e) (hne : x ≠ 0) :
    ∃ y ∈ groundSpace H e, ‖y‖ = 1 ∧ toEuclideanLin Y y ∈ groundSpace H e ∧
      ⟪toEuclideanLin Y y, y⟫_ℂ = 0 := by
  obtain ⟨a, y, hy, hy1, hya⟩ := exists_definite_label hQ hx hne
  refine ⟨y, hy, hy1, mem_groundSpace_apply_of_commute hY hy, ?_⟩
  have h1 : toEuclideanLin (labelTest q (i * a)) (toEuclideanLin Y y) = toEuclideanLin Y y := by
    rw [← toEuclideanLin_mul_apply, hshift a, toEuclideanLin_mul_apply, hya]
  have h2 : toEuclideanLin (labelTest q (i * a)) y = 0 := by
    rw [← hya, ← toEuclideanLin_mul_apply, labelTest_mul_eq_zero q
      (show i * a ≠ a by simpa only [Ne, mul_eq_right] using hi), map_zero, LinearMap.zero_apply]
  have hp : (labelTest q (i * a)).IsHermitian := (labelTest_projection ..).isSelfAdjoint
  simpa only [h1, h2, inner_zero_right] using
    (inner_toEuclideanLin_comm hp (toEuclideanLin Y y) y).symm

private theorem orbit_orthogonal (hQ : ∀ i b, labelTest q (i * b) * W i = W i * labelTest q b)
    {a : ι} {y : EuclideanSpace ℂ n} (hy : toEuclideanLin (labelTest q a) y = y)
    {O : Matrix n n ℂ} (hO : ∀ b, Commute O (labelTest q b)) {i j : ι} (hij : i ≠ j) :
    ⟪toEuclideanLin (W i) y, toEuclideanLin O (toEuclideanLin (W j) y)⟫_ℂ = 0 := by
  let P := labelTest q (i * a)
  have h1 : toEuclideanLin P (toEuclideanLin (W i) y) = toEuclideanLin (W i) y := by
    rw [← toEuclideanLin_mul_apply, hQ i a, toEuclideanLin_mul_apply, hy]
  have h2 : toEuclideanLin P (toEuclideanLin (W j) y) = 0 := by
    have h3 : P * W j * labelTest q a = 0 := by
      rw [Matrix.mul_assoc, ← hQ j a, ← Matrix.mul_assoc,
        labelTest_mul_eq_zero q (show i * a ≠ j * a from fun he ↦ hij (mul_right_cancel he)),
        Matrix.zero_mul]
    rw [← toEuclideanLin_mul_apply, ← hy, ← toEuclideanLin_mul_apply, h3, map_zero,
      LinearMap.zero_apply]
  have h4 : toEuclideanLin P (toEuclideanLin O (toEuclideanLin (W j) y)) = 0 := by
    rw [← toEuclideanLin_mul_apply, ← (hO (i * a)).eq, toEuclideanLin_mul_apply, h2, map_zero]
  have hp : P.IsHermitian := (labelTest_projection ..).isSelfAdjoint
  simpa only [h1, h4, inner_zero_right] using
    (inner_toEuclideanLin_comm hp (toEuclideanLin (W i) y)
      (toEuclideanLin O (toEuclideanLin (W j) y))).symm

/-- Shifts of a normalized vector with a definite label are orthonormal. -/
theorem orthonormal_sector_orbit (hu : ∀ i, W i ∈ unitary (Matrix n n ℂ))
    (hshift : ∀ i a, labelTest q (i * a) * W i = W i * labelTest q a)
    {a : ι} {y : EuclideanSpace ℂ n} (hy : ‖y‖ = 1) (hya : toEuclideanLin (labelTest q a) y = y) :
    Orthonormal ℂ (fun i ↦ toEuclideanLin (W i) y) := by
  refine ⟨fun i ↦ (norm_toEuclideanLin_of_unitary (hu i) y).trans hy, fun {i j} hij ↦ ?_⟩
  have h1 := orbit_orthogonal hshift hya (O := 1) (fun _ ↦ Commute.one_left _) hij
  have h2 : toEuclideanLin (1 : Matrix n n ℂ) (toEuclideanLin (W j) y) =
      toEuclideanLin (W j) y := WithLp.ofLp_injective 2 (one_mulVec _)
  rwa [h2] at h1

/-- **A correctable orbit in any nonempty eigenspace.** Label shifts need only be unitary.
There is no multiplication law assumed for the family of shifts. -/
theorem exists_sector_orbit [Finite ι] (hQ : ∀ a, Commute H (labelTest q a))
    (hW : ∀ i, Commute H (W i)) (hu : ∀ i, W i ∈ unitary (Matrix n n ℂ))
    (hshift : ∀ i a, labelTest q (i * a) * W i = W i * labelTest q a)
    {x : EuclideanSpace ℂ n} (hx : x ∈ groundSpace H e) (hne : x ≠ 0) :
    ∃ v : ι → EuclideanSpace ℂ n, Orthonormal ℂ v ∧
      (∀ i, v i ∈ groundSpace H e) ∧ ∀ O : Matrix n n ℂ,
      (∀ a, Commute O (labelTest q a)) → (∀ i, Commute O (W i)) →
      ScalarCompression (Submodule.span ℂ (Set.range v)) O 0 := by
  obtain ⟨a, y, hy, hy1, hya⟩ := exists_definite_label hQ hx hne
  let v := fun i ↦ toEuclideanLin (W i) y
  have hv : Orthonormal ℂ v := orthonormal_sector_orbit hu hshift hy1 hya
  refine ⟨v, hv, fun i ↦ mem_groundSpace_apply_of_commute (hW i) hy, fun O hO hO' ↦ ?_⟩
  refine ScalarCompression.of_span (z := ⟪y, toEuclideanLin O y⟫_ℂ) fun i j ↦ ?_
  rw [orthonormal_iff_ite.1 hv i j]
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, mul_one]
    unfold v
    rw [← toEuclideanLin_mul_apply, (hO' i).eq, toEuclideanLin_mul_apply, inner_unitary (hu i)]
  · rw [ite_eq_right h, mul_zero]
    exact orbit_orthogonal hshift hya hO h

end ManyBody.SpectralFlow

end
