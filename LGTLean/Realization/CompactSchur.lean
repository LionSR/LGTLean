/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.FiniteFourier
import LGTLean.Rep.EntrywiseIntegral

/-!
# The Schur orthogonality relations of a compact group

Let `μ` be a left invariant probability measure on a compact group `G`, that is its Haar measure
of total mass one, and let `D^j` be continuous unitary irreducible matrix representations of `G`.
The matrix coefficients satisfy the great orthogonality theorem

`∫ D^j_{mn}(g) conj(D^{j'}_{m'n'}(g)) dμ(g) = δ_{jj'} δ_{mm'} δ_{nn'} / dim j`,

from which the normalization of the non-Abelian Fourier transform
`⟨g | j m n⟩ = √(dim j / |G|) D^j_{mn}(g)` "follows" (arXiv:1409.3085v2, lines 93–98, for "any
finite or compact Lie group", line 76). Here `|G|` is the total mass one of `μ`; the sums over a
finite group are treated in `LGTLean/Realization/FiniteFourier.lean`.

The proof is Schur's: the average `∫ B(g) X A(g⁻¹) dμ(g)` intertwines `A` with `B`
(`LGT.CompactGroup.mul_twirl`), so it vanishes for inequivalent irreducible representations and is
the scalar `tr X / dim` for `A = B`.

This file mentions no gauge theory; it belongs in QICLean, next to the orthogonality relations of
a finite group, and moves there with them.

## Main definitions

* `LGT.CompactGroup.twirl` — the average `∫ B(g) X A(g⁻¹) dμ(g)`.

## Main results

* `LGT.CompactGroup.twirl_eq_zero`, `LGT.CompactGroup.twirl_self` — Schur's lemma for the average.
* `LGT.CompactGroup.integral_mul_star_of_isEmpty_equiv`,
  `LGT.CompactGroup.integral_mul_star_self` — the great orthogonality theorem.

## References

* E. Zohar, M. Burrello, arXiv:1409.3085v2, lines 76–101.
-/

open Matrix MeasureTheory

noncomputable section

namespace LGT

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- The average `∫ B(g) X A(g⁻¹) dμ(g)` over the group. -/
def twirl (μ : Measure G) (A : G →* Matrix m m ℂ) (B : G →* Matrix n n ℂ) (X : Matrix n m ℂ) :
    Matrix n m ℂ :=
  entrywiseIntegral μ fun g ↦ B g * X * A g⁻¹

variable {μ : Measure G} {A : G →* Matrix m m ℂ} {B : G →* Matrix n n ℂ}

omit [CompactSpace G] [MeasurableSpace G] [BorelSpace G] in
/-- The integrand of the average is continuous. -/
theorem continuous_twirl_integrand (hA : Continuous A) (hB : Continuous B) (X : Matrix n m ℂ) :
    Continuous fun g ↦ B g * X * A g⁻¹ :=
  (hB.matrix_mul continuous_const).matrix_mul (hA.comp continuous_inv)

/-- **The average intertwines**: `B(h) ∫ B(g) X A(g⁻¹) = (∫ B(g) X A(g⁻¹)) A(h)`, by left
invariance of `μ`. -/
theorem mul_twirl [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] (hA : Continuous A)
    (hB : Continuous B) (X : Matrix n m ℂ) (h : G) :
    B h * twirl μ A B X = twirl μ A B X * A h := by
  rw [twirl, mul_entrywiseIntegral (continuous_twirl_integrand hA hB X),
    entrywiseIntegral_mul (continuous_twirl_integrand hA hB X),
    ← entrywiseIntegral_comp_mul_left (fun g ↦ B g * X * A g⁻¹ * A h) h]
  congr 1
  funext g
  have hinv : A (h * g)⁻¹ * A h = A g⁻¹ := by
    rw [← map_mul]
    congr 1
    group
  rw [Matrix.mul_assoc _ (A (h * g)⁻¹), hinv, map_mul]
  simp only [Matrix.mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] in
/-- The average of a matrix unit is the matrix of integrals of products of matrix
coefficients. -/
theorem twirl_single_apply (i : n) (j : m) (x : n) (y : m) :
    twirl μ A B (Matrix.single i j 1) x y = ∫ g, B g x i * A g⁻¹ j y ∂μ := by
  rw [twirl, entrywiseIntegral_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

variable [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

/-- **The average over one representation is a scalar**: `∫ A(g) X A(g⁻¹) dμ(g) = tr X / dim A`
when every matrix commuting with `A` is a scalar. -/
theorem twirl_self_of_forall_commute (hA : Continuous A)
    (hcomm : ∀ X : Matrix m m ℂ, (∀ h, A h * X = X * A h) → X ∈ Set.range (scalar m))
    (X : Matrix m m ℂ) : twirl μ A A X = (X.trace / Fintype.card m) • 1 := by
  rcases isEmpty_or_nonempty m with hm | hm
  · exact Subsingleton.elim _ _
  obtain ⟨c, hc⟩ := hcomm _ (mul_twirl (μ := μ) hA hA X)
  have htr : (twirl μ A A X).trace = X.trace := by
    have h := linearMap_entrywiseIntegral (μ := μ) (continuous_twirl_integrand hA hA X)
      (Matrix.traceLinearMap m ℂ ℂ)
    simp only [traceLinearMap_apply] at h
    rw [twirl, h]
    have hg : ∀ g, (A g * X * A g⁻¹).trace = X.trace := fun g ↦ by
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one,
        Matrix.one_mul]
    simp [hg]
  have hcard : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have htr' : (Fintype.card m : ℂ) * c = X.trace := by
    rw [← htr, ← hc]
    simp [Matrix.trace_diagonal]
  rw [← hc, ← htr', mul_div_cancel_left₀ _ hcard]
  ext i j
  simp [Matrix.one_apply, Matrix.diagonal_apply]

/-- **Orthogonality of matrix coefficients, distinct representations**:
`∫ B_{xi}(g) A_{jy}(g⁻¹) dμ(g) = 0` when every intertwiner of `A` with `B` vanishes. -/
theorem integral_mul_inv_of_forall_intertwine (hA : Continuous A) (hB : Continuous B)
    (hAB : ∀ T : Matrix n m ℂ, (∀ h, B h * T = T * A h) → T = 0) (x i : n) (j y : m) :
    ∫ g, B g x i * A g⁻¹ j y ∂μ = 0 := by
  rw [← twirl_single_apply, hAB _ (mul_twirl hA hB _), Matrix.zero_apply]

/-- **Orthogonality of matrix coefficients, one representation**:
`∫ A_{xi}(g) A_{jy}(g⁻¹) dμ(g) = δ_{xy} δ_{ij} / dim A` when every matrix commuting with `A` is a
scalar. -/
theorem integral_mul_inv_self_of_forall_commute (hA : Continuous A)
    (hcomm : ∀ X : Matrix m m ℂ, (∀ h, A h * X = X * A h) → X ∈ Set.range (scalar m))
    (x i j y : m) :
    ∫ g, A g x i * A g⁻¹ j y ∂μ =
      if x = y ∧ i = j then (Fintype.card m : ℂ)⁻¹ else 0 := by
  rw [← twirl_single_apply, twirl_self_of_forall_commute hA hcomm]
  by_cases hij : i = j
  · subst hij
    by_cases hxy : x = y
    · simp [hxy, Matrix.trace_single_eq_same]
    · simp [hxy, Matrix.trace_single_eq_same]
  · simp [hij, Matrix.trace_single_eq_of_ne _ _ _ hij]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- For a unitary representation `A(g⁻¹)_{yx} = conj A(g)_{xy}`. -/
theorem inv_apply_eq_star (hU : ∀ g, A g ∈ unitaryGroup m ℂ) (g : G) (x y : m) :
    A g⁻¹ y x = star (A g x y) := by
  rw [FiniteFourier.map_inv_eq_conjTranspose (D := fun _ : Unit ↦ A) (fun _ ↦ hU) () g,
    conjTranspose_apply]

/-- The orthogonality relation of distinct unitary representations, from the vanishing of the
intertwiners. -/
theorem integral_mul_star_of_forall_intertwine (hA : Continuous A) (hB : Continuous B)
    (hU : ∀ g, A g ∈ unitaryGroup m ℂ)
    (hAB : ∀ T : Matrix n m ℂ, (∀ h, B h * T = T * A h) → T = 0) (a b : n) (c d : m) :
    ∫ g, B g a b * star (A g c d) ∂μ = 0 := by
  simp_rw [← inv_apply_eq_star hU]
  exact integral_mul_inv_of_forall_intertwine hA hB hAB a b d c

/-- The orthogonality relation of one unitary representation whose commutant is the scalars. -/
theorem integral_mul_star_self_of_forall_commute (hA : Continuous A)
    (hU : ∀ g, A g ∈ unitaryGroup m ℂ)
    (hcomm : ∀ X : Matrix m m ℂ, (∀ h, A h * X = X * A h) → X ∈ Set.range (scalar m))
    (a b c d : m) :
    ∫ g, A g a b * star (A g c d) ∂μ =
      if a = c ∧ b = d then (Fintype.card m : ℂ)⁻¹ else 0 := by
  simp_rw [← inv_apply_eq_star hU]
  exact integral_mul_inv_self_of_forall_commute hA hcomm a b d c

/-- **Schur's lemma, inequivalent representations**: the average `∫ B(g) X A(g⁻¹) dμ(g)`
vanishes. -/
theorem twirl_eq_zero (hA : Continuous A) (hB : Continuous B)
    [(mulVecRepresentation A).IsIrreducible] [(mulVecRepresentation B).IsIrreducible]
    [IsEmpty ((mulVecRepresentation A).Equiv (mulVecRepresentation B))] (X : Matrix n m ℂ) :
    twirl μ A B X = 0 :=
  FiniteFourier.eq_zero_of_isEmpty_equiv A B (mul_twirl hA hB X)

/-- **Schur's lemma, one representation**: the average `∫ A(g) X A(g⁻¹) dμ(g)` is the scalar
`tr X / dim A`. -/
theorem twirl_self (hA : Continuous A) [(mulVecRepresentation A).IsIrreducible]
    (X : Matrix m m ℂ) : twirl μ A A X = (X.trace / Fintype.card m) • 1 :=
  twirl_self_of_forall_commute hA
    (fun _ hX ↦ FiniteFourier.mem_range_scalar_of_isIrreducible A hX) X

/-- **The great orthogonality theorem of a compact group, inequivalent representations**:
`∫ D^{j'}_{ab}(g) conj(D^j_{cd}(g)) dμ(g) = 0`. It is quoted, for a finite or compact Lie group, at
arXiv:1409.3085v2, lines 93–98. -/
theorem integral_mul_star_of_isEmpty_equiv (hA : Continuous A) (hB : Continuous B)
    (hU : ∀ g, A g ∈ unitaryGroup m ℂ) [(mulVecRepresentation A).IsIrreducible]
    [(mulVecRepresentation B).IsIrreducible]
    [IsEmpty ((mulVecRepresentation A).Equiv (mulVecRepresentation B))] (a b : n) (c d : m) :
    ∫ g, B g a b * star (A g c d) ∂μ = 0 :=
  integral_mul_star_of_forall_intertwine hA hB hU
    (fun _ hT ↦ FiniteFourier.eq_zero_of_isEmpty_equiv A B hT) a b c d

/-- **The great orthogonality theorem of a compact group, one representation**:
`∫ D^j_{ab}(g) conj(D^j_{cd}(g)) dμ(g) = δ_{ac} δ_{bd} / dim j` for a continuous unitary
irreducible representation and the Haar measure of total mass one. It is quoted, for a finite or
compact Lie group, at arXiv:1409.3085v2, lines 93–98. -/
theorem integral_mul_star_self (hA : Continuous A) (hU : ∀ g, A g ∈ unitaryGroup m ℂ)
    [(mulVecRepresentation A).IsIrreducible] (a b c d : m) :
    ∫ g, A g a b * star (A g c d) ∂μ =
      if a = c ∧ b = d then (Fintype.card m : ℂ)⁻¹ else 0 :=
  integral_mul_star_self_of_forall_commute hA hU
    (fun _ hX ↦ FiniteFourier.mem_range_scalar_of_isIrreducible A hX) a b c d

end CompactGroup

end LGT

end
