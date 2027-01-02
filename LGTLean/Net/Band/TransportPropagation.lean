/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Band.LocalTransport
import LGTLean.Net.CommutantPropagation
import QICLean.ManyBody.Sites.Twirl

/-!
# Propagation of observables under a product of unitaries with local generators

Consider a finite quantum system with sites `V` and matrix observables. For every site `i` let `S i`
be a region, and let `dist_i(A)` be the distance of the observable `A` from the operators that
commute with all operators supported on `S i` (`ManyBody.commutantDist`). Let `U` be a product of
`N` unitaries `exp (i ∑ i, D i)`, where in each of them the `D i` are Hermitian, supported on `S i`,
and of norm at most `b`. Let `ω i ≥ 0` be weights with `∑ b ω j ≤ J ω i`, the sum over the `j` for
which `S j` meets `S i`. If `dist_i(A) ≤ ω i` for all `i`, then

`dist_i(U A U*) ≤ e^{2 J N} ω i` for all `i`.

Only the product `J N` enters, so that many steps with small generators are allowed. This is a
matrix form of a Lieb–Robinson bound. Compare arXiv:1102.0842, Theorem 4.5.

In the application every unitary maps a subspace `W j` into `W (j + 1)` up to a relative error `ε`
(`LGT.Transfers`), and the product maps `W 0` into `W N` up to `N ε`.

## Main results

* `LGT.exists_transfer_product`: the product of the unitaries, with both bounds.
* `LGT.norm_sub_regionExpectation_le_of_commutantDist`: if `i ∈ S i` for all `i`, and
  `dist_i(A) ≤ ε` for all sites `i` outside of a region `Y`, then `A` is within `2 |V| ε` of an
  observable on `Y`.
* `LGT.initial_commutantDist_le`: the hypothesis for an observable on a region `X`.
-/

open Matrix ManyBody SpectralFilter Finset LGT.PeriodicAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LGT

variable {V : Type*} [Fintype V] [DecidableEq V]
  {σ : V → Type*} [∀ i, Fintype (σ i)] [∀ i, DecidableEq (σ i)]

local notation "Mat" => Matrix (Config σ) (Config σ) ℂ

variable {S : V → Finset V} {ω : V → ℝ} {J b K ε : ℝ} {X Y : Finset V}

private theorem commutantDist_transfer_le {D : V → Mat} (hD : ∀ i, (D i).IsHermitian)
    (hS : ∀ i, D i ∈ supportedOperators σ (S i)) (hb : ∀ i, ‖D i‖ ≤ b)
    (hω : ∀ i, 0 ≤ ω i) (hK : 0 ≤ K) (hJ : ∀ i, ∑ j ∈ near S i, b * ω j ≤ J * ω i)
    {A : Mat} (hA : ∀ i, commutantDist (supportedOperators σ (S i)) A ≤ K * ω i)
    (i : V) :
    let U := hermitianUnitaryPath (∑ j, D j) 1
    commutantDist (supportedOperators σ (S i)) (U * A * star U) ≤ K * Real.exp (2 * J) * ω i := by
  let R (i : V) : Set (Mat) := supportedOperators σ (S i)
  have hc : ∀ i, ∀ C ∈ Subalgebra.centralizer ℂ (R i), Commute (D i) C :=
    fun i C hC ↦ (Subalgebra.mem_centralizer_iff ℂ).mp hC _ (hS i)
  have hrel : ∀ i j, j ∉ near S i → ∀ C ∈ Subalgebra.centralizer ℂ (R i),
      ⁅D j, C⁆ ∈ Subalgebra.centralizer ℂ (R i) := by
    intro i j hij C hC
    apply lie_mem_centralizer _ hC
    rw [Subalgebra.mem_centralizer_iff]
    intro B hB
    have hdis : Disjoint (S i) (S j) := by simpa only [mem_near, not_not] using hij
    exact (commute_of_mem_supportedOperators_of_disjoint hB (hS j) hdis).eq
  have hsum (a : V) : ∑ j ∈ near S a, ‖D j‖ * ω j ≤ J * ω a :=
    (sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_right (hb j) (hω j))).trans (hJ a)
  have h := commutantDist_flow_le (fun j ↦ (hD j).isSelfAdjoint)
    hc hrel hω hK hsum hA i 1
  have hself : (∑ j, D j).IsHermitian := isSelfAdjoint_sum _ fun j _ ↦ (hD j).isSelfAdjoint
  simp only [abs_one, mul_one] at h
  dsimp only
  rw [Matrix.star_eq_conjTranspose, hermitianUnitaryPath_conjTranspose hself]
  exact h

/-- For `j < N` let a unitary `exp (i ∑ i, D i)` map `W j` into `W (j + 1)` up to the relative error
`ε`, with Hermitian `D i` supported on `S i` and `‖D i‖ ≤ b`. Let `∑ b ω j ≤ J ω i`, the sum over
the `j` for which `S j` meets `S i`. Then there is a unitary `U` that maps `W 0` into `W N` up to
the relative error `N ε`, and such that every observable `A` with `dist_i(A) ≤ ω i` for all `i`
satisfies `dist_i(U A U*) ≤ e^{2 J N} ω i` for all `i`. -/
theorem exists_transfer_product {N : ℕ} {W : ℕ → Submodule ℂ (EuclideanSpace ℂ (Config σ))}
    (hε : 0 ≤ ε) (hω : ∀ i, 0 ≤ ω i)
    (hJ : ∀ i, ∑ j ∈ near S i, b * ω j ≤ J * ω i)
    (hstep : ∀ j < N, ∃ D : V → Mat, (∀ i, (D i).IsHermitian) ∧
      (∀ i, D i ∈ supportedOperators σ (S i)) ∧ (∀ i, ‖D i‖ ≤ b) ∧
      Transfers (hermitianUnitaryPath (∑ i, D i) 1) (W j) (W (j + 1)) ε) :
    ∃ U ∈ unitary (Mat), Transfers U (W 0) (W N) (N * ε) ∧
      ∀ A : Mat, (∀ i, commutantDist (supportedOperators σ (S i)) A ≤ ω i) →
        ∀ i, commutantDist (supportedOperators σ (S i)) (U * A * star U) ≤
          Real.exp (2 * J * N) * ω i := by
  induction N with
  | zero =>
    refine ⟨1, one_mem _, by simpa using Transfers.one (W 0), ?_⟩
    intro A hA i
    simpa using hA i
  | succ N ih =>
    obtain ⟨U, hU, htr, hprop⟩ := ih (fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi))
    obtain ⟨D, hD, hDS, hDb, hd⟩ := hstep N (Nat.lt_succ_self N)
    let P := hermitianUnitaryPath (∑ i, D i) 1
    have hP : P ∈ unitary (Mat) := hermitianUnitaryPath_mem_unitary
      (isSelfAdjoint_sum _ fun i _ ↦ (hD i).isSelfAdjoint) _
    refine ⟨P * U, mul_mem hP hU, ?_, ?_⟩
    · rw [Nat.cast_succ, add_mul, one_mul]
      exact htr.comp hd (CStarRing.norm_le_one_of_mem_unitary hP) hε
    intro A hA i
    have hh := commutantDist_transfer_le hD hDS hDb hω
      (Real.exp_pos _).le hJ (hprop A hA) i
    rw [Nat.cast_succ, mul_add, mul_one, Real.exp_add, star_mul,
      show P * U * A * (star U * star P) = P * (U * A * star U) * star P by simp [mul_assoc]]
    exact hh


/-- Let `i ∈ S i` for every site. If the distance of `A` from the commutant of the operators on
`S i` is at most `ω i`, and `ω i ≤ ε` for the sites `i` outside of `Y`, then `A` is within `2 |V| ε`
of its conditional expectation on the region `Y`. -/
theorem norm_sub_regionExpectation_le_of_commutantDist
    (hS : ∀ i, i ∈ S i) {A : Mat} (hA : ∀ i, commutantDist (supportedOperators σ (S i)) A ≤ ω i)
    (hε : 0 ≤ ε) (hY : ∀ i ∉ Y, ω i ≤ ε) :
    ‖A - regionExpectation Y A‖ ≤ 2 * Fintype.card V * ε := by
  refine (norm_sub_regionExpectation_le Y A (fun _ ↦ 2 * ε) ?_).trans ?_
  · intro i hi U hU hunit
    have hu : U ∈ supportedOperators σ (S i) :=
      supportedOperators_mono (singleton_subset_iff.mpr (hS i)) hU
    have hc : ∀ B ∈ Subalgebra.centralizer ℂ (supportedOperators σ (S i) : Set (Mat)),
        Commute U B := fun _ hB ↦ (Subalgebra.mem_centralizer_iff ℂ).mp hB _ hu
    rw [norm_sub_rev]
    refine (norm_lie_le_commutantDist (O := A) hc).trans ?_
    have hdist := (hA i).trans (hY i hi)
    have hUn := CStarRing.norm_le_one_of_mem_unitary hunit
    exact (mul_le_mul_of_nonneg_left hdist (by positivity)).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hUn) hε)
  · rw [sum_const, nsmul_eq_mul, ← mul_assoc, mul_comm _ (2 : ℝ)]
    gcongr
    exact card_le_univ _

/-- Let `A` be an observable of norm at most one on the region `X`. Its distance from the commutant
of the operators on `S i` is at most `ω i`, if `ω ≥ 0` and `ω i ≥ 1` for the `i` for which `S i`
meets `X`. -/
theorem initial_commutantDist_le
    (hω : ∀ i, 0 ≤ ω i) (hX : ∀ i, ¬Disjoint (S i) X → 1 ≤ ω i)
    {A : Mat} (hA : A ∈ supportedOperators σ X) (hn : ‖A‖ ≤ 1) (i : V) :
    commutantDist (supportedOperators σ (S i)) A ≤ ω i := by
  by_cases hd : Disjoint (S i) X
  · have hc : A ∈ Subalgebra.centralizer ℂ (supportedOperators σ (S i) : Set (Mat)) :=
      (Subalgebra.mem_centralizer_iff ℂ).mpr fun _ hB ↦
        (commute_of_mem_supportedOperators_of_disjoint hB hA hd).eq
    rw [commutantDist_eq_zero hc]
    exact hω i
  exact (commutantDist_le_norm _ _).trans (hn.trans (hX _ hd))

end LGT
