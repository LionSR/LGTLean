/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.ProductFormula.LocalChargeSteps
import LGTLean.Net.ProductFormula.LocalOrder
import LGTLean.Net.ProductFormula.UnboundedOrder

/-!
# Trotter errors of any order in a local observable, for unbounded energies

Let `H = ∑_i E_i + ∑_a T_a` be as in `ManyBody.WeightedSteps`: the energies `E_i` are real functions
of the configurations, bounded or not, that the bounded symmetric terms `T_a`, `a ∈ r_i`, change by
at most the weight `w_i`. The parts of the Hamiltonian are arbitrary sums of energies and terms. For
a product formula of order `p ≥ 1` over the unitary groups of the parts and a bounded observable `O`
this file bounds the difference of the expectation values of `O` after `N` steps and after the exact
evolution (`ManyBody.WeightedSteps.norm_inner_formula_pow_sub_le`):

`γ^{p+1}/(p+1) |t|^{p+1}/N^p 2 e ‖O‖ p! ∑_{a ∈ R} W_a 2 c_a (2 (2 g + δ_a))^p ‖x‖²
+ 2 (1 + γ) |t| ‖O‖ ∑_{a ∉ R} c_a min (1, e^{2 J T'} ω_a) ‖x‖²`,

`W_a = min (1, e^{2 J T'} ∑_b ω_b)`, where `b` runs over the terms within `p` steps of `a`.

The first sum is the bound `ManyBody.WeightedSteps.norm_sub_formula_pow_le` in the norm of the
states, times `2 ‖O‖ ‖x‖`, with the weight `W_a` of the term `a` in the light cone of the
observable. The numbers `ω_a ≥ 0` satisfy `∑_{b ~ a} c_b ω_b ≤ J ω_a` and are at least `1` for the
terms that do not commute with `O`, for example `ω_a = ∑_{a₀} e^{-μ d(a, a₀)}`; the rate `J` does
not contain the energies.

The set `R` of terms is arbitrary. The moments of the state enter through `δ_a`, only for the
energies that are changed by the terms of `R`. If `R` contains the light cone of the observable, the
second sum is exponentially small, and nothing is assumed about the energies far from the
observable.

*Proof.* For clipped, and thus bounded, energies the error is a sum of the nested commutators `Y` of
the parts in the form `⟨z, [Y, C] z⟩`, with `z` on the way of the state and `C` on the way of the
observable (`ProductFormula.norm_inner_productFormula_pow_sub_exp_le_of_growth`). A nested
commutator that grows from the term `a` commutes with the operators that commute with the influence
sets of the terms within `p` steps of `a`, so that
`|⟨z, [Y, C] z⟩| ≤ 2 ‖z‖ ‖Y z‖ L(C)` with the distance `L(C)` of `C` from the commutant of these
sets. The first factor is bounded by the moments of `z`, as for the error in the norm, and the
second by the propagation from `O` with weights (`ManyBody.commutantDist_flow_add_le`), whose rate
does not contain the energies. The terms outside `R` are first removed from the formula and from the
evolution of the observable; this costs their commutators with the evolved observable, without the
state (`ProductFormula.norm_conj_productFormula_sub_le`).

These statements mention no gauge theory and belong in QICLean.

*Sources.* Childs, Su, Tran, Wiebe and Zhu, arXiv:1912.08854, `theory.tex`,
`thm:trotter_error_comm_scaling`, for the expansion in nested commutators, and `app.tex`,
`prop:pf-local-obs`, for local observables, both for bounded operators. The bound for unbounded
energies is not in the source.
-/

open LGT NormedSpace ProductFormula
open LGT.PeriodicAverage (flow)
open scoped lp InnerProductSpace Nat

noncomputable section

namespace ManyBody

/-! ### Skew-adjoint brackets -/

section Bracket

variable {A : Type*} [NormedRing A] [StarRing A] {τ I : Type*}

private theorem star_lie_of_skew {X Y : A} (hX : star X = -X) (hY : star Y = -Y) :
    star ⁅X, Y⁆ = -⁅X, Y⁆ := by
  rw [Ring.lie_def, star_sub, star_mul, star_mul, hX, hY]
  noncomm_ring

/-- Brackets of skew-adjoint elements are skew-adjoint. -/
theorem star_eval {h : τ → A} {D : I → A} (hh : ∀ a, star (h a) = -h a)
    (hD : ∀ i, star (D i) = -D i) (e : ProductFormula.Bracket τ I) :
    star (e.eval h D) = -e.eval h D := by
  induction e with
  | term a w =>
    rw [ProductFormula.Bracket.eval]
    induction w with
    | nil => exact hh a
    | cons i w ih => exact star_lie_of_skew (hD i) ih
  | lie e f ihe ihf => exact star_lie_of_skew ihe ihf

omit [StarRing A] in
/-- An element that commutes with all dressed terms of a bracket commutes with the bracket. -/
theorem commute_eval_of_letters {h : τ → A} {D : I → A} {C : A} {e : ProductFormula.Bracket τ I}
    (he : ∀ a ∈ e.letters, ∀ w, Commute C (adWord D w (h a))) : Commute C (e.eval h D) := by
  induction e with
  | term a w => exact he a (by simp [ProductFormula.Bracket.letters]) w
  | lie e f ihe ihf =>
    have h1 := ihe fun a ha ↦ he a (List.mem_append_left _ ha)
    have h2 := ihf fun a ha ↦ he a (List.mem_append_right _ ha)
    rw [ProductFormula.Bracket.eval, Ring.lie_def]
    exact (h1.mul_right h2).sub_right (h2.mul_right h1)

end Bracket

/-- **The commutator with an observable in a state.** If the skew-adjoint operator `Y` commutes with
the commutant of the set `S`, then `|⟨z, [Y, C] z⟩| ≤ 2 ‖z‖ ‖Y z‖ L(C)` with the distance `L(C)` of
`C` from the commutant of `S`. -/
theorem norm_inner_lie_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {S : Set (E →L[ℂ] E)} {Y : E →L[ℂ] E} (hY : star Y = -Y)
    (hS : ∀ C ∈ Subalgebra.centralizer ℂ S, Commute C Y) (C : E →L[ℂ] E) (z : E) :
    ‖⟪z, ⁅Y, C⁆ z⟫_ℂ‖ ≤ 2 * (‖z‖ * ‖Y z‖) * commutantDist S C := by
  refine le_mul_commutantDist (by positivity) fun C' hC' ↦ ?_
  set X := C - C' with hX
  have h1 : ⁅Y, C⁆ = Y * X - X * Y := by
    rw [Ring.lie_def, hX, mul_sub, sub_mul, (hS C' hC').eq]; abel
  have h2 : ⟪z, (Y * X) z⟫_ℂ = -⟪Y z, X z⟫_ℂ := by
    rw [mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
      ← ContinuousLinearMap.star_eq_adjoint, hY, neg_apply, inner_neg_left]
  rw [h1, sub_apply, inner_sub_right, h2, mul_apply_eq_comp]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg]
  have h3 := (norm_inner_le_norm (𝕜 := ℂ) (Y z) (X z)).trans
    (mul_le_mul_of_nonneg_left (X.le_opNorm z) (norm_nonneg _))
  have h4 := (norm_inner_le_norm (𝕜 := ℂ) z (X (Y z))).trans
    (mul_le_mul_of_nonneg_left (X.le_opNorm (Y z)) (norm_nonneg _))
  linarith

private theorem isSelfAdjoint_sum_clm {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {s : Finset J} {A : J → E →L[ℂ] E} (h : ∀ i ∈ s, IsSelfAdjoint (A i)) :
    IsSelfAdjoint (∑ i ∈ s, A i) := isSelfAdjoint_sum s h

private theorem star_neg_I_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {X : E →L[ℂ] E} (hX : IsSelfAdjoint X) :
    star ((-Complex.I) • X) = -((-Complex.I) • X) := by
  rw [star_smul, hX.star_eq]
  simp

private theorem sum_filter_sub_sum_filter {A ι K : Type*} [AddCommGroup A] [Fintype ι]
    [DecidableEq ι] [DecidableEq K] (R : Finset ι) (f : ι → A) (grp : ι → K) (k : K) :
    ∑ a ∈ R with grp a = k, f a - ∑ a with grp a = k, f a =
      -∑ a ∈ {a | a ∉ R} with grp a = k, f a := by
  have h1 : ({a | a ∉ R} : Finset ι) = Rᶜ := by ext a; simp
  rw [h1, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_sum_compl R]
  abel

private theorem neg_sum_lie {A ι : Type*} [NormedRing A] (s : Finset ι) (f : ι → A) (X : A) :
    ⁅-∑ a ∈ s, f a, X⁆ = -∑ a ∈ s, ⁅f a, X⁆ := by
  simp only [Ring.lie_def, neg_mul, mul_neg, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib]
  abel

/-! ### Influence sets -/

section InfluenceSet

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {I τ : Type*}
  {T : τ → Module.End ℂ M} {E : I → κ → ℝ} {r : I → Finset τ} {a : τ}
  {X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}

/-- An operator that commutes with the unitary group of a function `ω` preserves `ω`. -/
theorem eq_of_commute_diagonalFlow {ω : κ → ℝ}
    (hX : ∀ t, Commute ((diagonalFlow ω).toCLM t) X) {j k : κ} (hj : X (toL2 b (b k)) j ≠ 0) :
    ω j = ω k := by
  by_contra hne
  have h0 : ω j - ω k ≠ 0 := sub_ne_zero.2 hne
  set t := Real.pi / (ω j - ω k) with ht
  have h1 : diagonalFlow ω t (X (toL2 b (b k))) j = X (diagonalFlow ω t (toL2 b (b k))) j :=
    congrArg (fun y : ℓ²(κ, ℂ) ↦ y j) (DFunLike.congr_fun (hX t).eq (toL2 b (b k)))
  rw [diagonalFlow_toL2_basis, map_smul, diagonalFlow_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul] at h1
  have h2 := mul_right_cancel₀ hj h1
  have h3 : ((-(t * ω k) : ℝ) : ℂ) * Complex.I =
      ((-(t * ω j) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I := by
    have : t * ω k = t * ω j - Real.pi := by rw [ht]; field_simp; ring
    rw [this]
    push_cast; ring
  rw [h3, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, self_eq_neg] at h2
  exact Complex.exp_ne_zero _ h2

private theorem extendL2_zero_end : extendL2 b (0 : Module.End ℂ M) = 0 :=
  extendL2_eq_of_toL2 isL2Bounded_zero fun x ↦ by simp

/-- The influence sets of functions of the energies have the larger commutants. -/
theorem centralizer_influenceSet_le {E' : I → κ → ℝ}
    (hE : ∀ i j k, E i j = E i k → E' i j = E' i k) :
    Subalgebra.centralizer ℂ (influenceSet b T E r a) ≤
      Subalgebra.centralizer ℂ (influenceSet b T E' r a) := fun X hX ↦ by
  obtain ⟨h1, h2⟩ := mem_centralizer_influenceSet_iff.1 hX
  exact mem_centralizer_influenceSet h1 fun i hi k j hj ↦
    hE i j k (eq_of_commute_diagonalFlow (h2 i hi) hj)

/-- An operator in the commutant of the influence set of `a` commutes with the bounded energies that
`a` changes. -/
theorem commute_extendL2_of_mem_centralizer
    (hX : X ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a)) {i : I} (hi : a ∈ r i) {B : ℝ}
    (hB : ∀ k, |E i k| ≤ B) : Commute (extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ))) X := by
  have h1 := (mem_centralizer_influenceSet_iff.1 hX).2 i hi
  have hb : IsL2Bounded b (diagonalEnd b fun k ↦ (E i k : ℂ)) |B| :=
    isL2Bounded_diagonalEnd (abs_nonneg _) fun k ↦ by
      rw [Complex.norm_real]; exact (hB k).trans (le_abs_self _)
  exact ((isMultiplication_extendL2 (diagonalEnd_basis _) hb).commute_of_apply_ne_zero (b := b)
    fun k j hj ↦ eq_of_commute_diagonalFlow h1 hj)

end InfluenceSet

/-! ### The influences of the terms within some steps -/

section Near

variable {τ A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

/-- The union of the sets `S_b` of the terms `b` within `p` steps of the term `a`. -/
def nearSet (rel : τ → τ → Prop) (S : τ → Set A) (p : ℕ) (a : τ) : Set A :=
  {X | ∃ a', Near rel p a a' ∧ X ∈ S a'}

variable {rel : τ → τ → Prop} {S : τ → Set A} {p : ℕ} {a : τ}

open scoped Classical in
/-- The sum of the weights `ω_b` of the terms `b` within `p` steps of the term `a`. -/
def nearWeight [Fintype τ] (rel : τ → τ → Prop) (ω : τ → ℝ) (p : ℕ) (a : τ) : ℝ :=
  ∑ a' with Near rel p a a', ω a'

omit [NormedRing A] [NormedAlgebra ℂ A] in
theorem nearWeight_nonneg [Fintype τ] {ω : τ → ℝ} (hω : ∀ a, 0 ≤ ω a) (p : ℕ) (a : τ) :
    0 ≤ nearWeight rel ω p a := Finset.sum_nonneg fun _ _ ↦ hω _

theorem mem_centralizer_nearSet {C : A} : C ∈ Subalgebra.centralizer ℂ (nearSet rel S p a) ↔
    ∀ a', Near rel p a a' → C ∈ Subalgebra.centralizer ℂ (S a') := by
  simp only [Subalgebra.mem_centralizer_iff, nearSet, Set.mem_ofPred_eq]
  exact ⟨fun h a' ha' X hX ↦ h X ⟨a', ha', hX⟩, fun h X ⟨a', ha', hX⟩ ↦ h a' ha' X hX⟩

/-- **The influence of the terms within some steps.** Let `O` commute with the sets `S_b` of the
terms `b ∉ S₀` and let `ω_b ≥ 1` for the terms of `S₀`. The distance of `O` from the commutant of
the union of the sets of the terms within `p` steps of `a` is at most `‖O‖ ∑_b ω_b` with the sum
over these terms. -/
theorem commutantDist_nearSet_le [Fintype τ] {ω : τ → ℝ} (hω : ∀ a, 0 ≤ ω a)
    {S₀ : Set τ} (h1 : ∀ a ∈ S₀, 1 ≤ ω a) {O : A}
    (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (S a)) (p : ℕ) (a : τ) :
    commutantDist (nearSet rel S p a) O ≤ ‖O‖ * nearWeight rel ω p a := by
  classical
  by_cases h : ∃ a', Near rel p a a' ∧ a' ∈ S₀
  · obtain ⟨a', ha', h2⟩ := h
    refine (commutantDist_le_norm _ _).trans (le_mul_of_one_le_right (norm_nonneg _) ?_)
    exact (h1 a' h2).trans (Finset.single_le_sum (fun b _ ↦ hω b)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha'⟩))
  · push Not at h
    rw [commutantDist_eq_zero (mem_centralizer_nearSet.2 fun a' ha' ↦ hO a' (h a' ha'))]
    exact mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun b _ ↦ hω b)

end Near

/-! ### The error in a local observable -/

namespace WeightedSteps

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M} {I τ : Type*}
  {T : τ → Module.End ℂ M} {c : τ → ℝ} {E w : I → κ → ℝ} {η : I → ℝ} {r : I → Finset τ}
  {rel : τ → τ → Prop} (h : WeightedSteps b T c E w η r rel)
include h

/-- The commutators with a bounded energy preserve the commutants of the influence sets. -/
private theorem lie_energy_mem (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B) (i : I) (a : τ)
    {C : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hC : C ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a)) :
    ⁅extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ)), C⁆ ∈
      Subalgebra.centralizer ℂ (influenceSet b T E r a) := by
  obtain ⟨B, hB⟩ := hEb i
  by_cases ha : a ∈ r i
  · rw [(commute_extendL2_of_mem_centralizer hC ha hB).lie_eq]
    exact zero_mem _
  · exact lie_mem_centralizer (diagonalEnd_mem_centralizer_influenceSet (abs_nonneg B)
      (fun k ↦ (hB k).trans (le_abs_self B)) (h.bounded a)
      fun k j hj ↦ (h.eq_of_notMem i a ha k j hj).1) hC

/-- The commutators with an unrelated term preserve the commutant of the influence set. -/
private theorem lie_term_mem {a a' : τ} (ha : ¬rel a a') {C : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hC : C ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a)) :
    ⁅extendL2 b (T a'), C⁆ ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a) := by
  refine lie_mem_centralizer (mem_centralizer_influenceSet ?_ fun i hi k j hj ↦ ?_) hC
  · change _ * _ = _ * _
    rw [← extendL2_mul (h.nonneg _) (h.bounded _) (h.bounded _),
      ← extendL2_mul (h.nonneg _) (h.bounded _) (h.bounded _), (h.commute a a' ha).eq]
  · rw [extendL2_toL2 (h.bounded a'), toL2_apply] at hj
    exact (h.eq_of_notMem i a' (h.notMem a a' ha i hi) k j hj).1

variable [Fintype τ] [DecidableRel rel] {ω : τ → ℝ} {J : ℝ}

/-- **The propagation of the influences** under the evolution of a sum of energies and terms. -/
private theorem commutantDist_flow_le (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B) (hω : ∀ a, 0 ≤ ω a)
    (hJ : 0 ≤ J) (hJω : ∀ a, ∑ a' with rel a a', c a' * ω a' ≤ J * ω a) (sD : Finset I)
    (sT : Finset τ) (p : ℕ) {K : ℝ} (hK : 0 ≤ K) {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hO : ∀ a, commutantDist (influenceSet b T E r a) O ≤ K * ω a ∧
      commutantDist (nearSet rel (influenceSet b T E r) p a) O ≤
        K * nearWeight rel ω p a) (t : ℝ) (a : τ) :
    commutantDist (influenceSet b T E r a)
        (flow (∑ i ∈ sD, extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ)) +
          ∑ a ∈ sT, extendL2 b (T a)) t O) ≤ K * Real.exp (|t| * (2 * J)) * ω a ∧
      commutantDist (nearSet rel (influenceSet b T E r) p a)
        (flow (∑ i ∈ sD, extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ)) +
          ∑ a ∈ sT, extendL2 b (T a)) t O) ≤
            K * Real.exp (|t| * (2 * J)) * nearWeight rel ω p a := by
  classical
  set n := ∑ i ∈ sD, extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ)) with hn
  let T' : τ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun a ↦ if a ∈ sT then extendL2 b (T a) else 0
  have hT' : ∑ a ∈ sT, extendL2 b (T a) = ∑ a, T' a := by
    simp only [T', Finset.sum_ite_mem, Finset.univ_inter]
  have hD : ∀ i, IsSelfAdjoint (extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ))) := fun i ↦ by
    obtain ⟨B, hB⟩ := hEb i
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (isSymmetric_extendL2
      (isL2Bounded_diagonalEnd (abs_nonneg B) fun k ↦ by
        rw [Complex.norm_real]; exact (hB k).trans (le_abs_self _)) (basisInner_diagonalEnd _))
  have hns : IsSelfAdjoint n := isSelfAdjoint_sum_clm fun i _ ↦ hD i
  have hnC : ∀ a, ∀ C ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a),
      ⁅n, C⁆ ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a) := fun a C hC ↦ by
    have h1 : ⁅n, C⁆ = ∑ i ∈ sD, ⁅extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ)), C⁆ := by
      simp only [hn, Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [h1]
    exact Subalgebra.sum_mem _ fun i _ ↦ h.lie_energy_mem hEb i a hC
  have hT'C : ∀ a a', ¬rel a a' → ∀ C ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a),
      ⁅T' a', C⁆ ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a) := fun a a' ha C hC ↦ by
    by_cases h1 : a' ∈ sT
    · simpa only [T', ite_eq_left h1] using h.lie_term_mem ha hC
    · simp only [T', ite_eq_right h1, Ring.lie_def, zero_mul, mul_zero, sub_zero]
      exact zero_mem _
  have hcω : ∀ a, 0 ≤ c a * ω a := fun a ↦ mul_nonneg (h.nonneg a) (hω a)
  have key : ∀ (R : Set (ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ))) (rel' : Finset τ) (ω' : ℝ),
      (∀ C ∈ Subalgebra.centralizer ℂ R, ⁅n, C⁆ ∈ Subalgebra.centralizer ℂ R) →
      (∀ a' ∉ rel', ∀ C ∈ Subalgebra.centralizer ℂ R, ⁅T' a', C⁆ ∈ Subalgebra.centralizer ℂ R) →
      0 ≤ ω' → ∑ a' ∈ rel', c a' * ω a' ≤ J * ω' → commutantDist R O ≤ K * ω' →
      commutantDist R (flow (n + ∑ a ∈ sT, extendL2 b (T a)) t O) ≤
        K * Real.exp (|t| * (2 * J)) * ω' := fun R rel' ω' h1 h2 h3 h4 h5 ↦ by
    rw [hT', mul_comm |t|]
    refine commutantDist_flow_add_le (S := influenceSet b T E r) (T := T') (c := c)
      (rel := fun a ↦ {a' | rel a a'}) hns (fun a ↦ ?_) (fun a ↦ ?_) (fun a C hC ↦ ?_) hnC
      (fun a a' ha ↦ hT'C a a' (by simpa using ha)) hω hJ hK hJω (fun a ↦ (hO a).1) h1 h2 h3 h4 h5 t
    · by_cases h6 : a ∈ sT
      · simp only [T', ite_eq_left h6]
        exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
          (isSymmetric_extendL2 (h.bounded a) (h.symm a))
      · simp only [T', ite_eq_right h6]
        exact IsSelfAdjoint.zero _
    · by_cases h6 : a ∈ sT
      · simpa only [T', ite_eq_left h6] using norm_extendL2_le (h.nonneg a) (h.bounded a)
      · simpa only [T', ite_eq_right h6, norm_zero] using h.nonneg a
    · by_cases h6 : a ∈ sT
      · simpa only [T', ite_eq_left h6] using (mem_centralizer_influenceSet_iff.1 hC).1
      · simpa only [T', ite_eq_right h6] using Commute.zero_left C
  refine ⟨key _ {a' | rel a a'} _ (hnC a) (fun a' ha ↦ hT'C a a' (by simpa using ha)) (hω a)
    (hJω a) (hO a).1, key _ {a' | ∃ a₁, Near rel p a a₁ ∧ rel a₁ a'} _ (fun C hC ↦ ?_)
      (fun a' ha C hC ↦ ?_) (nearWeight_nonneg hω p a) ?_ (hO a).2⟩
  · rw [mem_centralizer_nearSet] at hC ⊢
    exact fun a' ha' ↦ hnC a' C (hC a' ha')
  · rw [mem_centralizer_nearSet] at hC ⊢
    refine fun a₁ ha₁ ↦ hT'C a₁ a' (fun h1 ↦ ha ?_) C (hC a₁ ha₁)
    simpa using ⟨a₁, ha₁, h1⟩
  · calc ∑ a' with ∃ a₁, Near rel p a a₁ ∧ rel a₁ a', c a' * ω a'
        ≤ ∑ a₁ with Near rel p a a₁, ∑ a' with rel a₁ a', c a' * ω a' := by
          rw [Finset.sum_comm' (t' := Finset.univ)
            (s' := fun a' ↦ {a₁ | Near rel p a a₁ ∧ rel a₁ a'}) (by simp), Finset.sum_filter]
          refine Finset.sum_le_sum fun a' _ ↦ ?_
          split_ifs with h1
          · obtain ⟨a₁, h2⟩ := h1
            exact Finset.single_le_sum (f := fun _ ↦ c a' * ω a') (fun _ _ ↦ hcω a')
              (Finset.mem_filter.2 ⟨Finset.mem_univ a₁, h2⟩)
          · exact Finset.sum_nonneg fun _ _ ↦ hcω a'
      _ ≤ ∑ a₁ with Near rel p a a₁, J * ω a₁ := Finset.sum_le_sum fun a₁ _ ↦ hJω a₁
      _ = _ := (Finset.mul_sum _ _ _).symm

/-! ### The error for bounded energies -/

omit [Fintype τ] [DecidableRel rel] in
/-- **A bracket near the term `a` in a state**: its commutator with an observable is bounded by the
moments of the state and by the influence of the terms near `a`. -/
private theorem norm_inner_lie_eval_le [∀ a i, Decidable (a ∈ r i)]
    (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B) {ε : ℝ} (hε : 0 ≤ ε)
    (hwε : ∀ i k, η i ≤ ε * w i k) {p : ℕ} (hp1 : 1 ≤ p) (hp : (1 + ε) ^ p ≤ 2) {μ : I → ℝ}
    (hμ : ∀ i, 0 < μ i) {z : ℓ²(κ, ℂ)} {C D : ℝ} (hz : ‖z‖ ≤ C)
    (hm : ∀ i, (r i).Nonempty → MulNormLE (fun k ↦ w i k ^ p)
      (Real.exp 1 * (μ i ^ p * C)) z) {d : τ → I → ℝ} (hd0 : ∀ a i, 0 ≤ d a i) {a : τ}
    {e : ProductFormula.Bracket τ I} (hea : ∀ a' ∈ e.letters, Near rel p a a')
    (hd : ∀ a' ∈ e.letters, ∀ i, d a' i = if a' ∈ r i then 3 * μ i else 0)
    (he : e.word.length ≤ p) {X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hX : commutantDist (nearSet rel (influenceSet b T E r) p a) X ≤ D) :
    ‖⟪z, ⁅e.eval (fun a ↦ (-Complex.I) • extendL2 b (T a)) fun i ↦
      (-Complex.I) • extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ)), X⁆ z⟫_ℂ‖ ≤
        2 * (C * (Real.exp 1 * C)) * D * e.bound (fun a ↦ 2 * c a) d := by
  have hC : 0 ≤ C := (norm_nonneg z).trans hz
  have h5 := h.norm_eval_apply_le hEb hε hwε hp1 hp hμ (z := z) (C := Real.exp 1 * C)
    (hz.trans (le_mul_of_one_le_left hC (Real.one_le_exp zero_le_one)))
    (fun i hi ↦ (hm i hi).mono (le_of_eq (by ring))) hd0 e he hd
  have hB0 := ProductFormula.Bracket.bound_nonneg (c := fun a ↦ 2 * c a)
    (fun a ↦ mul_nonneg zero_le_two (h.nonneg a)) hd0 e
  have h6 := norm_inner_lie_le (S := nearSet rel (influenceSet b T E r) p a)
    (star_eval (h := fun a ↦ (-Complex.I) • extendL2 b (T a))
      (D := fun i ↦ (-Complex.I) • extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ)))
      (fun a ↦ star_neg_I_smul (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
        (isSymmetric_extendL2 (h.bounded a) (h.symm a))))
      (fun i ↦ by
        obtain ⟨B, hB⟩ := hEb i
        exact star_neg_I_smul (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
          (isSymmetric_extendL2 (isL2Bounded_diagonalEnd (abs_nonneg B) fun k ↦ by
            rw [Complex.norm_real]; exact (hB k).trans (le_abs_self _))
          (basisInner_diagonalEnd _)))) e)
    (fun C hC ↦ commute_eval_of_letters fun a' ha' u ↦ ?_) X z
  · refine h6.trans ?_
    have h8 := commutantDist_nonneg (nearSet rel (influenceSet b T E r) p a) X
    calc _ ≤ 2 * (C * (Real.exp 1 * C * e.bound (fun a ↦ 2 * c a) d)) * D := by gcongr
      _ = _ := by ring
  · have hC' := mem_centralizer_nearSet.1 hC a' (hea a' ha')
    by_cases hu : ∃ i ∈ u, a' ∉ r i
    · rw [h.adWord_eq_zero hEb a' u hu]
      exact Commute.zero_right _
    push Not at hu
    refine commute_adWord ((mem_centralizer_influenceSet_iff.1 hC').1.symm.smul_right _)
      fun i hi ↦ ?_
    obtain ⟨B, hB⟩ := hEb i
    exact (commute_extendL2_of_mem_centralizer hC' (hu i hi) hB).symm.smul_right _

variable {K : Type*} [Fintype K] [DecidableEq K] (grpD : I → K) (grp : τ → K) [Fintype I]
  [∀ a i, Decidable (a ∈ r i)] {g χ ε γ : ℝ} {μ : I → ℝ} {δ : τ → ℝ} {l : List (ℝ × K)} {p : ℕ}

omit [DecidableRel rel] [∀ a i, Decidable (a ∈ r i)] [Fintype K] in
private theorem extendL2_part (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B) (k : K) :
    extendL2 b (part b T E grpD grp k) =
      ∑ i with grpD i = k, extendL2 b (diagonalEnd b fun j ↦ (E i j : ℂ)) +
        ∑ a with grp a = k, extendL2 b (T a) := by
  rw [(h.isL2Bounded_part grpD grp hEb k).2.2, Finset.sum_filter, Fintype.sum_sum_type, add_comm,
    Finset.sum_filter, Finset.sum_filter]
  rfl

omit [Fintype τ] [∀ a i, Decidable (a ∈ r i)] [Fintype I] [DecidableRel rel] in
open scoped Classical in
/-- **The terms in a set `R`**: the terms outside `R` are replaced by zero. -/
theorem restrict (R : Finset τ) : WeightedSteps b (fun a ↦ if a ∈ R then T a else 0)
    (fun a ↦ if a ∈ R then c a else 0) E w η (fun i ↦ (r i).filter (· ∈ R)) rel := by
  have h0 : ∀ a k j, b.repr ((if a ∈ R then T a else 0) (b k)) j ≠ 0 →
      a ∈ R ∧ b.repr (T a (b k)) j ≠ 0 := fun a k j hj ↦ by
    split_ifs at hj with ha
    · exact ⟨ha, hj⟩
    · simp at hj
  refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a x y ↦ ?_, h.pos, h.two_mul_le,
    fun i a k j hj ↦ h.step i a k j (h0 a k j hj).2,
    fun i a k j hj ↦ h.weight_step i a k j (h0 a k j hj).2, fun i a ha k j hj ↦ ?_,
    fun a a' ha ↦ ?_, fun a a' ha i hi hi' ↦ ?_⟩
  · split_ifs
    exacts [h.nonneg a, le_rfl]
  · split_ifs
    exacts [h.bounded a, isL2Bounded_zero]
  · split_ifs
    · exact h.symm a x y
    · simp
  · obtain ⟨h1, h2⟩ := h0 a k j hj
    exact h.eq_of_notMem i a (fun h3 ↦ ha (Finset.mem_filter.2 ⟨h3, h1⟩)) k j h2
  · split_ifs
    exacts [h.commute a a' ha, Commute.zero_right _, Commute.zero_left _, Commute.zero_left _]
  · exact h.notMem a a' ha i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi').1

omit [DecidableRel rel] [Fintype K] in
/-- The growth of the moments under the evolution of a sum of energies and terms. -/
private theorem mulNormLE_exp_part (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B) (hε : 0 ≤ ε)
    (hwε : ∀ i k, η i ≤ ε * w i k) (k : K) (i : I) {β : ℝ}
    (hβ : ((1 + ε) ^ p - 1) * ∑ a ∈ {a | grp a = k} with a ∈ r i, c a ≤ β) (s : ℝ)
    {z : ℓ²(κ, ℂ)} {C : ℝ} (hz : MulNormLE (fun k ↦ w i k ^ p) C z) :
    MulNormLE (fun k ↦ w i k ^ p) (C * Real.exp (|s| * β))
      (exp (s • (-Complex.I) • extendL2 b (part b T E grpD grp k)) z) := by
  obtain ⟨⟨a, ha, hAb⟩, hsa, -⟩ := h.isL2Bounded_part grpD grp hEb k
  have hη := h.pos i
  have hq0 : 0 ≤ (1 + ε) ^ p - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
  refine (hz.exp (δ := (2 * η i) ^ p) (by positivity)
    (fun k ↦ pow_le_pow_left₀ (by positivity) (h.two_mul_le i k) p) ha hAb hsa
    (mul_nonneg hq0 (Finset.sum_nonneg fun a _ ↦ h.nonneg a))
    (h.isL2Bounded_conj_part hε hwε {i | grpD i = k} {a | grp a = k} i p) s).mono ?_
  have := hz.nonneg
  gcongr

omit h [Fintype τ] [DecidableRel rel] [∀ a i, Decidable (a ∈ r i)] [Fintype I] in
open scoped Classical in
/-- The influence of the terms of `R` near `a` is at most the influence of all terms near `a`. -/
private theorem commutantDist_nearSet_restrict_le (R : Finset τ) (p : ℕ) (a : τ)
    (X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) :
    commutantDist (nearSet rel (influenceSet b (fun a ↦ if a ∈ R then T a else 0) E
      fun i ↦ (r i).filter (· ∈ R)) p a) X ≤
        commutantDist (nearSet rel (influenceSet b T E r) p a) X := by
  rw [← one_mul (commutantDist (nearSet rel (influenceSet b T E r) p a) X)]
  refine le_mul_commutantDist zero_le_one fun C hC ↦ ?_
  rw [one_mul]
  refine commutantDist_le (mem_centralizer_nearSet.2 fun a' ha' ↦ ?_)
  obtain ⟨h1, h2⟩ := mem_centralizer_influenceSet_iff.1 (mem_centralizer_nearSet.1 hC a' ha')
  refine mem_centralizer_influenceSet_iff.2 ⟨?_, fun i hi ↦ h2 i (Finset.mem_filter.1 hi).1⟩
  by_cases h3 : a' ∈ R
  · simpa only [ite_eq_left h3] using h1
  · simp only [ite_eq_right h3, extendL2_zero_end]
    exact Commute.zero_left _

open scoped Classical in
/-- **The error in a local observable, for bounded energies**, with constants that do not contain
the bounds of the energies. -/
private theorem norm_inner_pow_sub_exp_le (hEb : ∀ i, ∃ B, ∀ k, |E i k| ≤ B)
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ) (hε : 0 ≤ ε)
    (hwε : ∀ i k, η i ≤ ε * w i k) (hp1 : 1 ≤ p) (hp : (1 + ε) ^ p ≤ 2) (hμ : ∀ i, 0 < μ i)
    (R : Finset τ) (hδ : ∀ a ∈ R, ∀ a' ∈ R, Near rel p a a' → ∑ i with a' ∈ r i, 3 * μ i ≤ δ a)
    (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ),
      IsOrder (productFormula A l) (∑ k, A k) p) {t : ℝ}
    (ht : γ * |t| * (((1 + ε) ^ p - 1) * χ) ≤ 1) {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, (∃ a ∈ R, a ∈ r i) → MulNormLE (fun k ↦ w i k ^ p) (μ i ^ p * ‖x‖) x)
    (hω : ∀ a, 0 ≤ ω a) (hJ : 0 ≤ J) (hJω : ∀ a, ∑ a' with rel a a', c a' * ω a' ≤ J * ω a)
    {S₀ : Set τ} (hω1 : ∀ a ∈ S₀, 1 ≤ ω a) {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a)) {T' : ℝ}
    (hT' : |t| + Fintype.card K * γ * |t| / N ≤ T') :
    ‖⟪(productFormula (fun k ↦ (-Complex.I) • extendL2 b (part b T E grpD grp k)) l (t / N) ^ N) x,
        O ((productFormula (fun k ↦ (-Complex.I) • extendL2 b (part b T E grpD grp k)) l
          (t / N) ^ N) x)⟫_ℂ -
      ⟪exp ((-Complex.I * t) • ∑ k, extendL2 b (part b T E grpD grp k)) x,
        O (exp ((-Complex.I * t) • ∑ k, extendL2 b (part b T E grpD grp k)) x)⟫_ℂ‖ ≤
      γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) * (p ! * ∑ a ∈ R,
        2 * (‖x‖ * (Real.exp 1 * ‖x‖)) *
          (‖O‖ * min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a)) *
          (2 * c a * (2 * (2 * g + δ a)) ^ p)) +
      (1 + γ) * |t| * (∑ a with a ∉ R, 2 * c a *
        (‖O‖ * min 1 (Real.exp (2 * J * T') * ω a))) * ‖x‖ ^ 2 := by
  have hq0 : 0 ≤ (1 + ε) ^ p - 1 := sub_nonneg.2 (one_le_pow₀ (by linarith))
  have hδ0 : ∀ a ∈ R, 0 ≤ δ a := fun a ha ↦
    (Finset.sum_nonneg fun i _ ↦ by have := hμ i; positivity).trans
      (hδ a ha a ha (near_self rel p a))
  set T₁ : τ → Module.End ℂ M := fun a ↦ if a ∈ R then T a else 0 with hT₁
  set c₁ : τ → ℝ := fun a ↦ if a ∈ R then c a else 0 with hc₁
  set r₁ : I → Finset τ := fun i ↦ (r i).filter (· ∈ R) with hr₁
  have h' : WeightedSteps b T₁ c₁ E w η r₁ rel := h.restrict R
  have hc₁0 : ∀ a, 0 ≤ c₁ a := h'.nonneg
  have hc₁c : ∀ a, c₁ a ≤ c a := fun a ↦ by
    simp only [hc₁]
    split_ifs
    exacts [le_rfl, h.nonneg a]
  have hW0 : ∀ a, 0 ≤ min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) := fun a ↦
    le_min zero_le_one (mul_nonneg (Real.exp_pos _).le (nearWeight_nonneg hω p a))
  -- the parts, and their sums as a single part
  have hsum : ∀ {T : τ → Module.End ℂ M} {c : τ → ℝ} {r : I → Finset τ}
      (_ : WeightedSteps b T c E w η r rel), ∑ k, extendL2 b (part b T E grpD grp k) =
        extendL2 b (part b T E (fun _ ↦ ()) (fun _ ↦ ()) ()) := by
    intro T c r h
    rw [(h.isL2Bounded_part (fun _ ↦ ()) (fun _ ↦ ()) hEb ()).2.2,
      Finset.sum_congr rfl fun k _ ↦ (h.isL2Bounded_part grpD grp hEb k).2.2,
      Finset.sum_fiberwise]
    exact (Finset.sum_congr (Finset.filter_true_of_mem fun y _ ↦ by rcases y <;> rfl)
      fun _ _ ↦ rfl).symm
  have hβsum : ∀ i, ∑ k, ((1 + ε) ^ p - 1) * ∑ a ∈ {a | grp a = k} with a ∈ r i, c a =
      ((1 + ε) ^ p - 1) * ∑ a ∈ r i, c a := fun i ↦ by
    rw [← Finset.mul_sum]
    have h1 : ∀ k, ∑ a ∈ {a | grp a = k} with a ∈ r i, c a =
        ∑ a ∈ r i with grp a = k, c a := fun k ↦
      Finset.sum_congr (by ext a; simp [and_comm]) fun _ _ ↦ rfl
    rw [Finset.sum_congr rfl fun k _ ↦ h1 k, Finset.sum_fiberwise]
  have hβ₁ : ∀ (s : Finset τ) i, ∑ a ∈ s with a ∈ r₁ i, c₁ a ≤ ∑ a ∈ s with a ∈ r i, c a :=
    fun s i ↦ (Finset.sum_le_sum fun a _ ↦ hc₁c a).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun a ha ↦ by
        simp only [hr₁, Finset.mem_filter] at ha ⊢
        exact ⟨ha.1, ha.2.1⟩) fun a _ _ ↦ h.nonneg a)
  -- the restricted parts as sums of terms of the full Hamiltonian
  have hpart₁ : ∀ {K' : Type _} [DecidableEq K'] (fD : I → K') (f : τ → K') (k : K'),
      extendL2 b (part b T₁ E fD f k) =
        ∑ i with fD i = k, extendL2 b (diagonalEnd b fun j ↦ (E i j : ℂ)) +
          ∑ a ∈ R with f a = k, extendL2 b (T a) := by
    intro K' _ fD f k
    rw [h'.extendL2_part fD f hEb k, Finset.sum_filter _ (fun a ↦ extendL2 b (T₁ a)),
      Finset.sum_filter _ (fun a ↦ extendL2 b (T a)),
      ← Finset.sum_subset (Finset.subset_univ R) fun a _ ha ↦ by
        simp [hT₁, ha, extendL2_zero_end]]
    refine congrArg _ (Finset.sum_congr rfl fun a ha ↦ ?_)
    simp only [hT₁, ite_eq_left ha]
  -- the growth of the influences
  have hinf : ∀ (sD : Finset I) (sT : Finset τ) (s : ℝ) (X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (C : ℝ),
      (0 ≤ C ∧ ∀ a, commutantDist (influenceSet b T E r a) X ≤ C * ω a ∧
        commutantDist (nearSet rel (influenceSet b T E r) p a) X ≤ C * nearWeight rel ω p a) →
      (0 ≤ C * Real.exp (|s| * (2 * J)) ∧ ∀ a, commutantDist (influenceSet b T E r a)
        (flow (∑ i ∈ sD, extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ)) +
          ∑ a ∈ sT, extendL2 b (T a)) s X) ≤ C * Real.exp (|s| * (2 * J)) * ω a ∧
        commutantDist (nearSet rel (influenceSet b T E r) p a)
        (flow (∑ i ∈ sD, extendL2 b (diagonalEnd b fun k ↦ (E i k : ℂ)) +
          ∑ a ∈ sT, extendL2 b (T a)) s X) ≤
            C * Real.exp (|s| * (2 * J)) * nearWeight rel ω p a) :=
    fun sD sT s X C hX ↦ ⟨mul_nonneg hX.1 (Real.exp_pos _).le,
      h.commutantDist_flow_le hEb hω hJ hJω sD sT p hX.1 hX.2 s⟩
  -- the terms outside `R`
  have hρ : ∀ (k : K) (X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)), ‖X‖ ≤ ‖O‖ →
      (∀ a, commutantDist (influenceSet b T E r a) X ≤ ‖O‖ * Real.exp (2 * J * T') * ω a) →
      ‖⁅extendL2 b (part b T₁ E grpD grp k) - extendL2 b (part b T E grpD grp k), X⁆‖ ≤
        ∑ a ∈ {a | a ∉ R} with grp a = k, 2 * c a *
          (‖O‖ * min 1 (Real.exp (2 * J * T') * ω a)) := by
    intro k X hX hXω
    have h1 : extendL2 b (part b T₁ E grpD grp k) - extendL2 b (part b T E grpD grp k) =
        -∑ a ∈ {a | a ∉ R} with grp a = k, extendL2 b (T a) := by
      rw [hpart₁, h.extendL2_part grpD grp hEb k, add_sub_add_left_eq_sub,
        sum_filter_sub_sum_filter]
    rw [h1, neg_sum_lie, norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    refine (norm_lie_le_commutantDist (S := influenceSet b T E r a) fun C hC ↦
      (mem_centralizer_influenceSet_iff.1 hC).1).trans ?_
    have h3 := norm_extendL2_le (h.nonneg a) (h.bounded a)
    have h4 := commutantDist_nonneg (influenceSet b T E r a) X
    have h5 := h.nonneg a
    have h6 : commutantDist (influenceSet b T E r a) X ≤
        ‖O‖ * min 1 (Real.exp (2 * J * T') * ω a) := by
      rw [mul_min_of_nonneg _ _ (norm_nonneg O), mul_one, ← mul_assoc]
      exact le_min ((commutantDist_le_norm _ _).trans hX) (hXω a)
    gcongr
  have hρsum : ∑ k, ∑ a ∈ {a | a ∉ R} with grp a = k, 2 * c a *
      (‖O‖ * min 1 (Real.exp (2 * J * T') * ω a)) = ∑ a with a ∉ R, 2 * c a *
        (‖O‖ * min 1 (Real.exp (2 * J * T') * ω a)) := Finset.sum_fiberwise _ _ _
  rw [← hρsum]
  refine norm_inner_productFormula_pow_sub_exp_le_of_growth (J := {i // (r₁ i).Nonempty})
    (H' := fun k ↦ extendL2 b (part b T₁ E grpD grp k))
    (h := Sum.elim (fun a ↦ extendL2 b (T₁ a)) fun i ↦
      extendL2 b (diagonalEnd b fun j ↦ (E i j : ℂ))) (grp := Sum.elim grp grpD)
    (Φ := fun i z C ↦ MulNormLE (fun k ↦ w i k ^ p) C z)
    (β := fun i k ↦ ((1 + ε) ^ p - 1) * ∑ a ∈ {a | grp a = k} with a ∈ r i, c a)
    (C := fun i ↦ μ i ^ p * ‖x‖)
    (Ψ := fun X C ↦ 0 ≤ C ∧ ∀ a, commutantDist (influenceSet b T E r a) X ≤ C * ω a ∧
        commutantDist (nearSet rel (influenceSet b T E r) p a) X ≤ C * nearWeight rel ω p a)
    (v := 2 * J) (c₀ := ‖O‖) hp1
    (fun k ↦ (h.isL2Bounded_part grpD grp hEb k).2.1)
    (fun k ↦ (h'.isL2Bounded_part grpD grp hEb k).2.1)
    (fun k ↦ (h'.isL2Bounded_part grpD grp hEb k).2.2) hS hγ hl
    (fun i k ↦ mul_nonneg hq0 (Finset.sum_nonneg fun a _ ↦ h.nonneg a))
    (fun i z C C' hC h ↦ h.mono hC)
    (fun i k s z C hz ↦ h.mulNormLE_exp_part grpD grp hEb hε hwε k i le_rfl s hz)
    (fun i k s z C hz ↦ h'.mulNormLE_exp_part grpD grp hEb hε hwε k i
      (mul_le_mul_of_nonneg_left (hβ₁ _ i) hq0) s hz)
    (fun i s z C hz ↦ ?_) (fun i ↦ ?_) hN
    (fun i ↦ mul_nonneg (pow_nonneg (hμ i).le p) (norm_nonneg x)) (fun i ↦ hx i ?_)
    (by positivity) (fun X C C' hC hX ↦ ⟨hX.1.trans hC, fun a ↦
      ⟨(hX.2 a).1.trans (mul_le_mul_of_nonneg_right hC (hω a)),
        (hX.2 a).2.trans (mul_le_mul_of_nonneg_right hC (nearWeight_nonneg hω p a))⟩⟩)
    (fun k s X C hX ↦ ?_) (fun k s X C hX ↦ ?_) (fun s X C hX ↦ ?_) (norm_nonneg O)
    ⟨norm_nonneg O, fun a ↦ ⟨commutantDist_le_mul_weight hω hω1 hO a,
      commutantDist_nearSet_le hω hω1 hO p a⟩⟩ hT' (fun k X hX hXω ↦ hρ k X hX fun a ↦
        (hXω.2 a).1) fun ν hν ↦ ?_
  · rw [hsum h', hβsum]
    refine h'.mulNormLE_exp_part (fun _ ↦ ()) (fun _ ↦ ()) hEb hε hwε () i
      (mul_le_mul_of_nonneg_left ((hβ₁ _ i).trans (le_of_eq ?_)) hq0) s hz
    exact Finset.sum_congr (by ext a; simp) fun _ _ ↦ rfl
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (zero_le_one.trans hγ)
      (abs_nonneg t))) ht
    rw [hβsum]
    exact mul_le_mul_of_nonneg_left (hχ i) hq0
  · obtain ⟨a, ha⟩ := i.property
    exact ⟨a, (Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 ha).1⟩
  · rw [h.extendL2_part grpD grp hEb k]
    exact hinf _ _ s X C hX
  · rw [hpart₁]
    exact hinf _ _ s X C hX
  · rw [hsum h, h.extendL2_part _ _ hEb ()]
    exact hinf _ _ s X C hX
  · -- the nested commutators
    have hδ' : ∀ a a', Near rel p a a' → ∑ i with a' ∈ r₁ i, 3 * μ i ≤
        if a ∈ R then δ a else ∑ i, 3 * μ i := fun a a' ha ↦ by
      have h1 : ∀ i, 0 ≤ 3 * μ i := fun i ↦ by have := hμ i; positivity
      split_ifs with h2
      · by_cases h3 : a' ∈ R
        · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_)
            fun i _ _ ↦ h1 i) (hδ a h2 a' h3 ha)
          simp only [hr₁, Finset.mem_filter] at hi ⊢
          exact ⟨hi.1, hi.2.1⟩
        · rw [Finset.sum_eq_zero fun i hi ↦ absurd (Finset.mem_filter.1
            (Finset.mem_filter.1 hi).2).2 h3]
          exact hδ0 a h2
      · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ ↦ h1 i
    refine (h'.sum_nestedNorm_le (ν := ν) (g := g)
      (m := fun a ↦ 2 * (‖x‖ * (Real.exp 1 * ‖x‖)) *
        (‖O‖ * min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a))) hEb
      (fun a ↦ (Finset.sum_le_sum fun a _ ↦ hc₁c a).trans (hg a)) hp1 hμ hδ'
      (fun a ↦ mul_nonneg (by positivity) (mul_nonneg (norm_nonneg O) (hW0 a)))
      fun a e d hd0 hd he ↦ hν _ _ fun z X hz1 hz2 hX1 hX2 ↦ ?_).trans_eq ?_
    · refine h'.norm_inner_lie_eval_le hEb hε hwε hp1 hp hμ hz1 (fun i hi ↦ hz2 ⟨i, hi⟩) hd0
        (fun a' ha' ↦ (hd a' ha').1) (fun a' ha' ↦ (hd a' ha').2) he
        ((commutantDist_nearSet_restrict_le (T := T) R p a X).trans ?_)
      rw [mul_min_of_nonneg _ _ (norm_nonneg O), mul_one, ← mul_assoc]
      exact le_min ((commutantDist_le_norm _ _).trans hX1) (hX2.2 a).2
    · congr 1
      rw [← Finset.sum_subset (Finset.subset_univ R) fun a _ ha ↦ by simp [hc₁, ha]]
      exact Finset.sum_congr rfl fun a ha ↦ by simp only [hc₁, ite_eq_left ha]

/-! ### The error for unbounded energies -/

open scoped Classical in
/-- **The error of a product formula of any order in a local observable, with unbounded energies.**
Let `H = ∑_i E_i + ∑_a T_a` with real functions `E_i` of the configurations, bounded or not, and
bounded symmetric terms, as in `ManyBody.WeightedSteps`, let the energies and terms be grouped into
`n` parts with the unitary groups `W_k`, and let `𝒮` be a product formula of order `p ≥ 1` with
`∑_{j : k_j = k} |a_j| ≤ γ` for every part, `γ ≥ 1`, and let `γ |t| ((1 + ε)^p - 1) χ ≤ 1`.

Let `O` be a bounded observable that commutes with the influence sets of the terms outside `S₀`, and
let `ω` be nonnegative weights with `ω_a ≥ 1` on `S₀` and `∑_{b ~ a} c_b ω_b ≤ J ω_a`. Let
`|t| + n γ |t| / N ≤ T'`.

Let `R` be any set of terms, for example the terms in the light cone of `O`. Assume
`‖w_i^p x‖ ≤ μ_i^p ‖x‖` for the energies that are changed by a term of `R`, and
`∑_{i : b ∈ r_i} 3 μ_i ≤ δ_a` for the terms `b ∈ R` within `p` steps of the term `a ∈ R`. With
`Ω_a = ∑_b ω_b`, the sum over the terms within `p` steps of `a`,
`|⟨𝒮(t/N)^N x, O 𝒮(t/N)^N x⟩ - ⟨e^{-itH} x, O e^{-itH} x⟩| ≤ γ^{p+1}/(p+1) |t|^{p+1}/N^p
2 e ‖O‖ p! ∑_{a ∈ R} min (1, e^{2 J T'} Ω_a) 2 c_a (2 (2 g + δ_a))^p ‖x‖²
+ 2 (1 + γ) |t| ‖O‖ ∑_{a ∉ R} c_a min (1, e^{2 J T'} ω_a) ‖x‖²`.
There is no assumption on the moments of the other energies. For the set `R` of all terms the last
sum is zero. -/
theorem norm_inner_formula_pow_sub_le {D : I → Module.End ℂ M}
    (hD : ∀ i k, D i (b k) = (E i k : ℂ) • b k) {W : K → UnitaryFlow ℓ²(κ, ℂ)}
    {U : UnitaryFlow ℓ²(κ, ℂ)} (hW : ∀ k, IsGeneratedBy b (W k)
      (∑ i with grpD i = k, D i + ∑ a with grp a = k, T a))
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a))
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hχ : ∀ i, ∑ a ∈ r i, c a ≤ χ) (hε : 0 ≤ ε)
    (hwε : ∀ i k, η i ≤ ε * w i k) (hp1 : 1 ≤ p) (hp : (1 + ε) ^ p ≤ 2) (hμ : ∀ i, 0 < μ i)
    (R : Finset τ) (hδ : ∀ a ∈ R, ∀ a' ∈ R, Near rel p a a' → ∑ i with a' ∈ r i, 3 * μ i ≤ δ a)
    (hγ : 1 ≤ γ) (hl : ∀ k, weight l k ≤ γ) (hS : ∀ A : K → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ),
      IsOrder (productFormula A l) (∑ k, A k) p) {t : ℝ}
    (ht : γ * |t| * (((1 + ε) ^ p - 1) * χ) ≤ 1) {N : ℕ} (hN : 0 < N) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, (∃ a ∈ R, a ∈ r i) → MulNormLE (fun k ↦ w i k ^ p) (μ i ^ p * ‖x‖) x)
    (hω : ∀ a, 0 ≤ ω a) (hJ : 0 ≤ J) (hJω : ∀ a, ∑ a' with rel a a', c a' * ω a' ≤ J * ω a)
    {S₀ : Set τ} (hω1 : ∀ a ∈ S₀, 1 ≤ ω a) {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hO : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (influenceSet b T E r a)) {T' : ℝ}
    (hT' : |t| + Fintype.card K * γ * |t| / N ≤ T') :
    ‖⟪(UnitaryFlow.formula W l (t / N) ^ N) x, O ((UnitaryFlow.formula W l (t / N) ^ N) x)⟫_ℂ -
      ⟪U t x, O (U t x)⟫_ℂ‖ ≤
      (γ ^ (p + 1) / (p + 1) * (|t| ^ (p + 1) / N ^ p) *
        (2 * Real.exp 1 * ‖O‖ * (p ! * ∑ a ∈ R,
          min 1 (Real.exp (2 * J * T') * nearWeight rel ω p a) *
            (2 * c a * (2 * (2 * g + δ a)) ^ p))) +
        2 * (1 + γ) * |t| * ‖O‖ * ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * J * T') * ω a)) *
          ‖x‖ ^ 2 := by
  obtain ⟨h1, h2⟩ := h.tendsto_clip_part grpD grp hD hW hU l t (t / N) N x
  refine le_of_tendsto ((h2.inner ((O.continuous.tendsto _).comp h2)).sub
    (h1.inner ((O.continuous.tendsto _).comp h1))).norm (Filter.Eventually.of_forall fun B ↦ ?_)
  refine ((h.clip B).norm_inner_pow_sub_exp_le grpD grp (fun i ↦ ⟨B, fun k ↦ abs_clip_le B _⟩) hg
    hχ hε hwε hp1 hp hμ R hδ hγ hl hS ht hN hx hω hJ hJω hω1 (fun a ha ↦
      centralizer_influenceSet_le (fun i j k hjk ↦ by rw [hjk]) (hO a ha)) hT').trans_eq ?_
  have e : ∑ a ∈ R, 2 * (‖x‖ * (Real.exp 1 * ‖x‖)) * (‖O‖ * min 1 (Real.exp (2 * J * T') *
      nearWeight rel ω p a)) * (2 * c a * (2 * (2 * g + δ a)) ^ p) =
      2 * (‖x‖ * (Real.exp 1 * ‖x‖)) * ‖O‖ * ∑ a ∈ R, min 1 (Real.exp (2 * J * T') *
        nearWeight rel ω p a) * (2 * c a * (2 * (2 * g + δ a)) ^ p) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have e' : ∑ a with a ∉ R, 2 * c a * (‖O‖ * min 1 (Real.exp (2 * J * T') * ω a)) =
      2 * ‖O‖ * ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * J * T') * ω a) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  rw [e, e']
  ring

end WeightedSteps

end ManyBody

end
