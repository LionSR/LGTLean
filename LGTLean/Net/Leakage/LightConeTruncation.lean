/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.LocalObservable
import LGTLean.Net.ProductFormula.LocalUnboundedOrder

/-!
# The truncation error of a local observable for states that are small in the light cone

Let `H = ∑_i D_i + ∑_a T_a` on the square-summable functions of a set of configurations, with real
functions `D_i` of the configuration, in general unbounded, and bounded local terms `T_a`
(`ManyBody.ChargeTerms`), and let the heights of the configurations, such as the electric fluxes of
the links of a lattice, be cut off at `k + m`. In `LGTLean.Net.Leakage.LocalObservable` the error of
the expectation value of a local observable `O` is bounded for states in which every height is at
most `k`. Here this is assumed only for the heights that are changed by the terms of a set `R`, for
example the terms in the light cone of `O`; nothing is assumed about the other heights.

For nonnegative weights `ω_a` with `ω_a ≥ 1` for the terms at `O` and `∑_{b ~ a} c_b ω_b ≤ J ω_a`,
the error is at most

`4 (√n ∑_{a ∈ R} c_a |t| (χ|t|)^m / (m+1)! + |t| ∑_{a ∉ R} c_a min(1, e^{2J|t|} ω_a)) ‖O‖ ‖x‖²`

(`ManyBody.IsGeneratedBy.norm_inner_sub_inner_truncatedTerm_le`), where `n` bounds the number of
heights that one term changes and `χ` the total norm of the terms that raise a height near `O`. For
`ω_a = ∑_{a₀} e^{-μ d(a, a₀)}` the second sum decreases exponentially with the distance of the
complement of `R` from `O`.

*Proof.* With `ψ(s) = e^{-isH} x` and `O'(s) = e^{isH̃} O e^{-isH̃}` the error is the integral of
`∑_a ⟨ψ(s), i[T_a - P_a T_a P_a, O'(t - s)] ψ(s)⟩`. For the terms in `R` one uses the state:
`(T_a - P_a T_a P_a) ψ` sees only the heights of `T_a` near the cutoff, and the amplitude of one
height at the cutoff is bounded by the leakage of this height, which depends on the initial values
of this height only. For the terms outside `R` one uses the distance of `O'` from the operators that
commute with the influence of the term, which is bounded by the propagation with weights.

These statements mention no gauge theory and belong in QICLean.

*Sources.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, line 486,
raise the question of bounds for local observables that respect locality. The bound of this file is
not in the source.
-/

open LGT ProductFormula NormedSpace
open LGT.PeriodicAverage (flow)
open scoped lp Nat InnerProductSpace

noncomputable section

namespace ManyBody

variable {κ M τ I ι : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}
  {D : I → Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ} {ω : I → κ → ℝ}
  {r : I → Finset τ} {f : ι → κ → ℕ} {s : ι → Finset τ} {rel : τ → τ → Prop}

namespace ChargeTerms

variable (h : ChargeTerms b D T c ω r f s rel) (L : ℕ)
  [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L]
include h

/-- **The truncation of a term acts only on configurations at the cutoff**: a state `y` in which
each of the at most `n` heights of the term is less than `L` except with an amplitude `ε` has
`‖(T_a - P_a T_a P_a) y‖ ≤ 2 c_a √n ε`. -/
theorem norm_sub_truncatedTerm_apply_le [Finite ι] (a : τ) {n : ℕ}
    (hn : {i | a ∈ s i}.ncard ≤ n) {ε : ℝ} (hε : 0 ≤ ε) {y : ℓ²(κ, ℂ)}
    (hy : ∀ i, a ∈ s i → ‖y - (cutoffSpace fun j ↦ f i j < L).starProjection y‖ ≤ ε) :
    ‖(extendL2 b (T a) - extendL2 b (truncatedTerm b T f s L a)) y‖ ≤ 2 * c a * (√n * ε) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let K : {i // a ∈ s i} → Submodule ℂ ℓ²(κ, ℂ) := fun i ↦ cutoffSpace fun j ↦ f i j < L
  have h1 := norm_sub_starProjection_iInf_sq_le (K := K)
    (fun i j z ↦ starProjection_cutoffSpace_comm _ _ z) y
  set z := (⨅ i, K i).starProjection y with hz
  have h2 : ‖y - z‖ ≤ √n * ε := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine h1.trans ((Finset.sum_le_sum fun (i : {i // a ∈ s i}) _ ↦
      pow_le_pow_left₀ (norm_nonneg _) (hy i.val i.property) 2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans (le_of_eq ?_) hn)) (sq_nonneg ε)
    rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
    rfl
  have hzK : z ∈ cutoffSpace fun j ↦ ∀ i : {i // a ∈ s i}, f i j < L := by
    rw [← iInf_cutoffSpace fun (i : {i // a ∈ s i}) j ↦ f i j < L]
    exact Submodule.starProjection_apply_mem _ y
  have h3 : (extendL2 b (T a) - extendL2 b (truncatedTerm b T f s L a)) z = 0 := by
    refine (eqOn_cutoffSpace (S' := (0 : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ))) b (fun k hk ↦ ?_) hzK).trans rfl
    rw [sub_apply, extendL2_toL2 (h.bounded a), extendL2_toL2 (h.isL2Bounded_truncatedTerm L a),
      ← map_sub, zero_apply, (toL2 b).map_eq_zero_iff (toL2_injective b)]
    refine b.ext_elem fun j ↦ ?_
    rw [map_sub, Finsupp.sub_apply, map_zero, Finsupp.zero_apply, truncatedTerm,
      repr_cutoffEnd_mul_mul]
    by_cases hj : b.repr (T a (b k)) j = 0
    · simp [hj]
    rw [ite_eq_left fun i hi ↦ ((h.height i).le_of_mem a hi k j hj).trans (hk ⟨i, hi⟩),
      ite_eq_left fun i hi ↦ (hk ⟨i, hi⟩).le, sub_self]
  have h6 : ‖extendL2 b (T a) - extendL2 b (truncatedTerm b T f s L a)‖ ≤ 2 * c a :=
    (norm_sub_le _ _).trans ((add_le_add (norm_extendL2_le (h.nonneg a) (h.bounded a))
      (norm_extendL2_le (h.nonneg a) (h.isL2Bounded_truncatedTerm L a))).trans_eq (by ring))
  calc _ = ‖(extendL2 b (T a) - extendL2 b (truncatedTerm b T f s L a)) (y - z)‖ := by
        rw [map_sub, h3, sub_zero]
    _ ≤ 2 * c a * ‖y - z‖ := ContinuousLinearMap.le_of_opNorm_le _ h6 _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (h.nonneg a))

/-- The amplitude of a height at the cutoff in the evolution without a cutoff: a state in which the
height `i` is at most `k` has at time `t` an amplitude at most `(χ|t|)^m / m!` on heights at least
`k + m`. -/
theorem norm_sub_starProjection_lt_le [Fintype τ] [Fintype I] {χ : ℝ} {k : ℕ} {i : ι}
    (hχ : ∑ a ∈ s i, c a ≤ χ) {U : UnitaryFlow ℓ²(κ, ℂ)}
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) {x : ℓ²(κ, ℂ)}
    (hx : x ∈ cutoffSpace fun j ↦ f i j ≤ k) (m : ℕ) (t : ℝ) :
    ‖U t x - (cutoffSpace fun j ↦ f i j < k + m).starProjection (U t x)‖ ≤
      (χ * |t|) ^ m / m ! * ‖x‖ := by
  rcases m with _ | m
  · refine (Leakage.norm_sub_starProjection_le_of_mem (Submodule.zero_mem _) _).trans ?_
    simp
  have h2 : (cutoffSpace fun j ↦ f i j < k + (m + 1)) = cutoffSpace fun j ↦ f i j ≤ k + m := by
    congr 1; funext j; exact propext Nat.lt_succ_iff
  rw [starProjection_congr h2]
  refine (hU.leakage h.isDiagonalAddTerms (h.height i) hx m t).trans ?_
  have := Finset.sum_nonneg fun a (_ : a ∈ s i) ↦ h.nonneg a
  gcongr

omit [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] in
/-- The commutators with a bounded energy preserve the commutant of the influence of a term, with
any further operator `Y` that changes only the energies of the term. -/
private theorem lie_energy_mem {i : I} {B : ℝ} (hB : ∀ k, |ω i k| ≤ B) (a : τ)
    {Y C : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hY : a ∉ r i → Commute Y (extendL2 b (diagonalEnd b fun k ↦ (ω i k : ℂ))))
    (hC : C ∈ Subalgebra.centralizer ℂ (insert Y (influenceSet b T ω r a))) :
    ⁅extendL2 b (diagonalEnd b fun k ↦ (ω i k : ℂ)), C⁆ ∈
      Subalgebra.centralizer ℂ (insert Y (influenceSet b T ω r a)) := by
  by_cases ha : a ∈ r i
  · rw [(commute_extendL2_of_mem_centralizer (Subalgebra.centralizer_le ℂ _ _
      (Set.subset_insert _ _) hC) ha hB).lie_eq]
    exact zero_mem _
  · refine lie_mem_centralizer ((Subalgebra.mem_centralizer_iff ℂ).2 ?_) hC
    rintro Z (rfl | hZ)
    · exact hY ha
    · exact (Subalgebra.mem_centralizer_iff ℂ).1 (diagonalEnd_mem_centralizer_influenceSet
        (abs_nonneg B) (fun k ↦ (hB k).trans (le_abs_self B)) (h.bounded a)
        fun k j hj ↦ h.energy_eq i a ha k j hj) Z hZ

/-- **The influence of the terms on an observable that evolves with the truncated terms**, for
bounded energies. -/
private theorem norm_lie_flow_le [Fintype τ] [Fintype I] [DecidableRel rel]
    (hB : ∀ i, ∃ B, ∀ k, |ω i k| ≤ B) {w : τ → ℝ} (hw : ∀ a, 0 ≤ w a) {J : ℝ} (hJ : 0 ≤ J)
    (hJw : ∀ a, ∑ a' with rel a a', c a' * w a' ≤ J * w a) {S₀ : Set τ} (hw1 : ∀ a ∈ S₀, 1 ≤ w a)
    {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} (hO : ∀ a ∉ S₀, IsAwayFrom b T ω r f s O a) (t : ℝ) (a : τ) :
    ‖⁅extendL2 b (T a) - extendL2 b (truncatedTerm b T f s L a),
        flow (∑ i, extendL2 b (diagonalEnd b fun k ↦ (ω i k : ℂ)) +
          ∑ a, extendL2 b (truncatedTerm b T f s L a)) t O⁆‖ ≤
      4 * c a * (‖O‖ * min 1 (Real.exp (2 * J * |t|) * w a)) := by
  set T' : τ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun a ↦ extendL2 b (truncatedTerm b T f s L a) with hT'
  set E : I → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun i ↦
    extendL2 b (diagonalEnd b fun k ↦ (ω i k : ℂ)) with hE
  set S : τ → Set (ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) := fun a ↦ insert (T' a) (influenceSet b T ω r a)
    with hS
  have hTn : ∀ a, ‖T' a‖ ≤ c a := fun a ↦
    norm_extendL2_le (h.nonneg a) (h.isL2Bounded_truncatedTerm L a)
  have hTsa : ∀ a, IsSelfAdjoint (T' a) := fun a ↦
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (isSymmetric_extendL2
      (h.isL2Bounded_truncatedTerm L a) (basisInner_cutoff _ (h.symm a)))
  have hEb : ∀ i, ∃ B, IsL2Bounded b (diagonalEnd b fun k ↦ (ω i k : ℂ)) B := fun i ↦ by
    obtain ⟨B, hB⟩ := hB i
    exact ⟨|B|, isL2Bounded_diagonalEnd (abs_nonneg B) fun k ↦ by
      rw [Complex.norm_real]; exact (hB k).trans (le_abs_self _)⟩
  have hEsa : IsSelfAdjoint (∑ i, E i) := isSelfAdjoint_sum _ fun i _ ↦ by
    obtain ⟨B, hB⟩ := hEb i
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (isSymmetric_extendL2 hB
      (basisInner_diagonalEnd _))
  have hmem : ∀ {a C}, C ∈ Subalgebra.centralizer ℂ (S a) ↔ Commute (T' a) C ∧
      C ∈ Subalgebra.centralizer ℂ (influenceSet b T ω r a) := fun {a C} ↦ by
    simp only [hS, Subalgebra.mem_centralizer_iff, Set.forall_mem_insert]
    rfl
  -- the influence at time zero
  have hO0 : ∀ a ∉ S₀, O ∈ Subalgebra.centralizer ℂ (S a) := fun a ha ↦ hmem.2
    ⟨h.commute_extendL2_truncatedTerm L (hO a ha).commute (hO a ha).height_eq,
      mem_centralizer_influenceSet (hO a ha).commute (hO a ha).charge_eq⟩
  -- the terms unrelated to `a`
  have hrel : ∀ a a', ¬rel a a' → T' a' ∈ Subalgebra.centralizer ℂ (S a) := fun a a' haa ↦ by
    refine hmem.2 ⟨h.commute_truncatedTerm L L haa, mem_centralizer_influenceSet
      (h.commute_extendL2_truncatedTerm L ?_ fun i hi k j hj ↦ ?_).symm fun i hi k j hj ↦ ?_⟩
    · exact (mem_centralizer_influenceSet_iff.1
        (h.extendL2_mem_centralizer_influenceSet haa)).1.symm
    · rw [extendL2_toL2 (h.bounded a), toL2_apply] at hj
      exact h.height_eq (fun hi' ↦ h.notMem_height a a' haa i hi' hi) hj
    · rw [extendL2_toL2 (h.isL2Bounded_truncatedTerm L a'), toL2_apply] at hj
      exact h.energy_eq i a' (h.notMem_energy a a' haa i hi) k j (repr_truncatedTerm_ne_zero L hj)
  -- the energies
  have hEC : ∀ a, ∀ C ∈ Subalgebra.centralizer ℂ (S a),
      ⁅∑ i, E i, C⁆ ∈ Subalgebra.centralizer ℂ (S a) := fun a C hC ↦ by
    have h1 : ⁅∑ i, E i, C⁆ = ∑ i, ⁅E i, C⁆ := by
      simp only [Ring.lie_def, Finset.sum_mul, Finset.mul_sum, Finset.sum_sub_distrib]
    rw [h1]
    refine Subalgebra.sum_mem _ fun i _ ↦ ?_
    obtain ⟨B, hB⟩ := hB i
    refine h.lie_energy_mem hB a (fun ha ↦ ?_) hC
    obtain ⟨B', hB'⟩ := hEb i
    refine ((isMultiplication_extendL2 (diagonalEnd_basis _) hB').commute_of_apply_ne_zero
      (b := b) fun k j hj ↦ ?_).symm
    rw [extendL2_toL2 (h.isL2Bounded_truncatedTerm L a), toL2_apply] at hj
    exact h.energy_eq i a ha k j (repr_truncatedTerm_ne_zero L hj)
  have key := commutantDist_flow_add_le (S := S) (T := T') (c := c)
    (rel := fun a ↦ {a' | rel a a'}) hEsa hTsa hTn (fun a C hC ↦ (hmem.1 hC).1) hEC
    (fun a a' haa C hC ↦ lie_mem_centralizer (hrel a a' (by simpa using haa)) hC) hw hJ
    (norm_nonneg O) hJw (commutantDist_le_mul_weight hw hw1 hO0) (hEC a)
    (fun a' haa C hC ↦ lie_mem_centralizer (hrel a a' (by simpa using haa)) hC) (hw a) (hJw a)
    (commutantDist_le_mul_weight hw hw1 hO0 a) t
  have hsa : IsSelfAdjoint (∑ i, E i + ∑ a, T' a) := hEsa.add (isSelfAdjoint_sum _ fun a _ ↦ hTsa a)
  have h1 : commutantDist (S a) (flow (∑ i, E i + ∑ a, T' a) t O) ≤
      ‖O‖ * min 1 (Real.exp (2 * J * |t|) * w a) := by
    rw [mul_min_of_nonneg _ _ (norm_nonneg O), mul_one, ← mul_assoc]
    exact le_min ((commutantDist_le_norm _ _).trans_eq (norm_flow_eq hsa t O)) key
  have h2 : ‖extendL2 b (T a) - T' a‖ ≤ 2 * c a :=
    (norm_sub_le _ _).trans ((add_le_add (norm_extendL2_le (h.nonneg a) (h.bounded a))
      (hTn a)).trans_eq (by ring))
  refine (norm_lie_le_commutantDist (S := S a) fun C hC ↦ ((mem_centralizer_influenceSet_iff.1
    (hmem.1 hC).2).1.sub_left (hmem.1 hC).1)).trans ?_
  calc _ ≤ 2 * (2 * c a) * (‖O‖ * min 1 (Real.exp (2 * J * |t|) * w a)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2 zero_le_two) h1 (commutantDist_nonneg _ _)
          (by have := h.nonneg a; positivity)
    _ = _ := by ring

end ChargeTerms

section Truncation

private theorem exp_neg_smul_mul_exp_smul {A : Type*} [CStarAlgebra A] (H O : A) (t : ℝ) :
    exp ((-t) • (-Complex.I) • H) * O * exp (t • (-Complex.I) • H) = flow H t O := by
  simp only [flow, neg_smul, smul_neg, neg_neg]

variable [Fintype τ] [Fintype I] [Finite ι] [DecidableRel rel] {χ : ℝ} {k m n : ℕ}
  {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m]
  {U U' : UnitaryFlow ℓ²(κ, ℂ)} {w : τ → ℝ} {J : ℝ} {S₀ : Set τ} {R : Finset τ}

open scoped Classical in
/-- The bound of `ManyBody.IsGeneratedBy.norm_inner_sub_inner_truncatedTerm_le` for bounded
energies; the bounds do not enter. -/
private theorem norm_inner_sub_inner_truncatedTerm_le_of_bounded
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (h : ChargeTerms b D T c ω r f s rel)
    (hU' : IsGeneratedBy b U' (∑ i, D i + ∑ a, ChargeTerms.truncatedTerm b T f s (k + m) a))
    (hB : ∀ i, ∃ B, ∀ k, |ω i k| ≤ B) (hχ0 : 0 ≤ χ)
    (hχ : ∀ i, (∃ a ∈ R, a ∈ s i) → ∑ a ∈ s i, c a ≤ χ) (hn : ∀ a ∈ R, {i | a ∈ s i}.ncard ≤ n)
    (hw : ∀ a, 0 ≤ w a) (hJ : 0 ≤ J) (hJw : ∀ a, ∑ a' with rel a a', c a' * w a' ≤ J * w a)
    (hw1 : ∀ a ∈ S₀, 1 ≤ w a) (hO : ∀ a ∉ S₀, IsAwayFrom b T ω r f s O a) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, (∃ a ∈ R, a ∈ s i) → x ∈ cutoffSpace fun j ↦ f i j ≤ k) (t : ℝ) :
    ‖⟪U t x, O (U t x)⟫_ℂ - ⟪U' t x, O (U' t x)⟫_ℂ‖ ≤
      4 * (√n * (∑ a ∈ R, c a) * (|t| * (χ * |t|) ^ m / (m + 1)!) +
        |t| * ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * J * |t|) * w a)) * ‖O‖ * ‖x‖ ^ 2 := by
  have hDe : ∀ i, D i = diagonalEnd b fun k ↦ (ω i k : ℂ) := fun i ↦ b.ext fun k ↦ by
    rw [h.diag, diagonalEnd_basis]
  have hEb : ∀ i, ∃ B, IsL2Bounded b (D i) B := fun i ↦ by
    obtain ⟨B, hB⟩ := hB i
    exact ⟨|B|, isL2Bounded_of_diagonal (h.diag i) (abs_nonneg B) fun k ↦
      (hB k).trans (le_abs_self _)⟩
  choose B hB' using hEb
  have hDb : IsL2Bounded b (∑ i, D i) (∑ i, B i) := IsL2Bounded.sum _ fun i _ ↦ hB' i
  have hdiag : ∀ k, (∑ i, D i) (b k) = ((∑ i, ω i k : ℝ) : ℂ) • b k := fun k ↦ by
    simp only [LinearMap.sum_apply, h.diag, Finset.sum_smul, Complex.ofReal_sum]
  have hDs := basisInner_apply_of_diagonal hdiag
  -- sums of bounded symmetric terms: the unitary group is that of a bounded operator
  have key : ∀ {A : τ → Module.End ℂ M} (_ : ∀ a, IsL2Bounded b (A a) (c a))
      (_ : ∀ a x y, basisInner b (A a x) y = basisInner b x (A a y)),
      ∃ hsa : IsSelfAdjoint (∑ i, extendL2 b (D i) + ∑ a, extendL2 b (A a)),
        ∀ {V : UnitaryFlow ℓ²(κ, ℂ)}, IsGeneratedBy b V (∑ i, D i + ∑ a, A a) → ∀ t x,
          V t x = UnitaryFlow.ofBounded _ hsa t x := by
    intro A hA hAs
    have hAb : IsL2Bounded b (∑ a, A a) (∑ a, c a) := IsL2Bounded.sum _ fun a _ ↦ hA a
    have hAs' : ∀ x y, basisInner b ((∑ a, A a) x) y = basisInner b x ((∑ a, A a) y) :=
      fun x y ↦ by simp only [LinearMap.sum_apply, map_sum, hAs]
    have hsum : extendL2 b (∑ i, D i + ∑ a, A a) =
        ∑ i, extendL2 b (D i) + ∑ a, extendL2 b (A a) := by
      rw [← extendL2_sum _ fun i _ ↦ hB' i, ← extendL2_sum _ fun a _ ↦ hA a]
      exact extendL2_eq_of_toL2 (hDb.add hAb) fun y ↦ by
        rw [add_apply, extendL2_toL2 hDb, extendL2_toL2 hAb, LinearMap.add_apply, map_add]
    have hsa : IsSelfAdjoint (extendL2 b (∑ i, D i + ∑ a, A a)) :=
      ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (isSymmetric_extendL2 (hDb.add hAb)
        fun x y ↦ by
          rw [LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, hDs,
            hAs'])
    refine ⟨hsum ▸ hsa, fun {V} hV t x ↦ ?_⟩
    rw [hV.apply_eq_ofBounded (p := fun _ ↦ True) hdiag hAb hAs' (fun _ _ _ _ ↦ trivial) hdiag hDb
      (fun _ _ ↦ rfl) hsa t (mem_cutoffSpace.2 fun j hj ↦ absurd trivial hj)]
    simp only [UnitaryFlow.ofBounded_apply, hsum]
  have hTb' := fun a ↦ h.isL2Bounded_truncatedTerm (k + m) a
  have hTs' : ∀ a x y, basisInner b (ChargeTerms.truncatedTerm b T f s (k + m) a x) y =
      basisInner b x (ChargeTerms.truncatedTerm b T f s (k + m) a y) := fun a ↦
    basisInner_cutoff _ (h.symm a)
  obtain ⟨hsa, hV⟩ := key h.bounded h.symm
  obtain ⟨hsa', hV'⟩ := key hTb' hTs'
  -- the amplitude of a height at the cutoff
  have hleak : ∀ i, (∃ a ∈ R, a ∈ s i) → ∀ u, ‖UnitaryFlow.ofBounded _ hsa u x -
      (cutoffSpace fun j ↦ f i j < k + m).starProjection (UnitaryFlow.ofBounded _ hsa u x)‖ ≤
        (χ * |u|) ^ m / m ! * ‖x‖ := fun i hi u ↦ by
    rw [← hV hU u]
    exact h.norm_sub_starProjection_lt_le (hχ i hi) hU (hx i hi) m u
  rw [hV hU, hV' hU']
  set CR := ∑ a ∈ R, c a with hCR
  set v := ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * J * |t|) * w a) with hv
  refine (norm_inner_ofBounded_sub_le (O := O) hsa hsa'
    (D := fun a ↦ extendL2 b (T a) - extendL2 b (ChargeTerms.truncatedTerm b T f s (k + m) a))
    (fun a ↦ (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (isSymmetric_extendL2
      (h.bounded a) (h.symm a))).sub (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
        (isSymmetric_extendL2 (hTb' a) (hTs' a))))
    (by rw [add_sub_add_left_eq_sub, Finset.sum_sub_distrib]) R x t
    (B := fun u ↦ 4 * ‖O‖ * (√n * CR * (|t| * (χ * |t|) ^ m / (m + 1)! * u ^ (m + 1)) +
      |t| * v * u) * ‖x‖ ^ 2)
    (B' := fun u ↦ 4 * ‖O‖ * (√n * CR * (|t| * (χ * |t|) ^ m / m ! * u ^ m) + |t| * v) * ‖x‖ ^ 2)
    (by simp) (fun u ↦ ?_) fun u hu ↦ ?_).trans (le_of_eq (by simp only [one_pow, mul_one]; ring))
  · have h1 := (((((hasDerivAt_pow (m + 1) u).const_mul (|t| * (χ * |t|) ^ m / (m + 1)!)).const_mul
      (√n * CR)).add ((hasDerivAt_id u).const_mul (|t| * v))).const_mul (4 * ‖O‖)).mul_const
        (‖x‖ ^ 2)
    refine h1.congr_deriv ?_
    have h2 : ((m + 1)! : ℝ) = (m + 1) * m ! := by rw [Nat.factorial_succ]; push_cast; ring
    have h3 : (m ! : ℝ) ≠ 0 := by positivity
    rw [h2]
    push_cast
    rw [mul_one, show |t| * (χ * |t|) ^ m / ((m + 1) * m !) * ((m + 1) * u ^ m) =
      |t| * (χ * |t|) ^ m / m ! * u ^ m by field_simp]
  · have hu1 : |t * u| ≤ |t| * u := by rw [abs_mul, abs_of_nonneg hu.1]
    have hnear : ∑ a ∈ R, ‖(extendL2 b (T a) - extendL2 b (ChargeTerms.truncatedTerm b T f s
        (k + m) a)) (UnitaryFlow.ofBounded _ hsa (t * u) x)‖ ≤
        2 * CR * (√n * ((χ * |t|) ^ m * u ^ m / m ! * ‖x‖)) := by
      rw [hCR, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun a ha ↦ h.norm_sub_truncatedTerm_apply_le (k + m) a (hn a ha)
        (by have := hu.1; positivity) fun i hi ↦ (hleak i ⟨a, ha, hi⟩ (t * u)).trans ?_
      rw [← mul_pow, mul_assoc]
      have := mul_nonneg hχ0 (abs_nonneg (t * u))
      gcongr
    have hu2 : |t * (1 - u)| ≤ |t| := by
      rw [abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg t) ?_
      rw [abs_of_nonneg (by linarith [hu.2])]; linarith [hu.1]
    have hfar : ∑ a ∈ Rᶜ, ‖⁅extendL2 b (T a) - extendL2 b (ChargeTerms.truncatedTerm b T f s
        (k + m) a), exp ((-(t * (1 - u))) • (-Complex.I) • (∑ i, extendL2 b (D i) +
          ∑ a, extendL2 b (ChargeTerms.truncatedTerm b T f s (k + m) a))) * O *
        exp ((t * (1 - u)) • (-Complex.I) • (∑ i, extendL2 b (D i) +
          ∑ a, extendL2 b (ChargeTerms.truncatedTerm b T f s (k + m) a)))⁆‖ ≤ 4 * ‖O‖ * v := by
      have e : Rᶜ = Finset.univ.filter (· ∉ R) := by ext a; simp
      rw [hv, e, Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      have h1 := h.norm_lie_flow_le (k + m) hB hw hJ hJw hw1 hO (t * (1 - u)) a
      simp only [← hDe] at h1
      refine (le_of_eq (congrArg (fun Z ↦ ‖⁅_, Z⁆‖)
        (exp_neg_smul_mul_exp_smul _ O (t * (1 - u))))).trans (h1.trans ?_)
      have := h.nonneg a
      have h3 := hw a
      calc _ ≤ 4 * c a * (‖O‖ * min 1 (Real.exp (2 * J * |t|) * w a)) := by gcongr
        _ = _ := by ring
    calc _ ≤ |t| * (2 * ‖O‖ * ‖x‖ * (2 * CR * (√n * ((χ * |t|) ^ m * u ^ m / m ! * ‖x‖))) +
          ‖x‖ ^ 2 * (4 * ‖O‖ * v)) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hnear (by positivity))
          (mul_le_mul_of_nonneg_left hfar (by positivity))) (abs_nonneg t)
      _ = _ := by ring

open scoped Classical in
/-- **The truncation error of a local observable for a state that is small in the light cone.** Let
`U` be generated by `H = ∑_i D_i + ∑_a T_a`, with diagonal terms that may be unbounded, and `U'` by
`H̃ = ∑_i D_i + ∑_a P_a T_a P_a`, where `P_a` cuts off the heights that `T_a` changes at `k + m`.
Let the terms outside `S₀` be away from the bounded observable `O`, and let `ω` be nonnegative
weights with `ω_a ≥ 1` on `S₀` and `∑_{b ~ a} c_b ω_b ≤ J ω_a`.

Let `R` be any set of terms, for example the terms in the light cone of `O`. For the heights that
are changed by a term of `R` let the terms that change the height have total norm at most `χ`, and
let the state `x` have height at most `k`; let every term of `R` change at most `n` heights. Then
`|⟨U(t)x, O U(t)x⟩ - ⟨U'(t)x, O U'(t)x⟩| ≤ 4 (√n ∑_{a ∈ R} c_a |t| (χ|t|)^m / (m+1)! +
  |t| ∑_{a ∉ R} c_a min(1, e^{2J|t|} ω_a)) ‖O‖ ‖x‖²`.
There is no assumption on the other heights of the state. -/
theorem IsGeneratedBy.norm_inner_sub_inner_truncatedTerm_le
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (h : ChargeTerms b D T c ω r f s rel)
    (hU' : IsGeneratedBy b U' (∑ i, D i + ∑ a, ChargeTerms.truncatedTerm b T f s (k + m) a))
    (hχ0 : 0 ≤ χ) (hχ : ∀ i, (∃ a ∈ R, a ∈ s i) → ∑ a ∈ s i, c a ≤ χ)
    (hn : ∀ a ∈ R, {i | a ∈ s i}.ncard ≤ n)
    (hw : ∀ a, 0 ≤ w a) (hJ : 0 ≤ J) (hJw : ∀ a, ∑ a' with rel a a', c a' * w a' ≤ J * w a)
    (hw1 : ∀ a ∈ S₀, 1 ≤ w a) (hO : ∀ a ∉ S₀, IsAwayFrom b T ω r f s O a) {x : ℓ²(κ, ℂ)}
    (hx : ∀ i, (∃ a ∈ R, a ∈ s i) → x ∈ cutoffSpace fun j ↦ f i j ≤ k) (t : ℝ) :
    ‖⟪U t x, O (U t x)⟫_ℂ - ⟪U' t x, O (U' t x)⟫_ℂ‖ ≤
      4 * (√n * (∑ a ∈ R, c a) * (|t| * (χ * |t|) ^ m / (m + 1)!) +
        |t| * ∑ a with a ∉ R, c a * min 1 (Real.exp (2 * J * |t|) * w a)) * ‖O‖ * ‖x‖ ^ 2 := by
  let DR : ℕ → I → Module.End ℂ M := fun R i ↦
    b.constr ℂ fun k ↦ (ManyBody.clip R (ω i k) : ℂ) • b k
  have hDR : ∀ R i k, DR R i (b k) = (ManyBody.clip R (ω i k) : ℂ) • b k := fun R i k ↦
    b.constr_basis ℂ _ k
  have hTb := IsL2Bounded.sum Finset.univ fun a _ ↦ h.bounded a
  have hTs : ∀ x y, basisInner b ((∑ a, T a) x) y = basisInner b x ((∑ a, T a) y) := fun x y ↦ by
    simp only [LinearMap.sum_apply, map_sum, h.symm]
  have hTb' := IsL2Bounded.sum Finset.univ fun a _ ↦ h.isL2Bounded_truncatedTerm (k + m) a
  have hTs' : ∀ x y, basisInner b ((∑ a, ChargeTerms.truncatedTerm b T f s (k + m) a) x) y =
      basisInner b x ((∑ a, ChargeTerms.truncatedTerm b T f s (k + m) a) y) := fun x y ↦ by
    simp only [LinearMap.sum_apply, map_sum, ChargeTerms.truncatedTerm,
      basisInner_cutoff _ (h.symm _)]
  have hdiag : ∀ (R : ℕ) (A : Module.End ℂ M) k, (∑ i, DR R i + A) (b k) =
      ((∑ i, ManyBody.clip R (ω i k) : ℝ) : ℂ) • b k + A (b k) := fun R A k ↦ by
    simp only [LinearMap.add_apply, LinearMap.sum_apply, hDR, Finset.sum_smul, Complex.ofReal_sum]
  choose V hV using fun R ↦ (ManyBody.existsUnique_isGeneratedBy (hdiag R _) hTb hTs).exists
  choose V' hV' using fun R ↦ (ManyBody.existsUnique_isGeneratedBy (hdiag R _) hTb' hTs').exists
  have h1 := IsGeneratedBy.tendsto_clip Finset.univ h.diag hDR hTb hTs hU hV t x
  have h2 := IsGeneratedBy.tendsto_clip Finset.univ h.diag hDR hTb' hTs' hU' hV' t x
  refine le_of_tendsto ((h1.inner ((O.continuous.tendsto _).comp h1)).sub
    (h2.inner ((O.continuous.tendsto _).comp h2))).norm (Filter.Eventually.of_forall fun N ↦ ?_)
  exact norm_inner_sub_inner_truncatedTerm_le_of_bounded (hV N) (h.clip N) (hV' N)
    (fun i ↦ ⟨N, fun k ↦ abs_clip_le N _⟩) hχ0 hχ hn hw hJ hJw hw1
    (fun a ha ↦ (hO a ha).of_eq fun i j k hij ↦ by rw [hij]) hx t

end Truncation

end ManyBody

end
