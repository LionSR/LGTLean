/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.DigitalSimulation
import LGTLean.Net.OnSitePropagation
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The truncation error of a local observable

Let `H = ∑_i D_i + ∑_a T_a` on the square-summable functions of a set of configurations, with real
functions `D_i` of the configuration, in general unbounded, and bounded local terms `T_a`, as in
`LGTLean.Net.Leakage.DigitalSimulation`. Cutting off finitely many heights, such as the fluxes of
the links of a lattice, changes the state at time `t` by an amount that grows with the number of
heights. The expectation value of an observable `O` on a bounded region changes by
an amount that does not: only the terms near the region matter.

For a state `x` of heights at most `k`, the cutoff `k + m` and any radius `R`, the error is at most

`4 ‖O‖ (√n C_R |t| (χ|t|)^m / (m+1)! + C₀ |t| e^{2μg|t|} / μ^R) ‖x‖²`, `μ ≥ 1`,

(`ManyBody.IsGeneratedBy.norm_inner_sub_inner_truncation_le`), where `C_R` is the total norm of the
terms at distance less than `R` from `O`, `C₀` that of the terms at `O`, `χ` that of the terms
raising a given height, `g` that of the terms related to a given one, and `n` the number of heights
that one term changes. The number of heights and of terms does not enter. The error is at most
`ε ‖O‖ ‖x‖²` for `R` of order `g|t| + log(C₀|t|/ε)` and `m` of order `χ|t| + log(C_R|t|/ε)`
(`ManyBody.IsGeneratedBy.norm_inner_sub_inner_truncation_le_of_le`); on a lattice of dimension `D`
the total norm `C_R` is of order `R^D`, and the cutoff is `k + O(|t| + log(1/ε))` for every volume.

*Proof.* With `ψ(s) = e^{-isH} x` and `O'(s) = e^{isH̃} O e^{-isH̃}` the error is the integral of
`∑_a ⟨ψ(s), i[T_a - P_a T_a P_a, O'(t - s)] ψ(s)⟩`. For the terms at distance less than `R` one uses
the state: `(T_a - P_a T_a P_a) ψ` sees only heights at the cutoff, which have small amplitude
(`ManyBody.IsGeneratedBy.leakage`). For the others one uses the observable: the commutators with
`O'` are summed by `ManyBody.sum_commutatorSup_evolution_far_le`, in which the on-site terms `D_i`
drop out whatever their norm. This needs bounded operators, and is applied to two cutoffs `k + m`
and `k + N`; the bound does not depend on `N`, and `N → ∞` gives the untruncated theory. The `D_i`
are first clipped to `[-R, R]`, and the limit `R → ∞` (`LGTLean.Net.Leakage.StrongLimit`) removes
the clipping, so that they need not be bounded, not even within a cutoff.

The locality of an observable is the condition that every term outside a set of terms is *away* from
it (`ManyBody.IsAwayFrom`): the observable commutes with the term and does not change the energies
and heights that the term changes. Bounded functions of the configuration
(`ManyBody.ChargeTerms.isAwayFrom_of_diagonal`), the terms of the Hamiltonian
(`ManyBody.ChargeTerms.isAwayFrom_term`) and their linear combinations are examples.

These statements mention no gauge theory and belong in QICLean.

*Source.* Tong, Albert, McClean, Preskill and Su, arXiv:2110.06942, `main_quantum.tex`, line 486,
raise the question: "For local observables in lattice models with a finite speed limit for
information propagation, one intuitively expects the observable error to also have a bound that
respects this locality." The theorem proves such a bound for bounded local observables. For the
terms, the leakage and the truncation, the same source, lines 593–684, 898–904
(`thm:long_time_bound2`) and 954–971 (`thm:truncate_ham`).
-/

open LGT ProductFormula NormedSpace
open scoped lp Nat InnerProductSpace

noncomputable section

namespace ManyBody

/-! ### Comparison of two bounded evolutions in one observable -/

section Bounded

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {τ : Type*} [Fintype τ]

theorem UnitaryFlow.ofBounded_apply' (H : E →L[ℂ] E) (hH : IsSelfAdjoint H) (t : ℝ) (x : E) :
    UnitaryFlow.ofBounded H hH t x = exp (t • (-Complex.I) • H) x := by
  rw [UnitaryFlow.ofBounded_apply, ← Complex.coe_smul, smul_smul, mul_comm]

/-- **Two evolutions in one observable.** Let `H - H' = ∑_a D_a` with `H`, `H'` and `D_a` bounded
and self-adjoint, `ψ(s) = e^{-isH} x` and `O'(s) = e^{isH'} O e^{-isH'}`. The difference of the
expectation values of `O` at time `t` is at most
`∫_0^{|t|} (2 ‖O‖ ‖x‖ ∑_{a ∈ n} ‖D_a ψ‖ + ‖x‖² ∑_{a ∉ n} ‖[D_a, O']‖)` for every set `n` of terms:
for the terms of `n` the state is used, for the others the locality of the observable. The integral
is replaced by a function `B` with a derivative that bounds the integrand. -/
theorem norm_inner_ofBounded_sub_le [DecidableEq τ] {H H' O : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (hH' : IsSelfAdjoint H') {D : τ → E →L[ℂ] E} (hD : ∀ a, IsSelfAdjoint (D a))
    (hHD : H - H' = ∑ a, D a) (n : Finset τ) (x : E) (t : ℝ) {B B' : ℝ → ℝ} (hB0 : 0 ≤ B 0)
    (hB : ∀ s, HasDerivAt B (B' s) s)
    (hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      |t| * (2 * ‖O‖ * ‖x‖ * ∑ a ∈ n, ‖D a (UnitaryFlow.ofBounded H hH (t * s) x)‖ +
        ‖x‖ ^ 2 * ∑ a ∈ nᶜ, ‖⁅D a, exp ((-(t * (1 - s))) • (-Complex.I) • H') * O *
          exp ((t * (1 - s)) • (-Complex.I) • H')⁆‖) ≤ B' s) :
    ‖⟪UnitaryFlow.ofBounded H hH t x, O (UnitaryFlow.ofBounded H hH t x)⟫_ℂ -
      ⟪UnitaryFlow.ofBounded H' hH' t x, O (UnitaryFlow.ofBounded H' hH' t x)⟫_ℂ‖ ≤ B 1 := by
  set V := UnitaryFlow.ofBounded H hH with hV
  set V' := UnitaryFlow.ofBounded H' hH' with hV'
  set X : E →L[ℂ] E := (-Complex.I) • H with hX
  set X' : E →L[ℂ] E := (-Complex.I) • H' with hX'
  have hVe : ∀ s y, V s y = exp (s • X) y := UnitaryFlow.ofBounded_apply' H hH
  have hVe' : ∀ s y, V' s y = exp (s • X') y := UnitaryFlow.ofBounded_apply' H' hH'
  set W : ℝ → E := fun s ↦ V' (t * (1 - s)) (V (t * s) x) with hW
  have hWd : ∀ s, HasDerivAt W (V' (t * (1 - s)) (t • (X - X') (V (t * s) x))) s := fun s ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ exp ((t * s) • X)) (t • (X * exp ((t * s) • X))) s :=
      (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (t * s)).scomp s
        (by simpa using (hasDerivAt_id s).const_mul t)
    have h2 : HasDerivAt (fun s : ℝ ↦ exp ((t * (1 - s)) • X'))
        ((-t) • (exp ((t * (1 - s)) • X') * X')) s :=
      (hasDerivAt_exp_smul_const (𝕂 := ℝ) X' (t * (1 - s))).scomp (h := fun s : ℝ ↦ t * (1 - s)) s
        (by simpa using ((hasDerivAt_id s).const_sub 1).const_mul t)
    have h3 := ((ContinuousLinearMap.apply ℂ E x).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s
      (h2.mul h1)
    refine (h3.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)
    · change ((-t) • (exp ((t * (1 - s)) • X') * X') * exp ((t * s) • X) +
        exp ((t * (1 - s)) • X') * t • (X * exp ((t * s) • X))) x = _
      rw [hVe', hVe, add_apply, mul_apply_eq_comp, mul_apply_eq_comp, FunLike.coe_smul,
        Pi.smul_apply, FunLike.coe_smul, Pi.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp,
        ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.map_smul_of_tower, sub_apply,
        map_sub, smul_sub, neg_smul]
      abel
    · change V' (t * (1 - u)) (V (t * u) x) = exp ((t * (1 - u)) • X') (exp ((t * u) • X) x)
      rw [hVe', hVe]
  -- the integrand
  have hEd : ∀ s, HasDerivAt (fun s ↦ ⟪W s, O (W s)⟫_ℂ)
      (⟪W s, O (V' (t * (1 - s)) (t • (X - X') (V (t * s) x)))⟫_ℂ +
        ⟪V' (t * (1 - s)) (t • (X - X') (V (t * s) x)), O (W s)⟫_ℂ) s := fun s ↦
    (hWd s).inner (𝕜 := ℂ) ((O.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hWd s))
  have hEb : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ‖⟪W s, O (V' (t * (1 - s)) (t • (X - X') (V (t * s) x)))⟫_ℂ +
        ⟪V' (t * (1 - s)) (t • (X - X') (V (t * s) x)), O (W s)⟫_ℂ‖ ≤ B' s := fun s hs ↦ by
    refine le_trans ?_ (hbound s hs)
    set u := t * (1 - s) with hu
    set ψ := V (t * s) x with hψ
    set Z : E →L[ℂ] E := exp ((-u) • X') * O * exp (u • X') with hZ
    have hZa : ∀ y, Z y = V' (-u) (O (V' u y)) := fun y ↦ by
      rw [hVe', hVe', hZ]; rfl
    have hZn : ∀ y, ‖Z y‖ ≤ ‖O‖ * ‖y‖ := fun y ↦ by
      rw [hZa, (V' _).norm_map]
      exact (O.le_opNorm _).trans_eq (by rw [(V' u).norm_map])
    have hψn : ‖ψ‖ = ‖x‖ := (V _).norm_map x
    have h1 : ∀ y z, ⟪V' u y, O (V' u z)⟫_ℂ = ⟪y, Z z⟫_ℂ := fun y z ↦ by
      rw [V'.inner_apply_left, hZa]
    have h2 : (X - X') ψ = (-Complex.I) • ∑ a, D a ψ := by
      rw [hX, hX', ← smul_sub, hHD, FunLike.coe_smul, Pi.smul_apply, _root_.sum_apply]
    have h3 : ⟪W s, O (V' u (t • (X - X') ψ))⟫_ℂ + ⟪V' u (t • (X - X') ψ), O (W s)⟫_ℂ =
        (-(Complex.I * t)) * ∑ a, (⟪ψ, Z (D a ψ)⟫_ℂ - ⟪D a ψ, Z ψ⟫_ℂ) := by
      change ⟪V' u ψ, _⟫_ℂ + ⟪_, O (V' u ψ)⟫_ℂ = _
      rw [h1, h1, h2, ← Complex.coe_smul, smul_smul, map_smul, inner_smul_right, inner_smul_left,
        map_sum, inner_sum, sum_inner, Finset.sum_sub_distrib, map_mul, map_neg, Complex.conj_I,
        Complex.conj_ofReal]
      ring
    have hnear : ∀ a, ‖⟪ψ, Z (D a ψ)⟫_ℂ - ⟪D a ψ, Z ψ⟫_ℂ‖ ≤ 2 * ‖O‖ * ‖x‖ * ‖D a ψ‖ := fun a ↦
      calc _ ≤ ‖ψ‖ * ‖Z (D a ψ)‖ + ‖D a ψ‖ * ‖Z ψ‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
        _ ≤ ‖x‖ * (‖O‖ * ‖D a ψ‖) + ‖D a ψ‖ * (‖O‖ * ‖x‖) := by
            have := hZn (D a ψ); have := hZn ψ
            rw [hψn] at this ⊢
            gcongr
        _ = _ := by ring
    have hfar : ∀ a, ‖⟪ψ, Z (D a ψ)⟫_ℂ - ⟪D a ψ, Z ψ⟫_ℂ‖ ≤ ‖x‖ ^ 2 * ‖⁅D a, Z⁆‖ := fun a ↦ by
      have h4 : ⟪D a ψ, Z ψ⟫_ℂ = ⟪ψ, D a (Z ψ)⟫_ℂ :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 (hD a) _ _
      have h5 : ⟪ψ, Z (D a ψ)⟫_ℂ - ⟪D a ψ, Z ψ⟫_ℂ = -⟪ψ, ⁅D a, Z⁆ ψ⟫_ℂ := by
        rw [h4, Ring.lie_def, sub_apply, inner_sub_right, neg_sub]; rfl
      rw [h5, norm_neg]
      calc _ ≤ ‖ψ‖ * (‖⁅D a, Z⁆‖ * ‖ψ‖) := (norm_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ = _ := by rw [hψn]; ring
    rw [h3, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (abs_nonneg t)
    rw [← Finset.sum_add_sum_compl n, Finset.mul_sum, Finset.mul_sum]
    exact add_le_add (Finset.sum_le_sum fun a _ ↦ hnear a) (Finset.sum_le_sum fun a _ ↦ hfar a)
  have h0 : W 0 = V' t x := by simp only [hW, mul_zero, sub_zero, mul_one, V.map_zero]
  have h1 : W 1 = V t x := by simp only [hW, sub_self, mul_zero, mul_one, V'.map_zero]
  have hmv := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := 1)
    (f := fun s ↦ ⟪W s, O (W s)⟫_ℂ - ⟪W 0, O (W 0)⟫_ℂ) (B := B) (B' := B')
    (fun s _ ↦ ((hEd s).sub_const _).continuousAt.continuousWithinAt)
    (fun s _ ↦ ((hEd s).sub_const _).hasDerivWithinAt) (by simpa using hB0) hB hEb
    ⟨zero_le_one, le_rfl⟩
  rwa [h0, h1] at hmv

end Bounded

/-! ### The truncation error -/

variable {κ M τ I ι : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-- **The term `a` is away from the observable `O`**: `O` commutes with `T_a` and changes none of
the functions `q_i` of the configuration, such as charges or energies, and none of the heights that
`T_a` changes. -/
structure IsAwayFrom {Q : Type*} (b : Module.Basis κ ℂ M) (T : τ → Module.End ℂ M)
    (q : I → κ → Q) (r : I → Finset τ) (f : ι → κ → ℕ) (s : ι → Finset τ)
    (O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (a : τ) : Prop where
  /-- The observable commutes with the term. -/
  commute : Commute (extendL2 b (T a)) O
  /-- The observable preserves the functions `q_i` of the term. -/
  charge_eq : ∀ i, a ∈ r i → ∀ k j, O (toL2 b (b k)) j ≠ 0 → q i j = q i k
  /-- The observable preserves the heights of the term. -/
  height_eq : ∀ i, a ∈ s i → ∀ k j, O (toL2 b (b k)) j ≠ 0 → f i j = f i k

namespace IsAwayFrom

variable {T : τ → Module.End ℂ M} {Q : Type*} {q : I → κ → Q} {r : I → Finset τ} {f : ι → κ → ℕ}
  {s : ι → Finset τ} {O O' : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {a : τ}

theorem add (h : IsAwayFrom b T q r f s O a) (h' : IsAwayFrom b T q r f s O' a) :
    IsAwayFrom b T q r f s (O + O') a := by
  have key : ∀ k j, (O + O') (toL2 b (b k)) j ≠ 0 →
      O (toL2 b (b k)) j ≠ 0 ∨ O' (toL2 b (b k)) j ≠ 0 := fun k j hj ↦ by
    by_contra! h0
    refine hj ?_
    change O (toL2 b (b k)) j + O' (toL2 b (b k)) j = 0
    rw [h0.1, h0.2, add_zero]
  exact ⟨h.commute.add_right h'.commute,
    fun i hi k j hj ↦ (key k j hj).elim (h.charge_eq i hi k j) (h'.charge_eq i hi k j),
    fun i hi k j hj ↦ (key k j hj).elim (h.height_eq i hi k j) (h'.height_eq i hi k j)⟩

theorem smul (h : IsAwayFrom b T q r f s O a) (z : ℂ) : IsAwayFrom b T q r f s (z • O) a := by
  have key : ∀ k j, (z • O) (toL2 b (b k)) j ≠ 0 → O (toL2 b (b k)) j ≠ 0 := fun k j hj h0 ↦ by
    refine hj ?_
    change z * O (toL2 b (b k)) j = 0
    rw [h0, mul_zero]
  exact ⟨h.commute.smul_right z, fun i hi k j hj ↦ h.charge_eq i hi k j (key k j hj),
    fun i hi k j hj ↦ h.height_eq i hi k j (key k j hj)⟩

/-- Away from a term with respect to the functions `q_i`, such as charges, is away from it with
respect to functions `ω_i` of the `q_i`, such as energies. -/
theorem of_eq {Q' : Type*} {ω : I → κ → Q'} (h : IsAwayFrom b T q r f s O a)
    (hω : ∀ i j k, q i j = q i k → ω i j = ω i k) : IsAwayFrom b T ω r f s O a :=
  ⟨h.commute, fun i hi k j hj ↦ hω i j k (h.charge_eq i hi k j hj), h.height_eq⟩

end IsAwayFrom

namespace ChargeTerms

variable {D : I → Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ} {ω : I → κ → ℝ}
  {r : I → Finset τ} {f : ι → κ → ℕ} {s : ι → Finset τ}
  {rel : τ → τ → Prop} (h : ChargeTerms b D T c ω r f s rel)

variable (b T f s) in
/-- The term `a` truncated to the heights at most `L` among those that it changes. -/
def truncatedTerm (L : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] (a : τ) :
    Module.End ℂ M :=
  cutoffEnd b (fun j ↦ ∀ i, a ∈ s i → f i j ≤ L) * T a *
    cutoffEnd b fun j ↦ ∀ i, a ∈ s i → f i j ≤ L

section Observables

include h

/-- **The terms of the Hamiltonian as observables**: a term is away from the terms unrelated to
it. -/
theorem isAwayFrom_term {Q : Type*} {q : I → κ → Q}
    (hq : ∀ i a, a ∉ r i → ∀ k j, b.repr (T a (b k)) j ≠ 0 → q i j = q i k) {a a' : τ}
    (haa : ¬rel a a') : IsAwayFrom b T q r f s (extendL2 b (T a')) a where
  commute := by
    change _ * _ = _ * _
    rw [← extendL2_mul (h.nonneg _) (h.bounded _) (h.bounded _),
      ← extendL2_mul (h.nonneg _) (h.bounded _) (h.bounded _), (h.commute a a' haa).eq]
  charge_eq i hi k j hj := by
    rw [extendL2_toL2 (h.bounded a'), toL2_apply] at hj
    exact hq i a' (h.notMem_energy a a' haa i hi) k j hj
  height_eq i hi k j hj := by
    rw [extendL2_toL2 (h.bounded a'), toL2_apply] at hj
    exact h.height_eq (h.notMem_height a a' haa i hi) hj

/-- **Functions of the configuration as observables**: a bounded function `w` of the configuration
is away from the terms that do not change it. -/
theorem isAwayFrom_of_diagonal {Q : Type*} {q : I → κ → Q} {A : Module.End ℂ M} {w : κ → ℝ}
    {C : ℝ} (hA : ∀ k, A (b k) = (w k : ℂ) • b k) (hC : IsL2Bounded b A C) {a : τ}
    (ha : ∀ k j, b.repr (T a (b k)) j ≠ 0 → w j = w k) :
    IsAwayFrom b T q r f s (extendL2 b A) a := by
  classical
  have h1 : ∀ k j, extendL2 b A (toL2 b (b k)) j ≠ 0 → j = k := fun k j hj ↦ by
    by_contra hne
    refine hj ?_
    rw [extendL2_toL2 hC, toL2_apply, hA, map_smul, Finsupp.smul_apply, b.repr_self,
      Finsupp.single_eq_of_ne hne, smul_zero]
  refine ⟨((isMultiplication_extendL2 hA hC).commute_of_apply_ne_zero (b := b)
    fun k j hj ↦ ?_).symm, fun i' _ k j hj ↦ by rw [h1 k j hj], fun i' _ k j hj ↦ by
      rw [h1 k j hj]⟩
  rw [extendL2_toL2 (h.bounded a), toL2_apply] at hj
  exact ha k j hj

end Observables

section TruncatedTerm

variable (L L' : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L]
  [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L']

include h

theorem isL2Bounded_truncatedTerm (a : τ) : IsL2Bounded b (truncatedTerm b T f s L a) (c a) :=
  (h.bounded a).cutoff _ (h.nonneg a)

omit h in
theorem repr_truncatedTerm_ne_zero {a : τ} {k j : κ}
    (hj : b.repr (truncatedTerm b T f s L a (b k)) j ≠ 0) : b.repr (T a (b k)) j ≠ 0 := by
  rw [truncatedTerm, repr_cutoffEnd_mul_mul] at hj
  split_ifs at hj with h1 h2
  · exact hj
  · exact absurd rfl hj
  · exact absurd rfl hj

/-- An operator that commutes with a term and preserves its heights commutes with the truncated
term. -/
theorem commute_extendL2_truncatedTerm {a : τ} {X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hX : Commute (extendL2 b (T a)) X)
    (hf : ∀ i, a ∈ s i → ∀ k j, X (toL2 b (b k)) j ≠ 0 → f i j = f i k) :
    Commute (extendL2 b (truncatedTerm b T f s L a)) X := by
  set P := cutoffEnd b fun j ↦ ∀ i, a ∈ s i → f i j ≤ L with hP
  have hPd : ∀ k, P (b k) = ((if ∀ i, a ∈ s i → f i k ≤ L then 1 else 0 : ℝ) : ℂ) • b k :=
    fun k ↦ by rw [hP, cutoffEnd_basis]; split_ifs <;> simp
  have hPb : IsL2Bounded b P 1 := isL2Bounded_of_diagonal hPd zero_le_one fun k ↦ by
    split_ifs <;> simp
  have hPX : Commute (extendL2 b P) X :=
    (isMultiplication_extendL2 hPd hPb).commute_of_apply_ne_zero (b := b) fun k j hj ↦ by
      have : (∀ i, a ∈ s i → f i j ≤ L) ↔ ∀ i, a ∈ s i → f i k ≤ L :=
        forall_congr' fun i ↦ forall_congr' fun hi ↦ by rw [hf i hi k j hj]
      simp only [this]
  have h1 : extendL2 b (truncatedTerm b T f s L a) =
      extendL2 b P * extendL2 b (T a) * extendL2 b P := by
    have hPT : IsL2Bounded b (P * T a) (1 * c a) := fun x ↦ (hPb _).trans
      ((mul_le_mul_of_nonneg_left (h.bounded a x) zero_le_one).trans_eq (mul_assoc _ _ _).symm)
    rw [truncatedTerm, ← hP, extendL2_mul (mul_nonneg zero_le_one (h.nonneg a)) hPT hPb,
      extendL2_mul zero_le_one hPb (h.bounded a)]
  rw [h1]
  exact (hPX.mul_left hX).mul_left hPX

/-- Unrelated truncated terms commute, also when they are truncated differently. -/
theorem commute_truncatedTerm {a a' : τ} (haa : ¬rel a a') :
    Commute (extendL2 b (truncatedTerm b T f s L a))
      (extendL2 b (truncatedTerm b T f s L' a')) := by
  refine h.commute_extendL2_truncatedTerm L (h.commute_extendL2_truncatedTerm L'
    (h.isAwayFrom_term h.energy_eq haa).commute.symm
    fun i hi k j hj ↦ ?_).symm fun i hi k j hj ↦ ?_
  · rw [extendL2_toL2 (h.bounded a), toL2_apply] at hj
    exact h.height_eq (fun hi' ↦ h.notMem_height a a' haa i hi' hi) hj
  · rw [extendL2_toL2 (h.isL2Bounded_truncatedTerm L' a'), toL2_apply] at hj
    exact h.height_eq (h.notMem_height a a' haa i hi) (repr_truncatedTerm_ne_zero L' hj)

/-- **The difference of two truncations of a term acts only on configurations at the cutoff**: for
`L ≤ L'`, a state `y` in which each of the at most `n` heights of the term is less than `L` except
with an amplitude `ε` has `‖(T_a^{L'} - T_a^L) y‖ ≤ 2 c_a √n ε`. -/
theorem norm_truncatedTerm_sub_apply_le [Finite ι] (hL : L ≤ L') (a : τ) {n : ℕ}
    (hn : {i | a ∈ s i}.ncard ≤ n) {ε : ℝ} (hε : 0 ≤ ε) {y : ℓ²(κ, ℂ)}
    (hy : ∀ i, a ∈ s i → ‖y - (cutoffSpace fun j ↦ f i j < L).starProjection y‖ ≤ ε) :
    ‖(extendL2 b (truncatedTerm b T f s L' a) - extendL2 b (truncatedTerm b T f s L a)) y‖ ≤
      2 * c a * (√n * ε) := by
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
  have h3 : (extendL2 b (truncatedTerm b T f s L' a) - extendL2 b (truncatedTerm b T f s L a)) z =
      0 := by
    refine (eqOn_cutoffSpace (S' := (0 : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ))) b (fun k hk ↦ ?_) hzK).trans rfl
    rw [sub_apply, extendL2_toL2 (h.isL2Bounded_truncatedTerm L' a),
      extendL2_toL2 (h.isL2Bounded_truncatedTerm L a), ← map_sub, zero_apply,
      (toL2 b).map_eq_zero_iff (toL2_injective b)]
    refine b.ext_elem fun j ↦ ?_
    rw [map_sub, Finsupp.sub_apply, map_zero, Finsupp.zero_apply, truncatedTerm, truncatedTerm,
      repr_cutoffEnd_mul_mul, repr_cutoffEnd_mul_mul]
    by_cases hj : b.repr (T a (b k)) j = 0
    · simp [hj]
    have h4 : ∀ i, a ∈ s i → f i j ≤ L := fun i hi ↦
      ((h.height i).le_of_mem a hi k j hj).trans (hk ⟨i, hi⟩)
    have h5 : ∀ i, a ∈ s i → f i k ≤ L := fun i hi ↦ (hk ⟨i, hi⟩).le
    rw [ite_eq_left h4, ite_eq_left h5, ite_eq_left fun i hi ↦ (h4 i hi).trans hL,
      ite_eq_left fun i hi ↦ (h5 i hi).trans hL, sub_self]
  have h6 : ‖extendL2 b (truncatedTerm b T f s L' a) - extendL2 b (truncatedTerm b T f s L a)‖ ≤
      2 * c a := (norm_sub_le _ _).trans ((add_le_add
    (norm_extendL2_le (h.nonneg a) (h.isL2Bounded_truncatedTerm L' a))
    (norm_extendL2_le (h.nonneg a) (h.isL2Bounded_truncatedTerm L a))).trans_eq (by ring))
  calc _ = ‖(extendL2 b (truncatedTerm b T f s L' a) - extendL2 b (truncatedTerm b T f s L a))
        (y - z)‖ := by rw [map_sub, h3, sub_zero]
    _ ≤ 2 * c a * ‖y - z‖ := ContinuousLinearMap.le_of_opNorm_le _ h6 _
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (mul_nonneg zero_le_two (h.nonneg a))

end TruncatedTerm

section Window

variable [Fintype τ] [Fintype I] [Finite ι] [DecidableRel rel] {χ g μ : ℝ} {k m R n : ℕ}
  {d : τ → ℕ} {t₀ : Set τ} [DecidablePred (· ∈ t₀)] {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}

include h

omit [Finite ι] [DecidableRel rel] in
/-- **The amplitude of a height at the cutoff.** In the evolution with truncated terms, a state of
height at most `k` has at time `t` an amplitude at most `(χ|t|)^m / m!` on heights at least
`k + m`. -/
theorem norm_sub_starProjection_truncated_le (L : ℕ)
    [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] {i : ι} (hχ : ∑ a ∈ s i, c a ≤ χ)
    {U : UnitaryFlow ℓ²(κ, ℂ)}
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, truncatedTerm b T f s L a)) {x : ℓ²(κ, ℂ)}
    (hx : x ∈ cutoffSpace fun j ↦ f i j ≤ k) (m : ℕ) (t : ℝ) :
    ‖U t x - (cutoffSpace fun j ↦ f i j < k + m).starProjection (U t x)‖ ≤
      (χ * |t|) ^ m / m ! * ‖x‖ := by
  have hdiag : ∀ k, (∑ i, D i) (b k) = ((∑ i, ω i k : ℝ) : ℂ) • b k := fun k ↦ by
    simp only [LinearMap.sum_apply, h.diag, Finset.sum_smul, Complex.ofReal_sum]
  rcases m with _ | m
  · refine (Leakage.norm_sub_starProjection_le_of_mem (Submodule.zero_mem _) _).trans ?_
    simp
  have h1 := hU.leakage (h.isDiagonalAddTerms.cutoffTerms hdiag
    fun a j ↦ ∀ i, a ∈ s i → f i j ≤ L) (f := f i) (s := s i)
    ⟨fun a ha k j hj ↦ (h.height i).le_of_notMem a ha k j (repr_truncatedTerm_ne_zero L hj),
      fun a ha k j hj ↦ (h.height i).le_of_mem a ha k j (repr_truncatedTerm_ne_zero L hj)⟩
    hx m t
  have h2 : (cutoffSpace fun j ↦ f i j < k + (m + 1)) = cutoffSpace fun j ↦ f i j ≤ k + m := by
    congr 1; funext j; exact propext Nat.lt_succ_iff
  rw [starProjection_congr h2]
  refine h1.trans ?_
  have := Finset.sum_nonneg fun a (_ : a ∈ s i) ↦ h.nonneg a
  gcongr

/-- **The truncation error of a local observable, between two cutoffs.** The bound of
`ManyBody.IsGeneratedBy.norm_inner_sub_inner_truncation_le` for the theory with the cutoff
`k + m` and the theory with any larger cutoff `L'`, on which the bound does not depend. -/
theorem norm_inner_sub_inner_le_of_cutoff (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ)
    (hB : ∀ L i, ∃ B, ∀ k, (∀ l, f l k ≤ L) → |ω i k| ≤ B)
    (hn : ∀ a, {i | a ∈ s i}.ncard ≤ n) (hrel : ∀ a a', rel a a' → rel a' a) (hg0 : 0 ≤ g)
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hd : ∀ a a', rel a a' → d a' ≤ d a + 1)
    (hdO : ∀ a ∈ t₀, d a = 0) (hO : ∀ a, a ∉ t₀ → IsAwayFrom b T ω r f s O a) (hμ : 1 ≤ μ)
    {L' : ℕ} (hL' : k + m ≤ L')
    [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m]
    [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L'] {U U' : UnitaryFlow ℓ²(κ, ℂ)}
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, truncatedTerm b T f s L' a))
    (hU' : IsGeneratedBy b U' (∑ i, D i + ∑ a, truncatedTerm b T f s (k + m) a))
    {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) (t : ℝ) :
    ‖⟪U t x, O (U t x)⟫_ℂ - ⟪U' t x, O (U' t x)⟫_ℂ‖ ≤
      4 * ‖O‖ * (√n * (∑ a with d a < R, c a) * (|t| * (χ * |t|) ^ m / (m + 1)!) +
        (∑ a with a ∈ t₀, c a) * (|t| * (Real.exp (2 * (μ * g) * |t|) / μ ^ R))) *
          ‖x‖ ^ 2 := by
  classical
  have hc := h.nonneg
  -- the diagonal terms, bounded outside the window
  choose B hB' using hB L'
  set ω₂ : I → κ → ℝ := fun i k ↦ if |ω i k| ≤ B i then ω i k else 0 with hω₂
  set D₂ : I → Module.End ℂ M := fun i ↦ b.constr ℂ fun k ↦ (ω₂ i k : ℂ) • b k with hD₂
  have hD₂d : ∀ i k, D₂ i (b k) = (ω₂ i k : ℂ) • b k := fun i k ↦ b.constr_basis ℂ _ k
  have hD₂b : ∀ i, IsL2Bounded b (D₂ i) |B i| := fun i ↦
    isL2Bounded_of_diagonal (hD₂d i) (abs_nonneg _) fun k ↦ by
      simp only [hω₂]
      split_ifs with hk
      · exact hk.trans (le_abs_self _)
      · simp
  have hω₂q : ∀ i j k, ω i j = ω i k → ω₂ i j = ω₂ i k := fun i j k hq ↦ by
    simp only [hω₂, hq]
  have hω₂w : ∀ i k, (∀ l, f l k ≤ L') → ω₂ i k = ω i k := fun i k hk ↦
    ite_eq_left (hB' i k hk)
  have hD₂m : ∀ i, IsMultiplication (extendL2 b (D₂ i)) (ω₂ i) := fun i ↦
    isMultiplication_extendL2 (hD₂d i) (hD₂b i)
  -- the bounded Hamiltonians
  let Tr : ∀ (L : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L], τ →
    Module.End ℂ M := fun L _ a ↦ truncatedTerm b T f s L a
  have hTb : ∀ (L : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] (a : τ),
      IsL2Bounded b (Tr L a) (c a) := fun L _ a ↦ h.isL2Bounded_truncatedTerm L a
  have hTs : ∀ (L : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] (a : τ) x y,
      basisInner b (Tr L a x) y = basisInner b x (Tr L a y) := fun L _ a ↦
    basisInner_cutoff _ (h.symm a)
  have hDs : ∀ x y, basisInner b ((∑ i, D₂ i) x) y = basisInner b x ((∑ i, D₂ i) y) :=
    basisInner_apply_of_diagonal (a := fun k ↦ ∑ i, ω₂ i k) fun k ↦ by
      simp only [LinearMap.sum_apply, hD₂d, Finset.sum_smul, Complex.ofReal_sum]
  have hDb : IsL2Bounded b (∑ i, D₂ i) (∑ i, |B i|) := IsL2Bounded.sum _ fun i _ ↦ hD₂b i
  have hTsum : ∀ (L : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L],
      IsL2Bounded b (∑ a, Tr L a) (∑ a, c a) := fun L _ ↦ IsL2Bounded.sum _ fun a _ ↦ hTb L a
  have hTsums : ∀ (L : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] x y,
      basisInner b ((∑ a, Tr L a) x) y = basisInner b x ((∑ a, Tr L a) y) := fun L _ x y ↦ by
    simp only [LinearMap.sum_apply, map_sum, hTs]
  have hsa : ∀ (L : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L],
      IsSelfAdjoint (extendL2 b (∑ i, D₂ i + ∑ a, Tr L a)) := fun L _ ↦
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
      (isSymmetric_extendL2 (hDb.add (hTsum L)) fun x y ↦ by
        rw [LinearMap.add_apply, LinearMap.add_apply, map_add, LinearMap.add_apply, map_add, hDs,
          hTsums])
  have hsum : ∀ (L : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L],
      extendL2 b (∑ i, D₂ i + ∑ a, Tr L a) =
        ∑ i, extendL2 b (D₂ i) + ∑ a, extendL2 b (Tr L a) := fun L _ ↦ by
    rw [← extendL2_sum _ fun i _ ↦ hD₂b i, ← extendL2_sum _ fun a _ ↦ hTb L a]
    exact extendL2_eq_of_toL2 (hDb.add (hTsum L)) fun y ↦ by
      rw [add_apply, extendL2_toL2 hDb, extendL2_toL2 (hTsum L), LinearMap.add_apply, map_add]
  -- the evolutions are those of the bounded Hamiltonians
  have hflow : ∀ (L : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L], k ≤ L → L ≤ L' →
      ∀ {V : UnitaryFlow ℓ²(κ, ℂ)}, IsGeneratedBy b V (∑ i, D i + ∑ a, Tr L a) → ∀ t,
        V t x = UnitaryFlow.ofBounded _ (hsa L) t x := fun L _ hkL hLL V hV t ↦ by
    refine hV.apply_eq_ofBounded (ω := fun k ↦ ∑ i, ω i k) (p := fun j ↦ ∀ i, f i j ≤ L)
      (fun k ↦ by simp only [LinearMap.sum_apply, h.diag, Finset.sum_smul, Complex.ofReal_sum])
      (hTsum L) (hTsums L) (fun k hk j hj ↦ h.repr_truncated_ne_zero Finset.univ hk hj)
      (ω₂ := fun k ↦ ∑ i, ω₂ i k)
      (fun k ↦ by simp only [LinearMap.sum_apply, hD₂d, Finset.sum_smul, Complex.ofReal_sum])
      hDb (fun k hk ↦ Finset.sum_congr rfl fun i _ ↦ hω₂w i k fun l ↦ (hk l).trans hLL)
      (hsa L) t ?_
    rw [← iInf_cutoffSpace fun i j ↦ f i j ≤ L]
    exact (Submodule.mem_iInf _).2 fun i ↦ monotone_cutoffSpace (f i) hkL (hx i)
  -- the amplitude of a link at the cutoff
  have hleak : ∀ (i : ι) (u : ℝ), ‖UnitaryFlow.ofBounded _ (hsa L') u x -
      (cutoffSpace fun j ↦ f i j < k + m).starProjection
        (UnitaryFlow.ofBounded _ (hsa L') u x)‖ ≤ (χ * |u|) ^ m / m ! * ‖x‖ := fun i u ↦ by
    rw [← hflow L' ((Nat.le_add_right k m).trans hL') le_rfl hU u]
    exact h.norm_sub_starProjection_truncated_le L' (hχ i) hU (hx i) m u
  -- the terms and the observable, for the propagation bound
  set X₀ : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := (-Complex.I) • ∑ i, extendL2 b (D₂ i) with hX₀
  set Y : τ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun a ↦
    (-Complex.I) • ∑ i with a ∈ r i, extendL2 b (D₂ i) with hY
  set T' : τ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun a ↦
    (-Complex.I) • extendL2 b (Tr (k + m) a) with hT'
  have hnI : ∀ X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), ‖(-Complex.I) • X‖ = ‖X‖ := fun X ↦ by
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
  have hXY : ∀ a, X₀ - Y a = (-Complex.I) • ∑ i with a ∉ r i, extendL2 b (D₂ i) := fun a ↦ by
    rw [hX₀, hY, ← smul_sub, ← Finset.sum_filter_add_sum_filter_not Finset.univ (a ∈ r ·),
      add_sub_cancel_left]
  have hcomm : ∀ (t : Finset I) (Z : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)),
      (∀ i ∈ t, ∀ k j, Z (toL2 b (b k)) j ≠ 0 → ω i j = ω i k) →
        Commute ((-Complex.I) • ∑ i ∈ t, extendL2 b (D₂ i)) Z := fun t Z hZ ↦
    (Commute.sum_left _ _ _ fun i hi ↦ (hD₂m i).commute_of_apply_ne_zero (b := b)
      fun k j hj ↦ hω₂q i j k (hZ i hi k j hj)).smul_left _
  have hTrq : ∀ (L : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] (a : τ) (i : I),
      a ∉ r i → ∀ k j, extendL2 b (Tr L a) (toL2 b (b k)) j ≠ 0 → ω i j = ω i k :=
    fun L _ a i hi k j hj ↦ by
      rw [extendL2_toL2 (hTb L a), toL2_apply] at hj
      exact h.energy_eq i a hi k j (repr_truncatedTerm_ne_zero L hj)
  have hmem : ∀ (L : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] (a : τ),
      (-Complex.I) • extendL2 b (Tr L a) ∈ localElements X₀ Y T' c rel t₀ O a := fun L _ a ↦ by
    refine ⟨?_, ?_, fun a' ha ↦ ((h.commute_truncatedTerm L (k + m) ha).smul_left _).smul_right _,
      fun ha ↦ (h.commute_extendL2_truncatedTerm L (hO a ha).commute
        (hO a ha).height_eq).smul_left _⟩
    · rw [hnI]; exact norm_extendL2_le (hc a) (hTb L a)
    · rw [hXY]
      exact ((hcomm _ _ fun i hi ↦ hTrq L a i (Finset.mem_filter.1 hi).2).symm).smul_left _
  have hH' : X₀ + ∑ a, T' a = (-Complex.I) • extendL2 b (∑ i, D₂ i + ∑ a, Tr (k + m) a) := by
    rw [hsum, smul_add, Finset.smul_sum (s := Finset.univ (α := τ))]
  have hDsa : IsSelfAdjoint (∑ i, extendL2 b (D₂ i)) := by
    rw [← extendL2_sum _ fun i _ ↦ hD₂b i]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (isSymmetric_extendL2 hDb hDs)
  have hTsa : ∀ (L : ℕ) [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ L] (a : τ),
      IsSelfAdjoint (extendL2 b (Tr L a)) := fun L _ a ↦
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 (isSymmetric_extendL2 (hTb L a) (hTs L a))
  have hfar := fun u : ℝ ↦ sum_commutatorSup_evolution_far_le (X₀ := X₀) (Y := Y) (T := T') (c := c)
    (rel := rel) (s := t₀) (O := O) (expGrowth_neg_I_smul hDsa)
    (fun a ↦ expGrowth_neg_I_smul (hTsa (k + m) a))
    (fun a ↦ (Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
      (hD₂m i).commute (hD₂m j)).smul_left _ |>.smul_right _)
    (fun a a' haa ↦ (hcomm _ _ fun i hi ↦ hTrq (k + m) a' i
      (h.notMem_energy a a' haa i (Finset.mem_filter.1 hi).2)).smul_right _)
    (fun a ha ↦ hcomm _ _ fun i hi ↦ (hO a ha).charge_eq i (Finset.mem_filter.1 hi).2)
    (hmem (k + m)) hrel hd hdO hg0 hg hμ R u
  -- the comparison
  set CR := ∑ a with d a < R, c a with hCR
  set C₀ := ∑ a with a ∈ t₀, c a with hC₀
  set v := Real.exp (2 * (μ * g) * |t|) / μ ^ R with hv
  have hμ0 : 0 < μ := zero_lt_one.trans_le hμ
  have hC₀0 : 0 ≤ C₀ := Finset.sum_nonneg fun a _ ↦ hc a
  rw [hflow L' ((Nat.le_add_right k m).trans hL') le_rfl hU t,
    hflow (k + m) (Nat.le_add_right k m) hL' hU' t]
  refine (norm_inner_ofBounded_sub_le (O := O) (hsa L') (hsa (k + m))
    (D := fun a ↦ extendL2 b (Tr L' a) - extendL2 b (Tr (k + m) a))
    (fun a ↦ (hTsa L' a).sub (hTsa (k + m) a))
    (by rw [hsum, hsum, add_sub_add_left_eq_sub, Finset.sum_sub_distrib])
    (Finset.univ.filter fun a ↦ d a < R) x t
    (B := fun u ↦ 4 * ‖O‖ * (√n * CR * (|t| * (χ * |t|) ^ m / (m + 1)! * u ^ (m + 1)) +
      C₀ * (|t| * v) * u) * ‖x‖ ^ 2)
    (B' := fun u ↦ 4 * ‖O‖ * (√n * CR * (|t| * (χ * |t|) ^ m / m ! * u ^ m) +
      C₀ * (|t| * v)) * ‖x‖ ^ 2) (by simp) (fun u ↦ ?_) fun u hu ↦ ?_).trans (le_of_eq (by simp))
  · have h1 := (((((hasDerivAt_pow (m + 1) u).const_mul (|t| * (χ * |t|) ^ m / (m + 1)!)).const_mul
      (√n * CR)).add ((hasDerivAt_id u).const_mul (C₀ * (|t| * v)))).const_mul
        (4 * ‖O‖)).mul_const (‖x‖ ^ 2)
    refine h1.congr_deriv ?_
    have h2 : ((m + 1)! : ℝ) = (m + 1) * m ! := by rw [Nat.factorial_succ]; push_cast; ring
    have h3 : (m ! : ℝ) ≠ 0 := by positivity
    rw [h2]
    push_cast
    rw [mul_one, show |t| * (χ * |t|) ^ m / ((m + 1) * m !) * ((m + 1) * u ^ m) =
      |t| * (χ * |t|) ^ m / m ! * u ^ m by field_simp]
  · have hu1 : |t * u| ≤ |t| * u := by rw [abs_mul, abs_of_nonneg hu.1]
    have hnear : ∑ a with d a < R, ‖(extendL2 b (Tr L' a) - extendL2 b (Tr (k + m) a))
        (UnitaryFlow.ofBounded _ (hsa L') (t * u) x)‖ ≤
        2 * CR * (√n * ((χ * |t|) ^ m * u ^ m / m ! * ‖x‖)) := by
      rw [hCR, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun a _ ↦ h.norm_truncatedTerm_sub_apply_le (k + m) L' hL' a (hn a)
        (by have := hu.1; positivity) fun i _ ↦ (hleak i (t * u)).trans ?_
      rw [← mul_pow, mul_assoc]
      have := mul_nonneg hχ0 (abs_nonneg (t * u))
      gcongr
    set w := t * (1 - u) with hw
    have hw1 : |w| ≤ |t| := by
      rw [hw, abs_mul]
      refine mul_le_of_le_one_right (abs_nonneg t) ?_
      rw [abs_of_nonneg (by linarith [hu.2])]; linarith [hu.1]
    set Z := exp ((-w) • (-Complex.I) • extendL2 b (∑ i, D₂ i + ∑ a, Tr (k + m) a)) * O *
      exp (w • (-Complex.I) • extendL2 b (∑ i, D₂ i + ∑ a, Tr (k + m) a)) with hZ
    have hfar1 : ∑ a ∈ (Finset.univ.filter fun a ↦ d a < R)ᶜ,
        ‖⁅extendL2 b (Tr L' a) - extendL2 b (Tr (k + m) a), Z⁆‖ ≤
          2 * (2 * C₀ * ‖O‖ * v) := by
      have h1 : ∑ a with R ≤ d a, commutatorSup (localElements X₀ Y T' c rel t₀ O a) Z ≤
          2 * C₀ * ‖O‖ * (Real.exp (2 * (μ * g) * |w|) / μ ^ R) := by
        have h0 := hfar w
        rw [hH'] at h0
        exact h0
      have h2 : (Finset.univ.filter fun a ↦ d a < R)ᶜ = Finset.univ.filter fun a ↦ R ≤ d a := by
        ext a; simp
      rw [h2]
      refine le_trans (Finset.sum_le_sum (g := fun a ↦ 2 * commutatorSup
        (localElements X₀ Y T' c rel t₀ O a) Z) fun a _ ↦ ?_) ?_
      · have hmem' := fun B hB ↦ (show B ∈ localElements X₀ Y T' c rel t₀ O a from hB).1
        have hnl : ∀ X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ), ‖⁅(-Complex.I) • X, Z⁆‖ = ‖⁅X, Z⁆‖ := fun X ↦ by
          rw [← hnI ⁅X, Z⁆, Ring.lie_def, Ring.lie_def, smul_sub, smul_mul_assoc, mul_smul_comm]
        have h3 := norm_lie_le_commutatorSup hmem' (hmem L' a) Z
        have h4 := norm_lie_le_commutatorSup hmem' (hmem (k + m) a) Z
        rw [hnl] at h3 h4
        have h5 : ⁅extendL2 b (Tr L' a) - extendL2 b (Tr (k + m) a), Z⁆ =
            ⁅extendL2 b (Tr L' a), Z⁆ - ⁅extendL2 b (Tr (k + m) a), Z⁆ := by
          simp only [Ring.lie_def, sub_mul, mul_sub]; abel
        rw [h5]
        exact (norm_sub_le _ _).trans ((add_le_add h3 h4).trans_eq (by ring))
      · rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) zero_le_two
        rw [hv]
        gcongr
    calc _ ≤ |t| * (2 * ‖O‖ * ‖x‖ * (2 * CR * (√n * ((χ * |t|) ^ m * u ^ m / m ! * ‖x‖))) +
          ‖x‖ ^ 2 * (2 * (2 * C₀ * ‖O‖ * v))) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left hnear (by positivity))
          (mul_le_mul_of_nonneg_left hfar1 (by positivity))) (abs_nonneg t)
      _ = _ := by ring

end Window

end ChargeTerms

/-! ### The untruncated evolution -/

section Untruncated

variable {D : I → Module.End ℂ M} {T : τ → Module.End ℂ M} {c : τ → ℝ} {ω : I → κ → ℝ}
  {r : I → Finset τ} {f : ι → κ → ℕ} {s : ι → Finset τ}
  {rel : τ → τ → Prop} [Fintype τ] [Fintype I] [Finite ι] [DecidableRel rel] {χ g : ℝ}
  {k m R n : ℕ} {d : τ → ℕ} {t₀ : Set τ} [DecidablePred (· ∈ t₀)] {O : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
  [∀ a, DecidablePred fun j ↦ ∀ i, a ∈ s i → f i j ≤ k + m] {U U' : UnitaryFlow ℓ²(κ, ℂ)}

/-- An expectation value changes by at most `‖O‖ (‖u‖ + ‖v‖) ‖u - v‖`. -/
theorem norm_inner_apply_sub_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (O : E →L[ℂ] E) (u v : E) :
    ‖⟪u, O u⟫_ℂ - ⟪v, O v⟫_ℂ‖ ≤ ‖O‖ * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have h1 : ⟪u, O u⟫_ℂ - ⟪v, O v⟫_ℂ = ⟪u - v, O u⟫_ℂ + ⟪v, O (u - v)⟫_ℂ := by
    rw [map_sub, inner_sub_left, inner_sub_right]; ring
  rw [h1]
  calc _ ≤ ‖u - v‖ * (‖O‖ * ‖u‖) + ‖v‖ * (‖O‖ * ‖u - v‖) :=
        (norm_add_le _ _).trans (add_le_add
          ((norm_inner_le_norm _ _).trans (by gcongr; exact O.le_opNorm _))
          ((norm_inner_le_norm _ _).trans (by gcongr; exact O.le_opNorm _)))
    _ = _ := by ring

/-- The bound of `ManyBody.IsGeneratedBy.norm_inner_sub_inner_truncation_le` for diagonal terms that
are bounded within every cutoff; the bounds do not enter. -/
theorem IsGeneratedBy.norm_inner_sub_inner_truncation_le_of_bounded
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (h : ChargeTerms b D T c ω r f s rel)
    (hU' : IsGeneratedBy b U' (∑ i, D i + ∑ a, ChargeTerms.truncatedTerm b T f s (k + m) a))
    (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ)
    (hB : ∀ L i, ∃ B, ∀ k, (∀ l, f l k ≤ L) → |ω i k| ≤ B)
    (hn : ∀ a, {i | a ∈ s i}.ncard ≤ n) (hrel : ∀ a a', rel a a' → rel a' a) (hg0 : 0 ≤ g)
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hd : ∀ a a', rel a a' → d a' ≤ d a + 1)
    (hdO : ∀ a ∈ t₀, d a = 0) (hO : ∀ a, a ∉ t₀ → IsAwayFrom b T ω r f s O a) {μ : ℝ}
    (hμ : 1 ≤ μ) {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) (t : ℝ) :
    ‖⟪U t x, O (U t x)⟫_ℂ - ⟪U' t x, O (U' t x)⟫_ℂ‖ ≤
      4 * ‖O‖ * (√n * (∑ a with d a < R, c a) * (|t| * (χ * |t|) ^ m / (m + 1)!) +
        (∑ a with a ∈ t₀, c a) * (|t| * (Real.exp (2 * (μ * g) * |t|) / μ ^ R))) *
          ‖x‖ ^ 2 := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  have hdiag : ∀ k, (∑ i, D i) (b k) = ((∑ i, ω i k : ℝ) : ℂ) • b k := fun k ↦ by
    simp only [LinearMap.sum_apply, h.diag, Finset.sum_smul, Complex.ofReal_sum]
  -- the error of the state vanishes as the cutoff is removed
  have hlim : Filter.Tendsto (fun N : ℕ ↦ 2 * ‖O‖ * ‖x‖ * ((√(Fintype.card ι) *
      ((χ * |t|) ^ (N + 1) / (N + 1)!) + Fintype.card ι * ((χ * |t|) ^ (N + 2) / (N + 2)!)) *
        ‖x‖)) Filter.atTop (nhds 0) := by
    have h1 := FloorSemiring.tendsto_pow_div_factorial_atTop (χ * |t|)
    simpa using (((((h1.comp (Filter.tendsto_add_atTop_nat 1)).const_mul √(Fintype.card ι)).add
      ((h1.comp (Filter.tendsto_add_atTop_nat 2)).const_mul (Fintype.card ι : ℝ))).mul_const
        ‖x‖).const_mul (2 * ‖O‖ * ‖x‖))
  refine ge_of_tendsto (by simpa using hlim.const_add _)
    (Filter.eventually_atTop.2 ⟨m, fun N hN ↦ ?_⟩)
  obtain ⟨V, hV, -⟩ := (h.isDiagonalAddTerms.cutoffTerms hdiag
    fun a j ↦ ∀ i, a ∈ s i → f i j ≤ k + N).existsUnique_isGeneratedBy
  have h1 := hU.truncation_terms hdiag h.isDiagonalAddTerms h.height hχ0 hχ hV hx t
  have h2 := h.norm_inner_sub_inner_le_of_cutoff hχ0 hχ hB hn hrel hg0 hg hd hdO hO hμ (R := R)
    (Nat.add_le_add_left hN k) hV hU' hx t
  have h3 := (norm_inner_apply_sub_le O (U t x) (V t x)).trans
    (mul_le_mul_of_nonneg_left h1 (by positivity))
  rw [(U t).norm_map, (V t).norm_map] at h3
  calc _ ≤ ‖⟪V t x, O (V t x)⟫_ℂ - ⟪U' t x, O (U' t x)⟫_ℂ‖ +
        ‖⟪U t x, O (U t x)⟫_ℂ - ⟪V t x, O (V t x)⟫_ℂ‖ := by
          rw [add_comm]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add h2 (h3.trans_eq (by ring))

/-- **The truncation error of a local observable, independent of the volume.** Let `U` be generated
by `H = ∑_i D_i + ∑_a T_a`, with diagonal terms that may be unbounded, and
`U'` by `H̃ = ∑_i D_i + ∑_a P_a T_a P_a`, where `P_a` cuts off the heights that `T_a` changes at
`k + m`. Suppose that

* the terms that raise a given height have total norm at most `χ`, those related to a given term at
  most `g`, and a term changes at most `n` heights;
* the bounded observable `O` is local: every term outside the set `t₀` is away from `O`;
* `d_a` is a distance of the term `a` from `t₀`: zero on `t₀`, and changing by at most one between
  related terms.

For a state `x` of heights at most `k`, every `t`, `μ ≥ 1` and radius `R`,
`|⟨U(t)x, O U(t)x⟩ - ⟨U'(t)x, O U'(t)x⟩| ≤ 4 ‖O‖ (√n ∑_{a : d_a < R} c_a |t| (χ|t|)^m / (m+1)! +
  ∑_{a ∈ t₀} c_a |t| e^{2μg|t|} / μ^R) ‖x‖²`.
Neither the number of terms and of heights nor the diagonal terms enter. -/
theorem IsGeneratedBy.norm_inner_sub_inner_truncation_le
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (h : ChargeTerms b D T c ω r f s rel)
    (hU' : IsGeneratedBy b U' (∑ i, D i + ∑ a, ChargeTerms.truncatedTerm b T f s (k + m) a))
    (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ)
    (hn : ∀ a, {i | a ∈ s i}.ncard ≤ n) (hrel : ∀ a a', rel a a' → rel a' a) (hg0 : 0 ≤ g)
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hd : ∀ a a', rel a a' → d a' ≤ d a + 1)
    (hdO : ∀ a ∈ t₀, d a = 0) (hO : ∀ a, a ∉ t₀ → IsAwayFrom b T ω r f s O a) {μ : ℝ}
    (hμ : 1 ≤ μ) {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) (t : ℝ) :
    ‖⟪U t x, O (U t x)⟫_ℂ - ⟪U' t x, O (U' t x)⟫_ℂ‖ ≤
      4 * ‖O‖ * (√n * (∑ a with d a < R, c a) * (|t| * (χ * |t|) ^ m / (m + 1)!) +
        (∑ a with a ∈ t₀, c a) * (|t| * (Real.exp (2 * (μ * g) * |t|) / μ ^ R))) *
          ‖x‖ ^ 2 := by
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
  have hex := fun R ↦ (ManyBody.existsUnique_isGeneratedBy (hdiag R _) hTb hTs).exists
  have hex' := fun R ↦ (ManyBody.existsUnique_isGeneratedBy (hdiag R _) hTb' hTs').exists
  choose V hV using hex
  choose V' hV' using hex'
  have h1 := IsGeneratedBy.tendsto_clip Finset.univ h.diag hDR hTb hTs hU hV t x
  have h2 := IsGeneratedBy.tendsto_clip Finset.univ h.diag hDR hTb' hTs' hU' hV' t x
  refine le_of_tendsto ((h1.inner ((O.continuous.tendsto _).comp h1)).sub
    (h2.inner ((O.continuous.tendsto _).comp h2))).norm (Filter.Eventually.of_forall fun N ↦ ?_)
  exact (hV N).norm_inner_sub_inner_truncation_le_of_bounded (h.clip N) (hV' N) hχ0 hχ
    (fun _ i ↦ ⟨N, fun k _ ↦ abs_clip_le N _⟩) hn hrel hg0 hg hd hdO
    (fun a ha ↦ (hO a ha).of_eq fun i j k hij ↦ by rw [hij]) hμ hx t

/-- `A e^{-y} ≤ ε` for `y ≥ log(A / ε)`. -/
theorem mul_exp_neg_le {A ε y : ℝ} (hA : 0 ≤ A) (hε : 0 < ε) (h : Real.log (A / ε) ≤ y) :
    A * Real.exp (-y) ≤ ε := by
  rcases hA.eq_or_lt with rfl | hA'
  · rw [zero_mul]; exact hε.le
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_comm₀ (Real.exp_pos y) hε]
  exact (Real.log_le_iff_le_exp (by positivity)).1 h

/-- The bound of `ManyBody.IsGeneratedBy.norm_inner_sub_inner_truncation_le` with `μ = e` is at most
`ε` for the radius and the cutoff of
`ManyBody.IsGeneratedBy.norm_inner_sub_inner_truncation_le_of_le`. -/
theorem local_truncation_bound_le {CR C₀ χ g t ε : ℝ} (hCR0 : 0 ≤ CR) (hC₀0 : 0 ≤ C₀)
    (hχ0 : 0 ≤ χ) (hε : 0 < ε) {n m R : ℕ}
    (hR : 2 * Real.exp 1 * g * |t| + Real.log (8 * C₀ * |t| / ε) ≤ R)
    (hm : Real.exp 2 * (χ * |t|) ≤ m) (hm' : Real.log (8 * √n * CR * |t| / ε) ≤ m) :
    4 * (√n * CR * (|t| * (χ * |t|) ^ m / (m + 1)!) +
      C₀ * (|t| * (Real.exp (2 * (Real.exp 1 * g) * |t|) / Real.exp 1 ^ R))) ≤ ε := by
  have h1 := mul_exp_neg_le (by positivity) hε hm'
  have h2 := mul_exp_neg_le (by positivity) hε (le_sub_iff_add_le'.2 hR)
  have h3 : (χ * |t|) ^ m / (m + 1)! ≤ Real.exp (-m) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by exact_mod_cast Nat.factorial_le (Nat.le_succ m))).trans
      (pow_div_factorial_le_exp_neg (by positivity) hm)
  have h4 : Real.exp (2 * (Real.exp 1 * g) * |t|) / Real.exp 1 ^ R =
      Real.exp (-(R - 2 * Real.exp 1 * g * |t|)) := by
    rw [← Real.exp_natCast_mul, mul_one, ← Real.exp_sub]; congr 1; ring
  rw [h4, mul_div_assoc]
  calc _ ≤ 4 * (√n * CR * (|t| * Real.exp (-m)) +
        C₀ * (|t| * Real.exp (-(R - 2 * Real.exp 1 * g * |t|)))) := by gcongr
    _ = 1 / 2 * (8 * √n * CR * |t| * Real.exp (-m)) + 1 / 2 * (8 * C₀ * |t| *
        Real.exp (-(R - 2 * Real.exp 1 * g * |t|))) := by ring
    _ ≤ 1 / 2 * ε + 1 / 2 * ε := by gcongr
    _ = ε := by ring

/-- **The cutoff for a local observable, independent of the volume.** In the situation of
`ManyBody.IsGeneratedBy.norm_inner_sub_inner_truncation_le` the error is at most `ε ‖O‖ ‖x‖²` if
`R ≥ 2 e g|t| + log(8 ∑_{a ∈ t₀} c_a |t| / ε)`, `m ≥ e² χ|t|` and
`m ≥ log(8 √n ∑_{a : d_a < R} c_a |t| / ε)`: the cutoff depends on the size of the region that the
observable reaches in time `t`, only through its logarithm. -/
theorem IsGeneratedBy.norm_inner_sub_inner_truncation_le_of_le
    (hU : IsGeneratedBy b U (∑ i, D i + ∑ a, T a)) (h : ChargeTerms b D T c ω r f s rel)
    (hU' : IsGeneratedBy b U' (∑ i, D i + ∑ a, ChargeTerms.truncatedTerm b T f s (k + m) a))
    (hχ0 : 0 ≤ χ) (hχ : ∀ i, ∑ a ∈ s i, c a ≤ χ)
    (hn : ∀ a, {i | a ∈ s i}.ncard ≤ n) (hrel : ∀ a a', rel a a' → rel a' a) (hg0 : 0 ≤ g)
    (hg : ∀ a, ∑ a' with rel a a', c a' ≤ g) (hd : ∀ a a', rel a a' → d a' ≤ d a + 1)
    (hdO : ∀ a ∈ t₀, d a = 0) (hO : ∀ a, a ∉ t₀ → IsAwayFrom b T ω r f s O a)
    {x : ℓ²(κ, ℂ)} (hx : ∀ i, x ∈ cutoffSpace fun j ↦ f i j ≤ k) {t ε : ℝ} (hε : 0 < ε)
    (hR : 2 * Real.exp 1 * g * |t| +
      Real.log (8 * (∑ a with a ∈ t₀, c a) * |t| / ε) ≤ R)
    (hm : Real.exp 2 * (χ * |t|) ≤ m)
    (hm' : Real.log (8 * √n * (∑ a with d a < R, c a) * |t| / ε) ≤ m) :
    ‖⟪U t x, O (U t x)⟫_ℂ - ⟪U' t x, O (U' t x)⟫_ℂ‖ ≤ ε * ‖O‖ * ‖x‖ ^ 2 := by
  refine (hU.norm_inner_sub_inner_truncation_le (R := R) h hU' hχ0 hχ hn hrel hg0 hg hd hdO hO
    (Real.one_le_exp zero_le_one) hx t).trans ?_
  have h1 := local_truncation_bound_le (n := n) (g := g)
    (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ.filter fun a ↦ d a < R) ↦ h.nonneg a)
    (Finset.sum_nonneg fun a (_ : a ∈ Finset.univ.filter (· ∈ t₀)) ↦ h.nonneg a) hχ0 hε hR hm hm'
  calc _ = _ * (‖O‖ * ‖x‖ ^ 2) := by ring
    _ ≤ ε * (‖O‖ * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

end Untruncated

end ManyBody

end
