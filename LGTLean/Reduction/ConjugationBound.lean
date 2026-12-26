/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.EnergyObservable

/-!
# Conjugation of local operators by the exponential of a number of defects

Let `N` be a function of the configurations with values in the natural numbers, for example the
number of links of some kind, and let a change of the configuration on a set `X` of sites change `N`
by the difference of a function with values in `{0, …, z |X|}` (`LGT.PatternGap.IsLocalCount`). Let
`Φ = e^{κ N}`, a bounded operator on a finite lattice.

* `LGT.PatternGap.IsLocalCount.norm_block_conj_le`: for an operator `A` on `X` the blocks of
  `Φ A Φ⁻¹` between two sets of configurations are at most `e^{(|κ| + 2) z |X|}` times those of
  `A`. So conjugation by `Φ` only lowers the exponential rate of a family of local operators.
* `LGT.PatternGap.HasConjBound`: the bound `‖Φ U Φ⁻¹‖, ‖Φ U* Φ⁻¹‖ ≤ e^{s |𝔼|}` for all invertible
  `Φ` that conjugate the local operators on `X` with a bound `e^{c |X|}`. It holds for the
  exponential of a sum of small anti-self-adjoint local operators
  (`LGT.PatternGap.hasConjBound_exp`), and for products (`LGT.PatternGap.HasConjBound.mul`).

The bounds are extensive in the number of sites. They compare exponential moments of `N` before and
after a transformation by finitely many local Schrieffer–Wolff steps.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail NormedSpace
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace PatternGap

variable {𝔼 κ : Type*}

/-- **A number of local defects**: if two configurations agree outside `X`, the difference of `N` is
that of a function with values in `{0, …, z |X|}`. -/
def IsLocalCount (N : (𝔼 → κ) → ℕ) (z : ℕ) : Prop :=
  ∀ X : Finset 𝔼, ∃ n : (𝔼 → κ) → ℕ, (∀ x, n x ≤ z * X.card) ∧
    ∀ x y : 𝔼 → κ, (∀ e ∉ X, x e = y e) → (N x : ℝ) - N y = n x - n y

/-- **The operator `e^{t N}`** for a bounded function `N` with values in the natural numbers. -/
def expCount (N : (𝔼 → κ) → ℕ) {M : ℕ} (hM : ∀ x, N x ≤ M) (t : ℝ) :
    ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ :=
  mulOp (fun x ↦ Real.exp (t * N x)) (Real.exp (|t| * M)) fun x ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right (le_abs_self t) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hM x) (abs_nonneg t)))

variable {N : (𝔼 → κ) → ℕ} {M : ℕ} {hM : ∀ x, N x ≤ M}

theorem expCount_apply (t : ℝ) (ψ : ConfigL2 𝔼 κ) (x : 𝔼 → κ) :
    expCount N hM t ψ x = (Real.exp (t * N x) : ℂ) * ψ x := rfl

theorem expCount_mul_expCount (s t : ℝ) :
    expCount N hM s * expCount N hM t = expCount N hM (s + t) := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  change (Real.exp (s * N x) : ℂ) * ((Real.exp (t * N x) : ℂ) * ψ x) = _
  rw [expCount_apply, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_mul]

theorem expCount_zero : expCount N hM 0 = 1 := by
  refine ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ ?_)
  rw [expCount_apply, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
  rfl

theorem expCount_mul_neg (t : ℝ) : expCount N hM t * expCount N hM (-t) = 1 := by
  rw [expCount_mul_expCount, add_neg_cancel, expCount_zero]

theorem expCount_neg_mul (t : ℝ) : expCount N hM (-t) * expCount N hM t = 1 := by
  rw [expCount_mul_expCount, neg_add_cancel, expCount_zero]

theorem isSelfAdjoint_expCount (t : ℝ) : IsSelfAdjoint (expCount N hM t) :=
  isSelfAdjoint_mulOp _ _ _

/-- **The blocks of a conjugated local operator.** Let the matrix elements of `A` vanish between
configurations that differ outside `X`. For all sets `P`, `Q` of configurations the norm of
`1_P e^{t N} A e^{-t N} 1_Q` is at most `e^{(|t| + 2) z |X|}` times that of `1_P A 1_Q`. -/
theorem IsLocalCount.norm_block_conj_le {z : ℕ} (hN : IsLocalCount N z) {X : Finset 𝔼}
    {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : ∀ x y : 𝔼 → κ, (∃ e ∉ X, x e ≠ y e) → A (ketL2 y) x = 0) (t : ℝ) (P Q : Set (𝔼 → κ)) :
    ‖cut P * (expCount N hM t * A * expCount N hM (-t)) * cut Q‖ ≤
      Real.exp ((|t| + 2) * z * X.card) * ‖cut P * A * cut Q‖ := by
  classical
  obtain ⟨n, hn, hNn⟩ := hN X
  set m := z * X.card with hm
  let q : ℕ → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ := fun k ↦ cut {x | n x = k}
  have hq : ∀ k ψ x, q k ψ x = if n x = k then ψ x else 0 := fun k ψ x ↦ by
    by_cases h : n x = k
    · rw [ite_eq_left h]; exact cut_apply_of_mem (B := {x | n x = k}) h ψ
    · rw [ite_eq_right h]; exact cut_apply_of_notMem (B := {x | n x = k}) h ψ
  have hcut : ∀ (P : Set (𝔼 → κ)) ψ x, cut P ψ x = if x ∈ P then ψ x else 0 := fun P ψ x ↦ by
    by_cases h : x ∈ P
    · rw [ite_eq_left h]; exact cut_apply_of_mem h ψ
    · rw [ite_eq_right h]; exact cut_apply_of_notMem h ψ
  -- the operator between given values of the local number
  have hsum : cut P * (expCount N hM t * A * expCount N hM (-t)) * cut Q =
      ∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
        (Real.exp (t * (k - l)) : ℂ) • (q k * (cut P * A * cut Q) * q l) := by
    refine ext_ketL2 fun y ↦ lp.ext (funext fun x ↦ ?_)
    have hy : ∀ s : ℝ, expCount N hM s (ketL2 y) = (Real.exp (s * N y) : ℂ) • ketL2 y := fun s ↦ by
      refine lp.ext (funext fun x ↦ ?_)
      rw [expCount_apply]
      change _ = _ * ketL2 y x
      rw [ketL2_apply]
      by_cases h : x = y
      · rw [h]
      · rw [ite_eq_right h, mul_zero, mul_zero]
    have hqy : ∀ l, q l (ketL2 y) = if n y = l then ketL2 y else 0 := fun l ↦ by
      refine lp.ext (funext fun x ↦ ?_)
      rw [hq]
      by_cases hl : n y = l
      · rw [ite_eq_left hl]
        by_cases h : x = y
        · rw [h, ite_eq_left hl]
        · rw [ketL2_apply, ite_eq_right h, ite_self]
      · rw [ite_eq_right hl]
        by_cases h : x = y
        · rw [h, ite_eq_right hl]; rfl
        · rw [ketL2_apply, ite_eq_right h, ite_self]; rfl
    have hQy : cut Q (ketL2 y) = if y ∈ Q then ketL2 y else 0 := by
      refine lp.ext (funext fun x ↦ ?_)
      rw [hcut]
      by_cases h : x = y
      · subst h
        split_ifs <;> rfl
      · have h1 : ketL2 y x = 0 := by rw [ketL2_apply, ite_eq_right h]
        rw [h1, ite_self]
        split_ifs
        exacts [h1.symm, rfl]
    have hR : (∑ k ∈ Finset.range (m + 1), ∑ l ∈ Finset.range (m + 1),
        (Real.exp (t * (k - l)) : ℂ) • (q k * (cut P * A * cut Q) * q l)) (ketL2 y) x =
        (Real.exp (t * (n x - n y)) : ℂ) * (cut P * A * cut Q) (ketL2 y) x := by
      simp only [sum_apply, lp.coeFn_sum, Finset.sum_apply]
      rw [Finset.sum_eq_single_of_mem (n x) (Finset.mem_range.2 (Nat.lt_succ_of_le (hn x)))
        fun k _ hk ↦ Finset.sum_eq_zero fun l _ ↦ ?_,
        Finset.sum_eq_single_of_mem (n y) (Finset.mem_range.2 (Nat.lt_succ_of_le (hn y)))
          fun l _ hl ↦ ?_]
      · change _ * q (n x) ((cut P * A * cut Q) (q (n y) (ketL2 y))) x = _
        rw [hq, ite_eq_left rfl, hqy, ite_eq_left rfl]
      · change _ * q (n x) ((cut P * A * cut Q) (q l (ketL2 y))) x = 0
        rw [hqy, ite_eq_right hl.symm, map_zero, map_zero]
        exact mul_zero _
      · change _ * q k ((cut P * A * cut Q) (q l (ketL2 y))) x = 0
        rw [hq, ite_eq_right hk.symm, mul_zero]
    rw [hR]
    change cut P (expCount N hM t (A (expCount N hM (-t) (cut Q (ketL2 y))))) x =
      _ * cut P (A (cut Q (ketL2 y))) x
    rw [hcut, hcut, expCount_apply, hQy]
    by_cases hx : x ∈ P
    · rw [ite_eq_left hx, ite_eq_left hx]
      by_cases hyQ : y ∈ Q
      · rw [ite_eq_left hyQ, hy, map_smul]
        change _ * (_ * A (ketL2 y) x) = _
        by_cases h0 : A (ketL2 y) x = 0
        · rw [h0]; ring
        have hxy : ∀ e ∉ X, x e = y e := fun e he ↦ by
          by_contra h1
          exact h0 (hA x y ⟨e, he, h1⟩)
        rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, ← hNn x y hxy]
        congr 3
        ring
      · rw [ite_eq_right hyQ, map_zero, map_zero]
        change _ * (0 : ℂ) = _ * (0 : ℂ)
        rw [mul_zero, mul_zero]
    · rw [ite_eq_right hx, ite_eq_right hx, mul_zero]
  rw [hsum]
  have hq1 : ∀ k, ‖q k‖ ≤ 1 := fun k ↦ norm_cut_le_one _
  set B := ‖cut P * A * cut Q‖ with hB
  have hterm : ∀ k ∈ Finset.range (m + 1), ∀ l ∈ Finset.range (m + 1),
      ‖(Real.exp (t * (k - l)) : ℂ) • (q k * (cut P * A * cut Q) * q l)‖ ≤
        Real.exp (|t| * m) * B := fun k hk l hl ↦ by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.2 ?_) ?_ (norm_nonneg _) (Real.exp_pos _).le
    · have hk' : (k : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have hl' : (l : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      have h1 : |(k : ℝ) - l| ≤ m := abs_le.2 ⟨by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)],
        by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]⟩
      calc t * (k - l) ≤ |t * (k - l)| := le_abs_self _
        _ = |t| * |(k : ℝ) - l| := abs_mul _ _
        _ ≤ |t| * m := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
    · calc _ ≤ ‖q k‖ * B * ‖q l‖ := (norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ 1 * B * 1 := by gcongr <;> exact hq1 _
        _ = B := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk ↦ (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun l hl ↦ hterm k hk l hl)).trans ?_)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h1 : ((m + 1 : ℕ) : ℝ) ≤ Real.exp m := by
    push_cast
    exact Real.add_one_le_exp _
  have h2 : Real.exp ((|t| + 2) * z * X.card) =
      Real.exp m * (Real.exp m * Real.exp (|t| * m)) := by
    rw [← Real.exp_add, ← Real.exp_add, hm]
    congr 1
    push_cast
    ring
  rw [h2, mul_assoc, mul_assoc]
  gcongr

/-- **The norm of a conjugated local operator.** -/
theorem IsLocalCount.norm_conj_le {z : ℕ} (hN : IsLocalCount N z) {X : Finset 𝔼}
    {A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    (hA : ∀ x y : 𝔼 → κ, (∃ e ∉ X, x e ≠ y e) → A (ketL2 y) x = 0) (t : ℝ) :
    ‖expCount N hM t * A * expCount N hM (-t)‖ ≤
      Real.exp ((|t| + 2) * z * X.card) * ‖A‖ := by
  have h1 : (cut Set.univ : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) = 1 :=
    ContinuousLinearMap.ext fun ψ ↦ lp.ext (funext fun x ↦ cut_apply_of_mem (Set.mem_univ x) ψ)
  simpa only [h1, one_mul, mul_one] using hN.norm_block_conj_le (hM := hM) hA t Set.univ Set.univ

/-! ### Conjugation of unitary operators -/

variable [Fintype 𝔼]

/-- **An extensive bound of the conjugated operator**: `‖Φ U Φ⁻¹‖, ‖Φ U* Φ⁻¹‖ ≤ e^{s |𝔼|}` for all
invertible `Φ` with `‖Φ A Φ⁻¹‖ ≤ e^{c |X|} ‖A‖` for the operators `A ∈ 𝒞_X`, if the space `𝒞_∅` is
zero. -/
def HasConjBound (𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)) (c s : ℝ)
    (U : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) : Prop :=
  ∀ Φ Φ' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ, Φ * Φ' = 1 → Φ' * Φ = 1 → 𝒞 ∅ = ⊥ →
    (∀ X, ∀ A ∈ 𝒞 X, ‖Φ * A * Φ'‖ ≤ Real.exp (c * X.card) * ‖A‖) →
      ‖Φ * U * Φ'‖ ≤ Real.exp (s * Fintype.card 𝔼) ∧
        ‖Φ * star U * Φ'‖ ≤ Real.exp (s * Fintype.card 𝔼)

variable {𝒞 : Finset 𝔼 → Submodule ℂ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)}
  {U U' : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ} {c c' s s' : ℝ}

theorem HasConjBound.mono (h : HasConjBound 𝒞 c s U) (hc : c' ≤ c) (hs : s ≤ s') :
    HasConjBound 𝒞 c' s' U := fun Φ Φ' h1 h2 h0 h3 ↦ by
  have h4 := h Φ Φ' h1 h2 h0 fun X A hA ↦ (h3 X A hA).trans (by gcongr)
  have h5 : Real.exp (s * Fintype.card 𝔼) ≤ Real.exp (s' * Fintype.card 𝔼) := by gcongr
  exact ⟨h4.1.trans h5, h4.2.trans h5⟩

theorem HasConjBound.mul (h' : HasConjBound 𝒞 c s' U') (h : HasConjBound 𝒞 c s U) :
    HasConjBound 𝒞 c (s + s') (U' * U) := fun Φ Φ' h1 h2 h0 h3 ↦ by
  obtain ⟨k1, k2⟩ := h Φ Φ' h1 h2 h0 h3
  obtain ⟨k3, k4⟩ := h' Φ Φ' h1 h2 h0 h3
  have h4 : ∀ A B : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ,
      Φ * (A * B) * Φ' = Φ * A * Φ' * (Φ * B * Φ') := fun A B ↦ by
    calc Φ * (A * B) * Φ' = Φ * A * (Φ' * Φ) * B * Φ' := by
          rw [h2, mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  have h5 : Real.exp ((s + s') * Fintype.card 𝔼) =
      Real.exp (s' * Fintype.card 𝔼) * Real.exp (s * Fintype.card 𝔼) := by
    rw [← Real.exp_add]; congr 1; ring
  constructor
  · rw [h4, h5]
    exact (norm_mul_le _ _).trans (mul_le_mul k3 k1 (norm_nonneg _) (Real.exp_pos _).le)
  · rw [star_mul, h4, h5, mul_comm]
    exact (norm_mul_le _ _).trans (mul_le_mul k2 k4 (norm_nonneg _) (Real.exp_pos _).le)

/-- **The exponential of a sum of small local operators.** -/
theorem hasConjBound_exp [DecidableEq 𝔼] {S : Finset 𝔼 → ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ}
    {v : Finset 𝔼 → ℝ} (hS : ∀ X, S X ∈ 𝒞 X) (hSs : ∀ X, star (S X) = -S X)
    (hv : ∀ X, 0 ≤ v X) (hSv : ∀ X, ‖S X‖ ≤ v X) (hw : HasWeight c v s) :
    HasConjBound 𝒞 c s (exp (∑ X, S X)) := fun Φ Φ' h1 h2 h0 h3 ↦ by
  have hS0 : S ∅ = 0 := by simpa [h0] using hS ∅
  -- the conjugated sum
  have hterm : ∀ X, ‖Φ * S X * Φ'‖ ≤ ∑ e, if e ∈ X then Real.exp (c * X.card) * v X else 0 := by
    intro X
    have h0 : ∀ e ∈ (Finset.univ : Finset 𝔼),
        0 ≤ if e ∈ X then Real.exp (c * X.card) * v X else 0 := fun e _ ↦ by
      split_ifs
      exacts [mul_nonneg (Real.exp_pos _).le (hv X), le_rfl]
    rcases X.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · rw [hS0, mul_zero, zero_mul, norm_zero]
      exact Finset.sum_nonneg h0
    · refine ((h3 X _ (hS X)).trans
        (mul_le_mul_of_nonneg_left (hSv X) (Real.exp_pos _).le)).trans ?_
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum h0 (Finset.mem_univ e))
      rw [ite_eq_left he]
  have hnorm : ‖Φ * (∑ X, S X) * Φ'‖ ≤ s * Fintype.card 𝔼 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun X _ ↦ hterm X).trans ?_)
    rw [Finset.sum_comm]
    refine (Finset.sum_le_card_nsmul _ _ s fun e _ ↦ ?_).trans (le_of_eq ?_)
    · rw [← Finset.sum_filter]
      exact hw e
    · rw [Finset.card_univ, nsmul_eq_mul, mul_comm]
  let _ : NormedAlgebra ℚ (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ) := .restrictScalars ℚ ℂ _
  let u : (ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ)ˣ := ⟨Φ, Φ', h1, h2⟩
  have hexp : ∀ A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ, Φ * exp A * Φ' = exp (Φ * A * Φ') := fun A ↦
    (exp_units_conj u A).symm
  have hle : ∀ A : ConfigL2 𝔼 κ →L[ℂ] ConfigL2 𝔼 κ, ‖exp A‖ ≤ Real.exp ‖A‖ := fun A ↦ by
    rcases subsingleton_or_nontrivial (ConfigL2 𝔼 κ) with h0 | h0
    · rw [show exp A = 0 from ContinuousLinearMap.ext fun ψ ↦ Subsingleton.elim _ _, norm_zero]
      exact (Real.exp_pos _).le
    · exact norm_exp_le_real_exp_norm A
  constructor
  · rw [hexp]
    exact (hle _).trans (Real.exp_le_exp.2 hnorm)
  · have h4 : star (∑ X, S X) = -∑ X, S X := by
      rw [star_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun X _ ↦ hSs X
    rw [star_exp, h4, hexp, mul_neg, neg_mul]
    refine (hle _).trans (Real.exp_le_exp.2 ?_)
    rwa [norm_neg]

end PatternGap

end LGT

end
