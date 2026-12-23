/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Generator
import LGTLean.Net.ProductFormula.DiagonalTerms
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The commutator with a function of a charge

Let `q : κ → ℤ` be a charge of the configurations, let `ω` be a real function of the configuration
that depends on `q` only, and let `X` be a bounded operator on `ℓ²(κ, ℂ)` that changes the charge by
at most one. If `ω` changes by at most `d` when `q` changes by one, then

`‖[ω, X]‖ ≤ d ‖X‖`

(`ProductFormula.norm_lie_diagonal_le`), and `n` such commutators have norm at most `d^n ‖X‖`
(`ProductFormula.norm_adWord_diagonal_le`, for several charges at once). For `ω = q²` on charges at
most `Λ` in absolute value one has `d = 2Λ - 1`, although `‖ω‖ = Λ²`. The constant `1` is optimal
and `X` may contain a part that preserves the charge.

*Proof.* Choose angles `θ_n`, `n ∈ ℤ`, with `d sin(θ_{n+1} - θ_n) = ω_{n+1} - ω_n`, and let `w` be
the multiplication by `e^{iθ_q}`. Then `[ω, X] = (d / 2i) (w X w⁻¹ - w⁻¹ X w)`, as a comparison of
the matrix elements shows, and `w` is unitary.

These statements mention no gauge theory and belong in QICLean.

*Source.* arXiv:2110.06942 (Tong, Albert, McClean, Preskill and Su), `main_quantum.tex`, uses that
`[H, ·]` is smaller than `H` for bosons in the section `sec:bounding_the_nested_commutators`; the
estimate for functions of a charge is not in the source.
-/

open ManyBody LGT
open scoped lp

noncomputable section

namespace ProductFormula

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] (b : Module.Basis κ ℂ M)

/-- The operator `D` multiplies the coefficients by the real function `ω`. -/
def IsMultiplication (D : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (ω : κ → ℝ) : Prop :=
  ∀ x j, D x j = (ω j : ℂ) * x j

/-- Two bounded operators with the same matrix elements are equal. -/
theorem ext_matrixElement {X Y : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (h : ∀ j k, X (toL2 b (b k)) j = Y (toL2 b (b k)) j) : X = Y := by
  refine ContinuousLinearMap.ext fun x ↦ congrFun ((denseRange_toL2 b).equalizer X.continuous
    Y.continuous (funext fun y ↦ ?_)) x
  have h1 : (X : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) ∘ₗ toL2 b = (Y : ℓ²(κ, ℂ) →ₗ[ℂ] ℓ²(κ, ℂ)) ∘ₗ toL2 b :=
    b.ext fun k ↦ lp.ext (funext fun j ↦ h j k)
  exact LinearMap.congr_fun h1 y

variable {b}

theorem IsMultiplication.apply_basis {D : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {ω : κ → ℝ}
    (h : IsMultiplication D ω) (k : κ) : D (toL2 b (b k)) = (ω k : ℂ) • toL2 b (b k) := by
  classical
  refine lp.ext (funext fun j ↦ ?_)
  rw [h, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, toL2_apply, b.repr_self, Finsupp.single_apply]
  split_ifs with hj
  · rw [hj]
  · rw [mul_zero, mul_zero]

/-- The matrix elements of the commutator with a multiplication operator. -/
theorem IsMultiplication.lie_apply {D : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {ω : κ → ℝ}
    (h : IsMultiplication D ω) (X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)) (j k : κ) :
    (⁅D, X⁆ (toL2 b (b k))) j = ((ω j - ω k : ℝ) : ℂ) * (X (toL2 b (b k))) j := by
  rw [Ring.lie_def]
  change (D (X (toL2 b (b k))) - X (D (toL2 b (b k)))) j = _
  rw [h.apply_basis, map_smul, lp.coeFn_sub, Pi.sub_apply, h, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  push_cast
  ring

/-- The bounded extension of a diagonal operator is a multiplication operator. -/
theorem isMultiplication_extendL2 {D : Module.End ℂ M} {ω : κ → ℝ} {C : ℝ}
    (hD : ∀ k, D (b k) = (ω k : ℂ) • b k) (hC : IsL2Bounded b D C) :
    IsMultiplication (extendL2 b D) ω := by
  classical
  intro x j
  refine congrFun ((denseRange_toL2 b).equalizer (g := fun x : ℓ²(κ, ℂ) ↦ extendL2 b D x j)
    (h := fun x : ℓ²(κ, ℂ) ↦ (ω j : ℂ) * x j) ?_ ?_ (funext fun y ↦ ?_)) x
  · exact (lp.lipschitzWith_one_eval 2 j).continuous.comp (ContinuousLinearMap.continuous _)
  · exact continuous_const.mul (lp.lipschitzWith_one_eval 2 j).continuous
  · change extendL2 b _ (toL2 b y) j = _ * toL2 b y j
    rw [extendL2_toL2 hC, toL2_apply, toL2_apply]
    induction b.mem_span y using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      rw [hD, map_smul, Finsupp.smul_apply, smul_eq_mul, b.repr_self, Finsupp.single_apply]
      by_cases hkj : k = j
      · rw [hkj]
      · rw [ite_eq_right hkj, mul_zero, mul_zero]
    | zero => simp
    | add y z _ _ hy hz => simp only [map_add, Finsupp.add_apply, hy, hz, mul_add]
    | smul a y _ hy => simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hy]; ring

/-- A bounded operator whose matrix elements connect only configurations with equal values of `ω`
commutes with the multiplication by `ω`. -/
theorem IsMultiplication.commute_of_apply_ne_zero {D X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {ω : κ → ℝ}
    (h : IsMultiplication D ω) (hX : ∀ k j, X (toL2 b (b k)) j ≠ 0 → ω j = ω k) :
    Commute D X := by
  have h1 : ⁅D, X⁆ = 0 := ext_matrixElement b fun j k ↦ by
    rw [h.lie_apply]
    by_cases hj : X (toL2 b (b k)) j = 0
    · rw [hj, mul_zero]; rfl
    · rw [hX k j hj, sub_self, Complex.ofReal_zero, zero_mul]; rfl
  rw [Ring.lie_def, sub_eq_zero] at h1
  exact h1

/-- Multiplication operators commute. -/
theorem IsMultiplication.commute {D D' : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {ω ω' : κ → ℝ}
    (h : IsMultiplication D ω) (h' : IsMultiplication D' ω') : Commute D D' :=
  ContinuousLinearMap.ext fun x ↦ lp.ext (funext fun j ↦ by
    change D (D' x) j = D' (D x) j
    rw [h, h', h', h]; ring)

/-- **The commutator as a difference of two unitary conjugations**: if
`ω_j - ω_k = d sin(θ_j - θ_k)` for every nonzero matrix element `X_{jk}`, then
`‖[ω, X]‖ ≤ d ‖X‖`. -/
theorem norm_lie_le_of_sin {D X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {ω θ : κ → ℝ} {d : ℝ}
    (hD : IsMultiplication D ω) (hd : 0 ≤ d)
    (h : ∀ j k, X (toL2 b (b k)) j ≠ 0 → ω j - ω k = d * Real.sin (θ j - θ k)) :
    ‖⁅D, X⁆‖ ≤ d * ‖X‖ := by
  let v : ℝ → ℓ²(κ, ℂ) →ₗᵢ[ℂ] ℓ²(κ, ℂ) := fun s ↦
    phaseIsometry (fun k ↦ Complex.exp ((s * θ k : ℝ) * Complex.I))
      fun k ↦ Complex.norm_exp_ofReal_mul_I _
  let w : ℝ → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ) := fun s ↦ (v s).toContinuousLinearMap
  have hn : ∀ s, ‖w s‖ ≤ 1 := fun s ↦ LinearIsometry.norm_toContinuousLinearMap_le _
  have hX : ∀ s, ‖w s * X * w (-s)‖ ≤ ‖X‖ := fun s ↦
    calc _ ≤ ‖w s‖ * ‖X‖ * ‖w (-s)‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * ‖X‖ * 1 := by gcongr <;> exact hn _
      _ = ‖X‖ := by ring
  have hel : ∀ s j k, ((w s * X * w (-s)) (toL2 b (b k))) j =
      Complex.exp ((s * (θ j - θ k) : ℝ) * Complex.I) * X (toL2 b (b k)) j := fun s j k ↦ by
    change v s (X (v (-s) (toL2 b (b k)))) j = _
    rw [phaseIsometry_apply, phaseIsometry_toL2_basis, map_smul, lp.coeFn_smul, Pi.smul_apply,
      smul_eq_mul, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast; ring
  have key : ⁅D, X⁆ = ((d / 2 : ℝ) : ℂ) • (-Complex.I) • (w 1 * X * w (-1) -
      w (-1) * X * w (-(-1))) := by
    refine ext_matrixElement b fun j k ↦ ?_
    rw [hD.lie_apply]
    simp only [smul_apply, sub_apply, lp.coeFn_smul, lp.coeFn_sub, Pi.smul_apply, Pi.sub_apply,
      hel, smul_eq_mul]
    by_cases h0 : X (toL2 b (b k)) j = 0
    · simp [h0]
    · rw [h j k h0, one_mul, neg_one_mul]
      push_cast
      rw [Complex.sin]
      ring
  rw [key, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_neg,
    Complex.norm_I, one_mul]
  calc _ ≤ d / 2 * (‖X‖ + ‖X‖) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hX 1) (hX (-1))))
          (by positivity)
    _ = _ := by ring

/-- A function on `ℤ` with given increments. -/
theorem exists_int_increments (α : ℤ → ℝ) : ∃ θ : ℤ → ℝ, ∀ n, θ (n + 1) - θ n = α n := by
  refine ⟨fun n ↦ ∑ i ∈ Finset.range n.toNat, α i - ∑ i ∈ Finset.range (-n).toNat, α (-(i + 1)),
    fun n ↦ ?_⟩
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have h1 : (-((m : ℤ) + 1)).toNat = 0 := by omega
    have h2 : (-(m : ℤ)).toNat = 0 := by omega
    have h3 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    simp only [h1, h2, h3, Int.toNat_natCast, Finset.range_zero, Finset.sum_empty,
      Finset.sum_range_succ]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m + 1 : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    have h1 : (-(-((m : ℤ) + 1) + 1)).toNat = m := by omega
    have h2 : (-(-((m : ℤ) + 1))).toNat = m + 1 := by omega
    have h3 : (-((m : ℤ) + 1) + 1).toNat = 0 := by omega
    have h4 : (-((m : ℤ) + 1)).toNat = 0 := by omega
    simp only [h1, h2, h3, h4, Finset.range_zero, Finset.sum_empty, Finset.sum_range_succ]
    ring

/-- **The commutator with a function of a charge.** Let `X` be a bounded operator whose matrix
elements vanish unless both configurations lie in the set `s` and their charges `q ∈ ℤ` differ by
at most one, and let `ω = F ∘ q` on `s` change by at most `d` between configurations of `s` whose
charges differ by one. Then `‖[ω, X]‖ ≤ d ‖X‖`. -/
theorem norm_lie_diagonal_le {D X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {ω : κ → ℝ} {q : κ → ℤ} {F : ℤ → ℝ}
    {s : κ → Prop} {d : ℝ} (hD : IsMultiplication D ω) (hd : 0 ≤ d) (hω : ∀ j, s j → ω j = F (q j))
    (hX : ∀ j k, X (toL2 b (b k)) j ≠ 0 → s j ∧ s k ∧ |q j - q k| ≤ 1)
    (hs : ∀ j k, s j → s k → q j = q k + 1 → |ω j - ω k| ≤ d) : ‖⁅D, X⁆‖ ≤ d * ‖X‖ := by
  obtain ⟨θ, hθ⟩ := exists_int_increments fun n ↦ Real.arcsin ((F (n + 1) - F n) / d)
  have key : ∀ j k, s j → s k → q j = q k + 1 →
      ω j - ω k = d * Real.sin (θ (q j) - θ (q k)) := fun j k hj hk h ↦ by
    have h1 := hs j k hj hk h
    rw [hω j hj, hω k hk, h] at h1
    rw [hω j hj, hω k hk, h, hθ]
    rcases hd.eq_or_lt with rfl | hd
    · rw [zero_mul]; exact abs_nonpos_iff.1 h1
    · rw [Real.sin_arcsin ((le_div_iff₀ hd).2 (by linarith [neg_abs_le (F (q k + 1) - F (q k))]))
        ((div_le_iff₀ hd).2 (by linarith [le_abs_self (F (q k + 1) - F (q k))]))]
      field_simp
  refine norm_lie_le_of_sin (b := b) (θ := θ ∘ q) hD hd fun j k h ↦ ?_
  obtain ⟨hj, hk, hq⟩ := hX j k h
  rw [abs_le] at hq
  rcases (by omega : q j = q k ∨ q j = q k + 1 ∨ q k = q j + 1) with h | h | h
  · rw [hω j hj, hω k hk, Function.comp_apply, Function.comp_apply, h]; simp
  · exact key j k hj hk h
  · have := key k j hk hj h
    rw [Function.comp_apply, Function.comp_apply, ← neg_sub (θ (q k)), Real.sin_neg]
    linarith

/-- **Nested commutators with functions of several charges.** Let `ω_i = F_i ∘ q_i` on the set `s`
change by at most `d_i` when the charge `q_i` changes by one. Let the matrix elements of the bounded
operator `X` vanish outside `s`, and let `X` change `q_i` by at most one, and not at all unless
`r i`. Then
`‖[ω_{i_1}, … [ω_{i_n}, X]]‖ ≤ ‖X‖ ∏_j d_{i_j}`, with `d_i` replaced by `0` unless `r i`. -/
theorem norm_adWord_diagonal_le {I : Type*} {D : I → ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)} {ω : I → κ → ℝ}
    {q : I → κ → ℤ} {F : I → ℤ → ℝ} {s : κ → Prop} {d : I → ℝ} {r : I → Prop} [DecidablePred r]
    (hD : ∀ i, IsMultiplication (D i) (ω i)) (hd : ∀ i, 0 ≤ d i)
    (hω : ∀ i j, s j → ω i j = F i (q i j))
    (hs : ∀ i j k, s j → s k → q i j = q i k + 1 → |ω i j - ω i k| ≤ d i)
    {X : ℓ²(κ, ℂ) →L[ℂ] ℓ²(κ, ℂ)}
    (hX : ∀ j k, X (toL2 b (b k)) j ≠ 0 →
      s j ∧ s k ∧ ∀ i, |q i j - q i k| ≤ 1 ∧ (¬r i → q i j = q i k)) (w : List I) :
    ‖adWord D w X‖ ≤ ‖X‖ * (w.map fun i ↦ if r i then d i else 0).prod := by
  have hel : ∀ w : List I, ∀ j k, adWord D w X (toL2 b (b k)) j ≠ 0 → X (toL2 b (b k)) j ≠ 0 :=
    fun w j k ↦ by
      induction w with
      | nil => exact id
      | cons i w ih =>
        rw [adWord_cons, (hD i).lie_apply]
        exact fun h ↦ ih (right_ne_zero_of_mul h)
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [adWord_cons, List.map_cons, List.prod_cons]
    split_ifs with hi
    · refine (norm_lie_diagonal_le (b := b) (hD i) (hd i) (hω i) (fun j k h ↦ ?_) (hs i)).trans ?_
      · obtain ⟨h1, h2, h3⟩ := hX j k (hel w j k h)
        exact ⟨h1, h2, (h3 i).1⟩
      · refine (mul_le_mul_of_nonneg_left ih (hd i)).trans_eq ?_
        ring
    · refine (norm_lie_le_of_sin (b := b) (θ := 0) (d := 0) (hD i) le_rfl fun j k h ↦ ?_).trans
        (by simp)
      obtain ⟨h1, h2, h3⟩ := hX j k (hel w j k h)
      rw [hω i j h1, hω i k h2, (h3 i).2 hi]; simp

end ProductFormula

end
