/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Generator
import LGTLean.Net.TrotterLocal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Commutators with functions of a charge

Let `b` be a basis, indexed by a set `κ` of configurations, of a vector space `M` with the norm in
which `b` is orthonormal. Let `q : κ → ℤ` be a charge of the configurations and let `T` be an
operator of norm at most `c` whose matrix elements vanish unless the charges of the two
configurations differ by at most one (`ManyBody.IsStep`). For a function `F` on `ℤ`, bounded or not,
the operator `F(q)` is diagonal (`ManyBody.diagonalEnd`).

* If `F` changes by at most `δ` between neighbouring integers, `‖[F(q), T]‖ ≤ δ c`
  (`ManyBody.IsStep.isL2Bounded_lie`). The constant is optimal. In particular `‖[q, T]‖ ≤ c` and
  `‖[q, [q, T]]‖ ≤ c`.
* For every `F`, with the central difference `h(n) = (F(n + 1) - F(n - 1)) / 2` and half the second
  difference `s(n) = (F(n + 1) - 2 F(n) + F(n - 1)) / 2`,
  `[F(q), T] = [q, T] h(q) + [q, [q, T]] s(q)` (`ManyBody.IsStep.lie_diagonalEnd`). Hence
  `‖[F(q), T] φ‖ ≤ c (‖h(q) φ‖ + σ ‖φ‖)` if `|s| ≤ σ`
  (`ManyBody.IsStep.norm_lie_diagonalEnd_le`): for `F = q²` one has `h = 2 q` and `σ = 1`.

The first statement is proved with angles `θ_n` such that `F(n + 1) - F(n) = δ sin(θ_{n+1} - θ_n)`:
`[F(q), T]` is `δ / 2i` times the difference of the conjugates of `T` by `e^{±iθ_q}`.

This file mentions no gauge theory and belongs in QICLean.
-/

open LGT

noncomputable section

namespace ManyBody

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] {b : Module.Basis κ ℂ M}

/-! ### Diagonal operators -/

variable (b) in
/-- The operator that multiplies the coefficients in the basis `b` by the function `f`. -/
def diagonalEnd (f : κ → ℂ) : Module.End ℂ M := b.constr ℂ fun k ↦ f k • b k

theorem diagonalEnd_basis (f : κ → ℂ) (k : κ) : diagonalEnd b f (b k) = f k • b k :=
  b.constr_basis ℂ _ k

theorem repr_diagonalEnd (f : κ → ℂ) (x : M) (j : κ) :
    b.repr (diagonalEnd b f x) j = f j * b.repr x j := by
  classical
  induction b.mem_span x using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    rw [diagonalEnd_basis, map_smul, Finsupp.smul_apply, b.repr_self, Finsupp.single_apply,
      smul_eq_mul]
    split_ifs with h
    · rw [h]
    · simp
  | zero => simp
  | add y z _ _ hy hz => simp only [map_add, Finsupp.add_apply, hy, hz, mul_add]
  | smul a y _ hy => simp only [map_smul, Finsupp.smul_apply, hy, smul_eq_mul]; ring

/-- Two operators with the same matrix elements are equal. -/
theorem end_ext {A B : Module.End ℂ M} (h : ∀ k j, b.repr (A (b k)) j = b.repr (B (b k)) j) :
    A = B :=
  b.ext fun k ↦ b.repr.injective (Finsupp.ext (h k))

theorem repr_mul_diagonalEnd (T : Module.End ℂ M) (f : κ → ℂ) (k j : κ) :
    b.repr ((T * diagonalEnd b f) (b k)) j = b.repr (T (b k)) j * f k := by
  rw [mul_apply_eq_comp, diagonalEnd_basis, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul,
    mul_comm]

theorem repr_diagonalEnd_mul (T : Module.End ℂ M) (f : κ → ℂ) (k j : κ) :
    b.repr ((diagonalEnd b f * T) (b k)) j = f j * b.repr (T (b k)) j := by
  rw [mul_apply_eq_comp, repr_diagonalEnd]

/-- The matrix elements of the commutator with a diagonal operator. -/
theorem repr_lie_diagonalEnd (T : Module.End ℂ M) (f : κ → ℂ) (k j : κ) :
    b.repr (⁅diagonalEnd b f, T⁆ (b k)) j = (f j - f k) * b.repr (T (b k)) j := by
  rw [Ring.lie_def, LinearMap.sub_apply, map_sub, Finsupp.sub_apply, repr_diagonalEnd_mul,
    repr_mul_diagonalEnd]
  ring

theorem diagonalEnd_sum {ι : Type*} (s : Finset ι) (f : ι → κ → ℂ) :
    diagonalEnd b (fun k ↦ ∑ i ∈ s, f i k) = ∑ i ∈ s, diagonalEnd b (f i) := b.ext fun k ↦ by
  rw [diagonalEnd_basis, LinearMap.sum_apply, Finset.sum_smul]
  simp only [diagonalEnd_basis]

theorem diagonalEnd_mul_diagonalEnd (f g : κ → ℂ) :
    diagonalEnd b f * diagonalEnd b g = diagonalEnd b fun k ↦ f k * g k := b.ext fun k ↦ by
  rw [mul_apply_eq_comp, diagonalEnd_basis, map_smul, diagonalEnd_basis, diagonalEnd_basis,
    smul_smul, mul_comm]

theorem commute_diagonalEnd (f g : κ → ℂ) : Commute (diagonalEnd b f) (diagonalEnd b g) := by
  rw [Commute, SemiconjBy, diagonalEnd_mul_diagonalEnd, diagonalEnd_mul_diagonalEnd]
  simp only [mul_comm]

/-- `[f, T g] = [f, T] g` for diagonal `f` and `g`. -/
theorem lie_diagonalEnd_mul (f g : κ → ℂ) (T : Module.End ℂ M) :
    ⁅diagonalEnd b f, T * diagonalEnd b g⁆ = ⁅diagonalEnd b f, T⁆ * diagonalEnd b g := by
  rw [Ring.lie_def, Ring.lie_def, mul_assoc T, (commute_diagonalEnd g f).eq]
  noncomm_ring

/-- A diagonal operator is monotone in the modulus of its entries. -/
theorem norm_toL2_diagonalEnd_mono {f g : κ → ℂ} (h : ∀ k, ‖f k‖ ≤ ‖g k‖) (x : M) :
    ‖toL2 b (diagonalEnd b f x)‖ ≤ ‖toL2 b (diagonalEnd b g x)‖ := by
  classical
  have hs : ∀ f : κ → ℂ, (b.repr (diagonalEnd b f x)).support ⊆ (b.repr x).support := by
    intro f j hj
    rw [Finsupp.mem_support_iff, repr_diagonalEnd] at hj
    exact Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hj)
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_toL2_sq _ _ (hs f), norm_toL2_sq _ _ (hs g)]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [repr_diagonalEnd, repr_diagonalEnd, norm_mul, norm_mul]
  have := h j
  gcongr

theorem isL2Bounded_diagonalEnd {f : κ → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ k, ‖f k‖ ≤ C) :
    IsL2Bounded b (diagonalEnd b f) C :=
  isL2Bounded_of_basis (σ := id) (diagonalEnd_basis f) Function.injective_id.injOn hC h

theorem IsL2Bounded.mul {A B : Module.End ℂ M} {C C' : ℝ} (hA : IsL2Bounded b A C) (hC : 0 ≤ C)
    (hB : IsL2Bounded b B C') : IsL2Bounded b (A * B) (C * C') := fun x ↦
  (hA (B x)).trans ((mul_le_mul_of_nonneg_left (hB x) hC).trans_eq (mul_assoc _ _ _).symm)

/-! ### Charges that change by at most one -/

variable (b) in
/-- The operator `T` changes the charge `q` by at most one. -/
def IsStep (q : κ → ℤ) (T : Module.End ℂ M) : Prop :=
  ∀ k j, b.repr (T (b k)) j ≠ 0 → |q j - q k| ≤ 1

variable {q : κ → ℤ} {T : Module.End ℂ M}

/-- A commutator with a diagonal operator changes the charges as the operator does. -/
theorem IsStep.lie (hT : IsStep b q T) (f : κ → ℂ) : IsStep b q ⁅diagonalEnd b f, T⁆ :=
  fun k j h ↦ hT k j (by rw [repr_lie_diagonalEnd] at h; exact right_ne_zero_of_mul h)

/-- **The commutator as a difference of two unitary conjugations**: if
`f_j - f_k = δ sin(θ_j - θ_k)` for every nonzero matrix element `T_{jk}`, then
`‖[f, T]‖ ≤ δ ‖T‖`. -/
theorem isL2Bounded_lie_of_sin {f θ : κ → ℝ} {δ c : ℝ} (hδ : 0 ≤ δ) (hTc : IsL2Bounded b T c)
    (h : ∀ k j, b.repr (T (b k)) j ≠ 0 → f j - f k = δ * Real.sin (θ j - θ k)) :
    IsL2Bounded b ⁅diagonalEnd b fun k ↦ (f k : ℂ), T⁆ (δ * c) := by
  set w : ℝ → Module.End ℂ M := fun s ↦ diagonalEnd b fun k ↦
    Complex.exp ((s * θ k : ℝ) * Complex.I) with hw
  have hw1 : ∀ s, IsL2Bounded b (w s) 1 := fun s ↦ isL2Bounded_diagonalEnd zero_le_one fun k ↦
    (Complex.norm_exp_ofReal_mul_I _).le
  have h1 : ∀ s, IsL2Bounded b (w s * (T * w (-s))) c := fun s x ↦ by
    have h2 := (hw1 s ((T * w (-s)) x)).trans_eq (one_mul _)
    refine h2.trans ((hTc _).trans ?_)
    rcases le_or_gt 0 c with hc | hc
    · exact mul_le_mul_of_nonneg_left ((hw1 (-s) x).trans_eq (one_mul _)) hc
    · have h3 : ∀ y : M, ‖toL2 b y‖ = 0 := fun y ↦ le_antisymm (by
        have h4 := (norm_nonneg _).trans (hTc y)
        nlinarith [norm_nonneg (toL2 b y)]) (norm_nonneg _)
      rw [h3, h3]
  have key : ⁅diagonalEnd b fun k ↦ (f k : ℂ), T⁆ = ((δ / 2 : ℝ) * -Complex.I) •
      (w 1 * (T * w (-1)) + (-1 : ℂ) • (w (-1) * (T * w (- -1)))) := by
    refine end_ext (b := b) fun k j ↦ ?_
    rw [repr_lie_diagonalEnd]
    simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, Finsupp.smul_apply,
      Finsupp.add_apply, hw, repr_diagonalEnd_mul, repr_mul_diagonalEnd, smul_eq_mul]
    by_cases h0 : b.repr (T (b k)) j = 0
    · simp [h0]
    · have h2 := h k j h0
      have h3 : ((f j : ℂ) - f k) = δ * Complex.sin (θ j - θ k) := by
        rw [← Complex.ofReal_sub, h2]; push_cast; rfl
      have h4 : ∀ x y : ℝ, Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) =
          Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) := fun x y ↦ by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have h5 : ∀ s : ℝ, Complex.exp ((s * θ j : ℝ) * Complex.I) * (b.repr (T (b k)) j *
          Complex.exp ((-s * θ k : ℝ) * Complex.I)) =
          b.repr (T (b k)) j * Complex.exp ((s * (θ j - θ k) : ℝ) * Complex.I) := fun s ↦ by
        rw [mul_left_comm, h4]; congr 3; ring_nf
      rw [h3, h5, h5, Complex.sin]
      push_cast
      ring_nf
  rw [key]
  refine (((h1 1).add ((h1 (-1)).smul (-1))).smul _).mono (le_of_eq ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_neg, norm_neg,
    Complex.norm_I, norm_one]
  ring

private theorem exists_sub_eq (α : ℤ → ℝ) : ∃ θ : ℤ → ℝ, ∀ n, θ (n + 1) - θ n = α n := by
  refine ⟨fun n ↦ ∑ i ∈ Finset.range n.toNat, α i - ∑ i ∈ Finset.range (-n).toNat, α (-(i + 1)),
    fun n ↦ ?_⟩
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    have h1 : (-((m : ℤ) + 1)).toNat = 0 := by omega
    have h2 : (-(m : ℤ)).toNat = 0 := by omega
    have h3 : ((m : ℤ) + 1).toNat = m + 1 := by omega
    simp only [h1, h2, h3, Int.toNat_natCast, Finset.sum_range_succ]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m + 1 : ℤ) := ⟨(-n - 1).toNat, by omega⟩
    have h1 : (-(-((m : ℤ) + 1) + 1)).toNat = m := by omega
    have h2 : (-(-((m : ℤ) + 1))).toNat = m + 1 := by omega
    have h3 : (-((m : ℤ) + 1) + 1).toNat = 0 := by omega
    have h4 : (-((m : ℤ) + 1)).toNat = 0 := by omega
    simp only [h1, h2, h3, h4, Finset.sum_range_succ]
    ring

/-- **The commutator with a function of a charge**: if `F` changes by at most `δ` between
neighbouring integers and `T` changes the charge by at most one, then `‖[F(q), T]‖ ≤ δ ‖T‖`. -/
theorem IsStep.isL2Bounded_lie (hT : IsStep b q T) {c : ℝ} (hTc : IsL2Bounded b T c) {F : ℤ → ℝ}
    {δ : ℝ} (hF : ∀ n, |F (n + 1) - F n| ≤ δ) :
    IsL2Bounded b ⁅diagonalEnd b fun k ↦ (F (q k) : ℂ), T⁆ (δ * c) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hF 0)
  obtain ⟨θ, hθ⟩ := exists_sub_eq fun n ↦ Real.arcsin ((F (n + 1) - F n) / δ)
  have key : ∀ n, F (n + 1) - F n = δ * Real.sin (θ (n + 1) - θ n) := fun n ↦ by
    have h1 := abs_le.1 (hF n)
    rcases hδ.eq_or_lt with rfl | hδ
    · rw [zero_mul]; linarith
    · rw [hθ, Real.sin_arcsin ((le_div_iff₀ hδ).2 (by linarith)) ((div_le_iff₀ hδ).2 (by linarith))]
      field_simp
  refine isL2Bounded_lie_of_sin (θ := fun k ↦ θ (q k)) hδ hTc fun k j h ↦ ?_
  have hq := abs_le.1 (hT k j h)
  rcases (by omega : q j = q k ∨ q j = q k + 1 ∨ q k = q j + 1) with h | h | h
  · rw [h]; simp
  · rw [h, key]
  · rw [h, ← neg_sub (θ (q j + 1)), Real.sin_neg, ← neg_sub (F (q j + 1)), key]
    ring

/-- A function of a charge commutes with the operators that do not change the charge. -/
theorem lie_diagonalEnd_eq_zero (hT : ∀ k j, b.repr (T (b k)) j ≠ 0 → q j = q k) (F : ℤ → ℝ) :
    ⁅diagonalEnd b fun k ↦ (F (q k) : ℂ), T⁆ = 0 := by
  refine end_ext (b := b) fun k j ↦ ?_
  rw [repr_lie_diagonalEnd]
  by_cases h : b.repr (T (b k)) j = 0
  · simp [h]
  · rw [hT k j h]; simp

variable (b q) in
/-- The charge as an operator. -/
def chargeEnd : Module.End ℂ M := diagonalEnd b fun k ↦ (q k : ℂ)

theorem IsStep.isL2Bounded_lie_chargeEnd (hT : IsStep b q T) {c : ℝ} (hTc : IsL2Bounded b T c) :
    IsL2Bounded b ⁅chargeEnd b q, T⁆ c := by
  have h := hT.isL2Bounded_lie hTc (F := fun n ↦ (n : ℝ)) (δ := 1) fun n ↦ by push_cast; simp
  rw [one_mul] at h
  simpa only [chargeEnd, Complex.ofReal_intCast] using h

/-! ### Functions with unbounded increments -/

/-- The central difference `(F(n + 1) - F(n - 1)) / 2`. -/
def centralDiff (F : ℤ → ℝ) (n : ℤ) : ℝ := (F (n + 1) - F (n - 1)) / 2

/-- Half the second difference, `(F(n + 1) - 2 F(n) + F(n - 1)) / 2`. -/
def halfSecondDiff (F : ℤ → ℝ) (n : ℤ) : ℝ := (F (n + 1) - 2 * F n + F (n - 1)) / 2

/-- For `F = a n²` the central difference is `2 a n`. -/
theorem centralDiff_mul_sq (a : ℝ) (n : ℤ) :
    centralDiff (fun n ↦ a * (n : ℝ) ^ 2) n = 2 * a * n := by
  rw [centralDiff]; push_cast; ring

/-- For `F = a n²` half the second difference is `a`. -/
theorem halfSecondDiff_mul_sq (a : ℝ) (n : ℤ) :
    halfSecondDiff (fun n ↦ a * (n : ℝ) ^ 2) n = a := by
  rw [halfSecondDiff]; push_cast; ring

/-- The central difference changes by at most twice the bound of half the second difference. -/
theorem abs_centralDiff_add_one_sub_le {F : ℤ → ℝ} {σ : ℝ} (hσ : ∀ n, |halfSecondDiff F n| ≤ σ)
    (n : ℤ) : |centralDiff F (n + 1) - centralDiff F n| ≤ 2 * σ := by
  have h1 := hσ (n + 1)
  have h2 := hσ n
  have h3 : centralDiff F (n + 1) - centralDiff F n =
      halfSecondDiff F (n + 1) + halfSecondDiff F n := by
    simp only [centralDiff, halfSecondDiff, add_sub_cancel_right]
    ring
  rw [h3]
  exact (abs_add_le _ _).trans (by linarith)

/-- **The commutator with `F(q)`** in terms of the commutators with the charge `q`. -/
theorem IsStep.lie_diagonalEnd (hT : IsStep b q T) (F : ℤ → ℝ) :
    ⁅diagonalEnd b fun k ↦ (F (q k) : ℂ), T⁆ =
      ⁅chargeEnd b q, T⁆ * (diagonalEnd b fun k ↦ (centralDiff F (q k) : ℂ)) +
        ⁅chargeEnd b q, ⁅chargeEnd b q, T⁆⁆ *
          diagonalEnd b fun k ↦ (halfSecondDiff F (q k) : ℂ) := by
  refine end_ext (b := b) fun k j ↦ ?_
  rw [LinearMap.add_apply, map_add, Finsupp.add_apply, repr_mul_diagonalEnd, repr_mul_diagonalEnd]
  simp only [chargeEnd, repr_lie_diagonalEnd]
  by_cases h0 : b.repr (T (b k)) j = 0
  · simp [h0]
  have h1 := abs_le.1 (hT k j h0)
  rcases (by omega : q j = q k ∨ q j = q k + 1 ∨ q j = q k - 1) with h | h | h <;>
  · rw [h]
    simp only [centralDiff, halfSecondDiff]
    push_cast
    ring

variable {F : ℤ → ℝ} {σ c : ℝ}

/-- **The commutator with a function of a charge with unbounded increments**: if half the second
difference of `F` is at most `σ` and `h` is its central difference, then
`‖[F(q), T] φ‖ ≤ c (‖h(q) φ‖ + σ ‖φ‖)`. -/
theorem IsStep.norm_lie_diagonalEnd_le (hT : IsStep b q T) (hc : 0 ≤ c) (hTc : IsL2Bounded b T c)
    (hσ : ∀ n, |halfSecondDiff F n| ≤ σ) (φ : M) :
    ‖toL2 b (⁅diagonalEnd b fun k ↦ (F (q k) : ℂ), T⁆ φ)‖ ≤
      c * (‖toL2 b ((diagonalEnd b fun k ↦ (centralDiff F (q k) : ℂ)) φ)‖ + σ * ‖toL2 b φ‖) := by
  have h1 := hT.isL2Bounded_lie_chargeEnd hTc
  have h2 := (hT.lie _).isL2Bounded_lie_chargeEnd h1
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans (hσ 0)
  rw [hT.lie_diagonalEnd, LinearMap.add_apply, map_add, mul_add]
  refine (norm_add_le _ _).trans (add_le_add (h1 _) ((h2 _).trans ?_))
  refine mul_le_mul_of_nonneg_left (isL2Bounded_diagonalEnd hσ0 (fun k ↦ ?_) φ) hc
  rw [Complex.norm_real]
  exact hσ _

/-- **Two commutators with functions of charges**: with the central differences `h`, `h'` of `F`,
`F'` and bounds `σ`, `σ'` of half their second differences, `‖[F'(q'), [F(q), T]] φ‖` is at most
`c (‖h' h φ‖ + σ' ‖h φ‖ + σ ‖h' φ‖ + σ σ' ‖φ‖)`. -/
theorem IsStep.norm_lie_lie_diagonalEnd_le {q' : κ → ℤ} {F' : ℤ → ℝ} {σ' : ℝ} (hT : IsStep b q T)
    (hT' : IsStep b q' T) (hc : 0 ≤ c) (hTc : IsL2Bounded b T c)
    (hσ : ∀ n, |halfSecondDiff F n| ≤ σ) (hσ' : ∀ n, |halfSecondDiff F' n| ≤ σ') (φ : M) :
    ‖toL2 b (⁅diagonalEnd b fun k ↦ (F' (q' k) : ℂ), ⁅diagonalEnd b fun k ↦ (F (q k) : ℂ), T⁆⁆ φ)‖ ≤
      c * (‖toL2 b ((diagonalEnd b fun k ↦
          ((centralDiff F' (q' k) * centralDiff F (q k) : ℝ) : ℂ)) φ)‖ +
        σ' * ‖toL2 b ((diagonalEnd b fun k ↦ (centralDiff F (q k) : ℂ)) φ)‖ +
        σ * ‖toL2 b ((diagonalEnd b fun k ↦ (centralDiff F' (q' k) : ℂ)) φ)‖ +
        σ * σ' * ‖toL2 b φ‖) := by
  have h1 := hT.isL2Bounded_lie_chargeEnd hTc
  have h2 := (hT.lie _).isL2Bounded_lie_chargeEnd h1
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans (hσ 0)
  have hσ0' : 0 ≤ σ' := (abs_nonneg _).trans (hσ' 0)
  have h3 := (hT'.lie fun k ↦ (q k : ℂ)).norm_lie_diagonalEnd_le hc h1 hσ'
    ((diagonalEnd b fun k ↦ (centralDiff F (q k) : ℂ)) φ)
  have h4 := ((hT'.lie fun k ↦ (q k : ℂ)).lie fun k ↦ (q k : ℂ)).norm_lie_diagonalEnd_le hc h2 hσ'
    ((diagonalEnd b fun k ↦ (halfSecondDiff F (q k) : ℂ)) φ)
  have h5 : ‖toL2 b ((diagonalEnd b fun k ↦ (centralDiff F' (q' k) : ℂ))
      ((diagonalEnd b fun k ↦ (halfSecondDiff F (q k) : ℂ)) φ))‖ ≤
      σ * ‖toL2 b ((diagonalEnd b fun k ↦ (centralDiff F' (q' k) : ℂ)) φ)‖ := by
    rw [← mul_apply_eq_comp, (commute_diagonalEnd _ _).eq, mul_apply_eq_comp]
    exact isL2Bounded_diagonalEnd hσ0 (fun k ↦ by rw [Complex.norm_real]; exact hσ _) _
  have h6 : ‖toL2 b ((diagonalEnd b fun k ↦ (halfSecondDiff F (q k) : ℂ)) φ)‖ ≤
      σ * ‖toL2 b φ‖ :=
    isL2Bounded_diagonalEnd hσ0 (fun k ↦ by rw [Complex.norm_real]; exact hσ _) _
  rw [← mul_apply_eq_comp (diagonalEnd b _) (diagonalEnd b _), diagonalEnd_mul_diagonalEnd] at h3
  simp only [← Complex.ofReal_mul] at h3
  rw [hT.lie_diagonalEnd, ProductFormula.ring_lie_add, lie_diagonalEnd_mul, lie_diagonalEnd_mul,
    LinearMap.add_apply, map_add]
  refine (norm_add_le _ _).trans ((add_le_add h3 (h4.trans
    (mul_le_mul_of_nonneg_left (add_le_add h5 (mul_le_mul_of_nonneg_left h6 hσ0')) hc))).trans_eq
      (by ring))

end ManyBody

end
