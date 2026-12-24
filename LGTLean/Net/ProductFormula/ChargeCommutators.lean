/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.Leakage.Generator
import LGTLean.Net.TrotterLocal
import Mathlib.NumberTheory.ZetaValues

/-!
# Commutators with functions of the configurations

Let `b` be a basis, indexed by a set `κ` of configurations, of a vector space `M` with the norm in
which `b` is orthonormal, and let `T` be an operator of norm at most `c`. A real function `f` of the
configurations, bounded or not, defines a diagonal operator (`ManyBody.diagonalEnd`).

* If `|f_j - f_k| ≤ δ` for every nonzero matrix element `T_{jk}`, then `‖[f, T]‖ ≤ δ c`
  (`ManyBody.IsStep.isL2Bounded_lie`). The values of `f` are arbitrary real numbers. The constant is
  optimal.
* Let `E` be an energy whose changes `E_j - E_k` along `T` are not bounded, but are
  `(θ_j - θ_k) h_k + (θ_j - θ_k)² s_k` with `|θ_j - θ_k| ≤ 1` and `|s| ≤ σ`
  (`ManyBody.IsEnergyStep`). Then `[E, T] = [θ, T] h + [θ, [θ, T]] s` and
  `‖[E, T] φ‖ ≤ c (‖h φ‖ + σ ‖φ‖)` (`ManyBody.IsEnergyStep.norm_lie_diagonalEnd_le`). This covers a
  quadratic function of a real charge that `T` changes by at most `m`
  (`ManyBody.isEnergyStep_quadratic`) and any function of an integer charge that `T` changes by at
  most one (`ManyBody.isEnergyStep_int`).

The first statement is proved with the Fourier series of the triangle wave: on `[-δ, δ]` the
function `x` is a combination of functions `cos(φ_n - τ_n x)` with nonnegative coefficients of sum
`δ` (`ManyBody.exists_hasSum_cos`), and the operator with the matrix elements
`cos(φ_n - τ_n (f_j - f_k)) T_{jk}` is the mean of two unitary conjugates of `T`, up to phases.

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

/-! ### Functions that change by a bounded amount -/

/-- **The function `x` on `[-δ, δ]` is a combination of cosines with nonnegative coefficients of
sum `δ`**: the Fourier series of the triangle wave. -/
theorem exists_hasSum_cos {δ : ℝ} (hδ : 0 ≤ δ) : ∃ a φ τ : ℕ → ℝ, (∀ n, 0 ≤ a n) ∧ HasSum a δ ∧
    ∀ x, |x| ≤ δ → HasSum (fun n ↦ a n * Real.cos (φ n - τ n * x)) x := by
  rcases hδ.eq_or_lt with rfl | hδ
  · refine ⟨0, 0, 0, fun _ ↦ le_rfl, hasSum_zero, fun x hx ↦ ?_⟩
    rw [abs_nonpos_iff.1 hx]
    simp
  set a : ℕ → ℝ := fun n ↦ 4 * δ / Real.pi ^ 2 * (1 / (n : ℝ) ^ 2 * (1 - (-1) ^ n)) with ha
  have cv : ∀ {g : ℕ → ℝ} {x y : ℝ}, HasSum g x → x = y → HasSum g y := fun h e ↦ e ▸ h
  -- the Bernoulli polynomial of degree two at `y` and at `y + 1/2`
  have hB : ∀ y ∈ Set.Icc (0 : ℝ) 1, HasSum
      (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 * Real.cos (2 * Real.pi * n * y))
        (Real.pi ^ 2 * (y ^ 2 - y + 6⁻¹)) := fun y hy ↦ by
    have h := hasSum_one_div_nat_pow_mul_cos one_ne_zero hy
    change HasSum _ (_ * bernoulliFun 2 y) at h
    rw [bernoulliFun_two] at h
    refine cv h ?_
    have h2 : ((2 * 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [h2]
    ring
  have h1 : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), HasSum
      (fun n ↦ a n * Real.cos (2 * Real.pi * n * y)) (4 * δ * (1 / 4 - y)) := fun y hy ↦ by
    have h2 := ((hB y ⟨hy.1, by linarith [hy.2]⟩).sub (hB (y + 1 / 2)
      ⟨by linarith [hy.1], by linarith [hy.2]⟩)).mul_left (4 * δ / Real.pi ^ 2)
    refine cv (h2.congr_fun fun n ↦ ?_) ?_
    · have h3 : Real.cos (2 * Real.pi * n * (y + 1 / 2)) =
          (-1) ^ n * Real.cos (2 * Real.pi * n * y) := by
        rw [← Real.cos_add_nat_mul_pi]
        congr 1
        ring
      rw [h3]
      simp only [ha]
      ring
    · field_simp
      ring
  refine ⟨a, fun n ↦ 2 * Real.pi * n * (1 / 4), fun n ↦ 2 * Real.pi * n / (4 * δ), fun n ↦ ?_,
    ?_, fun x hx ↦ ?_⟩
  · have h2 : (0 : ℝ) ≤ 1 - (-1) ^ n := by
      rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num
    positivity
  · refine cv ((h1 0 (by norm_num)).congr_fun fun n ↦ ?_) ?_
    · simp
    · ring
  · have hx := abs_le.1 hx
    have h2 : x / (4 * δ) ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith
    have h3 : -(1 / 4) ≤ x / (4 * δ) := by rw [le_div_iff₀ (by positivity)]; linarith
    refine cv ((h1 (1 / 4 - x / (4 * δ)) ⟨by linarith, by linarith⟩).congr_fun fun n ↦ ?_) ?_
    · congr 2
      ring
    · field_simp
      ring

variable (b) in
/-- The operator `T` changes the function `f` of the configurations by at most `δ`. -/
def IsStep (f : κ → ℝ) (δ : ℝ) (T : Module.End ℂ M) : Prop :=
  ∀ k j, b.repr (T (b k)) j ≠ 0 → |f j - f k| ≤ δ

variable {f : κ → ℝ} {δ c : ℝ} {T : Module.End ℂ M}

/-- A commutator with a diagonal operator changes the configurations as the operator does. -/
theorem IsStep.lie (hT : IsStep b f δ T) (g : κ → ℂ) : IsStep b f δ ⁅diagonalEnd b g, T⁆ :=
  fun k j h ↦ hT k j (by rw [repr_lie_diagonalEnd] at h; exact right_ne_zero_of_mul h)

/-- **The commutator with a function of the configurations**: if `T` changes the real function `f`
by at most `δ`, then `‖[f, T]‖ ≤ δ ‖T‖`, whatever the values of `f`. -/
theorem IsStep.isL2Bounded_lie (hT : IsStep b f δ T) (hδ : 0 ≤ δ) (hc : 0 ≤ c)
    (hTc : IsL2Bounded b T c) :
    IsL2Bounded b ⁅diagonalEnd b fun k ↦ (f k : ℂ), T⁆ (δ * c) := by
  obtain ⟨a, φ, τ, ha, ha', hx⟩ := exists_hasSum_cos hδ
  set w : ℝ → Module.End ℂ M := fun s ↦ diagonalEnd b fun k ↦
    Complex.exp ((s * f k : ℝ) * Complex.I) with hw
  have hw1 : ∀ s, IsL2Bounded b (w s) 1 := fun s ↦ isL2Bounded_diagonalEnd zero_le_one fun k ↦
    (Complex.norm_exp_ofReal_mul_I _).le
  have h1 : ∀ s, IsL2Bounded b (w s * (T * w (-s))) c := fun s ↦
    ((hw1 s).mul zero_le_one (hTc.mul hc (hw1 (-s)))).mono (by simp)
  -- the operator with matrix elements `cos (φ n - τ n (f j - f k)) T_{jk}`
  set P : ℕ → Module.End ℂ M := fun n ↦ (1 / 2 : ℂ) •
    (Complex.exp (φ n * Complex.I) • (w (-τ n) * (T * w (- -τ n))) +
      Complex.exp ((-φ n : ℝ) * Complex.I) • (w (τ n) * (T * w (-τ n)))) with hP
  have hP1 : ∀ n, IsL2Bounded b (P n) c := fun n ↦ by
    refine ((((h1 (-τ n)).smul _).add ((h1 (τ n)).smul _)).smul _).mono (le_of_eq ?_)
    rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
    norm_num
    ring
  have hP2 : ∀ n k j, b.repr (P n (b k)) j =
      (Real.cos (φ n - τ n * (f j - f k)) : ℂ) * b.repr (T (b k)) j := fun n k j ↦ by
    have h4 : ∀ x y : ℝ, Complex.exp ((x : ℂ) * Complex.I) * Complex.exp ((y : ℂ) * Complex.I) =
        Complex.exp (((x + y : ℝ) : ℂ) * Complex.I) := fun x y ↦ by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [hP, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, Finsupp.smul_apply,
      Finsupp.add_apply, hw, repr_diagonalEnd_mul, repr_mul_diagonalEnd, smul_eq_mul]
    have h5 : ∀ s u : ℝ, Complex.exp (u * Complex.I) * (Complex.exp ((s * f j : ℝ) * Complex.I) *
        (b.repr (T (b k)) j * Complex.exp ((-s * f k : ℝ) * Complex.I))) =
        Complex.exp ((u + s * (f j - f k) : ℝ) * Complex.I) * b.repr (T (b k)) j := fun s u ↦ by
      rw [mul_left_comm (Complex.exp ((s * f j : ℝ) * Complex.I)), h4, mul_left_comm, h4, mul_comm]
      congr 4
      ring
    rw [h5, h5, ← add_mul, ← mul_assoc, Complex.ofReal_cos, Complex.cos]
    congr 1
    push_cast
    ring_nf
  intro x
  refine lp.norm_le_of_tendsto (l := Filter.atTop)
    (F := fun N : ℕ ↦ toL2 b ((∑ n ∈ Finset.range N, ((a n : ℝ) : ℂ) • P n) x))
    (.of_forall fun N ↦ ?_) (tendsto_pi_nhds.2 fun j ↦ ?_)
  · have h6 : IsL2Bounded b (∑ n ∈ Finset.range N, ((a n : ℝ) : ℂ) • P n)
        (∑ n ∈ Finset.range N, a n * c) := IsL2Bounded.sum _ fun n _ ↦
      ((hP1 n).smul _).mono (by rw [Complex.norm_real, Real.norm_of_nonneg (ha n)])
    refine (h6 x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_le_hasSum _ (fun n _ ↦ ha n) ha') hc
  · change Filter.Tendsto (fun N : ℕ ↦ b.repr ((∑ n ∈ Finset.range N, ((a n : ℝ) : ℂ) • P n) x) j)
      Filter.atTop (nhds (b.repr (⁅diagonalEnd b fun k ↦ (f k : ℂ), T⁆ x) j))
    induction b.mem_span x using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      have h6 : ∀ N : ℕ, b.repr ((∑ n ∈ Finset.range N, ((a n : ℝ) : ℂ) • P n) (b k)) j =
          ∑ n ∈ Finset.range N, ((a n * Real.cos (φ n - τ n * (f j - f k)) : ℝ) : ℂ) *
            b.repr (T (b k)) j := fun N ↦ by
        rw [LinearMap.sum_apply, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [LinearMap.smul_apply, map_smul, Finsupp.smul_apply, hP2, smul_eq_mul]
        push_cast
        ring
      simp only [h6]
      rw [repr_lie_diagonalEnd, ← Complex.ofReal_sub]
      by_cases h0 : b.repr (T (b k)) j = 0
      · simp [h0]
      · exact ((Complex.hasSum_ofReal.2 (hx _ (hT k j h0))).mul_right _).tendsto_sum_nat
    | zero => simp
    | add y z _ _ hy hz => simpa only [map_add, Finsupp.add_apply] using hy.add hz
    | smul r y _ hy => simpa only [map_smul, Finsupp.smul_apply] using hy.const_smul r

/-- A function of the configurations commutes with the operators that do not change it. -/
theorem lie_diagonalEnd_eq_zero (hT : ∀ k j, b.repr (T (b k)) j ≠ 0 → f j = f k) :
    ⁅diagonalEnd b fun k ↦ (f k : ℂ), T⁆ = 0 := by
  refine end_ext (b := b) fun k j ↦ ?_
  rw [repr_lie_diagonalEnd]
  by_cases h : b.repr (T (b k)) j = 0
  · simp [h]
  · rw [hT k j h]; simp

/-! ### Energies that change by unbounded amounts -/

variable (b) in
/-- **The operator `T` changes the energy `E` with the derivative `h` and the curvature `σ`.** There
is a function `θ` of the configurations, a charge in suitable units, that `T` changes by at most
one, such that `E_j - E_k = (θ_j - θ_k) h_k + (θ_j - θ_k)² s_k` with `|s| ≤ σ` whenever
`T_{jk} ≠ 0`, and `h` changes by at most `2 σ`. The functions `E` and `h` need not be bounded.

Examples are `E = a q² + a' q + a''` for a real charge `q` that `T` changes by at most `m`, with
`h = m (2 a q + a')` and `σ = m² |a|` (`ManyBody.isEnergyStep_quadratic`), and any function `F(q)`
of an integer charge that `T` changes by at most one, with the central difference for `h`
(`ManyBody.isEnergyStep_int`). -/
def IsEnergyStep (E h : κ → ℝ) (σ : ℝ) (T : Module.End ℂ M) : Prop :=
  ∃ θ s : κ → ℝ, (∀ k, |s k| ≤ σ) ∧ IsStep b θ 1 T ∧ IsStep b h (2 * σ) T ∧
    ∀ k j, b.repr (T (b k)) j ≠ 0 → E j - E k = (θ j - θ k) * h k + (θ j - θ k) ^ 2 * s k

/-- A function that `T` does not change. -/
theorem isEnergyStep_of_eq {E h : κ → ℝ} {σ : ℝ} (hσ : 0 ≤ σ)
    (hE : ∀ k j, b.repr (T (b k)) j ≠ 0 → E j = E k)
    (hh : ∀ k j, b.repr (T (b k)) j ≠ 0 → h j = h k) :
    IsEnergyStep b E h σ T := by
  refine ⟨0, 0, fun _ ↦ by simpa using hσ, fun _ _ _ ↦ by simp, fun k j hj ↦ ?_, fun k j hj ↦ ?_⟩
  · rw [hh k j hj, sub_self, abs_zero]; positivity
  · rw [hE k j hj]; simp

/-- **A quadratic energy of a real charge** `q` that `T` changes by at most `m`. -/
theorem isEnergyStep_quadratic {q : κ → ℝ} {m : ℝ} (hm : 0 < m) (hT : IsStep b q m T)
    (a a' a'' : ℝ) : IsEnergyStep b (fun k ↦ a * q k ^ 2 + a' * q k + a'')
      (fun k ↦ m * (2 * a * q k + a')) (m ^ 2 * |a|) T := by
  refine ⟨fun k ↦ q k / m, fun _ ↦ m ^ 2 * a, fun _ ↦ ?_, fun k j hj ↦ ?_, fun k j hj ↦ ?_,
    fun k j _ ↦ ?_⟩
  · rw [abs_mul, abs_of_nonneg (sq_nonneg m)]
  · rw [← sub_div, abs_div, abs_of_pos hm, div_le_one hm]; exact hT k j hj
  · have h1 : m * (2 * a * q j + a') - m * (2 * a * q k + a') = 2 * m * a * (q j - q k) := by ring
    rw [h1, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * m)]
    calc _ ≤ 2 * m * |a| * m := mul_le_mul_of_nonneg_left (hT k j hj) (by positivity)
      _ = _ := by ring
  · field_simp
    ring

/-- The central difference `(F(n + 1) - F(n - 1)) / 2`. -/
def centralDiff (F : ℤ → ℝ) (n : ℤ) : ℝ := (F (n + 1) - F (n - 1)) / 2

/-- Half the second difference, `(F(n + 1) - 2 F(n) + F(n - 1)) / 2`. -/
def halfSecondDiff (F : ℤ → ℝ) (n : ℤ) : ℝ := (F (n + 1) - 2 * F n + F (n - 1)) / 2

/-- **Any function of an integer charge** that `T` changes by at most one. -/
theorem isEnergyStep_int {q : κ → ℤ} (hT : ∀ k j, b.repr (T (b k)) j ≠ 0 → |q j - q k| ≤ 1)
    {F : ℤ → ℝ} {σ : ℝ} (hσ : ∀ n, |halfSecondDiff F n| ≤ σ) :
    IsEnergyStep b (fun k ↦ F (q k)) (fun k ↦ centralDiff F (q k)) σ T := by
  have hσ0 : 0 ≤ σ := (abs_nonneg _).trans (hσ 0)
  have h2 : ∀ n, |centralDiff F (n + 1) - centralDiff F n| ≤ 2 * σ := fun n ↦ by
    have h3 : centralDiff F (n + 1) - centralDiff F n =
        halfSecondDiff F (n + 1) + halfSecondDiff F n := by
      simp only [centralDiff, halfSecondDiff, add_sub_cancel_right]
      ring
    rw [h3]
    exact (abs_add_le _ _).trans (by linarith [hσ (n + 1), hσ n])
  have h1 : ∀ k j, b.repr (T (b k)) j ≠ 0 → q j = q k ∨ q j = q k + 1 ∨ q k = q j + 1 :=
    fun k j hj ↦ by have := abs_le.1 (hT k j hj); omega
  refine ⟨fun k ↦ q k, fun k ↦ halfSecondDiff F (q k), fun k ↦ hσ _, fun k j hj ↦ ?_,
    fun k j hj ↦ ?_, fun k j hj ↦ ?_⟩
  · dsimp only
    exact_mod_cast hT k j hj
  · dsimp only
    rcases h1 k j hj with h | h | h
    · rw [h, sub_self, abs_zero]; positivity
    · rw [h]; exact h2 _
    · rw [h, abs_sub_comm]; exact h2 _
  · dsimp only
    rcases h1 k j hj with h | h | h
    · rw [h]; simp
    · rw [h, centralDiff, halfSecondDiff]; push_cast; ring
    · rw [h, centralDiff, halfSecondDiff, add_sub_cancel_right]; push_cast; ring

variable {E h : κ → ℝ} {σ : ℝ}

theorem IsEnergyStep.isStep (hT : IsEnergyStep b E h σ T) : IsStep b h (2 * σ) T :=
  hT.choose_spec.choose_spec.2.2.1

/-- A commutator with a diagonal operator changes the energies as the operator does. -/
theorem IsEnergyStep.lie (hT : IsEnergyStep b E h σ T) (g : κ → ℂ) :
    IsEnergyStep b E h σ ⁅diagonalEnd b g, T⁆ := by
  obtain ⟨θ, s, hs, h1, h2, h3⟩ := hT
  exact ⟨θ, s, hs, h1.lie g, h2.lie g, fun k j hj ↦ h3 k j (by
    rw [repr_lie_diagonalEnd] at hj; exact right_ne_zero_of_mul hj)⟩

/-- **The commutator with an energy** `[E, T] = X h + Y s`, where `X` and `Y` are `[θ, T]` and
`[θ, [θ, T]]`. -/
theorem IsEnergyStep.exists_lie_eq (hT : IsEnergyStep b E h σ T) (hc : 0 ≤ c)
    (hTc : IsL2Bounded b T c) : ∃ (θ s : κ → ℝ), (∀ k, |s k| ≤ σ) ∧
      IsL2Bounded b ⁅diagonalEnd b fun k ↦ (θ k : ℂ), T⁆ c ∧
      IsL2Bounded b ⁅diagonalEnd b fun k ↦ (θ k : ℂ), ⁅diagonalEnd b fun k ↦ (θ k : ℂ), T⁆⁆ c ∧
      ⁅diagonalEnd b fun k ↦ (E k : ℂ), T⁆ =
        ⁅diagonalEnd b fun k ↦ (θ k : ℂ), T⁆ * (diagonalEnd b fun k ↦ (h k : ℂ)) +
          ⁅diagonalEnd b fun k ↦ (θ k : ℂ), ⁅diagonalEnd b fun k ↦ (θ k : ℂ), T⁆⁆ *
            diagonalEnd b fun k ↦ (s k : ℂ) := by
  obtain ⟨θ, s, hs, h1, -, h3⟩ := hT
  have h4 := h1.isL2Bounded_lie zero_le_one hc hTc
  rw [one_mul] at h4
  have h5 := (h1.lie _).isL2Bounded_lie zero_le_one hc h4
  rw [one_mul] at h5
  refine ⟨θ, s, hs, h4, h5, end_ext (b := b) fun k j ↦ ?_⟩
  rw [LinearMap.add_apply, map_add, Finsupp.add_apply, repr_mul_diagonalEnd, repr_mul_diagonalEnd]
  simp only [repr_lie_diagonalEnd]
  by_cases h0 : b.repr (T (b k)) j = 0
  · simp [h0]
  rw [← Complex.ofReal_sub, h3 k j h0]
  push_cast
  ring

/-- **The commutator with an energy with unbounded increments**: if `T` changes `E` with the
derivative `h` and the curvature `σ`, then `‖[E, T] φ‖ ≤ ‖T‖ (‖h φ‖ + σ ‖φ‖)`. -/
theorem IsEnergyStep.norm_lie_diagonalEnd_le (hT : IsEnergyStep b E h σ T) (hσ : 0 ≤ σ)
    (hc : 0 ≤ c) (hTc : IsL2Bounded b T c) (φ : M) :
    ‖toL2 b (⁅diagonalEnd b fun k ↦ (E k : ℂ), T⁆ φ)‖ ≤
      c * (‖toL2 b ((diagonalEnd b fun k ↦ (h k : ℂ)) φ)‖ + σ * ‖toL2 b φ‖) := by
  obtain ⟨θ, s, hs, h1, h2, h3⟩ := hT.exists_lie_eq hc hTc
  rw [h3, LinearMap.add_apply, map_add, mul_add]
  refine (norm_add_le _ _).trans (add_le_add (h1 _) ((h2 _).trans ?_))
  refine mul_le_mul_of_nonneg_left (isL2Bounded_diagonalEnd hσ (fun k ↦ ?_) φ) hc
  rw [Complex.norm_real]
  exact hs _

/-- **Two commutators with energies**: for energies with derivatives `h`, `h'` and curvatures `σ`,
`σ'` along `T`, `‖[E', [E, T]] φ‖` is at most
`‖T‖ (‖h' h φ‖ + σ' ‖h φ‖ + σ ‖h' φ‖ + σ σ' ‖φ‖)`. -/
theorem IsEnergyStep.norm_lie_lie_diagonalEnd_le {E' h' : κ → ℝ} {σ' : ℝ}
    (hT : IsEnergyStep b E h σ T) (hT' : IsEnergyStep b E' h' σ' T) (hσ : 0 ≤ σ) (hσ' : 0 ≤ σ')
    (hc : 0 ≤ c) (hTc : IsL2Bounded b T c) (φ : M) :
    ‖toL2 b (⁅diagonalEnd b fun k ↦ (E' k : ℂ), ⁅diagonalEnd b fun k ↦ (E k : ℂ), T⁆⁆ φ)‖ ≤
      c * (‖toL2 b ((diagonalEnd b fun k ↦ ((h' k * h k : ℝ) : ℂ)) φ)‖ +
        σ' * ‖toL2 b ((diagonalEnd b fun k ↦ (h k : ℂ)) φ)‖ +
        σ * ‖toL2 b ((diagonalEnd b fun k ↦ (h' k : ℂ)) φ)‖ + σ * σ' * ‖toL2 b φ‖) := by
  obtain ⟨θ, s, hs, h1, h2, h0⟩ := hT.exists_lie_eq hc hTc
  have h3 := (hT'.lie fun k ↦ (θ k : ℂ)).norm_lie_diagonalEnd_le hσ' hc h1
    ((diagonalEnd b fun k ↦ (h k : ℂ)) φ)
  have h4 := ((hT'.lie fun k ↦ (θ k : ℂ)).lie fun k ↦ (θ k : ℂ)).norm_lie_diagonalEnd_le hσ' hc h2
    ((diagonalEnd b fun k ↦ (s k : ℂ)) φ)
  have hsb : IsL2Bounded b (diagonalEnd b fun k ↦ (s k : ℂ)) σ :=
    isL2Bounded_diagonalEnd hσ fun k ↦ by rw [Complex.norm_real]; exact hs _
  have h5 : ‖toL2 b ((diagonalEnd b fun k ↦ (h' k : ℂ))
      ((diagonalEnd b fun k ↦ (s k : ℂ)) φ))‖ ≤
      σ * ‖toL2 b ((diagonalEnd b fun k ↦ (h' k : ℂ)) φ)‖ := by
    rw [← mul_apply_eq_comp, (commute_diagonalEnd _ _).eq, mul_apply_eq_comp]
    exact hsb _
  rw [← mul_apply_eq_comp (diagonalEnd b _) (diagonalEnd b _), diagonalEnd_mul_diagonalEnd] at h3
  simp only [← Complex.ofReal_mul] at h3
  rw [h0, ProductFormula.ring_lie_add, lie_diagonalEnd_mul, lie_diagonalEnd_mul,
    LinearMap.add_apply, map_add]
  have h6 := mul_le_mul_of_nonneg_left (add_le_add h5 (mul_le_mul_of_nonneg_left (hsb φ) hσ')) hc
  exact (norm_add_le _ _).trans ((add_le_add h3 (h4.trans h6)).trans_eq (by ring))

end ManyBody

end
