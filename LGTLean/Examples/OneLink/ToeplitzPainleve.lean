/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.ToeplitzBessel
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Discrete Painlevé II for the Toeplitz determinants of the Bessel functions

Let `a : ℤ → K` be a sequence in a field with `a (-k) = a k`, let `D n = det (a_{i-j})` and
`E n = det (a_{i-j+1})`, `i, j < n`, and assume that no `D n` vanishes.  Put `α n = E n / D n`.  If
`k a_k = c (a_{k-1} - a_{k+1})` for all `k`, then

`(n + 1) α (n+1) = c (1 - α (n+1)²)(α (n+2) + α n)`.

For `a_k = I_k(x)`, `c = x / 2`, this is the equation of Periwal and Shevitz.  The proof uses the
orthogonal polynomials `p_n` of the functional `L (z^k) = a_k` and their recursion
`p_{n+1} = z p_n - γ_{n+1} z^n p_n(1/z)` (Szegő), with `γ_n = (-1)^{n-1} α_n`; the equation is the
identity `L (z f') = -c L ((z - 1/z) f)` for `f = z^{-n} p_n²`.

The module mentions no gauge theory; it moves to QICLean when its interface is settled.
-/

open Finset Matrix

open scoped LaurentPolynomial

namespace LGT.OneLink

open LaurentPolynomial (T C invert)

variable {K : Type*} [Field K] (a : ℤ → K)

/-- The functional `L (z^k) = a_k`. -/
noncomputable def moment : K[T;T⁻¹] →ₗ[K] K :=
  (Finsupp.lsum K fun k : ℤ ↦ LinearMap.toSpanSingleton K K (a k)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem moment_C_mul_T (r : K) (k : ℤ) : moment a (C r * T k) = r * a k := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, moment, LinearMap.comp_apply]
  change Finsupp.lsum K _ (Finsupp.single k r) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, smul_eq_mul]

theorem moment_T (k : ℤ) : moment a (T k) = a k := by
  have h := moment_C_mul_T a 1 k
  rwa [map_one, one_mul, one_mul] at h

theorem moment_C_mul (r : K) (f : K[T;T⁻¹]) : moment a (C r * f) = r * moment a f := by
  rw [← LaurentPolynomial.smul_eq_C_mul, map_smul, smul_eq_mul]

variable {a}

theorem moment_invert (hs : ∀ k, a (-k) = a k) (f : K[T;T⁻¹]) :
    moment a (invert f) = moment a f := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | C_mul_T k r =>
    rw [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, moment_C_mul_T,
      moment_C_mul_T, hs]

/-- `z d/dz`. -/
noncomputable def zdz : K[T;T⁻¹] →ₗ[K] K[T;T⁻¹] :=
  (Finsupp.lsum K fun k : ℤ ↦ LinearMap.toSpanSingleton K K[T;T⁻¹] (C (k : K) * T k)) ∘ₗ
      (AddMonoidAlgebra.coeffLinearEquiv K).toLinearMap

theorem zdz_C_mul_T (r : K) (k : ℤ) : zdz (C r * T k) = C (r * k) * T k := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, zdz, LinearMap.comp_apply]
  change Finsupp.lsum K _ (Finsupp.single k r) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, LaurentPolynomial.smul_eq_C_mul,
    ← mul_assoc, ← map_mul]

theorem zdz_T (k : ℤ) : zdz (T k : K[T;T⁻¹]) = C (k : K) * T k := by
  have h := zdz_C_mul_T (1 : K) k
  rwa [map_one, one_mul, one_mul] at h

theorem zdz_mul (f g : K[T;T⁻¹]) : zdz (f * g) = zdz f * g + f * zdz g := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add]; ring
  | C_mul_T k r =>
    induction g using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add]; ring
    | C_mul_T l t =>
      have e : C r * T k * (C t * T l) = C (r * t) * (T (k + l) : K[T;T⁻¹]) := by
        rw [map_mul, LaurentPolynomial.T_add]; ring
      rw [e, zdz_C_mul_T, zdz_C_mul_T, zdz_C_mul_T, LaurentPolynomial.T_add]
      simp only [Int.cast_add, map_mul, map_add]
      ring

/-- Integration by parts. -/
theorem moment_zdz {c : K} (hr : ∀ k : ℤ, k * a k = c * (a (k - 1) - a (k + 1)))
    (f : K[T;T⁻¹]) : moment a (zdz f) = c * (moment a (T (-1) * f) - moment a (T 1 * f)) := by
  induction f using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, mul_add, mul_add, map_add, map_add]; ring
  | C_mul_T k r =>
    have e : ∀ j : ℤ, T j * (C r * T k) = C r * (T (k + j) : K[T;T⁻¹]) := fun j ↦ by
      rw [LaurentPolynomial.T_add]; ring
    rw [zdz_C_mul_T, e, e, moment_C_mul_T, moment_C_mul_T, moment_C_mul_T, mul_assoc, hr,
      ← sub_eq_add_neg]
    ring

/-! ### Laurent polynomials with exponents in an interval -/

/-- The span of `z^k`, `m ≤ k ≤ n`. -/
noncomputable def expo (K : Type*) [Field K] (m n : ℤ) : Submodule K K[T;T⁻¹] :=
  Submodule.span K {f | ∃ k : ℤ, m ≤ k ∧ k ≤ n ∧ f = T k}

variable {m n m' n' : ℤ} {f g : K[T;T⁻¹]}

theorem T_mem_expo {k : ℤ} (h1 : m ≤ k) (h2 : k ≤ n) : (T k : K[T;T⁻¹]) ∈ expo K m n :=
  Submodule.subset_span ⟨k, h1, h2, rfl⟩

theorem expo_mono (h1 : m' ≤ m) (h2 : n ≤ n') : expo K m n ≤ expo K m' n' := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨k, k1, k2, rfl⟩
  exact T_mem_expo (by omega) (by omega)

theorem T_mul_mem_expo (j : ℤ) (hf : f ∈ expo K m n) (h1 : m' ≤ m + j) (h2 : n + j ≤ n') :
    T j * f ∈ expo K m' n' := by
  induction hf using Submodule.span_induction with
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨k, k1, k2, rfl⟩ := hx
    rw [← LaurentPolynomial.T_add]; exact T_mem_expo (by omega) (by omega)

theorem C_mul_mem_expo (r : K) (hf : f ∈ expo K m n) : C r * f ∈ expo K m n := by
  rw [← LaurentPolynomial.smul_eq_C_mul]; exact Submodule.smul_mem _ _ hf

theorem invert_mem_expo (hf : f ∈ expo K m n) : invert f ∈ expo K (-n) (-m) := by
  induction hf using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨k, k1, k2, rfl⟩ := hx
    rw [LaurentPolynomial.invert_T]; exact T_mem_expo (by omega) (by omega)

theorem zdz_mem_expo (hf : f ∈ expo K m n) : zdz f ∈ expo K m n := by
  induction hf using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
  | mem x hx =>
    obtain ⟨k, k1, k2, rfl⟩ := hx
    rw [zdz_T]; exact C_mul_mem_expo _ (T_mem_expo k1 k2)

/-- A functional that vanishes on `z^k g`, `m ≤ k ≤ n`, vanishes on `f g`. -/
theorem moment_mul_eq_zero (hg : ∀ k : ℤ, m ≤ k → k ≤ n → moment a (T k * g) = 0)
    (hf : f ∈ expo K m n) : moment a (f * g) = 0 := by
  induction hf using Submodule.span_induction with
  | zero => rw [zero_mul, map_zero]
  | add x y _ _ hx hy => rw [add_mul, map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [smul_mul_assoc, map_smul, hx, smul_zero]
  | mem x hx => obtain ⟨k, k1, k2, rfl⟩ := hx; exact hg k k1 k2

/-! ### The orthogonal polynomials -/

variable (a)

/-- The pair of the orthogonal polynomial `p_n` and its norm `h_n`. -/
noncomputable def szego : ℕ → K[T;T⁻¹] × K
  | 0 => (1, a 0)
  | n + 1 => (T 1 * (szego n).1 -
      C (moment a (T 1 * (szego n).1) / (szego n).2) * (T n * invert (szego n).1),
      (szego n).2 * (1 - (moment a (T 1 * (szego n).1) / (szego n).2) ^ 2))

/-- The monic orthogonal polynomials of the functional `L`. -/
noncomputable def ortho (n : ℕ) : K[T;T⁻¹] := (szego a n).1

/-- The norms `L (z^{-n} p_n)`. -/
noncomputable def orthoNorm (n : ℕ) : K := (szego a n).2

/-- The reflection coefficients, `γ_0 = -1` and `γ_{n+1} = L (z p_n) / h_n`. -/
noncomputable def reflCoeff : ℕ → K
  | 0 => -1
  | n + 1 => moment a (T 1 * ortho a n) / orthoNorm a n

/-- The coefficient of `z^{n-1}` in `p_n`. -/
noncomputable def subLead : ℕ → K
  | 0 => 0
  | n + 1 => subLead n + reflCoeff a (n + 1) * reflCoeff a n

theorem ortho_zero : ortho a 0 = 1 := rfl

theorem ortho_succ (n : ℕ) : ortho a (n + 1) =
    T 1 * ortho a n - C (reflCoeff a (n + 1)) * (T n * invert (ortho a n)) := rfl

theorem orthoNorm_succ (n : ℕ) :
    orthoNorm a (n + 1) = orthoNorm a n * (1 - reflCoeff a (n + 1) ^ 2) := rfl

variable {a}

private theorem T_mul_T (j k : ℤ) (f : K[T;T⁻¹]) : T j * (T k * f) = T (j + k) * f := by
  rw [LaurentPolynomial.T_add, mul_assoc]

/-- The leading and the constant coefficients of the orthogonal polynomials. -/
theorem ortho_expo (n : ℕ) :
    ortho a n - T n - C (subLead a n) * T (n - 1) ∈ expo K 0 (n - 2) ∧
      ortho a n - T n ∈ expo K 0 (n - 1) ∧ ortho a n + C (reflCoeff a n) ∈ expo K 1 n := by
  induction n with
  | zero => simp [ortho_zero, subLead, reflCoeff]
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e0 : (T ((n : ℤ) + 1) : K[T;T⁻¹]) = T 1 * T n := by
      rw [← LaurentPolynomial.T_add, add_comm]
    have e1 : (T 1 * T ((n : ℤ) - 1) : K[T;T⁻¹]) = T n := by
      rw [← LaurentPolynomial.T_add]; congr 1; ring
    have e2 : (T (n : ℤ) * T (-(n : ℤ)) : K[T;T⁻¹]) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    have g2 : T (n : ℤ) * invert (ortho a n - T n) ∈ expo K 1 n :=
      T_mul_mem_expo _ (invert_mem_expo h2) (by omega) (by omega)
    have g3 : T (n : ℤ) * invert (ortho a n + C (reflCoeff a n)) ∈ expo K 0 (n - 1) :=
      T_mul_mem_expo _ (invert_mem_expo h3) (by omega) (by omega)
    rw [map_sub, LaurentPolynomial.invert_T] at g2
    rw [map_add, LaurentPolynomial.invert_C] at g3
    refine ⟨?_, ?_, ?_⟩
    · have e : ortho a (n + 1) - T ((n + 1 : ℕ) : ℤ) -
          C (subLead a (n + 1)) * T (((n + 1 : ℕ) : ℤ) - 1) =
            T 1 * (ortho a n - T n - C (subLead a n) * T (n - 1)) -
              C (reflCoeff a (n + 1)) *
                (T (n : ℤ) * (invert (ortho a n) + C (reflCoeff a n))) := by
        rw [ortho_succ, subLead, Nat.cast_succ, add_sub_cancel_right, e0, map_add, map_mul]
        linear_combination C (subLead a n) * e1
      rw [e]
      exact Submodule.sub_mem _ (T_mul_mem_expo _ h1 (by omega) (by push_cast; omega))
        (C_mul_mem_expo _ (expo_mono (by omega) (by push_cast; omega) g3))
    · have e : ortho a (n + 1) - T ((n + 1 : ℕ) : ℤ) = T 1 * (ortho a n - T n) -
          C (reflCoeff a (n + 1)) * (T (n : ℤ) * (invert (ortho a n) + C (reflCoeff a n)) -
            C (reflCoeff a n) * T n) := by
        rw [ortho_succ, Nat.cast_succ, e0]; ring
      rw [e]
      exact Submodule.sub_mem _ (T_mul_mem_expo _ h2 (by omega) (by push_cast; omega))
        (C_mul_mem_expo _ (Submodule.sub_mem _
          (expo_mono (by omega) (by push_cast; omega) g3)
            (C_mul_mem_expo _ (T_mem_expo (by omega) (by push_cast; omega)))))
    · have e : ortho a (n + 1) + C (reflCoeff a (n + 1)) =
          T 1 * (ortho a n + C (reflCoeff a n)) - C (reflCoeff a n) * T 1 -
            C (reflCoeff a (n + 1)) * (T (n : ℤ) * (invert (ortho a n) - T (-n))) := by
        rw [ortho_succ]
        linear_combination -C (reflCoeff a (n + 1)) * e2
      rw [e]
      exact Submodule.sub_mem _ (Submodule.sub_mem _
        (T_mul_mem_expo _ h3 (by omega) (by push_cast; omega))
          (C_mul_mem_expo _ (T_mem_expo (by omega) (by push_cast; omega))))
        (C_mul_mem_expo _ (expo_mono (by omega) (by push_cast; omega) g2))

/-- Orthogonality. -/
theorem moment_ortho (hs : ∀ k, a (-k) = a k) {n : ℕ} (hh : ∀ k < n, orthoNorm a k ≠ 0) :
    (∀ i : ℤ, -n < i → i ≤ 0 → moment a (T i * ortho a n) = 0) ∧
      moment a (T (-n) * ortho a n) = orthoNorm a n := by
  induction n with
  | zero =>
    refine ⟨fun i h1 h2 ↦ by omega, ?_⟩
    rw [ortho_zero, mul_one, moment_T]; rfl
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih fun k hk ↦ hh k (by omega)
    have hn := hh n (Nat.lt_succ_self n)
    have hγ : moment a (T 1 * ortho a n) = reflCoeff a (n + 1) * orthoNorm a n := by
      rw [reflCoeff, div_mul_cancel₀ _ hn]
    have e : ∀ i : ℤ, moment a (T i * ortho a (n + 1)) = moment a (T (i + 1) * ortho a n) -
        reflCoeff a (n + 1) * moment a (T (-(i + n)) * ortho a n) := fun i ↦ by
      have : T i * ortho a (n + 1) = T (i + 1) * ortho a n -
          C (reflCoeff a (n + 1)) * invert (T (-(i + n)) * ortho a n) := by
        rw [map_mul, LaurentPolynomial.invert_T, neg_neg, ortho_succ, mul_sub, T_mul_T,
          mul_left_comm, T_mul_T]
      rw [this, map_sub, moment_C_mul, moment_invert hs]
    refine ⟨fun i i1 i2 ↦ ?_, ?_⟩
    · rw [e]
      rcases eq_or_lt_of_le i2 with rfl | i3
      · rw [zero_add, zero_add, hγ, h2, sub_self]
      · rw [h1 (i + 1) (by push_cast at i1; omega) (by omega),
          h1 (-(i + n)) (by omega) (by push_cast at i1; omega), mul_zero, sub_zero]
    · rw [e, show -((n + 1 : ℕ) : ℤ) + 1 = -n by push_cast; ring, h2,
        show -(-((n + 1 : ℕ) : ℤ) + n) = 1 by push_cast; ring, hγ, orthoNorm_succ]
      ring

/-- **Discrete Painlevé II** for the reflection coefficients. -/
theorem reflCoeff_painleve {c : K} (hs : ∀ k, a (-k) = a k)
    (hr : ∀ k : ℤ, k * a k = c * (a (k - 1) - a (k + 1))) (hh : ∀ k, orthoNorm a k ≠ 0) (n : ℕ) :
    ((n : K) + 1) * reflCoeff a (n + 1) =
      -c * ((1 - reflCoeff a (n + 1) ^ 2) * (reflCoeff a (n + 2) + reflCoeff a n)) := by
  obtain ⟨o1, o2⟩ := moment_ortho hs (n := n + 1) fun k _ ↦ hh k
  obtain ⟨q1, q2⟩ := moment_ortho hs (n := n + 2) fun k _ ↦ hh k
  obtain ⟨s1, s2, s3⟩ := ortho_expo (a := a) (n + 1)
  obtain ⟨t1, t2, t3⟩ := ortho_expo (a := a) (n + 2)
  obtain ⟨r1, r2, r3⟩ := ortho_expo (a := a) n
  set p := ortho a (n + 1) with hp
  set γ := reflCoeff a (n + 1) with hγ
  set h := orthoNorm a (n + 1) with hhd
  have hh0 : h ≠ 0 := hh _
  have hm : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := by push_cast; ring
  have hm2 : ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 := by push_cast; ring
  rw [hm] at o1 o2 s1 s2 s3
  rw [hm2] at t1 q1
  have e1 : moment a (T 1 * p) = reflCoeff a (n + 2) * h := by
    rw [reflCoeff, div_mul_cancel₀ _ hh0]
  have TT : ∀ i j : ℤ, (T i * T j : K[T;T⁻¹]) = T (i + j) := fun i j ↦
    (LaurentPolynomial.T_add i j).symm
  -- the second coefficient of `p`
  have hp1 : p + C γ - C (-reflCoeff a n - γ * subLead a n) * T 1 ∈ expo K 2 (n + 1) := by
    have g1 : T (n : ℤ) * invert (ortho a n - T n - C (subLead a n) * T (n - 1)) ∈
        expo K 2 n := T_mul_mem_expo _ (invert_mem_expo r1) (by omega) (by omega)
    have e : p + C γ - C (-reflCoeff a n - γ * subLead a n) * T 1 =
        T 1 * (ortho a n + C (reflCoeff a n)) -
          C γ * (T (n : ℤ) * invert (ortho a n - T n - C (subLead a n) * T (n - 1))) := by
      rw [hp, ortho_succ, ← hγ]
      simp only [map_sub, map_neg, map_mul, LaurentPolynomial.invert_T, LaurentPolynomial.invert_C]
      have f1 := TT n (-n)
      have f2 := TT n (-(n - 1))
      rw [add_neg_cancel, LaurentPolynomial.T_zero] at f1
      rw [show (n : ℤ) + -(n - 1) = 1 by ring] at f2
      linear_combination -C γ * f1 - C γ * C (subLead a n) * f2
    rw [e]
    exact Submodule.sub_mem _ (T_mul_mem_expo _ r3 (by omega) (by omega))
      (C_mul_mem_expo _ (expo_mono (by omega) (by omega) g1))
  -- the moment `L (z^{-n-2} p)`
  have e2 : moment a (T (-(n + 1) - 1) * p) = -subLead a (n + 2) * h := by
    have k1 : moment a (invert p * ortho a (n + 2)) = 0 := by
      refine moment_mul_eq_zero (m := -(n + 1)) (n := 0) (fun k k1 k2 ↦ q1 k (by omega) k2) ?_
      have : p ∈ expo K 0 (n + 1) := by
        have := Submodule.add_mem _ (expo_mono (le_refl _) (by omega) s2)
          (T_mem_expo (K := K) (m := 0) (n := n + 1) (k := n + 1) (by omega) le_rfl)
        rwa [sub_add_cancel] at this
      simpa using invert_mem_expo this
    rw [← moment_invert hs, map_mul, LaurentPolynomial.involutive_invert p] at k1
    have k2 := invert_mem_expo t1
    rw [map_sub, map_sub, map_mul, LaurentPolynomial.invert_T, LaurentPolynomial.invert_C,
      LaurentPolynomial.invert_T] at k2
    have k3 := moment_mul_eq_zero (a := a) (g := p) (fun k k1 k2 ↦ o1 k (by omega) (by omega)) k2
    have k4 : (invert (ortho a (n + 2)) - T (-(n + 2)) - C (subLead a (n + 2)) *
        T (-(n + 2 - 1))) * p = p * invert (ortho a (n + 2)) - T (-(n + 1) - 1) * p -
          C (subLead a (n + 2)) * (T (-(n + 1)) * p) := by
      rw [show (-(n + 1) - 1 : ℤ) = -(n + 2) by ring, show (-(n + 1) : ℤ) = -(n + 2 - 1) by ring]
      ring
    rw [k4, map_sub, map_sub, k1, moment_C_mul, o2] at k3
    linear_combination -k3
  -- the four moments of `z^{-n-1} p²`
  have E1 : moment a (T (-(n + 1)) * (p * p)) = -γ * h := by
    have k1 : T (-(n + 1)) * (p + C γ) ∈ expo K (-n) 0 :=
      T_mul_mem_expo _ s3 (by omega) (by omega)
    have k2 := moment_mul_eq_zero (a := a) (g := p) (fun k k1 k2 ↦ o1 k (by omega) k2) k1
    rw [show T (-(n + 1)) * (p + C γ) * p = T (-(n + 1)) * (p * p) +
      C γ * (T (-(n + 1)) * p) by ring, map_add, moment_C_mul, o2] at k2
    linear_combination k2
  have E2 : moment a (T (-(n + 1)) * zdz p * p) = 0 := by
    refine moment_mul_eq_zero (m := -n) (n := 0) (fun k k1 k2 ↦ o1 k (by omega) k2) ?_
    have k1 := zdz_mem_expo s3
    have k2 : zdz (C γ : K[T;T⁻¹]) = 0 := by
      have := zdz_C_mul_T γ 0
      simpa using this
    rw [map_add, k2, add_zero] at k1
    exact T_mul_mem_expo _ k1 (by omega) (by omega)
  have E3 : moment a (T 1 * (T (-(n + 1)) * (p * p))) = reflCoeff a (n + 2) * h := by
    have k1 : T (-n) * (p - T (n + 1)) ∈ expo K (-n) 0 :=
      T_mul_mem_expo _ s2 (by omega) (by omega)
    have k2 := moment_mul_eq_zero (a := a) (g := p) (fun k k1 k2 ↦ o1 k (by omega) k2) k1
    have f1 := TT (-n) (n + 1)
    have f2 := TT 1 (-(n + 1))
    rw [show (-n + (n + 1) : ℤ) = 1 by ring] at f1
    rw [show (1 + -(n + 1) : ℤ) = -n by ring] at f2
    have k3 : T 1 * (T (-(n + 1)) * (p * p)) = T (-n) * (p - T (n + 1)) * p + T 1 * p := by
      linear_combination p * p * f2 + p * f1
    rw [k3, map_add, k2, zero_add, e1]
  have E4 : moment a (T (-1) * (T (-(n + 1)) * (p * p))) =
      γ * subLead a (n + 2) * h + (-reflCoeff a n - γ * subLead a n) * h := by
    have k1 := T_mul_mem_expo (m' := -n) (n' := 0) (-(n + 1) - 1) hp1 (by omega) (by omega)
    have k2 := moment_mul_eq_zero (a := a) (g := p) (fun k k1 k2 ↦ o1 k (by omega) k2) k1
    have f1 := TT (-1) (-(n + 1))
    have f2 := TT (-(n + 1) - 1) 1
    rw [show (-1 + -(n + 1) : ℤ) = -(n + 1) - 1 by ring] at f1
    rw [show (-(n + 1) - 1 + 1 : ℤ) = -(n + 1) by ring] at f2
    have k3 : T (-1) * (T (-(n + 1)) * (p * p)) = T (-(n + 1) - 1) *
        (p + C γ - C (-reflCoeff a n - γ * subLead a n) * T 1) * p -
          C γ * (T (-(n + 1) - 1) * p) +
            C (-reflCoeff a n - γ * subLead a n) * (T (-(n + 1)) * p) := by
      linear_combination p * p * f1 + C (-reflCoeff a n - γ * subLead a n) * p * f2
    rw [k3, map_add, map_sub, k2, moment_C_mul, moment_C_mul, e2, o2]
    ring
  have key := moment_zdz hr (T (-(n + 1)) * (p * p))
  have k1 : zdz (T (-(n + 1)) * (p * p)) = C (-((n : K) + 1)) * (T (-(n + 1)) * (p * p)) +
      (T (-(n + 1)) * zdz p * p + T (-(n + 1)) * zdz p * p) := by
    rw [zdz_mul, zdz_mul, zdz_T]
    push_cast
    ring
  rw [k1, map_add, map_add, moment_C_mul, E1, E2, E3, E4, subLead, subLead] at key
  refine mul_right_cancel₀ hh0 ?_
  linear_combination key

end LGT.OneLink
