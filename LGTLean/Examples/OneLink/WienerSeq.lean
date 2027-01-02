/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum

/-!
# The convolution ring of absolutely summable sequences on `ℤ`

`LGT.OneLink.Wiener` is the commutative ring of the absolutely summable sequences `a : ℤ → ℂ`
under the convolution `(a b)_n = ∑_k a_k b_{n-k}`, that is, the ring of absolutely convergent
Fourier series `∑ a_n z^n`, `|z| = 1`. The coefficients of `exp (u z)` and of `exp (u / z)` are
`LGT.OneLink.Wiener.up u` and `LGT.OneLink.Wiener.dn u`.

## Main definitions

* `LGT.OneLink.Wiener`: the ring.
* `LGT.OneLink.Wiener.restrict`, `LGT.OneLink.Wiener.refl`, `LGT.OneLink.Wiener.cj`: restriction
  to a set of indices, reflection `n ↦ -n` and complex conjugation.
* `LGT.OneLink.Wiener.up`, `LGT.OneLink.Wiener.dn`: the two exponentials.

## Main results

* `LGT.OneLink.Wiener.up_mul`, `LGT.OneLink.Wiener.dn_mul`:
  `exp (u z) exp (v z) = exp ((u + v) z)`, and the same for `1 / z`.
* `LGT.OneLink.Wiener.tsum_sq_up_mul_dn`: Parseval's identity for `exp (u z + v / z)`.
-/

open Finset

open scoped Nat ComplexConjugate

namespace LGT.OneLink

/-- The additive group of the absolutely summable sequences `ℤ → ℂ`. -/
def wienerGroup : AddSubgroup (ℤ → ℂ) where
  carrier := {a | Summable fun n ↦ ‖a n‖}
  zero_mem' := by simp [summable_zero]
  add_mem' {a b} ha hb := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_add_le (a n) (b n)) (ha.add hb)
  neg_mem' {a} ha := by simpa using ha

/-- The ring of absolutely summable sequences on `ℤ`. -/
def Wiener : Type := wienerGroup

namespace Wiener

noncomputable instance : AddCommGroup Wiener := inferInstanceAs (AddCommGroup wienerGroup)

instance : CoeFun Wiener fun _ ↦ ℤ → ℂ := ⟨fun a ↦ a.1⟩

theorem summable (a : Wiener) : Summable fun n ↦ ‖a n‖ := a.2

@[ext] theorem ext {a b : Wiener} (h : ∀ n, a n = b n) : a = b := Subtype.ext (funext h)

@[simp] theorem add_apply (a b : Wiener) (n : ℤ) : (a + b) n = a n + b n := rfl
@[simp] theorem zero_apply (n : ℤ) : (0 : Wiener) n = 0 := rfl
@[simp] theorem neg_apply (a : Wiener) (n : ℤ) : (-a) n = -a n := rfl

/-- The shear `(k, n) ↦ (k, k + n)`. -/
private def shear : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp
  right_inv p := by simp

theorem summable_prod (a b : Wiener) :
    Summable fun p : ℤ × ℤ ↦ ‖a p.1 * b (p.2 - p.1)‖ := by
  rw [← shear.summable_iff]
  refine (a.summable.mul_of_nonneg b.summable (fun _ ↦ norm_nonneg _)
    fun _ ↦ norm_nonneg _).congr fun p ↦ ?_
  simp [shear]

/-- The series `∑_k a_k b_{n-k}` of the convolution converges absolutely. -/
theorem summable_mul (a b : Wiener) (n : ℤ) : Summable fun k ↦ ‖a k * b (n - k)‖ :=
  (summable_prod a b).prod_symm.prod_factor n

noncomputable instance : Mul Wiener where
  mul a b := ⟨fun n ↦ ∑' k, a k * b (n - k), by
    change Summable fun n ↦ ‖∑' k, a k * b (n - k)‖
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_tsum_le_tsum_norm (summable_mul a b n)) (summable_prod a b).prod_symm.prod⟩

theorem mul_apply (a b : Wiener) (n : ℤ) : (a * b) n = ∑' k, a k * b (n - k) := rfl

noncomputable instance : One Wiener where
  one := ⟨fun n ↦ if n = 0 then 1 else 0, by
    change Summable fun n : ℤ ↦ ‖(if n = 0 then 1 else 0 : ℂ)‖
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp_all⟩

theorem one_apply (n : ℤ) : (1 : Wiener) n = if n = 0 then 1 else 0 := rfl

private theorem mul_comm' (a b : Wiener) : a * b = b * a := by
  ext n
  rw [mul_apply, mul_apply, ← (Equiv.subLeft n).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp [mul_comm]

private theorem one_mul' (a : Wiener) : 1 * a = a := by
  ext n
  rw [mul_apply, tsum_eq_single 0 fun k hk ↦ by simp [one_apply, hk]]
  simp [one_apply]

private theorem mul_add' (a b c : Wiener) : a * (b + c) = a * b + a * c := by
  ext n
  simp only [mul_apply, add_apply, mul_add]
  exact (summable_mul a b n).of_norm.tsum_add (summable_mul a c n).of_norm

private theorem norm_le_tsum (a : Wiener) (n : ℤ) : ‖a n‖ ≤ ∑' k, ‖a k‖ :=
  a.summable.le_tsum n fun _ _ ↦ norm_nonneg _

private theorem mul_assoc' (a b c : Wiener) : a * b * c = a * (b * c) := by
  ext n
  have h1 : (a * b * c) n = ∑' m, ∑' k, a k * b (m - k) * c (n - m) := by
    rw [mul_apply]
    exact tsum_congr fun m ↦ by rw [mul_apply, tsum_mul_right]
  have h2 : (a * (b * c)) n = ∑' k, ∑' m, a k * b (m - k) * c (n - m) := by
    rw [mul_apply]
    refine tsum_congr fun k ↦ ?_
    rw [mul_apply, ← tsum_mul_left, ← (Equiv.subRight k).tsum_eq]
    refine tsum_congr fun m ↦ ?_
    simp only [Equiv.subRight_apply]
    rw [mul_assoc, show n - k - (m - k) = n - m by ring]
  rw [h1, h2]
  refine Summable.tsum_comm (f := fun k m ↦ a k * b (m - k) * c (n - m)) (Summable.of_norm ?_)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    ((summable_prod a b).mul_right (∑' k, ‖c k‖))
  simp only [Function.uncurry]
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_le_tsum c _) (norm_nonneg _)

noncomputable instance : CommRing Wiener where
  __ := (inferInstance : AddCommGroup Wiener)
  mul_assoc := mul_assoc'
  mul_comm := mul_comm'
  one_mul := one_mul'
  mul_one a := by rw [mul_comm', one_mul']
  left_distrib := mul_add'
  right_distrib a b c := by rw [mul_comm', mul_add', mul_comm' c a, mul_comm' c b]
  zero_mul a := by ext n; simp [mul_apply]
  mul_zero a := by ext n; simp [mul_apply]

/-! ### Supports -/

/-- A product of sequences supported in `[m, ∞)` and `[n, ∞)` is supported in `[m + n, ∞)`. -/
theorem mul_apply_eq_zero {a b : Wiener} {m n : ℤ} (ha : ∀ k < m, a k = 0)
    (hb : ∀ k < n, b k = 0) {j : ℤ} (hj : j < m + n) : (a * b) j = 0 := by
  rw [mul_apply]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  by_cases h : k < m
  · rw [ha k h, zero_mul]
  · rw [hb (j - k) (by omega), mul_zero]

/-- A product of sequences supported in `(-∞, m]` and `(-∞, n]` is supported in `(-∞, m + n]`. -/
theorem mul_apply_eq_zero' {a b : Wiener} {m n : ℤ} (ha : ∀ k, m < k → a k = 0)
    (hb : ∀ k, n < k → b k = 0) {j : ℤ} (hj : m + n < j) : (a * b) j = 0 := by
  rw [mul_apply]
  refine (tsum_congr fun k ↦ ?_).trans tsum_zero
  by_cases h : m < k
  · rw [ha k h, zero_mul]
  · rw [hb (j - k) (by omega), mul_zero]

open Classical in
/-- The restriction to a set of indices. -/
noncomputable def restrict (a : Wiener) (s : Set ℤ) : Wiener :=
  ⟨fun n ↦ if n ∈ s then a n else 0, by
    change Summable fun n ↦ ‖(if n ∈ s then a n else 0 : ℂ)‖
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) a.summable
    split_ifs <;> simp⟩

theorem restrict_of_mem (a : Wiener) {s : Set ℤ} {n : ℤ} (h : n ∈ s) : a.restrict s n = a n :=
  ite_eq_left h

theorem restrict_of_notMem (a : Wiener) {s : Set ℤ} {n : ℤ} (h : n ∉ s) : a.restrict s n = 0 :=
  ite_eq_right h

/-- The reflection `n ↦ -n`. -/
def refl (a : Wiener) : Wiener :=
  ⟨fun n ↦ a (-n), (Equiv.neg ℤ).summable_iff.2 a.summable⟩

@[simp] theorem refl_apply (a : Wiener) (n : ℤ) : a.refl n = a (-n) := rfl

/-- The reflection `n ↦ -n` is multiplicative. -/
theorem refl_mul (a b : Wiener) : (a * b).refl = a.refl * b.refl := by
  ext n
  rw [refl_apply, mul_apply, mul_apply, ← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [Equiv.neg_apply, refl_apply]
  congr 2; ring_nf

/-- Complex conjugation of the entries. -/
noncomputable def cj (a : Wiener) : Wiener :=
  ⟨fun n ↦ conj (a n), by
    change Summable fun n ↦ ‖conj (a n)‖
    simpa using a.summable⟩

@[simp] theorem cj_apply (a : Wiener) (n : ℤ) : a.cj n = conj (a n) := rfl

/-- Complex conjugation of the entries is multiplicative. -/
theorem cj_mul (a b : Wiener) : (a * b).cj = a.cj * b.cj := by
  ext n
  rw [cj_apply, mul_apply, mul_apply, Complex.conj_tsum]
  exact tsum_congr fun k ↦ by simp

/-! ### The exponentials -/

/-- `u ^ n / n!` for `n ≥ 0`, extended by zero. -/
noncomputable def expCoeff (u : ℂ) (n : ℤ) : ℂ := if 0 ≤ n then u ^ n.toNat / n.toNat ! else 0

theorem expCoeff_natCast (u : ℂ) (n : ℕ) : expCoeff u n = u ^ n / n ! := by simp [expCoeff]

theorem expCoeff_of_neg (u : ℂ) {n : ℤ} (h : n < 0) : expCoeff u n = 0 := by simp [expCoeff, h]

/-- A sum over `ℤ` of a sequence supported on `ℕ`. -/
theorem tsum_int_eq_nat {R : Type*} [AddCommMonoid R] [TopologicalSpace R] {f : ℤ → R}
    (h : ∀ n < 0, f n = 0) : ∑' n : ℤ, f n = ∑' n : ℕ, f n := by
  refine (Function.Injective.tsum_eq (g := fun n : ℕ ↦ (n : ℤ)) Nat.cast_injective ?_).symm
  intro n hn
  by_contra h'
  exact hn (h n (by
    by_contra h2
    exact h' ⟨n.toNat, by simp only; omega⟩))

/-- The coefficients of `exp (u z)`. -/
noncomputable def up (u : ℂ) : Wiener :=
  ⟨expCoeff u, by
    change Summable fun n ↦ ‖expCoeff u n‖
    refine (Function.Injective.summable_iff (f := fun n ↦ ‖expCoeff u n‖)
      (g := fun n : ℕ ↦ (n : ℤ)) Nat.cast_injective fun n hn ↦ ?_).1 ?_
    · rw [expCoeff_of_neg, norm_zero]
      by_contra h2
      exact hn ⟨n.toNat, by simp only; omega⟩
    · refine (Real.summable_pow_div_factorial ‖u‖).congr fun n ↦ ?_
      simp [expCoeff_natCast]⟩

/-- The coefficients of `exp (u / z)`. -/
noncomputable def dn (u : ℂ) : Wiener := (up u).refl

@[simp] theorem up_apply (u : ℂ) (n : ℤ) : up u n = expCoeff u n := rfl
@[simp] theorem dn_apply (u : ℂ) (n : ℤ) : dn u n = expCoeff u (-n) := rfl

/-- `exp (u z) exp (v z) = exp ((u + v) z)`. -/
theorem up_mul (u v : ℂ) : up u * up v = up (u + v) := by
  ext n
  rw [mul_apply]
  rcases lt_or_ge n 0 with hn | hn
  · rw [up_apply, expCoeff_of_neg _ hn]
    refine (tsum_congr fun k ↦ ?_).trans tsum_zero
    rcases lt_or_ge k 0 with hk | hk
    · rw [up_apply, expCoeff_of_neg _ hk, zero_mul]
    · rw [up_apply v, expCoeff_of_neg _ (by omega), mul_zero]
  · lift n to ℕ using hn
    rw [tsum_int_eq_nat fun k hk ↦ by rw [up_apply, expCoeff_of_neg _ hk, zero_mul],
      tsum_eq_sum (s := range (n + 1)) fun k hk ↦ by
        rw [up_apply v, expCoeff_of_neg _ (by simp at hk; omega), mul_zero],
      up_apply, expCoeff_natCast, add_pow, sum_div]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ n := by simp at hk; omega
    rw [up_apply, up_apply, expCoeff_natCast, show (n : ℤ) - k = ((n - k : ℕ) : ℤ) by omega,
      expCoeff_natCast, Nat.cast_choose ℂ hk']
    have h1 : (n ! : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have h2 : (k ! : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    have h3 : ((n - k)! : ℂ) ≠ 0 := by exact_mod_cast (n - k).factorial_ne_zero
    field_simp

/-- `exp (u / z) exp (v / z) = exp ((u + v) / z)`. -/
theorem dn_mul (u v : ℂ) : dn u * dn v = dn (u + v) := by
  rw [dn, dn, ← refl_mul, up_mul, dn]

theorem up_zero : up 0 = 1 := by
  ext n
  rw [up_apply, one_apply]
  rcases lt_trichotomy n 0 with h | h | h
  · rw [expCoeff_of_neg _ h, ite_eq_right h.ne]
  · subst h; simp [expCoeff]
  · rw [ite_eq_right h.ne']
    lift n to ℕ using h.le
    rw [expCoeff_natCast, zero_pow (by omega), zero_div]

theorem dn_zero : dn 0 = 1 := by
  rw [dn, up_zero]
  ext n; simp [one_apply]

theorem up_mul_up_neg (u : ℂ) : up u * up (-u) = 1 := by rw [up_mul, add_neg_cancel, up_zero]

theorem dn_mul_dn_neg (u : ℂ) : dn u * dn (-u) = 1 := by rw [dn_mul, add_neg_cancel, dn_zero]

theorem cj_up (u : ℂ) : (up u).cj = up (conj u) := by
  ext n
  simp only [cj_apply, up_apply, expCoeff]
  split_ifs <;> simp

theorem cj_dn (u : ℂ) : (dn u).cj = dn (conj u) := by
  ext n
  have := congrArg (fun a : Wiener ↦ a (-n)) (cj_up u)
  simpa using this

/-- The coefficient of `z^n` in `exp (u z + v / z)` is `∑_k u^{k+n} v^k / ((k + n)! k!)`, over the
`k ≥ 0` with `k + n ≥ 0`. -/
theorem up_mul_dn_apply (u v : ℂ) (n : ℤ) :
    (up u * dn v) n = ∑' k : ℕ, expCoeff u (k + n) * (v ^ k / k !) := by
  rw [mul_apply, ← (Equiv.addRight n).tsum_eq]
  simp only [Equiv.coe_addRight, up_apply, dn_apply]
  rw [tsum_int_eq_nat fun k hk ↦ by
    rw [show -(n - (k + n)) = k by ring, expCoeff_of_neg v hk, mul_zero]]
  refine tsum_congr fun k ↦ ?_
  rw [show -(n - ((k : ℤ) + n)) = k by ring, expCoeff_natCast]

/-- **Parseval's identity** for `exp (u z + v / z)`: the sum of the absolute squares of the
coefficients is `∑_k (|u + v̄|^k / k!)²`, the value of a modified Bessel function of order zero. -/
theorem tsum_sq_up_mul_dn (u v : ℂ) :
    ∑' n, ‖(up u * dn v) n‖ ^ 2 = ∑' k : ℕ, (‖u + conj v‖ ^ k / k !) ^ 2 := by
  set c := up u * dn v with hc
  have h1 : (c * c.cj.refl) 0 = ((∑' n, ‖c n‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_apply, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [refl_apply, cj_apply, zero_sub, neg_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : c * c.cj.refl = up (u + conj v) * dn (conj (u + conj v)) := by
    rw [hc, cj_mul, cj_up, cj_dn, refl_mul, ← dn]
    have : (dn (conj v)).refl = up (conj v) := by ext n; simp
    rw [this, map_add, Complex.conj_conj, ← up_mul, ← dn_mul]
    ring
  have h3 : (c * c.cj.refl) 0 = ((∑' k : ℕ, (‖u + conj v‖ ^ k / k !) ^ 2 : ℝ) : ℂ) := by
    rw [h2, up_mul_dn_apply, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [add_zero, expCoeff_natCast]
    push_cast
    rw [div_pow, div_mul_div_comm, ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rw [← pow_mul, ← pow_mul, mul_comm 2 k, sq (k ! : ℂ)]
  exact_mod_cast h1.symm.trans h3

end Wiener

end LGT.OneLink
