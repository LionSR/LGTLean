/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum

/-!
# Central binomial coefficients summed over a residue class

For `N ≥ 1` let
```
S_N(m) = Σ_{r ∈ ℤ} binom(2m, m + r N),
```
the constant coefficient of `(x + 2 + x⁻¹)^m` modulo `x^N = 1`
(`LGT.wrappedCentralBinomial`). For `N = 2^{η+2}` the exact power of `2` in `S_N(m)` is computed,
and it follows that `S_N(m)` is a power of `2` only for `m ≤ 1`.

**Recursion.** From `(1 + x)² = (1 + x²) + 2 x`,
```
S_{2M}(m) = Σ_{i ≡ m mod 2} binom(m, i) 2^i S_M((m - i) / 2)
```
(`LGT.wrappedCentralBinomial_two_mul`). In the term `i = m mod 2` the binomial coefficient is odd,
and by induction the other terms are divisible by a higher power of `2`. With
`S_4(m) = 2^{m-1} (2^{m-1} + 1)` for `m ≥ 1` this gives
```
v₂(S_{2^{η+2}}(m)) = v_η(m),   v_{η+1}(m) = v_η(⌊m/2⌋) + (m mod 2),   v_0(m) = m - 1 for m ≥ 2,
```
and in particular `v₂(S_N(m)) ≤ m`. Since `S_N(m) ≥ binom(2m, m) > 2^m` for `m ≥ 2`, the number
`S_N(m)` has an odd factor larger than one.

This file mentions no gauge theory. It is used in `LGTLean.Models.PhysicalDimension.PowerOfTwo`.

## Main results

* `LGT.wrappedCentralBinomial_two_mul` — the recursion.
* `LGT.exists_odd_wrappedCentralBinomial` — the exact power of `2`.
* `LGT.wrappedCentralBinomial_ne_two_pow` — `S_N(m)` is not a power of `2` for `m ≥ 2`.
-/

open Finset Polynomial

namespace LGT

/-- The sum of the binomial coefficients `binom(2m, j)` over `j ≡ m mod N`, that is
`Σ_{r ∈ ℤ} binom(2m, m + r N)`. -/
def wrappedCentralBinomial (N m : ℕ) : ℕ :=
  ∑ j ∈ range (2 * m + 1) with j ≡ m [MOD N], (2 * m).choose j

/-- The sum of the coefficients of a polynomial in the degrees `j ≡ a mod N`. -/
private noncomputable def residueSum (N a : ℕ) : ℕ[X] →ₗ[ℕ] ℕ :=
  Polynomial.lsum fun j ↦ if j ≡ a [MOD N] then LinearMap.id else 0

private lemma residueSum_monomial (N a j c : ℕ) :
    residueSum N a (monomial j c) = if j ≡ a [MOD N] then c else 0 := by
  rw [residueSum, Polynomial.lsum_apply, Polynomial.sum_monomial_index]
  · split_ifs <;> simp
  · simp

private lemma residueSum_one_add_X_pow (N a k : ℕ) :
    residueSum N a ((1 + X) ^ k) = ∑ j ∈ range (k + 1) with j ≡ a [MOD N], k.choose j := by
  have h : ((1 + X : ℕ[X]) ^ k) = ∑ j ∈ range (k + 1), monomial j (k.choose j) := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [one_pow, mul_one, ← C_mul_X_pow_eq_monomial, mul_comm]
    simp
  rw [h, map_sum, sum_filter]
  exact sum_congr rfl fun j _ ↦ residueSum_monomial ..

private lemma residueSum_eq_wrapped (N m : ℕ) :
    residueSum N m ((1 + X) ^ (2 * m)) = wrappedCentralBinomial N m :=
  residueSum_one_add_X_pow ..

/-- Halving the residue class: degrees `i + 2 j ≡ i + 2 b mod 2 M` are those with `j ≡ b mod M`. -/
private lemma residueSum_X_pow_mul_expand (M i b : ℕ) (q : ℕ[X]) :
    residueSum (2 * M) (i + 2 * b) (X ^ i * expand ℕ 2 q) = residueSum M b q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, map_add]
  | monomial j c =>
    rw [expand_monomial, X_pow_mul, monomial_mul_X_pow, residueSum_monomial, residueSum_monomial]
    refine if_congr ?_ rfl rfl
    rw [add_comm (j * 2) i, mul_comm j 2]
    constructor
    · exact fun h ↦ (Nat.ModEq.add_left_cancel' i h).mul_left_cancel' two_ne_zero
    · exact fun h ↦ (h.mul_left' 2).add_left i

/-- Degrees of the wrong parity do not contribute. -/
private lemma residueSum_X_pow_mul_expand_eq_zero {M i a : ℕ} (h : ¬ i ≡ a [MOD 2]) (q : ℕ[X]) :
    residueSum (2 * M) a (X ^ i * expand ℕ 2 q) = 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq]
  | monomial j c =>
    rw [expand_monomial, X_pow_mul, monomial_mul_X_pow, residueSum_monomial, ite_eq_right]
    intro h'
    have := h'.of_mul_right M
    exact h ((by simp [Nat.ModEq] : i ≡ j * 2 + i [MOD 2]).trans this)

/-- **Recursion** from `(1 + x)² = (1 + x²) + 2 x`. -/
theorem wrappedCentralBinomial_two_mul (M m : ℕ) :
    wrappedCentralBinomial (2 * M) m =
      ∑ i ∈ range (m + 1) with i ≡ m [MOD 2],
        m.choose i * (2 ^ i * wrappedCentralBinomial M ((m - i) / 2)) := by
  have h : ((1 + X : ℕ[X]) ^ (2 * m)) =
      ∑ i ∈ range (m + 1),
        (m.choose i * 2 ^ i) • (X ^ i * expand ℕ 2 ((1 + X) ^ (m - i))) := by
    have h2 : ((1 + X : ℕ[X]) ^ 2) = 2 * X + expand ℕ 2 (1 + X) := by
      simp only [map_add, map_one, expand_X]; ring
    rw [pow_mul, h2, add_pow]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [map_pow, mul_pow, nsmul_eq_mul]
    push_cast
    ring
  rw [← residueSum_eq_wrapped, h, map_sum, sum_filter]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [map_nsmul, smul_eq_mul]
  have him : i ≤ m := Nat.lt_succ_iff.1 (mem_range.1 hi)
  split_ifs with hp
  · obtain ⟨b, hb⟩ : 2 ∣ m - i := (Nat.modEq_iff_dvd' him).1 hp
    have hm : m = i + 2 * b := by omega
    have hdiv : (m - i) / 2 = b := by omega
    rw [hdiv, hb]
    conv_lhs => rw [show residueSum (2 * M) m = residueSum (2 * M) (i + 2 * b) by rw [← hm]]
    rw [residueSum_X_pow_mul_expand, residueSum_eq_wrapped, mul_assoc]
  · rw [residueSum_X_pow_mul_expand_eq_zero hp, mul_zero]

/-- Half of the coefficients of `(1 + x)^{k+1}` sit in each parity. -/
private lemma sum_choose_parity (k a : ℕ) :
    ∑ j ∈ range (k + 1 + 1) with j ≡ a [MOD 2], (k + 1).choose j = 2 ^ k := by
  have key (p : ℕ[X]) : residueSum 2 a (p * (1 + X)) = p.eval 1 := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [add_mul, map_add, hp, hq, eval_add]
    | monomial j c =>
      rw [mul_add, mul_one, monomial_mul_X, map_add, residueSum_monomial, residueSum_monomial,
        eval_monomial, one_pow, mul_one]
      rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
        rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        simp [Nat.ModEq, hj, ha, Nat.add_mod]
  rw [← residueSum_one_add_X_pow, pow_succ, key]
  simp [one_add_one_eq_two]

/-- `S_2(m) = 2^{2m-1}` for `m ≥ 1`. -/
private lemma wrappedCentralBinomial_two (n : ℕ) :
    wrappedCentralBinomial 2 (n + 1) = 2 ^ (2 * n + 1) :=
  sum_choose_parity (2 * n + 1) (n + 1)

@[simp] lemma wrappedCentralBinomial_zero (N : ℕ) : wrappedCentralBinomial N 0 = 1 := by
  simp [wrappedCentralBinomial, sum_filter, Nat.ModEq]

/-- `S_4(m) = 2^{m-1} (2^{m-1} + 1)` for `m ≥ 1`. -/
theorem wrappedCentralBinomial_four (n : ℕ) :
    wrappedCentralBinomial 4 (n + 1) = 2 ^ n * (2 ^ n + 1) := by
  have h : ∀ i ∈ (range (n + 1 + 1)).filter (· ≡ n + 1 [MOD 2]),
      (n + 1).choose i * (2 ^ i * wrappedCentralBinomial 2 ((n + 1 - i) / 2)) =
        2 ^ n * (n + 1).choose i + if i = n + 1 then 2 ^ n else 0 := by
    intro i hi
    obtain ⟨hi, hp⟩ := mem_filter.1 hi
    have hi' : i ≤ n + 1 := Nat.lt_succ_iff.1 (mem_range.1 hi)
    split_ifs with h
    · subst h; simp; ring
    · obtain ⟨b, hb⟩ : 2 ∣ n + 1 - i := (Nat.modEq_iff_dvd' hi').1 hp
      obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
      have hd : (n + 1 - i) / 2 = c + 1 := by omega
      have hn : n = i + (2 * c + 1) := by omega
      rw [hd, wrappedCentralBinomial_two, ← pow_add, ← hn]
      ring
  have hself : n + 1 ∈ (range (n + 1 + 1)).filter (· ≡ n + 1 [MOD 2]) :=
    mem_filter.2 ⟨self_mem_range_succ _, Nat.ModEq.refl _⟩
  rw [show (4 : ℕ) = 2 * 2 from rfl, wrappedCentralBinomial_two_mul, sum_congr rfl h,
    sum_add_distrib, ← mul_sum, sum_choose_parity, sum_ite_eq', ite_eq_left hself]
  ring

/-- The exponent of `2` in `S_{2^{η+2}}(m)`. -/
def wrappedCentralBinomialExponent : ℕ → ℕ → ℕ
  | 0, m => if m ≤ 1 then m else m - 1
  | η + 1, m => wrappedCentralBinomialExponent η (m / 2) + m % 2

local notation "v" => wrappedCentralBinomialExponent

private lemma exponent_succ_le (η m : ℕ) : v η (m + 1) ≤ v η m + 1 := by
  induction η generalizing m with
  | zero => simp only [wrappedCentralBinomialExponent]; split_ifs <;> omega
  | succ η ih =>
    simp only [wrappedCentralBinomialExponent]
    rcases Nat.mod_two_eq_zero_or_one m with h | h
    · rw [show (m + 1) / 2 = m / 2 by omega]; omega
    · rw [show (m + 1) / 2 = m / 2 + 1 by omega]
      have := ih (m / 2)
      omega

private lemma exponent_add_le (η m l : ℕ) : v η (m + l) ≤ v η m + l := by
  induction l with
  | zero => simp
  | succ l ih => have := exponent_succ_le η (m + l); rw [← add_assoc]; omega

/-- The exponent of `2` is at most `m`. -/
theorem wrappedCentralBinomialExponent_le (η m : ℕ) : v η m ≤ m := by
  have h0 : v η 0 = 0 := by
    induction η with
    | zero => rfl
    | succ η ih => simpa [wrappedCentralBinomialExponent] using ih
  simpa [h0] using exponent_add_le η 0 m

/-- **The exact power of `2`** in `S_N(m)` for `N = 2^{η+2}`. -/
theorem exists_odd_wrappedCentralBinomial (η m : ℕ) :
    ∃ u, Odd u ∧ wrappedCentralBinomial (2 ^ (η + 2)) m = 2 ^ v η m * u := by
  induction η generalizing m with
  | zero =>
    rcases m with _ | _ | m
    · exact ⟨1, odd_one, by simp [wrappedCentralBinomialExponent]⟩
    · exact ⟨1, odd_one, by simpa [wrappedCentralBinomialExponent] using
        wrappedCentralBinomial_four 0⟩
    · refine ⟨2 ^ (m + 1) + 1, Even.add_one (by simp [pow_succ]), ?_⟩
      simpa [wrappedCentralBinomialExponent] using wrappedCentralBinomial_four (m + 1)
  | succ η ih =>
    set s := m % 2 with hs
    set k := m / 2 with hk
    have hm : m = 2 * k + s := (Nat.div_add_mod m 2).symm
    have hs2 : s < 2 := Nat.mod_lt _ two_pos
    have hmem : s ∈ (range (m + 1)).filter (· ≡ m [MOD 2]) :=
      mem_filter.2 ⟨mem_range.2 (by omega), Nat.mod_modEq m 2⟩
    -- the other terms are divisible by a higher power of two
    have hrest : 2 ^ (v (η + 1) m + 1) ∣
        ∑ i ∈ ((range (m + 1)).filter (· ≡ m [MOD 2])).erase s,
          m.choose i * (2 ^ i * wrappedCentralBinomial (2 ^ (η + 2)) ((m - i) / 2)) := by
      refine dvd_sum fun i hi ↦ Dvd.dvd.mul_left ?_ _
      obtain ⟨his, hi⟩ := mem_erase.1 hi
      obtain ⟨hi, hp⟩ := mem_filter.1 hi
      have hi := mem_range.1 hi
      have hp : i % 2 = m % 2 := hp
      obtain ⟨l, hl⟩ : ∃ l, i = s + 2 * (l + 1) := ⟨(i - s) / 2 - 1, by omega⟩
      obtain ⟨u, -, hu⟩ := ih ((m - i) / 2)
      have hle := exponent_add_le η ((m - i) / 2) (l + 1)
      rw [show (m - i) / 2 + (l + 1) = k by omega] at hle
      rw [hu, ← mul_assoc, ← pow_add]
      refine Dvd.dvd.mul_right (pow_dvd_pow 2 ?_) _
      simp only [wrappedCentralBinomialExponent, ← hk, ← hs]
      omega
    obtain ⟨u, hu, hSu⟩ := ih k
    obtain ⟨t, ht⟩ := hrest
    have hchoose : Odd (m.choose s) := by
      rcases (by omega : s = 0 ∨ s = 1) with h | h
      · simp [h]
      · rw [h, Nat.choose_one_right, Nat.odd_iff]; omega
    refine ⟨m.choose s * u + 2 * t, (hchoose.mul hu).add_even (even_two_mul t), ?_⟩
    rw [show 2 ^ (η + 1 + 2) = 2 * 2 ^ (η + 2) by ring, wrappedCentralBinomial_two_mul,
      ← add_sum_erase _ _ hmem, ht, show (m - s) / 2 = k by omega, hSu]
    simp only [wrappedCentralBinomialExponent, ← hk, ← hs]
    ring

/-- The central binomial coefficient is one of the terms. -/
theorem centralBinom_le_wrappedCentralBinomial (N m : ℕ) :
    m.centralBinom ≤ wrappedCentralBinomial N m :=
  single_le_sum (f := fun j ↦ (2 * m).choose j) (fun _ _ ↦ Nat.zero_le _)
    (mem_filter.2 ⟨mem_range.2 (by omega), rfl⟩)

private lemma two_pow_lt_centralBinom {m : ℕ} (hm : 2 ≤ m) : 2 ^ m < m.centralBinom := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have h := Nat.succ_mul_centralBinom_succ m
    have : (m + 1) * 2 ^ (m + 1) < (m + 1) * (m + 1).centralBinom := by
      rw [h, pow_succ]; nlinarith
    exact lt_of_mul_lt_mul_left this (Nat.zero_le _)

/-- **`Σ_r binom(2m, m + r N)` is not a power of `2`** for `N = 2^{η+2}` and `m ≥ 2`. -/
theorem wrappedCentralBinomial_ne_two_pow (η : ℕ) {m : ℕ} (hm : 2 ≤ m) (K : ℕ) :
    wrappedCentralBinomial (2 ^ (η + 2)) m ≠ 2 ^ K := by
  intro h
  obtain ⟨u, hu, hSu⟩ := exists_odd_wrappedCentralBinomial η m
  have hu1 : u = 1 := by
    have hdvd : u ∣ 2 ^ K := ⟨2 ^ v η m, by rw [← h, hSu, mul_comm]⟩
    exact Nat.eq_one_of_dvd_coprimes (hu.coprime_two_right.pow_right K) dvd_rfl hdvd
  have h1 := centralBinom_le_wrappedCentralBinomial (2 ^ (η + 2)) m
  rw [hSu, hu1, mul_one] at h1
  exact absurd (h1.trans (Nat.pow_le_pow_right two_pos (wrappedCentralBinomialExponent_le η m)))
    (two_pow_lt_centralBinom hm).not_ge

end LGT
