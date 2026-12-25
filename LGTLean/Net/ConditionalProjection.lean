/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic
import QICLean.Algebra.Matrix.MatrixAux

/-!
# Conditional expectations of a positive weight as projections, and two regions

Let `W > 0` be a weight on a finite set `Ω` and `p : Ω → X` a map. The conditional expectation
given `p` replaces a function by its average over the fibres of `p` with respect to `W`. Conjugated
with `√W` it is the orthogonal projection
```
condProj W p ω ω' = √(W ω) √(W ω') / ∑ {η | p η = p ω}, W η   if p ω = p ω',   and 0 otherwise.
```
For `Ω` the configurations of the links of a lattice, `W` the Boltzmann weight and `p` the
restriction to the links outside a region, this is the heat bath of that region.

If `r` is a function of `p`, then `P_r P_p = P_p P_r = P_r` (`condProj_mul_of_comp`). Now let `r` be
a function of `p` and also of `q`, and suppose that the joint weight of `p = x` and `q = y` is
`a(x) b(y) k(x, y)` with `|k - 1| ≤ ε < 1` whenever `x` and `y` agree on `r`. Then
```
‖P_q P_p - P_r‖ ≤ ε (1 + ε) / (1 - ε)
```
(`norm_condProj_mul_condProj_sub_le`), whatever the factors `a` and `b` are. The bound is the
hypothesis of the gap criterion for two regions,
`forall_hasEigenvalue_of_two_ground_projection_bounds` of QICLean.

Without a small parameter there is Doeblin's bound: if the joint weight relative to the weight of
the common value of `r` is at least `m` times the product of its marginals, the norm is at most
`1 - m` (`norm_condProj_mul_condProj_sub_le_of_minorization`).

This file mentions no gauge theory and belongs in QICLean.

## Main statements

* `LGT.ConditionalProjection.norm_sum_mul_le` — the correlation of two functions of zero average.
* `LGT.ConditionalProjection.isStarProjection_condProj`, `condProj_mul_of_comp`.
* `LGT.ConditionalProjection.norm_condProj_mul_condProj_sub_le` — the estimate for two regions.
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LGT.ConditionalProjection

variable {Ω X Y Z : Type*}

/-! ### The correlation of two functions -/

/-- Replacing the factor `k` by one changes a sum by at most `ε` times the sum of the norms. -/
private theorem norm_sum_sub_sum_le {s : Finset X} {t : Finset Y} {a : X → ℝ} {b : Y → ℝ}
    {k : X → Y → ℝ} {ε : ℝ} (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ y ∈ t, 0 ≤ b y)
    (hk : ∀ x ∈ s, ∀ y ∈ t, |k x y - 1| ≤ ε) (g : X → ℂ) (f : Y → ℂ) :
    ‖∑ x ∈ s, ∑ y ∈ t, ((a x * b y * k x y : ℝ) : ℂ) * (g x * f y) -
        (∑ x ∈ s, (a x : ℂ) * g x) * ∑ y ∈ t, (b y : ℂ) * f y‖ ≤
      ε * ((∑ x ∈ s, a x * ‖g x‖) * ∑ y ∈ t, b y * ‖f y‖) := by
  rw [sum_mul_sum, sum_mul_sum, ← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x hx ↦ ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun y hy ↦ ?_)
  have h : ((a x * b y * k x y : ℝ) : ℂ) * (g x * f y) - (a x : ℂ) * g x * ((b y : ℂ) * f y) =
      ((a x * b y * (k x y - 1) : ℝ) : ℂ) * (g x * f y) := by
    push_cast
    ring
  rw [h, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (mul_nonneg (ha x hx) (hb y hy))]
  have h₀ : 0 ≤ a x * b y * (‖g x‖ * ‖f y‖) :=
    mul_nonneg (mul_nonneg (ha x hx) (hb y hy)) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left (hk x hx y hy) h₀]

private theorem sq_sum_mul_norm_le {s : Finset X} {a : X → ℝ} (ha : ∀ x ∈ s, 0 ≤ a x)
    (g : X → ℂ) : (∑ x ∈ s, a x * ‖g x‖) ^ 2 ≤ (∑ x ∈ s, a x) * ∑ x ∈ s, a x * ‖g x‖ ^ 2 :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul s ha
    (fun x hx ↦ mul_nonneg (ha x hx) (sq_nonneg _)) fun x _ ↦ le_of_eq (by ring)

private theorem norm_sum_le_sum_norm {s : Finset X} {a : X → ℝ} (ha : ∀ x ∈ s, 0 ≤ a x)
    (g : X → ℂ) : ‖∑ x ∈ s, (a x : ℂ) * g x‖ ≤ ∑ x ∈ s, a x * ‖g x‖ :=
  (norm_sum_le _ _).trans (sum_le_sum fun x hx ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha x hx)])

/-- **Two nearly independent variables.** For the weight `a(x) b(y) k(x, y)` with `|k - 1| ≤ ε < 1`,
a function `g` of `x` and a function `f` of `y`, both of average zero, have correlation at most
`ε (1 + ε) / (1 - ε)`, whatever the nonnegative factors `a` and `b` are. -/
theorem norm_sum_mul_le {s : Finset X} {t : Finset Y} {a : X → ℝ} {b : Y → ℝ} {k : X → Y → ℝ}
    {ε : ℝ} (ha : ∀ x ∈ s, 0 ≤ a x) (hb : ∀ y ∈ t, 0 ≤ b y) (hε : 0 ≤ ε) (hε1 : ε < 1)
    (hk : ∀ x ∈ s, ∀ y ∈ t, |k x y - 1| ≤ ε) {g : X → ℂ} {f : Y → ℂ}
    (hg : ∑ x ∈ s, ∑ y ∈ t, ((a x * b y * k x y : ℝ) : ℂ) * g x = 0)
    (hf : ∑ x ∈ s, ∑ y ∈ t, ((a x * b y * k x y : ℝ) : ℂ) * f y = 0) :
    ‖∑ x ∈ s, ∑ y ∈ t, ((a x * b y * k x y : ℝ) : ℂ) * (g x * f y)‖ ≤
      ε * (1 + ε) / (1 - ε) *
        (√(∑ x ∈ s, ∑ y ∈ t, a x * b y * k x y * ‖g x‖ ^ 2) *
          √(∑ x ∈ s, ∑ y ∈ t, a x * b y * k x y * ‖f y‖ ^ 2)) := by
  set A := ∑ x ∈ s, a x with hA
  set B := ∑ y ∈ t, b y with hB
  set α := ∑ x ∈ s, (a x : ℂ) * g x with hα
  set β := ∑ y ∈ t, (b y : ℂ) * f y with hβ
  set Sg := ∑ x ∈ s, a x * ‖g x‖ with hSg
  set Sf := ∑ y ∈ t, b y * ‖f y‖ with hSf
  set Ng := ∑ x ∈ s, a x * ‖g x‖ ^ 2 with hNg
  set Nf := ∑ y ∈ t, b y * ‖f y‖ ^ 2 with hNf
  set Wg := ∑ x ∈ s, ∑ y ∈ t, a x * b y * k x y * ‖g x‖ ^ 2 with hWg
  set Wf := ∑ x ∈ s, ∑ y ∈ t, a x * b y * k x y * ‖f y‖ ^ 2 with hWf
  have hA0 : 0 ≤ A := sum_nonneg ha
  have hB0 : 0 ≤ B := sum_nonneg hb
  have hSg0 : 0 ≤ Sg := sum_nonneg fun x hx ↦ mul_nonneg (ha x hx) (norm_nonneg _)
  have hSf0 : 0 ≤ Sf := sum_nonneg fun y hy ↦ mul_nonneg (hb y hy) (norm_nonneg _)
  have hNg0 : 0 ≤ Ng := sum_nonneg fun x hx ↦ mul_nonneg (ha x hx) (sq_nonneg _)
  have hNf0 : 0 ≤ Nf := sum_nonneg fun y hy ↦ mul_nonneg (hb y hy) (sq_nonneg _)
  have hSgsq : Sg ^ 2 ≤ A * Ng := sq_sum_mul_norm_le ha g
  have hSfsq : Sf ^ 2 ≤ B * Nf := sq_sum_mul_norm_le hb f
  have hαS : ‖α‖ ≤ Sg := norm_sum_le_sum_norm ha g
  have hβS : ‖β‖ ≤ Sf := norm_sum_le_sum_norm hb f
  -- the averages of `g` and `f` for the product weight are small
  have hαB : ‖α‖ * B ≤ ε * (Sg * B) := by
    have h := norm_sum_sub_sum_le ha hb hk g fun _ ↦ 1
    simp only [mul_one, norm_one, hg, zero_sub, norm_neg, norm_mul] at h
    have hBn : ‖∑ y ∈ t, (b y : ℂ)‖ = B := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hB0]
    rwa [hBn] at h
  have hβA : ‖β‖ * A ≤ ε * (Sf * A) := by
    have h := norm_sum_sub_sum_le ha hb hk (fun _ ↦ 1) f
    simp only [mul_one, one_mul, norm_one, hf, zero_sub, norm_neg, norm_mul] at h
    have hAn : ‖∑ x ∈ s, (a x : ℂ)‖ = A := by
      rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg hA0]
    rw [hAn] at h
    linarith [mul_comm A ‖β‖, mul_comm A Sf]
  have hαβ : ‖α‖ * ‖β‖ ≤ ε ^ 2 * (Sg * Sf) := by
    rcases hA0.eq_or_lt with hA' | hA'
    · have : Sg = 0 := by nlinarith [sq_nonneg Sg]
      have : ‖α‖ = 0 := le_antisymm (this ▸ hαS) (norm_nonneg _)
      rw [this, zero_mul]
      positivity
    rcases hB0.eq_or_lt with hB' | hB'
    · have : Sf = 0 := by nlinarith [sq_nonneg Sf]
      have : ‖β‖ = 0 := le_antisymm (this ▸ hβS) (norm_nonneg _)
      rw [this, mul_zero]
      positivity
    have h₁ : ‖α‖ ≤ ε * Sg := le_of_mul_le_mul_right (by linarith) hB'
    have h₂ : ‖β‖ ≤ ε * Sf := le_of_mul_le_mul_right (by linarith) hA'
    calc ‖α‖ * ‖β‖ ≤ (ε * Sg) * (ε * Sf) := mul_le_mul h₁ h₂ (norm_nonneg _) (by positivity)
      _ = ε ^ 2 * (Sg * Sf) := by ring
  -- the correlation in terms of the product weight
  have hC : ‖∑ x ∈ s, ∑ y ∈ t, ((a x * b y * k x y : ℝ) : ℂ) * (g x * f y)‖ ≤
      ε * (1 + ε) * (Sg * Sf) := by
    have h := norm_sum_sub_sum_le ha hb hk g f
    have h' := norm_le_norm_sub_add
      (∑ x ∈ s, ∑ y ∈ t, ((a x * b y * k x y : ℝ) : ℂ) * (g x * f y)) (α * β)
    rw [norm_mul] at h'
    nlinarith
  -- the norms for the product weight are bounded by those for the weight
  have hlow : ∀ x ∈ s, ∀ y ∈ t, (1 - ε) * (a x * b y) ≤ a x * b y * k x y := fun x hx y hy ↦ by
    have h₀ := mul_nonneg (ha x hx) (hb y hy)
    nlinarith [(abs_le.mp (hk x hx y hy)).1]
  have hWgl : (1 - ε) * (B * Ng) ≤ Wg := by
    rw [mul_comm B, hNg, hB, sum_mul_sum, mul_sum]
    refine sum_le_sum fun x hx ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun y hy ↦ ?_
    nlinarith [mul_le_mul_of_nonneg_right (hlow x hx y hy) (sq_nonneg ‖g x‖)]
  have hWfl : (1 - ε) * (A * Nf) ≤ Wf := by
    rw [hNf, hA, sum_mul_sum, mul_sum]
    refine sum_le_sum fun x hx ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun y hy ↦ ?_
    nlinarith [mul_le_mul_of_nonneg_right (hlow x hx y hy) (sq_nonneg ‖f y‖)]
  have h1ε : 0 < 1 - ε := by linarith
  have hWg0 : 0 ≤ Wg := le_trans (by positivity) hWgl
  have hWf0 : 0 ≤ Wf := le_trans (by positivity) hWfl
  have hSS : (1 - ε) * (Sg * Sf) ≤ √Wg * √Wf := by
    rw [← Real.sqrt_mul hWg0]
    refine Real.le_sqrt_of_sq_le ?_
    calc ((1 - ε) * (Sg * Sf)) ^ 2 = (1 - ε) ^ 2 * (Sg ^ 2 * Sf ^ 2) := by ring
      _ ≤ (1 - ε) ^ 2 * ((A * Ng) * (B * Nf)) := by gcongr
      _ = ((1 - ε) * (B * Ng)) * ((1 - ε) * (A * Nf)) := by ring
      _ ≤ Wg * Wf := mul_le_mul hWgl hWfl (by positivity) hWg0
  refine hC.trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ h1ε]
  nlinarith [mul_le_mul_of_nonneg_left hSS (by positivity : 0 ≤ ε * (1 + ε))]

/-- **A minorized joint weight** (Doeblin). If `J ≥ 0` satisfies `m J₁(x) J₂(y) ≤ J(x, y) J₀` with
its marginals `J₁`, `J₂` and its sum `J₀`, then a function `g` of `x` of average zero and any
function `f` of `y` have correlation at most `1 - m`. -/
theorem norm_sum_mul_le_of_minorization {s : Finset X} {t : Finset Y} {J : X → Y → ℝ} {m : ℝ}
    (hJ : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ J x y)
    (h : ∀ x ∈ s, ∀ y ∈ t, m * ((∑ y ∈ t, J x y) * ∑ x ∈ s, J x y) ≤
      J x y * ∑ x ∈ s, ∑ y ∈ t, J x y) {g : X → ℂ} {f : Y → ℂ}
    (hg : ∑ x ∈ s, ∑ y ∈ t, (J x y : ℂ) * g x = 0) :
    ‖∑ x ∈ s, ∑ y ∈ t, (J x y : ℂ) * (g x * f y)‖ ≤ (1 - m) *
      (√(∑ x ∈ s, ∑ y ∈ t, J x y * ‖g x‖ ^ 2) * √(∑ x ∈ s, ∑ y ∈ t, J x y * ‖f y‖ ^ 2)) := by
  set T := ∑ x ∈ s, ∑ y ∈ t, J x y with hT
  have hT0 : 0 ≤ T := sum_nonneg fun x hx ↦ sum_nonneg fun y hy ↦ hJ x hx y hy
  rcases hT0.eq_or_lt with hT' | hT'
  · have hz : ∀ x ∈ s, ∀ y ∈ t, J x y = 0 := fun x hx y hy ↦
      (sum_eq_zero_iff_of_nonneg fun y hy ↦ hJ x hx y hy).mp
        ((sum_eq_zero_iff_of_nonneg fun x hx ↦ sum_nonneg fun y hy ↦ hJ x hx y hy).mp hT'.symm
          x hx) y hy
    have e₁ : ∑ x ∈ s, ∑ y ∈ t, (J x y : ℂ) * (g x * f y) = 0 :=
      sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦ by simp [hz x hx y hy]
    have e₂ : ∑ x ∈ s, ∑ y ∈ t, J x y * ‖g x‖ ^ 2 = 0 :=
      sum_eq_zero fun x hx ↦ sum_eq_zero fun y hy ↦ by simp [hz x hx y hy]
    rw [e₁, e₂]
    simp
  set J₁ : X → ℝ := fun x ↦ ∑ y ∈ t, J x y with hJ₁
  set J₂ : Y → ℝ := fun y ↦ ∑ x ∈ s, J x y with hJ₂
  set K : X → Y → ℝ := fun x y ↦ J x y - m * (J₁ x * J₂ y) / T with hK
  have hK0 : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ K x y := fun x hx y hy ↦
    sub_nonneg.mpr ((div_le_iff₀ hT').mpr (h x hx y hy))
  have hsJ₁ : ∑ x ∈ s, J₁ x = T := rfl
  have hsJ₂ : ∑ y ∈ t, J₂ y = T := by rw [hT, sum_comm]
  have hK₁ : ∀ x, ∑ y ∈ t, K x y = (1 - m) * J₁ x := fun x ↦ by
    simp only [hK, sum_sub_distrib, ← sum_div, ← mul_sum, hsJ₂]
    rw [mul_div_assoc, mul_div_assoc, div_self hT'.ne', mul_one, sub_mul, one_mul]
  have hK₂ : ∀ y, ∑ x ∈ s, K x y = (1 - m) * J₂ y := fun y ↦ by
    simp only [hK, sum_sub_distrib, ← sum_div, ← mul_sum, ← sum_mul, hsJ₁]
    rw [mul_div_assoc, mul_comm T, mul_div_assoc, div_self hT'.ne', mul_one, sub_mul, one_mul]
  -- subtracting the product of the marginals does not change the correlation
  have hsub : ∑ x ∈ s, ∑ y ∈ t, (J x y : ℂ) * (g x * f y) =
      ∑ x ∈ s, ∑ y ∈ t, (K x y : ℂ) * (g x * f y) := by
    have hg' : ∑ x ∈ s, (J₁ x : ℂ) * g x = 0 := by
      rw [← hg]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [hJ₁, Complex.ofReal_sum, sum_mul]
    have hprod : ∑ x ∈ s, ∑ y ∈ t, ((m * (J₁ x * J₂ y) / T : ℝ) : ℂ) * (g x * f y) = 0 := by
      have : ∀ x ∈ s, ∑ y ∈ t, ((m * (J₁ x * J₂ y) / T : ℝ) : ℂ) * (g x * f y) =
          ((J₁ x : ℂ) * g x) * ∑ y ∈ t, ((m / T : ℝ) : ℂ) * ((J₂ y : ℂ) * f y) := fun x _ ↦ by
        rw [mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        push_cast
        ring
      rw [sum_congr rfl this, ← sum_mul, hg', zero_mul]
    rw [← sub_zero (∑ x ∈ s, ∑ y ∈ t, (J x y : ℂ) * (g x * f y)), ← hprod, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    simp only [hK]
    push_cast
    ring
  have hG : ∑ x ∈ s, ∑ y ∈ t, K x y * ‖g x‖ ^ 2 =
      (1 - m) * ∑ x ∈ s, ∑ y ∈ t, J x y * ‖g x‖ ^ 2 := by
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← sum_mul, ← sum_mul, hK₁, mul_assoc]
  have hF : ∑ x ∈ s, ∑ y ∈ t, K x y * ‖f y‖ ^ 2 =
      (1 - m) * ∑ x ∈ s, ∑ y ∈ t, J x y * ‖f y‖ ^ 2 := by
    rw [sum_comm, sum_comm (f := fun x y ↦ J x y * ‖f y‖ ^ 2), mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [← sum_mul, ← sum_mul, hK₂, mul_assoc]
  have hm1 : 0 ≤ 1 - m := by
    have h₀ : 0 ≤ ∑ x ∈ s, ∑ y ∈ t, K x y :=
      sum_nonneg fun x hx ↦ sum_nonneg fun y hy ↦ hK0 x hx y hy
    simp only [hK₁, ← mul_sum, hsJ₁] at h₀
    exact nonneg_of_mul_nonneg_left h₀ hT'
  rw [hsub]
  calc ‖∑ x ∈ s, ∑ y ∈ t, (K x y : ℂ) * (g x * f y)‖
      ≤ ∑ x ∈ s, ∑ y ∈ t, √(K x y * ‖g x‖ ^ 2) * √(K x y * ‖f y‖ ^ 2) := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun x hx ↦ ?_)
        refine (norm_sum_le _ _).trans (sum_le_sum fun y hy ↦ le_of_eq ?_)
        have hk := hK0 x hx y hy
        rw [← Real.sqrt_mul (by positivity), norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hk,
          show K x y * ‖g x‖ ^ 2 * (K x y * ‖f y‖ ^ 2) = (K x y * (‖g x‖ * ‖f y‖)) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
    _ ≤ √(∑ x ∈ s, ∑ y ∈ t, K x y * ‖g x‖ ^ 2) * √(∑ x ∈ s, ∑ y ∈ t, K x y * ‖f y‖ ^ 2) := by
        rw [← sum_product', ← sum_product', ← sum_product']
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt (s ×ˢ t) (fun xy ↦ √(K xy.1 xy.2 * ‖g xy.1‖ ^ 2))
          fun xy ↦ √(K xy.1 xy.2 * ‖f xy.2‖ ^ 2)
        refine hcs.trans (le_of_eq ?_)
        congr 2 <;> refine sum_congr rfl fun xy hxy ↦ Real.sq_sqrt ?_ <;>
          exact mul_nonneg (hK0 _ (mem_product.mp hxy).1 _ (mem_product.mp hxy).2) (sq_nonneg _)
    _ = _ := by
        rw [hG, hF, Real.sqrt_mul hm1, Real.sqrt_mul hm1]
        linear_combination √(∑ x ∈ s, ∑ y ∈ t, J x y * ‖g x‖ ^ 2) *
          √(∑ x ∈ s, ∑ y ∈ t, J x y * ‖f y‖ ^ 2) * Real.mul_self_sqrt hm1

/-! ### Conditional expectations as projections -/

variable [Fintype Ω]

section Projection

variable [DecidableEq X] [DecidableEq Z]

/-- The weight of the fibre of `p` over `x`. -/
def fiberWeight (W : Ω → ℝ) (p : Ω → X) (x : X) : ℝ :=
  ∑ ω with p ω = x, W ω

/-- **The conditional expectation given `p`**, conjugated with the square root of the weight. -/
noncomputable def condProj (W : Ω → ℝ) (p : Ω → X) : Matrix Ω Ω ℂ :=
  Matrix.of fun ω ω' ↦
    if p ω = p ω' then ((√(W ω) * √(W ω') / fiberWeight W p (p ω) : ℝ) : ℂ) else 0

theorem condProj_apply (W : Ω → ℝ) (p : Ω → X) (ω ω' : Ω) :
    condProj W p ω ω' =
      if p ω = p ω' then ((√(W ω) * √(W ω') / fiberWeight W p (p ω) : ℝ) : ℂ) else 0 :=
  rfl

theorem fiberWeight_pos {W : Ω → ℝ} (hW : ∀ ω, 0 < W ω) (p : Ω → X) (ω : Ω) :
    0 < fiberWeight W p (p ω) :=
  sum_pos (fun η _ ↦ hW η) ⟨ω, by simp⟩

/-- The conditional expectation of a vector is `√W` times a function of `p`. -/
theorem condProj_mulVec (W : Ω → ℝ) (p : Ω → X) (v : Ω → ℂ) (ω : Ω) :
    (condProj W p *ᵥ v) ω = (√(W ω) : ℂ) *
      ((fiberWeight W p (p ω) : ℂ)⁻¹ * ∑ η with p η = p ω, (√(W η) : ℂ) * v η) := by
  rw [mulVec, dotProduct, mul_sum, mul_sum, sum_filter]
  refine sum_congr rfl fun η _ ↦ ?_
  rw [condProj_apply]
  by_cases h : p ω = p η
  · rw [ite_eq_left h, ite_eq_left h.symm]
    push_cast
    ring
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), zero_mul]

theorem isHermitian_condProj (W : Ω → ℝ) (p : Ω → X) : (condProj W p).IsHermitian := by
  ext ω ω'
  rw [conjTranspose_apply, condProj_apply, condProj_apply]
  by_cases h : p ω = p ω'
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
    simp [mul_comm]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

/-- **Tower property.** If `r` is a function of `p`, conditioning on `p` and then on `r` is
conditioning on `r`. -/
theorem condProj_mul_of_comp {W : Ω → ℝ} (hW : ∀ ω, 0 < W ω) {p : Ω → X} {r : Ω → Z} (c : X → Z)
    (hr : ∀ ω, r ω = c (p ω)) : condProj W r * condProj W p = condProj W r := by
  ext ω ω'
  have hterm : ∀ η, condProj W r ω η * condProj W p η ω' =
      if p η = p ω' then (if r ω = r ω' then
        ((√(W ω) * √(W ω') / fiberWeight W r (r ω) / fiberWeight W p (p ω') * W η : ℝ) : ℂ)
          else 0) else 0 := by
    intro η
    rw [condProj_apply, condProj_apply]
    by_cases h : p η = p ω'
    · have hη : r η = r ω' := by rw [hr, hr, h]
      rw [ite_eq_left h, ite_eq_left h, hη, h]
      by_cases h' : r ω = r ω'
      · rw [ite_eq_left h', ite_eq_left h', ← Complex.ofReal_mul]
        congr 1
        have := Real.mul_self_sqrt (hW η).le
        rw [div_mul_div_comm, div_div, div_mul_eq_mul_div]
        congr 1
        linear_combination √(W ω) * √(W ω') * this
      · rw [ite_eq_right h', ite_eq_right h', zero_mul]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [Matrix.mul_apply, sum_congr rfl fun η _ ↦ hterm η, ← sum_filter, condProj_apply]
  by_cases h' : r ω = r ω'
  · have hne := (fiberWeight_pos hW p ω').ne'
    simp only [ite_eq_left h']
    rw [← Complex.ofReal_sum, ← mul_sum]
    congr 1
    exact div_mul_cancel₀ _ hne
  · simp only [ite_eq_right h', sum_const_zero]

theorem condProj_mul_of_comp' {W : Ω → ℝ} (hW : ∀ ω, 0 < W ω) {p : Ω → X} {r : Ω → Z} (c : X → Z)
    (hr : ∀ ω, r ω = c (p ω)) : condProj W p * condProj W r = condProj W r := by
  have h := congrArg conjTranspose (condProj_mul_of_comp hW c hr)
  rwa [conjTranspose_mul, (isHermitian_condProj W p).eq, (isHermitian_condProj W r).eq] at h

theorem condProj_mul_self {W : Ω → ℝ} (hW : ∀ ω, 0 < W ω) (p : Ω → X) :
    condProj W p * condProj W p = condProj W p :=
  condProj_mul_of_comp hW id fun _ ↦ rfl

/-- **The conditional expectation is an orthogonal projection** after conjugation with the square
root of the weight. -/
theorem isStarProjection_condProj {W : Ω → ℝ} (hW : ∀ ω, 0 < W ω) (p : Ω → X) :
    IsStarProjection (condProj W p) :=
  ⟨condProj_mul_self hW p, isHermitian_condProj W p⟩

end Projection

/-! ### Two regions -/

section TwoRegions

variable [DecidableEq X] [DecidableEq Y] [DecidableEq Z]

/-- The joint weight of `p = x` and `q = y`. -/
def jointWeight (W : Ω → ℝ) (p : Ω → X) (q : Ω → Y) (x : X) (y : Y) : ℝ :=
  ∑ ω with p ω = x ∧ q ω = y, W ω

/-- A sum over a fibre of `r` of a function of `p` and `q`, if `p` and `q` determine `r`. -/
theorem sum_fiber [Fintype X] [Fintype Y] (W : Ω → ℝ) {p : Ω → X} {q : Ω → Y} {r : Ω → Z}
    {c : X → Z} {c' : Y → Z} (hp : ∀ ω, r ω = c (p ω)) (hq : ∀ ω, r ω = c' (q ω)) {M : Type*}
    [AddCommMonoid M] [Module ℝ M] (H : X → Y → M) (z : Z) :
    ∑ ω with r ω = z, W ω • H (p ω) (q ω) =
      ∑ x with c x = z, ∑ y with c' y = z, jointWeight W p q x y • H x y := by
  rw [← sum_product', ← sum_fiberwise_of_maps_to (g := fun ω ↦ (p ω, q ω))
    (t := (univ.filter fun x ↦ c x = z) ×ˢ univ.filter fun y ↦ c' y = z)]
  · refine sum_congr rfl fun xy hxy ↦ ?_
    obtain ⟨x, y⟩ := xy
    obtain ⟨hx, hy⟩ : c x = z ∧ c' y = z := by simpa using hxy
    have hset : (univ.filter fun ω ↦ r ω = z).filter (fun ω ↦ (p ω, q ω) = (x, y)) =
        univ.filter fun ω ↦ p ω = x ∧ q ω = y := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, Prod.mk.injEq, and_iff_right_iff_imp]
      rintro ⟨rfl, -⟩
      exact (hp ω).trans hx
    rw [hset, jointWeight, sum_smul]
    refine sum_congr rfl fun ω hω ↦ ?_
    obtain ⟨hω₁, hω₂⟩ : p ω = x ∧ q ω = y := by simpa using hω
    rw [hω₁, hω₂]
  · intro ω hω
    have hz : r ω = z := by simpa using hω
    simp [← hp, ← hq, hz]

/-- A bound of a correlation on every fibre of `r` gives the bound for the sum over the fibres. -/
private theorem norm_sum_le_of_fiber [Finite Z] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω) {r : Ω → Z}
    {δ : ℝ} (hδ : 0 ≤ δ) {g f : Ω → ℂ}
    (h : ∀ z, ‖∑ ω with r ω = z, W ω • (g ω * f ω)‖ ≤ δ *
      (√(∑ ω with r ω = z, W ω * ‖g ω‖ ^ 2) * √(∑ ω with r ω = z, W ω * ‖f ω‖ ^ 2))) :
    ‖∑ ω, W ω • (g ω * f ω)‖ ≤
      δ * (√(∑ ω, W ω * ‖g ω‖ ^ 2) * √(∑ ω, W ω * ‖f ω‖ ^ 2)) := by
  cases nonempty_fintype Z
  rw [← sum_fiberwise univ r, ← sum_fiberwise univ r fun ω ↦ W ω * ‖g ω‖ ^ 2,
    ← sum_fiberwise univ r fun ω ↦ W ω * ‖f ω‖ ^ 2]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun z _ ↦ h z).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le _
    (fun z ↦ sum_nonneg fun ω _ ↦ mul_nonneg (hW ω) (sq_nonneg _))
    fun z ↦ sum_nonneg fun ω _ ↦ mul_nonneg (hW ω) (sq_nonneg _)) hδ

/-- **Two maps with nearly independent joint weight.** Both `p : Ω → X` and `q : Ω → Y` determine
`r : Ω → Z`, and the joint weight of `p = x` and `q = y` is `a(x) b(y) k(x, y)` with
`|k - 1| ≤ ε` whenever `x` and `y` agree on `r`. -/
structure IsNearProduct (W : Ω → ℝ) (p : Ω → X) (q : Ω → Y) (r : Ω → Z) (ε : ℝ) where
  /-- The map `r` as a function of `p`. -/
  left : X → Z
  /-- The map `r` as a function of `q`. -/
  right : Y → Z
  /-- The factor of the joint weight depending on `p`. -/
  a : X → ℝ
  /-- The factor of the joint weight depending on `q`. -/
  b : Y → ℝ
  /-- The factor of the joint weight close to one. -/
  k : X → Y → ℝ
  left_apply : ∀ ω, r ω = left (p ω)
  right_apply : ∀ ω, r ω = right (q ω)
  a_nonneg : ∀ x, 0 ≤ a x
  b_nonneg : ∀ y, 0 ≤ b y
  abs_sub_le : ∀ x y, left x = right y → |k x y - 1| ≤ ε
  jointWeight_eq : ∀ x y, left x = right y → jointWeight W p q x y = a x * b y * k x y

namespace IsNearProduct

variable {W : Ω → ℝ} {p : Ω → X} {q : Ω → Y} {r : Ω → Z} {ε : ℝ}

/-- A sum over a fibre of `r` of a function of `p` and `q`. -/
theorem sum_fiber [Fintype X] [Fintype Y] (h : IsNearProduct W p q r ε) {M : Type*}
    [AddCommMonoid M] [Module ℝ M] (H : X → Y → M) (z : Z) :
    ∑ ω with r ω = z, W ω • H (p ω) (q ω) =
      ∑ x with h.left x = z, ∑ y with h.right y = z, (h.a x * h.b y * h.k x y) • H x y := by
  rw [ConditionalProjection.sum_fiber W h.left_apply h.right_apply]
  refine sum_congr rfl fun x hx ↦ sum_congr rfl fun y hy ↦ ?_
  rw [h.jointWeight_eq x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)]

/-- The correlation of a function of `p` and a function of `q`, both of average zero on every fibre
of `r`. -/
theorem norm_sum_mul_le [Finite X] [Finite Y] [Finite Z] (h : IsNearProduct W p q r ε)
    (hW : ∀ ω, 0 ≤ W ω) (hε : 0 ≤ ε) (hε1 : ε < 1) {g : X → ℂ} {f : Y → ℂ}
    (hg : ∀ z, ∑ ω with r ω = z, W ω • g (p ω) = 0)
    (hf : ∀ z, ∑ ω with r ω = z, W ω • f (q ω) = 0) :
    ‖∑ ω, W ω • (g (p ω) * f (q ω))‖ ≤ ε * (1 + ε) / (1 - ε) *
      (√(∑ ω, W ω * ‖g (p ω)‖ ^ 2) * √(∑ ω, W ω * ‖f (q ω)‖ ^ 2)) := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  cases nonempty_fintype Z
  have hfib : ∀ z, ‖∑ ω with r ω = z, W ω • (g (p ω) * f (q ω))‖ ≤ ε * (1 + ε) / (1 - ε) *
      (√(∑ ω with r ω = z, W ω * ‖g (p ω)‖ ^ 2) *
        √(∑ ω with r ω = z, W ω * ‖f (q ω)‖ ^ 2)) := by
    intro z
    have e₁ := h.sum_fiber (fun x _ ↦ g x) z
    have e₂ := h.sum_fiber (fun _ y ↦ f y) z
    have e₃ := h.sum_fiber (fun x y ↦ g x * f y) z
    have e₄ := h.sum_fiber (fun x _ ↦ ‖g x‖ ^ 2) z
    have e₅ := h.sum_fiber (fun _ y ↦ ‖f y‖ ^ 2) z
    rw [hg z] at e₁
    rw [hf z] at e₂
    simp only [Complex.real_smul] at e₁ e₂ e₃
    simp only [smul_eq_mul] at e₄ e₅
    simp only [Complex.real_smul]
    rw [e₃, e₄, e₅]
    exact ConditionalProjection.norm_sum_mul_le (fun x _ ↦ h.a_nonneg x) (fun y _ ↦ h.b_nonneg y)
      hε hε1 (fun x hx y hy ↦ h.abs_sub_le x y
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)) e₁.symm e₂.symm
  exact norm_sum_le_of_fiber hW (div_nonneg (by positivity) (sub_nonneg.mpr hε1.le)) hfib

end IsNearProduct

/-- A vector in the range of the conditional expectation given `p` and orthogonal to the functions
of `r` is `√W` times a function of `p` with average zero on every fibre of `r`. -/
private theorem exists_eq_sqrt_mul [DecidableEq Ω] {W : Ω → ℝ} (hW : ∀ ω, 0 < W ω)
    {p : Ω → X} {r : Ω → Z} (c : X → Z) (hr : ∀ ω, r ω = c (p ω)) (u : Ω → ℂ) :
    ∃ g : X → ℂ, (∀ ω, (condProj W p *ᵥ ((1 - condProj W r) *ᵥ u)) ω = (√(W ω) : ℂ) * g (p ω)) ∧
      ∀ z, ∑ ω with r ω = z, W ω • g (p ω) = 0 := by
  set φ := condProj W p *ᵥ ((1 - condProj W r) *ᵥ u) with hφ
  refine ⟨fun x ↦ (fiberWeight W p x : ℂ)⁻¹ *
    ∑ η with p η = x, (√(W η) : ℂ) * ((1 - condProj W r) *ᵥ u) η,
    fun ω ↦ condProj_mulVec W p _ ω, fun z ↦ ?_⟩
  have hzero : condProj W r *ᵥ φ = 0 := by
    rw [hφ, mulVec_mulVec, condProj_mul_of_comp hW c hr, mulVec_mulVec, mul_sub, mul_one,
      condProj_mul_self hW, sub_self, zero_mulVec]
  by_cases hz : ∃ ω, r ω = z
  · obtain ⟨ω, rfl⟩ := hz
    have h := congrFun hzero ω
    rw [condProj_mulVec, Pi.zero_apply, mul_eq_zero, mul_eq_zero, inv_eq_zero,
      Complex.ofReal_eq_zero, Complex.ofReal_eq_zero] at h
    have h' := (h.resolve_left (Real.sqrt_pos.mpr (hW ω)).ne').resolve_left
      (fiberWeight_pos hW r ω).ne'
    rw [← h']
    refine sum_congr rfl fun η _ ↦ ?_
    rw [hφ, condProj_mulVec, ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (hW η).le,
      Complex.real_smul]
  · rw [filter_eq_empty_iff.mpr fun ω _ h ↦ hz ⟨ω, h⟩, sum_empty]

private theorem norm_toLp_sq {W : Ω → ℝ} (hW : ∀ ω, 0 < W ω) {φ g : Ω → ℂ}
    (hφ : ∀ ω, φ ω = (√(W ω) : ℂ) * g ω) :
    √(∑ ω, W ω * ‖g ω‖ ^ 2) = ‖(WithLp.toLp 2 φ : EuclideanSpace ℂ Ω)‖ := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  refine sum_congr rfl fun ω _ ↦ ?_
  change _ = ‖φ ω‖ ^ 2
  rw [hφ, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (hW ω).le]

variable [DecidableEq Ω]

/-- A matrix is bounded by `δ` if its sesquilinear form is. -/
private theorem l2_opNorm_le_of_dotProduct {A : Matrix Ω Ω ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ u v : Ω → ℂ, ‖star u ⬝ᵥ (A *ᵥ v)‖ ≤
      δ * (‖(WithLp.toLp 2 v : EuclideanSpace ℂ Ω)‖ *
        ‖(WithLp.toLp 2 u : EuclideanSpace ℂ Ω)‖)) : ‖A‖ ≤ δ := by
  refine l2_opNorm_le_of_forall hδ fun v ↦ ?_
  change ‖(WithLp.toLp 2 (A *ᵥ v) : EuclideanSpace ℂ Ω)‖ ≤
    δ * ‖(WithLp.toLp 2 v : EuclideanSpace ℂ Ω)‖
  have hk := h (A *ᵥ v) v
  generalize A *ᵥ v = w at hk ⊢
  have hself : ‖(WithLp.toLp 2 w : EuclideanSpace ℂ Ω)‖ ^ 2 ≤ ‖star w ⬝ᵥ w‖ := by
    have := re_star_dotProduct_self_eq_norm_sq w
    exact this.symm.le.trans (RCLike.re_le_norm _)
  rcases (norm_nonneg (WithLp.toLp 2 w : EuclideanSpace ℂ Ω)).eq_or_lt with h0 | h0
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_right ?_ h0
    rw [← sq, mul_assoc]
    exact hself.trans hk

/-- The projection onto the functions of `p` after the one orthogonal to the functions of `r` is a
contraction. -/
private theorem norm_condProj_mulVec_one_sub_le {W : Ω → ℝ} (hW : ∀ ω, 0 < W ω) (p : Ω → X)
    (r : Ω → Z) (u : Ω → ℂ) :
    ‖(WithLp.toLp 2 (condProj W p *ᵥ ((1 - condProj W r) *ᵥ u)) : EuclideanSpace ℂ Ω)‖ ≤
      ‖(WithLp.toLp 2 u : EuclideanSpace ℂ Ω)‖ := by
  have h₁ := l2_opNorm_mulVec (condProj W p) (WithLp.toLp 2 ((1 - condProj W r) *ᵥ u))
  have h₂ := l2_opNorm_mulVec (1 - condProj W r) (WithLp.toLp 2 u)
  have n₁ : ‖condProj W p‖ ≤ 1 := (isStarProjection_condProj hW p).norm_le
  have n₂ : ‖1 - condProj W r‖ ≤ 1 := (isStarProjection_condProj hW r).one_sub.norm_le
  exact (h₁.trans (mul_le_of_le_one_left (norm_nonneg _) n₁)).trans
    (h₂.trans (mul_le_of_le_one_left (norm_nonneg _) n₂))

/-- If `p` and `q` determine `r`, the operator `P_q P_p - P_r` is the product of `P_q` and `P_p`
between the projections orthogonal to the functions of `r`. -/
private theorem condProj_mul_condProj_sub_eq {W : Ω → ℝ} (hW : ∀ ω, 0 < W ω) {p : Ω → X}
    {q : Ω → Y} {r : Ω → Z} (c : X → Z) (c' : Y → Z) (hp : ∀ ω, r ω = c (p ω))
    (hq : ∀ ω, r ω = c' (q ω)) : condProj W q * condProj W p - condProj W r =
      (condProj W q * (1 - condProj W r))ᴴ * (condProj W p * (1 - condProj W r)) := by
  have hRR := condProj_mul_self hW r
  have hRQ := condProj_mul_of_comp hW c' hq
  have hPR := condProj_mul_of_comp' hW c hp
  have hQR := condProj_mul_of_comp' hW c' hq
  have hRP := condProj_mul_of_comp hW c hp
  rw [conjTranspose_mul, conjTranspose_sub, conjTranspose_one, (isHermitian_condProj W q).eq,
    (isHermitian_condProj W r).eq, sub_mul, one_mul, hRQ, mul_sub, mul_one, hPR, sub_mul, mul_sub,
    mul_sub, hQR, hRP, hRR]
  abel

/-- If every function of `p` and every function of `q`, both of average zero on the fibres of `r`,
have correlation at most `δ`, then `‖P_q P_p - P_r‖ ≤ δ`. -/
private theorem norm_le_of_correlation {W : Ω → ℝ} (hW : ∀ ω, 0 < W ω) {p : Ω → X} {q : Ω → Y}
    {r : Ω → Z} (c : X → Z) (c' : Y → Z) (hp : ∀ ω, r ω = c (p ω)) (hq : ∀ ω, r ω = c' (q ω))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ (g : X → ℂ) (f : Y → ℂ), (∀ z, ∑ ω with r ω = z, W ω • g (p ω) = 0) →
      (∀ z, ∑ ω with r ω = z, W ω • f (q ω) = 0) →
        ‖∑ ω, W ω • (g (p ω) * f (q ω))‖ ≤
          δ * (√(∑ ω, W ω * ‖g (p ω)‖ ^ 2) * √(∑ ω, W ω * ‖f (q ω)‖ ^ 2))) :
    ‖condProj W q * condProj W p - condProj W r‖ ≤ δ := by
  refine l2_opNorm_le_of_dotProduct hδ fun u v ↦ ?_
  obtain ⟨g, hg, hg0⟩ := exists_eq_sqrt_mul hW c hp v
  obtain ⟨f, hf, hf0⟩ := exists_eq_sqrt_mul hW c' hq u
  have hf0' : ∀ z, ∑ ω with r ω = z, W ω • star (f (q ω)) = 0 := fun z ↦ by
    have := congrArg star (hf0 z)
    rw [star_sum, star_zero] at this
    rw [← this]
    exact sum_congr rfl fun ω _ ↦ by simp
  have hsum : star u ⬝ᵥ ((condProj W q * condProj W p - condProj W r) *ᵥ v) =
      ∑ ω, W ω • (g (p ω) * star (f (q ω))) := by
    rw [condProj_mul_condProj_sub_eq hW c c' hp hq, ← mulVec_mulVec,
      dotProduct_mulVec, ← star_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct]
    refine sum_congr rfl fun ω _ ↦ ?_
    have hc : ((√(W ω) : ℝ) : ℂ) * ((√(W ω) : ℝ) : ℂ) = (W ω : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hW ω).le]
    rw [Pi.star_apply, hf, hg, star_mul', Complex.real_smul, ← hc]
    simp only [Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hsum]
  refine (h g (fun y ↦ star (f y)) hg0 hf0').trans (mul_le_mul_of_nonneg_left ?_ hδ)
  simp only [norm_star]
  rw [norm_toLp_sq hW hg, norm_toLp_sq hW hf]
  exact mul_le_mul (norm_condProj_mulVec_one_sub_le hW p r v)
    (norm_condProj_mulVec_one_sub_le hW q r u) (norm_nonneg _) (norm_nonneg _)

/-- **Two regions.** If `p` and `q` determine `r` and their joint weight is
`a(x) b(y) k(x, y)` with `|k - 1| ≤ ε < 1` where `x` and `y` agree on `r`, then conditioning on `p`
and then on `q` is conditioning on `r` up to an operator of norm at most `ε (1 + ε) / (1 - ε)`. The
factors `a` and `b` do not enter the bound. -/
theorem norm_condProj_mul_condProj_sub_le [Finite X] [Finite Y] [Finite Z] {W : Ω → ℝ}
    (hW : ∀ ω, 0 < W ω) {p : Ω → X} {q : Ω → Y} {r : Ω → Z} {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1)
    (h : IsNearProduct W p q r ε) :
    ‖condProj W q * condProj W p - condProj W r‖ ≤ ε * (1 + ε) / (1 - ε) :=
  norm_le_of_correlation hW h.left h.right h.left_apply h.right_apply
    (div_nonneg (by positivity) (sub_nonneg.mpr hε1.le)) fun _ _ hg hf ↦
      h.norm_sum_mul_le (fun ω ↦ (hW ω).le) hε hε1 hg hf

/-- **Two regions with a minorized joint weight** (Doeblin). If the joint weight of `p = x` and
`q = y`, relative to the weight of the common value of `r`, is at least `m` times the product of
the relative weights of `p = x` and of `q = y`, then `‖P_q P_p - P_r‖ ≤ 1 - m`. -/
theorem norm_condProj_mul_condProj_sub_le_of_minorization [Finite X] [Finite Y] [Finite Z]
    {W : Ω → ℝ} (hW : ∀ ω, 0 < W ω) {p : Ω → X} {q : Ω → Y} {r : Ω → Z} (c : X → Z) (c' : Y → Z)
    (hp : ∀ ω, r ω = c (p ω)) (hq : ∀ ω, r ω = c' (q ω)) {m : ℝ} (hm : m ≤ 1)
    (h : ∀ x y, c x = c' y → m * (fiberWeight W p x * fiberWeight W q y) ≤
      jointWeight W p q x y * fiberWeight W r (c x)) :
    ‖condProj W q * condProj W p - condProj W r‖ ≤ 1 - m := by
  cases nonempty_fintype X
  cases nonempty_fintype Y
  cases nonempty_fintype Z
  refine norm_le_of_correlation hW c c' hp hq (sub_nonneg.mpr hm) fun g f hg _ ↦
    norm_sum_le_of_fiber (r := r) (fun ω ↦ (hW ω).le) (sub_nonneg.mpr hm) fun z ↦ ?_
  have e₁ := sum_fiber W hp hq (fun x _ ↦ g x) z
  have e₂ := sum_fiber W hp hq (fun x y ↦ g x * f y) z
  have e₃ := sum_fiber W hp hq (fun x _ ↦ ‖g x‖ ^ 2) z
  have e₄ := sum_fiber W hp hq (fun _ y ↦ ‖f y‖ ^ 2) z
  have e₅ := sum_fiber W hp hq (fun _ _ ↦ (1 : ℝ)) z
  rw [hg z] at e₁
  simp only [Complex.real_smul] at e₁ e₂
  simp only [smul_eq_mul, mul_one] at e₃ e₄ e₅
  simp only [Complex.real_smul]
  rw [e₂, e₃, e₄]
  refine norm_sum_mul_le_of_minorization (J := jointWeight W p q)
    (fun x _ y _ ↦ sum_nonneg fun ω _ ↦ (hW ω).le)
    (fun x hx y hy ↦ ?_) e₁.symm
  have hx' : c x = z := (mem_filter.mp hx).2
  have hy' : c' y = z := (mem_filter.mp hy).2
  have h₁ : ∑ y with c' y = z, jointWeight W p q x y = fiberWeight W p x := by
    rw [fiberWeight, ← sum_fiberwise_of_maps_to (g := q) (t := univ.filter fun y ↦ c' y = z)]
    · exact sum_congr rfl fun y _ ↦ by rw [filter_filter, jointWeight]
    · intro ω hω
      have : p ω = x := by simpa using hω
      simp [← hq, hp, this, hx']
  have h₂ : ∑ x with c x = z, jointWeight W p q x y = fiberWeight W q y := by
    rw [fiberWeight, ← sum_fiberwise_of_maps_to (g := p) (t := univ.filter fun x ↦ c x = z)]
    · refine sum_congr rfl fun x _ ↦ ?_
      rw [filter_filter, jointWeight]
      exact sum_congr (filter_congr fun ω _ ↦ and_comm) fun _ _ ↦ rfl
    · intro ω hω
      have : q ω = y := by simpa using hω
      simp [← hp, hq, this, hy']
  have h₃ : ∑ x with c x = z, ∑ y with c' y = z, jointWeight W p q x y = fiberWeight W r z :=
    e₅.symm
  rw [h₁, h₂, h₃]
  have := h x y (hx'.trans hy'.symm)
  rwa [hx'] at this

end TwoRegions

end LGT.ConditionalProjection
