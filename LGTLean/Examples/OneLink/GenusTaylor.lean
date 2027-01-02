/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.OneLink.GenusForm
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Truncations of formal genus expansions as functions

In the gapped phase of the Gross–Witten–Wadia matrix model the genus expansion is a formal series
`f = ∑ f_m h^m` whose coefficients are Laurent polynomials in `s = √(1 - ξ)` (`Ser`, defined in
`LGTLean/Examples/OneLink/GenusShift.lean`). For `ξ < 1` it has the truncations
`trunc L f (ξ, h) = ∑_{m < L} f_m(ξ) h^m`.

A function `Φ (ξ, h)` is approximated by `f` to order `L`, `Approx δ L f Φ`, if
`Φ - trunc L f = O(h^L)` uniformly on the region `0 ≤ ξ`, `0 < h ≤ 1`, `ξ + h ≤ 1 - δ`. This
relation is compatible with sums and products. The truncation at a shifted argument `ξ + c h`,
`|c| ≤ 1`, is approximated by the formal shift `shiftHom c f`: this is Taylor's formula with a
uniform remainder.

As an application, the truncation of the formal solution of the discrete Painlevé II equation
solves the equation up to `O(h^L)`.

## Main definitions

* `LGT.OneLink.Genus.val`, `LGT.OneLink.Genus.trunc`, `LGT.OneLink.Genus.region`,
  `LGT.OneLink.Genus.Approx`.

## Main results

* `LGT.OneLink.Genus.exists_taylor_bound`: Taylor's formula.
* `LGT.OneLink.Genus.Approx.mul`, `LGT.OneLink.Genus.approx_shift`: products and shifts.
* `LGT.OneLink.Genus.IsGenusSolution.residual`: the residual of the Painlevé equation.
-/

open Finset Asymptotics Filter

open scoped Nat LaurentPolynomial

namespace LGT.OneLink.Genus

open LaurentPolynomial (T)

open PowerSeries (coeff)

/-- `√(1 - ξ)` as a unit, `ξ < 1`. -/
noncomputable def rootUnit (ξ : ℝ) (h : ξ < 1) : ℝˣ :=
  Units.mk0 √(1 - ξ) (Real.sqrt_ne_zero'.2 (sub_pos.2 h))

/-- The value at `ξ` of a Laurent polynomial in `s = √(1 - ξ)`, and `0` for `ξ ≥ 1`. -/
noncomputable def val (F : Lau) (ξ : ℝ) : ℝ := if h : ξ < 1 then ev (rootUnit ξ h) F else 0

theorem val_of_lt (F : Lau) {ξ : ℝ} (h : ξ < 1) : val F ξ = ev (rootUnit ξ h) F := dite_eq_left h

theorem val_add (F G : Lau) (ξ : ℝ) : val (F + G) ξ = val F ξ + val G ξ := by
  rw [val, val, val]; split_ifs <;> simp

theorem val_mul (F G : Lau) (ξ : ℝ) : val (F * G) ξ = val F ξ * val G ξ := by
  rw [val, val, val]; split_ifs <;> simp

theorem val_zero (ξ : ℝ) : val 0 ξ = 0 := by rw [val]; split_ifs <;> simp

theorem val_smul (c : ℝ) (F : Lau) (ξ : ℝ) : val (c • F) ξ = c * val F ξ := by
  rw [val, val, LaurentPolynomial.smul_eq_C_mul]; split_ifs <;> simp [ev_C]

theorem val_sum {ι : Type*} (S : Finset ι) (F : ι → Lau) (ξ : ℝ) :
    val (∑ i ∈ S, F i) ξ = ∑ i ∈ S, val (F i) ξ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [val_zero]
  | insert i S hi ih => rw [sum_insert hi, sum_insert hi, val_add, ih]

theorem val_T_two {ξ : ℝ} (h : ξ < 1) : val (T 2) ξ = 1 - ξ := by
  rw [val_of_lt _ h, ev_T, rootUnit, Units.val_mk0, zpow_ofNat, Real.sq_sqrt (sub_pos.2 h).le]

theorem val_T_one {ξ : ℝ} (h : ξ < 1) : val (T 1) ξ = √(1 - ξ) := by
  rw [val_of_lt _ h, ev_T, rootUnit, Units.val_mk0, zpow_one]

theorem val_one {ξ : ℝ} (h : ξ < 1) : val 1 ξ = 1 := by rw [val_of_lt _ h, map_one]

/-- For `ξ < 1` the derivative of the value of `F` is the value of the formal derivative `dxi F`. -/
theorem hasDerivAt_val (F : Lau) {ξ : ℝ} (h : ξ < 1) : HasDerivAt (val F) (val (dxi F) ξ) ξ := by
  induction F using LaurentPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, val_add]
    exact (hp.add hq).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ val_add p q t)
  | C_mul_T k r =>
    have hs : 0 < √(1 - ξ) := Real.sqrt_pos.2 (sub_pos.2 h)
    have h1 : HasDerivAt (fun t : ℝ ↦ √(1 - t)) (-1 / (2 * √(1 - ξ))) ξ :=
      ((hasDerivAt_id ξ).const_sub 1).sqrt (sub_pos.2 h).ne'
    have h2 := ((hasDerivAt_zpow k _ (Or.inl hs.ne')).comp ξ h1).const_mul r
    refine (h2.congr_deriv ?_).congr_of_eventuallyEq
      ((eventually_lt_nhds h).mono fun t ht ↦ ?_)
    · rw [dxi_C_mul_T, val_of_lt _ h, map_mul, ev_C, ev_T, rootUnit, Units.val_mk0,
        show k - 2 = k - 1 - 1 by ring, zpow_sub_one₀ hs.ne' (k - 1)]
      field_simp
    · rw [val_of_lt _ ht, map_mul, ev_C, ev_T, rootUnit, Units.val_mk0]; rfl

variable {δ : ℝ}

/-- For `δ > 0` the values of a Laurent polynomial are bounded on `[-1, 1 - δ]`. -/
theorem exists_val_bound (hδ : 0 < δ) (F : Lau) :
    ∃ C, ∀ ξ ∈ Set.Icc (-1) (1 - δ), |val F ξ| ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (f := val F)
    (s := Set.Icc (-1) (1 - δ)) fun ξ hξ ↦
      (hasDerivAt_val F (by linarith [hξ.2])).continuousAt.continuousWithinAt
  exact ⟨C, hC⟩

/-- **Taylor's formula with a uniform remainder.** For `δ > 0`, `J` and a Laurent polynomial `F`
there is a `C` such that for all `a, b ∈ [-1, 1 - δ]` the Taylor polynomial of `F` at `a` with `J`
terms differs from `F(b)` by at most `C |b - a|^J`. -/
theorem exists_taylor_bound (hδ : 0 < δ) (J : ℕ) : ∀ F : Lau, ∃ C, 0 ≤ C ∧
    ∀ a ∈ Set.Icc (-1) (1 - δ), ∀ b ∈ Set.Icc (-1) (1 - δ),
      |val F b - ∑ j ∈ range J, (b - a) ^ j / j ! * val ((dxi ^ j) F) a| ≤ C * |b - a| ^ J := by
  induction J with
  | zero =>
    intro F
    obtain ⟨C, hC⟩ := exists_val_bound hδ F
    exact ⟨|C|, abs_nonneg _, fun a _ b hb ↦ by simpa using (hC b hb).trans (le_abs_self C)⟩
  | succ J ih =>
    intro F
    obtain ⟨C, hC0, hC⟩ := ih (dxi F)
    refine ⟨C, hC0, fun a ha b hb ↦ ?_⟩
    let R : ℝ → ℝ := fun t ↦ val F t - ∑ j ∈ range (J + 1), (t - a) ^ j / j ! * val ((dxi ^ j) F) a
    have hR : ∀ t ∈ Set.uIcc a b, HasDerivWithinAt R
        (val (dxi F) t - ∑ j ∈ range J, (t - a) ^ j / j ! * val ((dxi ^ j) (dxi F)) a)
          (Set.uIcc a b) t := fun t ht ↦ by
      have ht' : t ∈ Set.Icc (-1) (1 - δ) := Set.uIcc_subset_Icc ha hb ht
      refine HasDerivAt.hasDerivWithinAt
        ((hasDerivAt_val F (by linarith [ht'.2])).sub ?_)
      have h1 : ∀ j ∈ range (J + 1), HasDerivAt
          (fun t : ℝ ↦ (t - a) ^ j / j ! * val ((dxi ^ j) F) a)
            (j * (t - a) ^ (j - 1) / j ! * val ((dxi ^ j) F) a) t := fun j _ ↦ by
        have := ((((hasDerivAt_id t).sub_const a).pow j).div_const (j ! : ℝ)).mul_const
          (val ((dxi ^ j) F) a)
        simpa using this
      refine (HasDerivAt.fun_sum h1).congr_deriv ?_
      rw [sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
      refine sum_congr rfl fun j _ ↦ ?_
      have hj : (j ! : ℝ) ≠ 0 := by positivity
      rw [Nat.add_sub_cancel, Nat.factorial_succ, pow_succ dxi, Module.End.mul_apply]
      push_cast
      field_simp
    have hb' : ∀ t ∈ Set.uIcc a b,
        ‖val (dxi F) t - ∑ j ∈ range J, (t - a) ^ j / j ! * val ((dxi ^ j) (dxi F)) a‖ ≤
          C * |b - a| ^ J := fun t ht ↦ by
      refine (hC a ha t (Set.uIcc_subset_Icc ha hb ht)).trans ?_
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (Set.abs_sub_left_of_mem_uIcc ht) _) hC0
    have h2 := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le hR hb'
      Set.left_mem_uIcc Set.right_mem_uIcc
    have h3 : R a = 0 := by
      simp only [R]
      rw [sum_range_succ', sum_eq_zero fun j _ ↦ by simp]
      simp
    rw [h3, sub_zero] at h2
    rw [pow_succ, ← mul_assoc]
    exact h2

/-! ### The approximation relation -/

/-- The region `0 ≤ ξ`, `0 < h ≤ 1`, `ξ + h ≤ 1 - δ`. -/
def region (δ : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 < p.2 ∧ p.2 ≤ 1 ∧ p.1 + p.2 ≤ 1 - δ}

/-- `∑_{m < L} f_m(ξ) h^m`. -/
noncomputable def trunc (L : ℕ) (f : Ser) (p : ℝ × ℝ) : ℝ :=
  ∑ m ∈ range L, val (coeff m f) p.1 * p.2 ^ m

/-- `Φ` agrees with `f` up to `O(h^L)`, uniformly on the region. -/
def Approx (δ : ℝ) (L : ℕ) (f : Ser) (Φ : ℝ × ℝ → ℝ) : Prop :=
  (fun p ↦ Φ p - trunc L f p) =O[𝓟 (region δ)] fun p ↦ p.2 ^ L

variable {L : ℕ} {f g : Ser} {Φ Ψ : ℝ × ℝ → ℝ}

theorem region_mem (hδ : 0 < δ) {p : ℝ × ℝ} (hp : p ∈ region δ) {c : ℝ} (hc : |c| ≤ 1) :
    p.1 + c * p.2 ∈ Set.Icc (-1) (1 - δ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hp
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  constructor <;> nlinarith

theorem region_mem' (hδ : 0 < δ) {p : ℝ × ℝ} (hp : p ∈ region δ) :
    p.1 ∈ Set.Icc (-1) (1 - δ) := by
  simpa using region_mem hδ hp (c := 0) (by simp)

theorem region_lt (hδ : 0 < δ) {p : ℝ × ℝ} (hp : p ∈ region δ) : p.1 < 1 := by
  linarith [(region_mem' hδ hp).2]

theorem isBigO_val (hδ : 0 < δ) (F : Lau) :
    (fun p : ℝ × ℝ ↦ val F p.1) =O[𝓟 (region δ)] fun _ ↦ (1 : ℝ) := by
  obtain ⟨C, hC⟩ := exists_val_bound hδ F
  exact IsBigO.of_bound C (eventually_principal.2 fun p hp ↦ by
    simpa using hC _ (region_mem' hδ hp))

theorem isBigO_pow {k L : ℕ} (h : L ≤ k) :
    (fun p : ℝ × ℝ ↦ p.2 ^ k) =O[𝓟 (region δ)] fun p ↦ p.2 ^ L :=
  IsBigO.of_bound 1 (eventually_principal.2 fun p hp ↦ by
    rw [one_mul, norm_pow, norm_pow, Real.norm_of_nonneg hp.2.1.le]
    exact pow_le_pow_of_le_one hp.2.1.le hp.2.2.1 h)

theorem isBigO_term (hδ : 0 < δ) (F : Lau) {k : ℕ} (h : L ≤ k) :
    (fun p : ℝ × ℝ ↦ val F p.1 * p.2 ^ k) =O[𝓟 (region δ)] fun p ↦ p.2 ^ L := by
  simpa using (isBigO_val hδ F).mul (isBigO_pow h)

/-- A formal series approximates its truncation to the order `L`. -/
theorem approx_trunc (f : Ser) : Approx δ L f (trunc L f) := by
  simpa [Approx] using isBigO_zero _ _

/-- An approximation to the order `L` is one to every smaller order. -/
theorem Approx.mono (hδ : 0 < δ) (h : Approx δ L f Φ) {K : ℕ} (hK : K ≤ L) :
    Approx δ K f Φ := by
  have e : (fun p ↦ Φ p - trunc K f p) = fun p ↦ (Φ p - trunc L f p) +
      ∑ m ∈ Ico K L, val (coeff m f) p.1 * p.2 ^ m := by
    funext p
    rw [trunc, trunc, ← sum_range_add_sum_Ico _ hK]
    ring
  rw [Approx, e]
  exact (IsBigO.trans h (isBigO_pow hK)).add
    (IsBigO.fun_sum fun m hm ↦ isBigO_term hδ _ (mem_Ico.1 hm).1)

theorem Approx.isBigO_one (hδ : 0 < δ) (h : Approx δ L f Φ) :
    Φ =O[𝓟 (region δ)] fun _ ↦ (1 : ℝ) := by
  simpa [Approx, trunc] using h.mono hδ (Nat.zero_le L)

/-- The relation `Approx` is compatible with sums. -/
theorem Approx.add (h : Approx δ L f Φ) (h' : Approx δ L g Ψ) :
    Approx δ L (f + g) fun p ↦ Φ p + Ψ p := by
  have e : (fun p ↦ Φ p + Ψ p - trunc L (f + g) p) =
      fun p ↦ (Φ p - trunc L f p) + (Ψ p - trunc L g p) := by
    funext p
    simp only [trunc, map_add, val_add, add_mul, sum_add_distrib]
    ring
  rw [Approx, e]
  exact IsBigO.add h h'

private theorem flip_sum (a : ℕ → ℕ → ℝ) (t : ℝ) (L : ℕ) :
    ∑ m ∈ range L, (∑ q ∈ antidiagonal m, a q.1 q.2) * t ^ m =
      ∑ i ∈ range L, t ^ i * ∑ j ∈ range (L - i), a i j * t ^ j := by
  have h := sum_range_diag_flip L fun i j ↦ a i j * t ^ (i + j)
  have e1 : ∑ m ∈ range L, (∑ q ∈ antidiagonal m, a q.1 q.2) * t ^ m =
      ∑ m ∈ range L, ∑ k ∈ range (m + 1), a k (m - k) * t ^ (k + (m - k)) := by
    refine sum_congr rfl fun m _ ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_mul]
    refine sum_congr rfl fun k hk ↦ ?_
    rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hk))]
  rw [e1, h]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ ↦ by rw [pow_add]; ring

/-- The relation `Approx` is compatible with products. -/
theorem Approx.mul (hδ : 0 < δ) (h : Approx δ L f Φ) (h' : Approx δ L g Ψ) :
    Approx δ L (f * g) fun p ↦ Φ p * Ψ p := by
  have e : (fun p ↦ Φ p * Ψ p - trunc L (f * g) p) = fun p ↦ (Φ p - trunc L f p) * Ψ p +
      ∑ i ∈ range L, val (coeff i f) p.1 * (p.2 ^ i * (Ψ p - trunc (L - i) g p)) := by
    funext p
    have e1 : trunc L (f * g) p = ∑ i ∈ range L, p.2 ^ i *
        ∑ j ∈ range (L - i), val (coeff i f) p.1 * val (coeff j g) p.1 * p.2 ^ j := by
      rw [← flip_sum]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [PowerSeries.coeff_mul, val_sum]
      simp only [val_mul]
    have e2 : ∑ i ∈ range L, val (coeff i f) p.1 * (p.2 ^ i * (Ψ p - trunc (L - i) g p)) =
        trunc L f p * Ψ p - trunc L (f * g) p := by
      rw [e1, trunc, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [trunc, mul_sub, mul_sub, mul_sum, mul_sum, mul_sum]
      congr 1
      · ring
      · exact sum_congr rfl fun j _ ↦ by ring
    rw [e2]; ring
  rw [Approx, e]
  refine IsBigO.add ?_ (IsBigO.fun_sum fun i hi ↦ ?_)
  · simpa using IsBigO.mul h (h'.isBigO_one hδ)
  · have h1 : (fun p : ℝ × ℝ ↦ p.2 ^ i * (Ψ p - trunc (L - i) g p)) =O[𝓟 (region δ)]
        fun p ↦ p.2 ^ L := by
      have := (isBigO_refl (fun p : ℝ × ℝ ↦ p.2 ^ i) (𝓟 (region δ))).mul
        (h'.mono hδ (Nat.sub_le L i))
      refine this.congr_right fun p ↦ ?_
      rw [← pow_add, Nat.add_sub_cancel' (mem_range.1 hi).le]
    simpa using (isBigO_val hδ (coeff i f)).mul h1

theorem approx_C (hδ : 0 < δ) (a : Lau) :
    Approx δ L (PowerSeries.C a) fun p ↦ val a p.1 := by
  cases L with
  | zero => simpa [Approx, trunc] using isBigO_val hδ a
  | succ L =>
    have e : (fun p : ℝ × ℝ ↦ val a p.1 - trunc (L + 1) (PowerSeries.C a) p) = fun _ ↦ 0 := by
      funext p
      rw [trunc, sum_range_succ', sum_eq_zero fun m _ ↦ by
        rw [PowerSeries.coeff_C, ite_eq_right (Nat.succ_ne_zero m), val_zero, zero_mul]]
      simp
    rw [Approx, e]
    exact isBigO_zero _ _

theorem Approx.congr (h : Approx δ L f Φ) (h' : ∀ p ∈ region δ, Φ p = Ψ p) : Approx δ L f Ψ :=
  IsBigO.congr' h (eventually_principal.2 fun p hp ↦ by simp only [h' p hp])
    EventuallyEq.rfl

theorem approx_one (hδ : 0 < δ) : Approx δ L 1 fun _ ↦ 1 := by
  have := (approx_C (L := L) hδ 1).congr fun p hp ↦ val_one (region_lt hδ hp)
  rwa [map_one] at this

theorem Approx.neg (hδ : 0 < δ) (h : Approx δ L f Φ) : Approx δ L (-f) fun p ↦ -Φ p := by
  have h1 := (approx_C (L := L) hδ (-1)).mul hδ h
  rw [map_neg, map_one, neg_one_mul] at h1
  refine h1.congr fun p hp ↦ ?_
  have : val (-1) p.1 = -1 := by rw [val_of_lt _ (region_lt hδ hp), map_neg, map_one]
  rw [this, neg_one_mul]

theorem Approx.sub (hδ : 0 < δ) (h : Approx δ L f Φ) (h' : Approx δ L g Ψ) :
    Approx δ L (f - g) fun p ↦ Φ p - Ψ p := by
  rw [sub_eq_add_neg]
  exact (h.add (h'.neg hδ)).congr fun p _ ↦ (sub_eq_add_neg _ _).symm

/-- For `|c| ≤ 1` the formal shift `shiftHom c f` approximates the truncation of `f` at the argument
`ξ + c h`, to the order `L`. -/
theorem approx_shift (hδ : 0 < δ) {c : ℝ} (hc : |c| ≤ 1) (f : Ser) :
    Approx δ L (shiftHom c f) fun p ↦ trunc L f (p.1 + c * p.2, p.2) := by
  have e : (fun p : ℝ × ℝ ↦ trunc L f (p.1 + c * p.2, p.2) - trunc L (shiftHom c f) p) =
      fun p ↦ ∑ i ∈ range L, p.2 ^ i * (val (coeff i f) (p.1 + c * p.2) -
        ∑ j ∈ range (L - i), (c * p.2) ^ j / j ! * val ((dxi ^ j) (coeff i f)) p.1) := by
    funext p
    have e1 : trunc L (shiftHom c f) p = ∑ i ∈ range L, p.2 ^ i *
        ∑ j ∈ range (L - i), val (taylor c j (coeff i f)) p.1 * p.2 ^ j := by
      rw [← flip_sum fun i j ↦ val (taylor c j (coeff i f)) p.1]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [coeff_shiftHom, val_sum, ← Finset.Nat.sum_antidiagonal_swap]
      rfl
    rw [e1, trunc, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sub, mul_comm (val _ _)]
    congr 2
    refine sum_congr rfl fun j _ ↦ ?_
    rw [taylor, LinearMap.smul_apply, val_smul, mul_pow]
    ring
  rw [Approx, e]
  refine IsBigO.fun_sum fun i hi ↦ ?_
  obtain ⟨C, hC0, hC⟩ := exists_taylor_bound hδ (L - i) (coeff i f)
  refine IsBigO.of_bound C (eventually_principal.2 fun p hp ↦ ?_)
  have h1 := hC p.1 (region_mem' hδ hp) _ (region_mem hδ hp hc)
  rw [add_sub_cancel_left] at h1
  have hp2 := hp.2.1
  have h2 : |c * p.2| ^ (L - i) ≤ p.2 ^ (L - i) := by
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    rw [abs_mul, abs_of_pos hp2]
    exact mul_le_of_le_one_left hp2.le hc
  rw [norm_mul, norm_pow, norm_pow, Real.norm_of_nonneg hp2.le, Real.norm_eq_abs]
  calc _ ≤ p.2 ^ i * (C * p.2 ^ (L - i)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left h2 hC0
    _ = C * p.2 ^ L := by
        rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' (mem_range.1 hi).le]

/-- Let `f` be the formal solution of the discrete Painlevé II equation and `α` its truncation at
the order `L`. Then `(1 - α(ξ)²) (α(ξ + h) + α(ξ - h)) - 2 ξ α(ξ) = O(h^L)`, uniformly on the
region. -/
theorem IsGenusSolution.residual (hf : IsGenusSolution f) (hδ : 0 < δ) (L : ℕ) :
    (fun p : ℝ × ℝ ↦ (1 - trunc L f p ^ 2) *
      (trunc L f (p.1 + p.2, p.2) + trunc L f (p.1 - p.2, p.2)) - 2 * p.1 * trunc L f p)
        =O[𝓟 (region δ)] fun p ↦ p.2 ^ L := by
  have h1 := approx_one (L := L) hδ
  have h0 := approx_trunc (δ := δ) (L := L) f
  have hs := (approx_shift (L := L) hδ (c := 1) (by simp) f).add
    (approx_shift (L := L) hδ (c := -1) (by simp) f)
  have hy := approx_C (L := L) hδ (T 2)
  have hξ := h1.sub hδ hy
  have h := (((h1.sub hδ (h0.mul hδ h0)).mul hδ hs).sub hδ ((hξ.add hξ).mul hδ h0))
  have e : (1 - f * f) * (shiftHom 1 f + shiftHom (-1) f) -
      ((1 - PowerSeries.C (T 2)) + (1 - PowerSeries.C (T 2))) * f = 0 := by
    have := hf.eq
    rw [painleve, y] at this
    linear_combination this
  rw [e] at h
  have h3 := h.congr (Ψ := fun p ↦ (1 - trunc L f p ^ 2) *
      (trunc L f (p.1 + p.2, p.2) + trunc L f (p.1 - p.2, p.2)) - 2 * p.1 * trunc L f p)
    fun p hp ↦ by
      rw [val_T_two (region_lt hδ hp), one_mul, neg_one_mul, ← sub_eq_add_neg]; ring
  simpa [Approx, trunc, val_zero] using h3

end LGT.OneLink.Genus
