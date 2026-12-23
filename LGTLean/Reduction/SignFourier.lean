/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Int.Order.Units

/-!
# Fourier coefficients of functions of finitely many signs

A function `F` of a configuration `g : E → {±1}` of finitely many signs is a combination of the
monomials `χ_X(g) = Π_{e ∈ X} g_e`, one for every subset `X` of `E`, the characters of the group
`{±1}^E`. Its coefficients are `F̂(X) = 2^{-|E|} Σ_g χ_X(g) F(g)`. The sums `Σ_{X ∈ S} |F̂(X)|`
over a family `S` of subsets are seminorms; the sum over all subsets is submultiplicative, and
the sum over the subsets containing a fixed `a` obeys a Leibniz inequality, because
`a ∈ X ∆ Y` forces `a ∈ X` or `a ∈ Y`. Both pass to the power series of the exponential.

These estimates are used for the logarithm of a ground state in
`LGTLean/Reduction/FieldGap.lean`. The file mentions no gauge theory and belongs in QICLean, next
to `QICLean/Algebra/Combinatorics/BinaryCharacterSum.lean`; it is stated here while its interface
is unsettled, and moves there together with `LGTLean/Reduction/FieldGap.lean`.

## Main definitions

* `ManyBody.signMonomial` — the monomial `χ_X`.
* `ManyBody.signCoeff` — the coefficients `F̂(X)`, as a linear map.
* `ManyBody.signNorm` — the sum of `|F̂(X)|` over a family of subsets.

## Main results

* `ManyBody.sum_signCoeff_mul_signMonomial`, `ManyBody.signCoeff_sum` — Fourier inversion.
* `ManyBody.signCoeff_mul` — the coefficients of a product.
* `ManyBody.signNorm_univ_mul_le`, `ManyBody.signNorm_mem_mul_le` — the two inequalities for a
  product.
* `ManyBody.signNorm_univ_exp_sub_one_le`, `ManyBody.signNorm_mem_exp_sub_le` — the two
  inequalities for the exponential.
-/

open Finset Filter Topology
open scoped symmDiff Nat

noncomputable section

namespace ManyBody

variable {E : Type*} [DecidableEq E]

/-- The monomial `χ_X(g) = Π_{e ∈ X} g_e` in the signs `g`. -/
def signMonomial (X : Finset E) (g : E → ℤˣ) : ℂ :=
  ∏ e ∈ X, ((g e : ℤ) : ℂ)

omit [DecidableEq E] in
@[simp]
theorem signMonomial_empty (g : E → ℤˣ) : signMonomial ∅ g = 1 :=
  prod_empty

omit [DecidableEq E] in
theorem signMonomial_mul_config (X : Finset E) (g h : E → ℤˣ) :
    signMonomial X (g * h) = signMonomial X g * signMonomial X h := by
  simp [signMonomial, prod_mul_distrib]

/-- The monomials are the characters of `{±1}^E`: `χ_X χ_Y = χ_{X ∆ Y}`. -/
theorem signMonomial_mul (X Y : Finset E) (g : E → ℤˣ) :
    signMonomial X g * signMonomial Y g = signMonomial (X ∆ Y) g := by
  have h : ∀ e, ((g e : ℤ) : ℂ) * ((g e : ℤ) : ℂ) = 1 := fun e ↦ by
    rcases Int.units_eq_one_or (g e) with h | h <;> simp [h]
  have hX : X = X \ Y ∪ X ∩ Y := (sdiff_union_inter X Y).symm
  have hY : Y = Y \ X ∪ X ∩ Y := by rw [inter_comm]; exact (sdiff_union_inter Y X).symm
  have d1 : Disjoint (X \ Y) (X ∩ Y) := disjoint_sdiff_inter X Y
  have d2 : Disjoint (Y \ X) (X ∩ Y) := by rw [inter_comm]; exact disjoint_sdiff_inter Y X
  have h1 : signMonomial X g = signMonomial (X \ Y) g * signMonomial (X ∩ Y) g := by
    conv_lhs => rw [hX]
    exact prod_union d1
  have h2 : signMonomial Y g = signMonomial (Y \ X) g * signMonomial (X ∩ Y) g := by
    conv_lhs => rw [hY]
    exact prod_union d2
  have h3 : signMonomial (X ∆ Y) g = signMonomial (X \ Y) g * signMonomial (Y \ X) g :=
    prod_union (disjoint_sdiff_sdiff)
  have h4 : signMonomial (X ∩ Y) g * signMonomial (X ∩ Y) g = 1 := by
    rw [signMonomial, ← prod_mul_distrib]
    exact prod_eq_one fun e _ ↦ h e
  rw [h1, h2, h3]
  linear_combination signMonomial (X \ Y) g * signMonomial (Y \ X) g * h4

/-- Flipping the sign `e` multiplies `χ_X` by `-1` exactly when `e ∈ X`. -/
theorem signMonomial_mulSingle (X : Finset E) (e : E) :
    signMonomial X (Pi.mulSingle e (-1)) = if e ∈ X then -1 else 1 := by
  have h : ∀ e', (((Pi.mulSingle e (-1) : E → ℤˣ) e' : ℤ) : ℂ) = if e' = e then -1 else 1 :=
    fun e' ↦ by by_cases h : e' = e <;> simp [h]
  simp only [signMonomial, h, prod_ite_eq']

omit [DecidableEq E] in
@[simp]
theorem norm_signMonomial (X : Finset E) (g : E → ℤˣ) : ‖signMonomial X g‖ = 1 := by
  rw [signMonomial, norm_prod]
  exact prod_eq_one fun e _ ↦ by rcases Int.units_eq_one_or (g e) with h | h <;> simp [h]

variable [Fintype E]

omit [DecidableEq E] in
/-- Orthogonality of the monomials in the subset. -/
theorem sum_signMonomial_mul (g h : E → ℤˣ) :
    ∑ X : Finset E, signMonomial X g * signMonomial X h =
      if g = h then 2 ^ Fintype.card E else 0 := by
  have h1 : ∑ X : Finset E, signMonomial X g * signMonomial X h =
      ∏ e, (1 + ((g e : ℤ) : ℂ) * ((h e : ℤ) : ℂ)) := by
    rw [prod_one_add, ← powerset_univ]
    exact sum_congr rfl fun X _ ↦ by rw [signMonomial, signMonomial, prod_mul_distrib]
  rw [h1]
  split_ifs with hgh
  · subst hgh
    rw [prod_congr rfl (g := fun _ ↦ (2 : ℂ)) fun e _ ↦ by
      rcases Int.units_eq_one_or (g e) with h | h <;> simp [h] <;> norm_num, prod_const, card_univ]
  · obtain ⟨e, he⟩ := Function.ne_iff.mp hgh
    refine prod_eq_zero (mem_univ e) ?_
    rcases Int.units_eq_one_or (g e) with h1 | h1 <;>
      rcases Int.units_eq_one_or (h e) with h2 | h2 <;> simp_all

/-- Orthogonality of the monomials in the configuration. -/
theorem sum_config_signMonomial_mul (X Y : Finset E) :
    ∑ g : E → ℤˣ, signMonomial X g * signMonomial Y g =
      if X = Y then 2 ^ Fintype.card E else 0 := by
  split_ifs with hXY
  · subst hXY
    simp_rw [signMonomial_mul]
    simp [Fintype.card_units_int]
  · obtain ⟨e, he⟩ : (X ∆ Y).Nonempty := by
      rw [nonempty_iff_ne_empty]
      exact fun h ↦ hXY (symmDiff_eq_bot.mp h)
    simp_rw [signMonomial_mul]
    have h := Equiv.sum_comp (Equiv.mulRight (Pi.mulSingle e (-1) : E → ℤˣ))
      (signMonomial (X ∆ Y))
    simp_rw [Equiv.coe_mulRight, signMonomial_mul_config, signMonomial_mulSingle, ite_eq_left he,
      mul_neg, mul_one, sum_neg_distrib] at h
    linear_combination (-1 / 2 : ℂ) * h

/-- **The Fourier coefficients** `F̂(X) = 2^{-|E|} Σ_g χ_X(g) F(g)` of a function of signs. -/
def signCoeff : ((E → ℤˣ) → ℂ) →ₗ[ℂ] Finset E → ℂ where
  toFun F X := ((2 : ℂ) ^ Fintype.card E)⁻¹ * ∑ g, signMonomial X g * F g
  map_add' F G := by
    funext X
    simp [mul_add, sum_add_distrib]
  map_smul' c F := by
    funext X
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring

theorem signCoeff_apply (F : (E → ℤˣ) → ℂ) (X : Finset E) :
    signCoeff F X = ((2 : ℂ) ^ Fintype.card E)⁻¹ * ∑ g, signMonomial X g * F g :=
  rfl

/-- **Fourier inversion**: `F = Σ_X F̂(X) χ_X`. -/
theorem sum_signCoeff_mul_signMonomial (F : (E → ℤˣ) → ℂ) (g : E → ℤˣ) :
    ∑ X, signCoeff F X * signMonomial X g = F g := by
  simp_rw [signCoeff_apply, mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  have h : ∀ h : E → ℤˣ, ∑ X : Finset E, signMonomial X h * F h * signMonomial X g =
      if h = g then 2 ^ Fintype.card E * F h else 0 := fun h ↦ by
    rw [sum_congr rfl fun X _ ↦ show _ = signMonomial X h * signMonomial X g * F h by ring,
      ← sum_mul, sum_signMonomial_mul]
    split_ifs <;> simp
  simp_rw [h]
  rw [sum_ite_eq' univ g, ite_eq_left (mem_univ g),
    inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]

/-- The coefficients of `Σ_X a(X) χ_X` are the `a(X)`. -/
theorem signCoeff_sum (a : Finset E → ℂ) :
    signCoeff (fun g ↦ ∑ X, a X * signMonomial X g) = a := by
  funext Y
  simp_rw [signCoeff_apply, mul_sum]
  rw [sum_comm]
  have h : ∀ X, ∑ g : E → ℤˣ, ((2 : ℂ) ^ Fintype.card E)⁻¹ * (signMonomial Y g *
      (a X * signMonomial X g)) = if Y = X then a X else 0 := fun X ↦ by
    rw [sum_congr rfl fun g _ ↦ show _ = ((2 : ℂ) ^ Fintype.card E)⁻¹ * a X *
      (signMonomial Y g * signMonomial X g) by ring, ← mul_sum, sum_config_signMonomial_mul]
    split_ifs
    · field_simp
    · simp
  simp_rw [h]
  simp

/-- Two functions with the same coefficients are equal. -/
theorem signCoeff_injective : Function.Injective (signCoeff (E := E)) := fun F G h ↦
  funext fun g ↦ by
    rw [← sum_signCoeff_mul_signMonomial F, h, sum_signCoeff_mul_signMonomial]

/-- A constant function has only the coefficient of the empty subset. -/
theorem signCoeff_const (c : ℂ) (X : Finset E) :
    signCoeff (fun _ : E → ℤˣ ↦ c) X = if X = ∅ then c else 0 := by
  have h := signCoeff_sum (E := E) fun X ↦ if X = ∅ then c else 0
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true, signMonomial_empty, mul_one] at h
  exact congrFun h X

/-- A function whose coefficients vanish on nonempty subsets is constant. -/
theorem eq_const_of_signCoeff_eq_zero {F : (E → ℤˣ) → ℂ}
    (h : ∀ X, X ≠ ∅ → signCoeff F X = 0) (g : E → ℤˣ) : F g = signCoeff F ∅ := by
  rw [← sum_signCoeff_mul_signMonomial F g, sum_eq_single ∅ (fun X _ hX ↦ by rw [h X hX, zero_mul])
    fun h ↦ (h (mem_univ _)).elim, signMonomial_empty, mul_one]

/-- The coefficients of a product are the convolution of the coefficients over the subsets with
the symmetric difference. -/
theorem signCoeff_mul (F G : (E → ℤˣ) → ℂ) (X : Finset E) :
    signCoeff (F * G) X = ∑ Y, signCoeff F Y * signCoeff G (Y ∆ X) := by
  have h : F * G = fun g ↦ ∑ X, (∑ Y, signCoeff F Y * signCoeff G (Y ∆ X)) * signMonomial X g := by
    funext g
    simp_rw [sum_mul]
    rw [sum_comm, Pi.mul_apply]
    conv_lhs => rw [← sum_signCoeff_mul_signMonomial F g, sum_mul]
    refine sum_congr rfl fun Y _ ↦ ?_
    rw [← sum_signCoeff_mul_signMonomial G g, mul_sum]
    refine Fintype.sum_equiv ((symmDiff_right_involutive Y).toPerm) _ _ fun Z ↦ ?_
    simp only [Function.Involutive.coe_toPerm, symmDiff_symmDiff_cancel_left]
    rw [← signMonomial_mul]
    ring
  rw [h, signCoeff_sum]

/-- Translating a function by `h` multiplies its coefficients by `χ_X(h)`. -/
theorem signCoeff_translate (F : (E → ℤˣ) → ℂ) (h : E → ℤˣ) (X : Finset E) :
    signCoeff (fun g ↦ F (g * h)) X = signMonomial X h * signCoeff F X := by
  have h1 : (fun g ↦ F (g * h)) = fun g ↦ ∑ X, signMonomial X h * signCoeff F X *
      signMonomial X g := by
    funext g
    rw [← sum_signCoeff_mul_signMonomial F]
    exact sum_congr rfl fun X _ ↦ by rw [signMonomial_mul_config]; ring
  rw [h1, signCoeff_sum]

/-- A function invariant under the translation by `h` has coefficients only on the subsets with
`χ_X(h) = 1`. -/
theorem signMonomial_eq_one_of_signCoeff_ne_zero {F : (E → ℤˣ) → ℂ} {h : E → ℤˣ}
    (hF : ∀ g, F (g * h) = F g) {X : Finset E} (hX : signCoeff F X ≠ 0) :
    signMonomial X h = 1 := by
  have h1 := signCoeff_translate F h X
  simp_rw [hF] at h1
  exact mul_right_cancel₀ hX (h1.symm.trans (one_mul _).symm)

/-- The coefficients of the difference `F(g with e flipped) - F(g)`. -/
theorem signCoeff_flip_sub (F : (E → ℤˣ) → ℂ) (e : E) (X : Finset E) :
    signCoeff (fun g ↦ F (g * Pi.mulSingle e (-1)) - F g) X =
      if e ∈ X then -2 * signCoeff F X else 0 := by
  have h := congrFun (map_sub signCoeff (fun g ↦ F (g * Pi.mulSingle e (-1))) F) X
  rw [Pi.sub_apply, signCoeff_translate, signMonomial_mulSingle] at h
  refine h.trans ?_
  split_ifs <;> ring

/-- **The seminorm** `Σ_{X ∈ S} |F̂(X)|` of a function of signs, for a family `S` of subsets. -/
def signNorm (S : Finset (Finset E)) (F : (E → ℤˣ) → ℂ) : ℝ :=
  ∑ X ∈ S, ‖signCoeff F X‖

variable (S : Finset (Finset E))

theorem signNorm_nonneg (F : (E → ℤˣ) → ℂ) : 0 ≤ signNorm S F :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

theorem signNorm_smul (c : ℂ) (F : (E → ℤˣ) → ℂ) : signNorm S (c • F) = ‖c‖ * signNorm S F := by
  simp [signNorm, mul_sum]

theorem signNorm_sum_le {ι : Type*} (s : Finset ι) (F : ι → (E → ℤˣ) → ℂ) :
    signNorm S (∑ i ∈ s, F i) ≤ ∑ i ∈ s, signNorm S (F i) := by
  simp only [signNorm, map_sum, Finset.sum_apply]
  rw [sum_comm]
  exact sum_le_sum fun X _ ↦ norm_sum_le _ _

theorem continuous_signCoeff_apply (X : Finset E) :
    Continuous fun F : (E → ℤˣ) → ℂ ↦ signCoeff F X := by
  simp only [signCoeff_apply]
  fun_prop

theorem continuous_signNorm : Continuous (signNorm S) := by
  unfold signNorm
  have := fun X ↦ continuous_signCoeff_apply (E := E) X
  fun_prop

/-- The seminorm of the sum of a series is at most the sum of a series of bounds. -/
theorem signNorm_le_of_hasSum {F : ℕ → (E → ℤˣ) → ℂ} {G : (E → ℤˣ) → ℂ} {b : ℕ → ℝ} {B : ℝ}
    (hF : HasSum F G) (hb : HasSum b B) (h : ∀ k, signNorm S (F k) ≤ b k) :
    signNorm S G ≤ B :=
  le_of_tendsto_of_tendsto' (((continuous_signNorm S).tendsto _).comp hF.tendsto_sum_nat)
    hb.tendsto_sum_nat fun _ ↦ (signNorm_sum_le S _ F).trans (sum_le_sum fun k _ ↦ h k)

/-- The sum of all coefficients is submultiplicative. -/
theorem signNorm_univ_mul_le (F G : (E → ℤˣ) → ℂ) :
    signNorm univ (F * G) ≤ signNorm univ F * signNorm univ G := by
  calc signNorm univ (F * G) ≤ ∑ X, ∑ Y, ‖signCoeff F Y‖ * ‖signCoeff G (Y ∆ X)‖ :=
        sum_le_sum fun X _ ↦ by
          rw [signCoeff_mul]
          exact (norm_sum_le _ _).trans (sum_le_sum fun Y _ ↦ (norm_mul _ _).le)
    _ = signNorm univ F * signNorm univ G := by
        rw [sum_comm, signNorm, sum_mul]
        refine sum_congr rfl fun Y _ ↦ ?_
        rw [← mul_sum]
        congr 1
        exact Fintype.sum_equiv ((symmDiff_right_involutive Y).toPerm) _ _ fun _ ↦ rfl

/-- **The Leibniz inequality** for the sum of the coefficients of the subsets containing `a`. -/
theorem signNorm_mem_mul_le (a : E) (F G : (E → ℤˣ) → ℂ) :
    signNorm {X | a ∈ X} (F * G) ≤
      signNorm {X | a ∈ X} F * signNorm univ G + signNorm univ F * signNorm {X | a ∈ X} G := by
  have hle : ∀ X Y : Finset E, (if a ∈ X then ‖signCoeff F Y‖ * ‖signCoeff G (Y ∆ X)‖ else 0) ≤
      (if a ∈ Y then ‖signCoeff F Y‖ else 0) * ‖signCoeff G (Y ∆ X)‖ +
        ‖signCoeff F Y‖ * (if a ∈ Y ∆ X then ‖signCoeff G (Y ∆ X)‖ else 0) := fun X Y ↦ by
    have h1 := norm_nonneg (signCoeff F Y)
    have h2 := norm_nonneg (signCoeff G (Y ∆ X))
    have h3 := mul_nonneg h1 h2
    by_cases hX : a ∈ X <;> by_cases hY : a ∈ Y <;> simp [hX, hY, mem_symmDiff, h3]
  calc signNorm {X | a ∈ X} (F * G)
      ≤ ∑ X, ∑ Y, if a ∈ X then ‖signCoeff F Y‖ * ‖signCoeff G (Y ∆ X)‖ else 0 := by
        rw [signNorm, sum_filter]
        refine sum_le_sum fun X _ ↦ ?_
        split_ifs
        · rw [signCoeff_mul]
          exact (norm_sum_le _ _).trans (sum_le_sum fun Y _ ↦ (norm_mul _ _).le)
        · simp
    _ ≤ ∑ X, ∑ Y, ((if a ∈ Y then ‖signCoeff F Y‖ else 0) * ‖signCoeff G (Y ∆ X)‖ +
        ‖signCoeff F Y‖ * (if a ∈ Y ∆ X then ‖signCoeff G (Y ∆ X)‖ else 0)) :=
        sum_le_sum fun X _ ↦ sum_le_sum fun Y _ ↦ hle X Y
    _ = _ := by
        rw [sum_comm]
        simp_rw [sum_add_distrib, ← mul_sum]
        have h1 : ∀ Y : Finset E, ∑ X, ‖signCoeff G (Y ∆ X)‖ = signNorm univ G := fun Y ↦
          Fintype.sum_equiv ((symmDiff_right_involutive Y).toPerm) _ _ fun _ ↦ rfl
        have h2 : ∀ Y : Finset E, ∑ X, (if a ∈ Y ∆ X then ‖signCoeff G (Y ∆ X)‖ else 0) =
            signNorm {X | a ∈ X} G := fun Y ↦ by
          rw [signNorm, sum_filter]
          exact Fintype.sum_equiv ((symmDiff_right_involutive Y).toPerm) _ _ fun _ ↦ rfl
        simp_rw [h1, h2, ← sum_mul]
        rw [← sum_filter]
        rfl

theorem signNorm_univ_pow_le (F : (E → ℤˣ) → ℂ) (k : ℕ) :
    signNorm univ (F ^ k) ≤ signNorm univ F ^ k := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, signNorm, show (1 : (E → ℤˣ) → ℂ) = fun _ ↦ 1 from rfl]
    simp_rw [signCoeff_const]
    rw [sum_eq_single ∅ (fun X _ hX ↦ by simp [hX]) fun h ↦ (h (mem_univ _)).elim]
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (signNorm_univ_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (signNorm_nonneg _ _))

theorem signNorm_mem_pow_succ_le (a : E) (F : (E → ℤˣ) → ℂ) (k : ℕ) :
    signNorm {X | a ∈ X} (F ^ (k + 1)) ≤
      (k + 1) * (signNorm {X | a ∈ X} F * signNorm univ F ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ F (k + 1)]
    refine (signNorm_mem_mul_le a _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_right ih (signNorm_nonneg univ F)
    have h2 := mul_le_mul_of_nonneg_right (signNorm_univ_pow_le F (k + 1))
      (signNorm_nonneg {X | a ∈ X} F)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    push_cast
    ring

omit [DecidableEq E] [Fintype E] in
/-- The exponential series of a function of signs. -/
theorem hasSum_signExp (F : (E → ℤˣ) → ℂ) :
    HasSum (fun k : ℕ ↦ ((k ! : ℂ)⁻¹) • F ^ k) fun g ↦ Complex.exp (F g) := by
  rw [Pi.hasSum]
  intro g
  have h := NormedSpace.expSeries_div_hasSum_exp (F g)
  rw [← Complex.exp_eq_exp_ℂ] at h
  refine h.congr_fun fun k ↦ ?_
  simp [div_eq_inv_mul]

theorem hasSum_real_exp (x : ℝ) : HasSum (fun k : ℕ ↦ (k ! : ℝ)⁻¹ * x ^ k) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at h
  exact h.congr_fun fun k ↦ by rw [div_eq_inv_mul]

/-- **The exponential minus one**: `‖e^F - 1‖ ≤ e^{‖F‖} - 1` in the sum of all coefficients. -/
theorem signNorm_univ_exp_sub_one_le (F : (E → ℤˣ) → ℂ) :
    signNorm univ (fun g ↦ Complex.exp (F g) - 1) ≤ Real.exp (signNorm univ F) - 1 := by
  have h1 := (hasSum_nat_add_iff' 1).mpr (hasSum_signExp F)
  have h2 := (hasSum_nat_add_iff' 1).mpr (hasSum_real_exp (signNorm univ F))
  simp only [sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero,
    mul_one] at h1 h2
  refine signNorm_le_of_hasSum univ h1 h2 fun k ↦ ?_
  rw [signNorm_smul, norm_inv, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (signNorm_univ_pow_le F _) (by positivity)

/-- **The exponential minus its linear part**, in the sum of the coefficients of the subsets
containing `a`. -/
theorem signNorm_mem_exp_sub_le (a : E) (F : (E → ℤˣ) → ℂ) :
    signNorm {X | a ∈ X} (fun g ↦ Complex.exp (F g) - 1 - F g) ≤
      signNorm {X | a ∈ X} F * (Real.exp (signNorm univ F) - 1) := by
  have h1 := (hasSum_nat_add_iff' 2).mpr (hasSum_signExp F)
  have h2 := ((hasSum_nat_add_iff' 1).mpr (hasSum_real_exp (signNorm univ F))).mul_left
    (signNorm {X | a ∈ X} F)
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, pow_zero, pow_one, mul_one] at h1 h2
  have h3 : (fun g ↦ Complex.exp (F g) - 1 - F g) = (fun g ↦ Complex.exp (F g)) - (1 + F) := by
    funext g
    simp [sub_sub]
  rw [h3]
  refine signNorm_le_of_hasSum _ h1 h2 fun k ↦ ?_
  rw [signNorm_smul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (signNorm_mem_pow_succ_le a F (k + 1))
    (by positivity)).trans (le_of_eq ?_)
  have h4 : ((k + 1) ! : ℝ) ≠ 0 := by positivity
  rw [show k + 2 = (k + 1) + 1 from rfl, Nat.factorial_succ]
  push_cast
  field_simp

end ManyBody

end
