/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.DualWeights.ScalarBaryons

/-!
# Scalar QCD at strong coupling: a negative weight for four or more flavors

This file continues `LGTLean/Models/DualWeights/ScalarBaryons.lean`, on the conjecture of F. Bruckmann and
J. Wellnhofer, arXiv:1710.08243, that all weights are positive for `N_f > 3` when the exponents
depend on the flavors (abstract, and TeX line 243). It includes the mesons `X = tr (J† J)` and all
factors of the weight (`resolvedWeight`, TeX lines 87–125).

* `resolvedWeight_ring_neg`: for `N_f ≥ 4`, every mass and every chemical potential the following
  configuration on a `3 × 3` block of sites has a negative weight. A baryon runs around the eight
  outer sites, and three mesons connect the center with three of them. The baryon has the flavors
  `123`, then `124`, then `134`, then `123` again.
* `resolvedWeight_plaquette_neg`: the plaquette of `weight_plaquette_neg` with all factors, for
  `N_f ≥ 5`.

**Proof.** The integral of `d_{pqf} d_{pqg}^* (φ^f† φ^g)` over the fields of a site is positive: the
average over changes of sign of the components of `φ^f` and `φ^g` turns the integrand into a sum of
squares. The three changes of flavor of the baryon are of this form with the signs `+, +, -` from
the order of the flavors in `d`.

**Scope restriction (configurations):** the definition covers configurations with the exponents of
`Y` and `Z` equal to zero. Only the sites of the block are included; any other site of a lattice
gives a positive factor. The weight for flavor-summed exponents is not treated.
See `docs/paper-gaps/bw17_scalar_qcd_flavor_exponents.tex`.
-/

open MeasureTheory Complex ComplexConjugate

namespace LGT.ScalarBaryons

variable {F : Type*} [Fintype F]

/-! ### Integrals of polynomials at a site -/

/-- `1 + ∑ |φ|²`. -/
noncomputable def size (φ : Field F) : ℝ := 1 + ∑ f, ∑ a, ‖φ f a‖ ^ 2

theorem one_le_size (φ : Field F) : 1 ≤ size φ := by
  unfold size
  have : 0 ≤ ∑ f, ∑ a, ‖φ f a‖ ^ 2 := by positivity
  linarith

theorem norm_le_size (φ : Field F) (f : F) (a : Fin 3) : ‖φ f a‖ ≤ size φ := by
  have h1 : ‖φ f a‖ ^ 2 ≤ ∑ f, ∑ a, ‖φ f a‖ ^ 2 :=
    (Finset.single_le_sum (f := fun a ↦ ‖φ f a‖ ^ 2) (fun _ _ ↦ by positivity)
      (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun f ↦ ∑ a, ‖φ f a‖ ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ f))
  unfold size
  nlinarith [sq_nonneg (‖φ f a‖ - 1)]

theorem integrable_of_le {κ : ℝ} (hκ : 0 < κ) {P : Field F → ℂ} (hP : Continuous P) (B : ℝ)
    (hB : ∀ φ, ‖P φ‖ ≤ B * size φ ^ 12) : Integrable fun φ ↦ (gauss κ φ : ℂ) * P φ := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → (1 + s) ^ 12 ≤ C * Real.exp (κ / 2 * s) := by
    refine ⟨Nat.factorial 12 / (κ / 2) ^ 12 * Real.exp (κ / 2), fun s hs ↦ ?_⟩
    have h := Real.pow_div_factorial_le_exp (κ / 2 * (1 + s)) (by positivity) 12
    rw [mul_pow, div_le_iff₀ (by positivity)] at h
    rw [mul_assoc, ← Real.exp_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
      show κ / 2 + κ / 2 * s = κ / 2 * (1 + s) by ring]
    linarith
  have hB0 : 0 ≤ B := by
    have := (norm_nonneg _).trans (hB 0)
    have h1 := one_le_size (0 : Field F)
    exact nonneg_of_mul_nonneg_left this (by positivity)
  refine ((integrable_gauss (F := F) (half_pos hκ)).const_mul (B * C)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun φ ↦ ?_)
  have hs : 0 ≤ ∑ f, ∑ a, ‖φ f a‖ ^ 2 := by positivity
  have h1 := hB φ
  have h3 := hC _ hs
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ gauss κ φ from (Real.exp_pos _).le)]
  unfold gauss
  unfold size at h1
  generalize ∑ f, ∑ a, ‖φ f a‖ ^ 2 = s at *
  calc Real.exp (-κ * s) * ‖P φ‖ ≤ Real.exp (-κ * s) * (B * (C * Real.exp (κ / 2 * s))) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = B * C * (Real.exp (-κ * s) * Real.exp (κ / 2 * s)) := by ring
    _ = B * C * Real.exp (-(κ / 2) * s) := by rw [← Real.exp_add]; ring_nf

/-- The integral of a nonnegative continuous function that is positive somewhere. -/
theorem integral_gauss_pos {κ : ℝ} {R : Field F → ℝ} (hR : Continuous R) (h0 : ∀ φ, 0 ≤ R φ)
    (hint : Integrable fun φ ↦ (gauss κ φ : ℂ) * (R φ : ℂ)) (φ₀ : Field F) (h1 : R φ₀ ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∫ φ, (gauss κ φ : ℂ) * (R φ : ℂ) = D := by
  have : (volume : Measure (Fin 3 → ℂ)).IsOpenPosMeasure := inferInstance
  have : (volume : Measure (Field F)).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  have hint' : Integrable fun φ ↦ gauss κ φ * R φ := by
    refine hint.re.congr (Filter.Eventually.of_forall fun φ ↦ ?_)
    simp [← Complex.ofReal_mul]
  refine ⟨∫ φ, gauss κ φ * R φ, ?_, ?_⟩
  · refine (integral_pos_iff_support_of_nonneg
      (fun φ ↦ mul_nonneg (Real.exp_pos _).le (h0 φ)) hint').mpr ?_
    have hc : Continuous fun φ ↦ gauss κ φ * R φ := by fun_prop
    exact hc.isOpen_support.measure_pos _ ⟨φ₀, mul_ne_zero (Real.exp_pos _).ne' h1⟩
  · rw [← integral_complex_ofReal]
    simp

variable [DecidableEq F]

/-- The change of the sign of one component of the field. -/
def flip (f : F) (c : Fin 3) (φ : Field F) : Field F :=
  fun f' a ↦ if f' = f ∧ a = c then -φ f' a else φ f' a

omit [Fintype F] in
theorem norm_flip (f : F) (c : Fin 3) (φ : Field F) (f' : F) (a : Fin 3) :
    ‖flip f c φ f' a‖ = ‖φ f' a‖ := by
  unfold flip
  split_ifs <;> simp

theorem integral_flip (κ : ℝ) (P : Field F → ℂ) (f : F) (c : Fin 3) :
    ∫ φ, (gauss κ φ : ℂ) * P (flip f c φ) = ∫ φ, (gauss κ φ : ℂ) * P φ := by
  let e (f' : F) (a : Fin 3) : ℂ ≃ᵐ ℂ :=
    if f' = f ∧ a = c then MeasurableEquiv.neg ℂ else MeasurableEquiv.refl ℂ
  have he (f' : F) (a : Fin 3) : MeasurePreserving (e f' a) := by
    simp only [e]
    split_ifs
    · exact Measure.measurePreserving_neg _
    · exact MeasurePreserving.id _
  have h := (volume_preserving_pi fun f' ↦ volume_preserving_pi fun a ↦ he f' a)
  have hemb : MeasurableEmbedding fun (φ : Field F) f' a ↦ e f' a (φ f' a) :=
    (MeasurableEquiv.piCongrRight fun f' ↦ MeasurableEquiv.piCongrRight fun a ↦
      e f' a).measurableEmbedding
  rw [← h.integral_comp hemb fun φ ↦ (gauss κ φ : ℂ) * P φ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
  have h1 : (fun f' a ↦ e f' a (φ f' a)) = flip f c φ := by
    funext f' a
    simp only [e, flip]
    split_ifs <;> rfl
  have h2 : gauss κ (flip f c φ) = gauss κ φ := by simp only [gauss, norm_flip]
  simp only [h1, h2]

omit [Fintype F] in
theorem continuous_flip (f : F) (c : Fin 3) : Continuous (flip f c) := by
  refine continuous_pi fun f' ↦ continuous_pi fun a ↦ ?_
  simp only [flip]
  split_ifs <;> fun_prop

theorem size_flip (f : F) (c : Fin 3) (φ : Field F) : size (flip f c φ) = size φ := by
  simp only [size, norm_flip]

/-- The average over four choices of signs of the field of the flavor `f`. -/
noncomputable def average (f : F) (P : Field F → ℂ) (φ : Field F) : ℂ :=
  (P φ + P (flip f 0 φ) + P (flip f 1 φ) + P (flip f 2 φ)) / 4

omit [DecidableEq F] in
theorem integral_add_four {a b c d : Field F → ℂ} (ha : Integrable a) (hb : Integrable b)
    (hc : Integrable c) (hd : Integrable d) :
    ∫ φ, (a φ + b φ + c φ + d φ) =
      (∫ φ, a φ) + (∫ φ, b φ) + (∫ φ, c φ) + ∫ φ, d φ := by
  have h1 := integral_add ((ha.add hb).add hc) hd
  have h2 := integral_add (ha.add hb) hc
  have h3 := integral_add ha hb
  simp only [Pi.add_apply] at h1 h2 h3
  rw [h1, h2, h3]

theorem integral_average {κ : ℝ} (hκ : 0 < κ) {P : Field F → ℂ} (hP : Continuous P) (B : ℝ)
    (hB : ∀ φ, ‖P φ‖ ≤ B * size φ ^ 12) (f : F) :
    ∫ φ, (gauss κ φ : ℂ) * average f P φ = ∫ φ, (gauss κ φ : ℂ) * P φ := by
  have h (c : Fin 3) : Integrable fun φ ↦ (gauss κ φ : ℂ) * P (flip f c φ) :=
    integrable_of_le hκ (hP.comp (continuous_flip f c)) B fun φ ↦ by
      simpa only [size_flip] using hB (flip f c φ)
  have h0 := integrable_of_le hκ hP B hB
  have e : (fun φ ↦ (gauss κ φ : ℂ) * average f P φ) = fun φ ↦ (1 / 4 : ℂ) *
      ((gauss κ φ : ℂ) * P φ + (gauss κ φ : ℂ) * P (flip f 0 φ) + (gauss κ φ : ℂ) * P (flip f 1 φ) +
        (gauss κ φ : ℂ) * P (flip f 2 φ)) := by
    funext φ; unfold average; ring
  rw [e, integral_const_mul, integral_add_four h0 (h 0) (h 1) (h 2), integral_flip, integral_flip,
    integral_flip]
  ring

theorem average_le {P : Field F → ℂ} {B : ℝ} (hB : ∀ φ, ‖P φ‖ ≤ B * size φ ^ 12) (f : F)
    (φ : Field F) : ‖average f P φ‖ ≤ B * size φ ^ 12 := by
  have h (c : Fin 3) : ‖P (flip f c φ)‖ ≤ B * size φ ^ 12 := by
    simpa only [size_flip] using hB (flip f c φ)
  have e1 := norm_add_le (P φ + P (flip f 0 φ) + P (flip f 1 φ)) (P (flip f 2 φ))
  have e2 := norm_add_le (P φ + P (flip f 0 φ)) (P (flip f 1 φ))
  have e3 := norm_add_le (P φ) (P (flip f 0 φ))
  rw [average, norm_div, Complex.norm_ofNat, div_le_iff₀ (by norm_num)]
  linarith [h 0, h 1, h 2, hB φ]

omit [Fintype F] in
theorem continuous_average {P : Field F → ℂ} (hP : Continuous P) (f : F) :
    Continuous (average f P) := by
  have h (c : Fin 3) := hP.comp (continuous_flip f c)
  unfold average
  exact (((hP.add (h 0)).add (h 1)).add (h 2)).div_const _

/-- An integral is positive if two averages turn the integrand into a nonnegative function. -/
theorem integral_pos_of_average {κ : ℝ} (hκ : 0 < κ) {P : Field F → ℂ} (hP : Continuous P) (B : ℝ)
    (hB : ∀ φ, ‖P φ‖ ≤ B * size φ ^ 12) (f g : F) {R : Field F → ℝ} (hR : Continuous R)
    (h0 : ∀ φ, 0 ≤ R φ) (h : ∀ φ, average g (average f P) φ = R φ) (φ₀ : Field F)
    (h1 : R φ₀ ≠ 0) : ∃ D : ℝ, 0 < D ∧ ∫ φ, (gauss κ φ : ℂ) * P φ = D := by
  have e : ∫ φ, (gauss κ φ : ℂ) * P φ = ∫ φ, (gauss κ φ : ℂ) * (R φ : ℂ) := by
    rw [← integral_average hκ hP B hB f, ← integral_average hκ (continuous_average hP f) B
      (average_le hB f) g]
    simp only [h]
  rw [e]
  refine integral_gauss_pos hR h0 ?_ φ₀ h1
  simp only [← h]
  exact integrable_of_le hκ (continuous_average (continuous_average hP f) g) B
    (average_le (average_le hB f) g)

/-! ### Baryons that change their flavor -/

/-- The bilinear `φ^f† φ^g`. -/
noncomputable def meson (f g : F) (φ : Field F) : ℂ :=
  conj (φ f 0) * φ g 0 + conj (φ f 1) * φ g 1 + conj (φ f 2) * φ g 2

omit [Fintype F] [DecidableEq F] in
@[fun_prop]
theorem continuous_meson (f g : F) : Continuous (meson f g) := by
  unfold meson; fun_prop

omit [DecidableEq F] in
theorem norm_meson_le (f g : F) (φ : Field F) : ‖meson f g φ‖ ≤ 3 * size φ ^ 2 := by
  have h (a : Fin 3) : ‖conj (φ f a) * φ g a‖ ≤ size φ ^ 2 := by
    rw [norm_mul, RCLike.norm_conj, pow_two]
    have := one_le_size φ
    gcongr <;> exact norm_le_size _ _ _
  have e1 := norm_add_le (conj (φ f 0) * φ g 0 + conj (φ f 1) * φ g 1) (conj (φ f 2) * φ g 2)
  have e2 := norm_add_le (conj (φ f 0) * φ g 0) (conj (φ f 1) * φ g 1)
  unfold meson
  linarith [h 0, h 1, h 2]

omit [DecidableEq F] in
theorem norm_baryon_le' (f g h : F) (φ : Field F) : ‖baryon f g h φ‖ ≤ 6 * size φ ^ 3 :=
  norm_baryon_le f g h φ

/-- **The change of a flavor has a positive amplitude**: the integral of
`d_{pqf} d_{pqg}^* (φ^f† φ^g)` is positive if the four flavors are different. -/
theorem change_pos {κ : ℝ} (hκ : 0 < κ) {p q f g : F} (hpq : p ≠ q) (hpf : p ≠ f) (hpg : p ≠ g)
    (hqf : q ≠ f) (hqg : q ≠ g) (hfg : f ≠ g) : ∃ D : ℝ, 0 < D ∧
      ∫ φ, (gauss κ φ : ℂ) * (baryon p q f φ * conj (baryon p q g φ) * meson f g φ) = D := by
  let C (a b : Fin 3) (φ : Field F) : ℂ := φ p a * φ q b - φ p b * φ q a
  refine integral_pos_of_average hκ (by fun_prop) 108 (fun φ ↦ ?_) f g
    (R := fun φ ↦ ‖C 1 2 φ‖ ^ 2 * ‖φ f 0‖ ^ 2 * ‖φ g 0‖ ^ 2 +
      ‖C 2 0 φ‖ ^ 2 * ‖φ f 1‖ ^ 2 * ‖φ g 1‖ ^ 2 + ‖C 0 1 φ‖ ^ 2 * ‖φ f 2‖ ^ 2 * ‖φ g 2‖ ^ 2)
    (by simp only [C]; fun_prop) (fun φ ↦ by positivity) (fun φ ↦ ?_)
    (fun f' a ↦ if f' = p ∧ a = 0 ∨ f' = q ∧ a = 1 ∨ (f' = f ∨ f' = g) ∧ a = 2 then 1 else 0) ?_
  · rw [norm_mul, norm_mul, RCLike.norm_conj]
    have h1 := one_le_size φ
    calc _ ≤ (6 * size φ ^ 3) * (6 * size φ ^ 3) * (3 * size φ ^ 2) := by
          gcongr
          exacts [norm_baryon_le' _ _ _ _, norm_baryon_le' _ _ _ _, norm_meson_le _ _ _]
      _ = 108 * size φ ^ 8 := by ring
      _ ≤ 108 * size φ ^ 12 := by gcongr; norm_num
  · have hb (h : F) (φ : Field F) : baryon p q h φ =
        C 1 2 φ * φ h 0 + C 2 0 φ * φ h 1 + C 0 1 φ * φ h 2 := by
      rw [baryon_eq]; ring
    have hC (a b c : Fin 3) (h : F) (h1 : p ≠ h) (h2 : q ≠ h) (φ : Field F) :
        C a b (flip h c φ) = C a b φ := by simp [C, flip, h1, h2]
    simp only [average, hb, hC _ _ _ _ hpf hqf, hC _ _ _ _ hpg hqg, meson, map_add, map_mul]
    generalize C 1 2 φ = x
    generalize C 2 0 φ = y
    generalize C 0 1 φ = z
    simp only [flip, hfg, hfg.symm, true_and, false_and, ite_true, ite_false, Fin.isValue,
      Fin.reduceEq, map_neg]
    push_cast
    simp only [← Complex.mul_conj']
    ring
  · simp [C, hpq, hpq.symm, hpf, hpf.symm, hpg, hpg.symm, hqf, hqf.symm, hqg, hqg.symm]

/-- The integral at a site where three mesons meet and no baryon passes. -/
theorem center_pos {κ : ℝ} (hκ : 0 < κ) {f g h : F} (hfg : f ≠ g) (hfh : f ≠ h) (hgh : g ≠ h) :
    ∃ D : ℝ, 0 < D ∧
      ∫ φ, (gauss κ φ : ℂ) * (meson f g φ * meson g h φ * meson h f φ) = D := by
  refine integral_pos_of_average hκ (by fun_prop) 27 (fun φ ↦ ?_) f g
    (R := fun φ ↦ ‖φ f 0‖ ^ 2 * ‖φ g 0‖ ^ 2 * ‖φ h 0‖ ^ 2 +
      ‖φ f 1‖ ^ 2 * ‖φ g 1‖ ^ 2 * ‖φ h 1‖ ^ 2 + ‖φ f 2‖ ^ 2 * ‖φ g 2‖ ^ 2 * ‖φ h 2‖ ^ 2)
    (by fun_prop) (fun φ ↦ by positivity) (fun φ ↦ ?_) (fun _ _ ↦ 1) (by norm_num)
  · rw [norm_mul, norm_mul]
    have h1 := one_le_size φ
    calc _ ≤ (3 * size φ ^ 2) * (3 * size φ ^ 2) * (3 * size φ ^ 2) := by
          gcongr <;> exact norm_meson_le _ _ _
      _ = 27 * size φ ^ 6 := by ring
      _ ≤ 27 * size φ ^ 12 := by gcongr; norm_num
  · simp only [average, meson, flip, hfg, hfg.symm, hfh.symm, hgh.symm, true_and, false_and,
      ite_true, ite_false, Fin.isValue, Fin.reduceEq, map_neg]
    push_cast
    simp only [← Complex.mul_conj']
    ring

/-- The integral at a site through which a baryon passes without a change of flavor. -/
theorem baryon_pos {κ : ℝ} (hκ : 0 < κ) {p q f : F} (hpq : p ≠ q) (hpf : p ≠ f) (hqf : q ≠ f) :
    ∃ D : ℝ, 0 < D ∧
      ∫ φ, (gauss κ φ : ℂ) * (baryon p q f φ * conj (baryon p q f φ)) = D := by
  have e (φ : Field F) : baryon p q f φ * conj (baryon p q f φ) =
      ((‖baryon p q f φ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']; push_cast; rfl
  simp only [e]
  refine integral_gauss_pos (by fun_prop) (fun φ ↦ by positivity) ?_
    (fun f' a ↦ if f' = p ∧ a = 0 ∨ f' = q ∧ a = 1 ∨ f' = f ∧ a = 2 then 1 else 0) ?_
  · refine integrable_of_le hκ (by fun_prop) 36 fun φ ↦ ?_
    have h1 := one_le_size φ
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc _ ≤ (6 * size φ ^ 3) ^ 2 := by gcongr; exact norm_baryon_le' _ _ _ _
      _ = 36 * size φ ^ 6 := by ring
      _ ≤ 36 * size φ ^ 12 := by gcongr; norm_num
  · simp [baryon_eq, hpq, hpq.symm, hpf, hpf.symm, hqf, hqf.symm]

/-! ### The weight with mesons and all factors -/

/-- A term `(φ^f(x)† φ^g(x)) (φ^g(y)† φ^f(y))` of `X = tr (J† J)` on the link between `x` and `y`.
-/
structure MesonLink (V F : Type*) where
  /-- The first site. -/
  x : V
  /-- The second site. -/
  y : V
  /-- The first flavor. -/
  f : F
  /-- The second flavor. -/
  g : F

section Weight

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq F] [DecidableEq V] in
/-- The integral over the scalar fields for given baryon hops and meson terms. -/
noncomputable def fieldIntegral (κ : ℝ) (l : List (Hop V F)) (m : List (MesonLink V F)) : ℂ :=
  ∫ φ : V → Field F, (∏ x, (gauss κ (φ x) : ℂ)) *
    ((l.map fun e ↦ baryon e.f e.g e.h (φ e.target) *
        conj (baryon e.f e.g e.h (φ e.source))).prod *
      (m.map fun e ↦ meson e.f e.g (φ e.x) * meson e.g e.f (φ e.y)).prod)

/-- The number of baryons that hop from `x` to `y`. -/
def hopCount (l : List (Hop V F)) (x y : V) : ℕ :=
  l.countP fun e ↦ e.source = x ∧ e.target = y

/-- The number of meson terms on the link between `x` and `y`. -/
def mesonCount (m : List (MesonLink V F)) (x y : V) : ℕ :=
  m.countP fun e ↦ e.x = x ∧ e.y = y ∨ e.x = y ∧ e.y = x

/-- The factor `2 α^{3 (n - n̄)} / (g₁! g₂!)` of a link with `n` and `n̄` baryon hops and `j` meson
terms, where `α = exp a`, `g₁ = n + n̄ + 1` and `g₂ = j + n + n̄ + 2`; the exponents `k, l` of
`Y, Z` are zero. -/
noncomputable def linkFactor (a : ℝ) (j n n' : ℕ) : ℝ :=
  2 * Real.exp (3 * a * (n - n')) / ((n + n' + 1).factorial * (j + n + n' + 2).factorial)

open scoped Classical in
/-- **The flavor-resolved weight** of arXiv:1710.08243 for configurations with baryons and mesons
`X`. The oriented links of the lattice are the list `L`, and `a` is `μ` on the links in the
direction of time and `0` on the others. The factorials of the exponents `j, n, n̄` are replaced by
those of the flavor-dependent exponents, by the multinomial expansion. Terms with equal flavors on
the same link have to be written in the same way in the lists. -/
noncomputable def resolvedWeight (κ : ℝ) (a : V × V → ℝ) (L : List (V × V)) (l : List (Hop V F))
    (m : List (MesonLink V F)) : ℂ :=
  (((L.map fun e ↦ linkFactor (a e) (mesonCount m e.1 e.2) (hopCount l e.1 e.2)
      (hopCount l e.2 e.1)).prod *
    ((∏ e ∈ l.toFinset, ((l.count e).factorial : ℝ)⁻¹) *
      ∏ e ∈ m.toFinset, ((m.count e).factorial : ℝ)⁻¹) : ℝ) : ℂ) * fieldIntegral κ l m

omit [DecidableEq F] in
/-- The factors that do not depend on the fields are positive. -/
theorem resolvedWeight_neg {κ : ℝ} (a : V × V → ℝ) (L : List (V × V)) {l : List (Hop V F)}
    {m : List (MesonLink V F)} (h : ∃ w : ℝ, w < 0 ∧ fieldIntegral κ l m = w) :
    ∃ w : ℝ, w < 0 ∧ resolvedWeight κ a L l m = w := by
  classical
  obtain ⟨w, hw, h⟩ := h
  have key (r : ℝ) (hr : 0 < r) : ∃ w' : ℝ, w' < 0 ∧ (r : ℂ) * w = w' :=
    ⟨r * w, mul_neg_of_pos_of_neg hr hw, by push_cast; rfl⟩
  rw [resolvedWeight, h]
  refine key _ (mul_pos ?_ ?_)
  · refine List.prod_pos fun r hr ↦ ?_
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hr
    unfold linkFactor
    positivity
  · positivity

end Weight

/-! ### Four flavors -/

/-- A baryon that runs around the eight outer sites of a `3 × 3` block and changes its flavors from
`123` to `124`, to `134` and back to `123`. -/
def ringHops (ι : Fin 4 ↪ F) : List (Hop (Fin 3 × Fin 3) F) :=
  [⟨(0, 0), (0, 1), ι 0, ι 1, ι 2⟩, ⟨(0, 1), (0, 2), ι 0, ι 1, ι 3⟩,
    ⟨(0, 2), (1, 2), ι 0, ι 1, ι 3⟩, ⟨(1, 2), (2, 2), ι 0, ι 2, ι 3⟩,
    ⟨(2, 2), (2, 1), ι 0, ι 2, ι 3⟩, ⟨(2, 1), (2, 0), ι 0, ι 1, ι 2⟩,
    ⟨(2, 0), (1, 0), ι 0, ι 1, ι 2⟩, ⟨(1, 0), (0, 0), ι 0, ι 1, ι 2⟩]

/-- Three mesons that connect the center of the block with the sites where the flavors change. -/
def ringMesons (ι : Fin 4 ↪ F) : List (MesonLink (Fin 3 × Fin 3) F) :=
  [⟨(0, 1), (1, 1), ι 2, ι 3⟩, ⟨(1, 2), (1, 1), ι 1, ι 2⟩, ⟨(2, 1), (1, 1), ι 3, ι 1⟩]

omit [Fintype F] [DecidableEq F] in
theorem baryon_swap (f g h : F) (φ : Field F) : baryon f h g φ = -baryon f g h φ := by
  rw [baryon_eq, baryon_eq]; ring

omit [DecidableEq F] in
theorem fieldIntegral_ring_neg {κ : ℝ} (hκ : 0 < κ) (ι : Fin 4 ↪ F) :
    ∃ w : ℝ, w < 0 ∧ fieldIntegral κ (ringHops ι) (ringMesons ι) = w := by
  classical
  have hne {i j : Fin 4} (h : i ≠ j) : ι i ≠ ι j := fun h' ↦ h (ι.injective h')
  obtain ⟨A, hA, eA⟩ := baryon_pos hκ (hne (show (0 : Fin 4) ≠ 1 by decide))
    (hne (show (0 : Fin 4) ≠ 2 by decide)) (hne (show (1 : Fin 4) ≠ 2 by decide))
  obtain ⟨B, hB, eB⟩ := baryon_pos hκ (hne (show (0 : Fin 4) ≠ 1 by decide))
    (hne (show (0 : Fin 4) ≠ 3 by decide)) (hne (show (1 : Fin 4) ≠ 3 by decide))
  obtain ⟨C, hC, eC⟩ := baryon_pos hκ (hne (show (0 : Fin 4) ≠ 2 by decide))
    (hne (show (0 : Fin 4) ≠ 3 by decide)) (hne (show (2 : Fin 4) ≠ 3 by decide))
  obtain ⟨D₁, h₁, e₁⟩ := change_pos hκ (p := ι 0) (q := ι 1) (f := ι 2) (g := ι 3)
    (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide))
    (hne (by decide))
  obtain ⟨D₂, h₂, e₂⟩ := change_pos hκ (p := ι 0) (q := ι 3) (f := ι 1) (g := ι 2)
    (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide))
    (hne (by decide))
  obtain ⟨D₃, h₃, e₃⟩ := change_pos hκ (p := ι 0) (q := ι 2) (f := ι 3) (g := ι 1)
    (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide)) (hne (by decide))
    (hne (by decide))
  obtain ⟨E, hE, eE⟩ := center_pos hκ (f := ι 3) (g := ι 2) (h := ι 1)
    (hne (by decide)) (hne (by decide)) (hne (by decide))
  -- the integrands at the nine sites
  let P : Fin 3 → Fin 3 → Field F → ℂ :=
    ![![fun φ ↦ baryon (ι 0) (ι 1) (ι 2) φ * conj (baryon (ι 0) (ι 1) (ι 2) φ),
        fun φ ↦ baryon (ι 0) (ι 1) (ι 2) φ * conj (baryon (ι 0) (ι 1) (ι 3) φ) *
          meson (ι 2) (ι 3) φ,
        fun φ ↦ baryon (ι 0) (ι 1) (ι 3) φ * conj (baryon (ι 0) (ι 1) (ι 3) φ)],
      ![fun φ ↦ baryon (ι 0) (ι 1) (ι 2) φ * conj (baryon (ι 0) (ι 1) (ι 2) φ),
        fun φ ↦ meson (ι 3) (ι 2) φ * meson (ι 2) (ι 1) φ * meson (ι 1) (ι 3) φ,
        fun φ ↦ baryon (ι 0) (ι 3) (ι 1) φ * conj (baryon (ι 0) (ι 3) (ι 2) φ) *
          meson (ι 1) (ι 2) φ],
      ![fun φ ↦ baryon (ι 0) (ι 1) (ι 2) φ * conj (baryon (ι 0) (ι 1) (ι 2) φ),
        fun φ ↦ baryon (ι 0) (ι 2) (ι 3) φ * conj (baryon (ι 0) (ι 2) (ι 1) φ) *
          meson (ι 3) (ι 1) φ,
        fun φ ↦ baryon (ι 0) (ι 2) (ι 3) φ * conj (baryon (ι 0) (ι 2) (ι 3) φ)]]
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℂ)
    fun (x : Fin 3 × Fin 3) (φ : Field F) ↦ (gauss κ φ : ℂ) * P x.1 x.2 φ
  refine ⟨-(A * D₁ * B * (A * E * D₂) * (A * D₃ * C)), by
    have : 0 < A * D₁ * B * (A * E * D₂) * (A * D₃ * C) := by positivity
    linarith, ?_⟩
  have h' : fieldIntegral κ (ringHops ι) (ringMesons ι) =
      -∫ φ : Fin 3 × Fin 3 → Field F, ∏ x, (gauss κ (φ x) : ℂ) * P x.1 x.2 (φ x) := by
    rw [fieldIntegral, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    simp only [Fintype.prod_prod_type, Fin.prod_univ_three, ringHops, ringMesons, P, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, Matrix.cons_val, baryon_swap (ι 0) (ι 1) (ι 3),
      baryon_swap (ι 0) (ι 2) (ι 3), baryon_swap (ι 0) (ι 1) (ι 2), map_neg]
    ring
  rw [h', h]
  simp only [Fintype.prod_prod_type, Fin.prod_univ_three, P, Matrix.cons_val, eA, eB, eC, e₁, e₂,
    e₃, eE]
  push_cast
  ring

omit [DecidableEq F] in
/-- **A negative weight for scalar QCD with `N_f ≥ 4` flavors**, for every `κ = m² + 2 d > 0`, every
chemical potential and every list of links. -/
theorem resolvedWeight_ring_neg {κ : ℝ} (hκ : 0 < κ) (a : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) → ℝ)
    (L : List ((Fin 3 × Fin 3) × (Fin 3 × Fin 3))) (ι : Fin 4 ↪ F) :
    ∃ w : ℝ, w < 0 ∧ resolvedWeight κ a L (ringHops ι) (ringMesons ι) = w :=
  resolvedWeight_neg a L (fieldIntegral_ring_neg hκ ι)

omit [DecidableEq F] in
/-- The plaquette with two baryons and `N_f ≥ 5` flavors has a negative weight also with all
factors. -/
theorem resolvedWeight_plaquette_neg {κ : ℝ} (hκ : 0 < κ) (a : Fin 4 × Fin 4 → ℝ)
    (L : List (Fin 4 × Fin 4)) (ι : Fin 5 ↪ F) :
    ∃ w : ℝ, w < 0 ∧ resolvedWeight κ a L (plaquette ι) [] = w := by
  refine resolvedWeight_neg a L ?_
  have h : fieldIntegral κ (plaquette ι) [] = weight κ (plaquette ι) := by
    simp [fieldIntegral, weight]
  rw [h]
  exact weight_plaquette_neg hκ ι

end LGT.ScalarBaryons
