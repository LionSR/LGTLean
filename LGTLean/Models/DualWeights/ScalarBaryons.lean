/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Scalar QCD at strong coupling: a negative weight for five or more flavors

F. Bruckmann and J. Wellnhofer, arXiv:1710.08243, integrate the gauge links of `SU(3)` lattice gauge
theory with `N_f` scalar quarks at strong coupling. The weights contain powers of
`Δ = det J = (1/3!) ∑_{f,g,h} d_{fgh}(y) d_{fgh}(x)^*` on every link, with
`d_{fgh} = det(φ^f | φ^g | φ^h)` (TeX lines 157–164). They prove that the weights are
positive for `N_f ≤ 3`. For more flavors they propose "to break down the flavor-summed exponents
`{j, …, n̄}` into flavor-dependent exponents through multinomials" (line 243), and state: "In our
opinion, these examples point at the positivity of all diagrammatic weights even for `N_f > 3`, when
flavor dependent constraints, i.e., the conservation of each flavor current, are used at all
sites." The abstract says "conjecture that all weights are positive".

`weight_plaquette_neg` shows that this fails for `N_f ≥ 5` and every mass: two baryons that run
around one plaquette, with flavors that are given on each link, have a negative weight after the
integration over the scalar fields. The current of every flavor is conserved at every site.

**Proof.** The products `a = d_{125} d_{345}`, `b = d_{135} d_{245}`, `c = d_{145} d_{235}` have the
same flavor content and satisfy the Plücker relation `a - b + c = 0`. They have equal norms by the
symmetry under permutations of the flavors. So the overlaps are `⟨a, b⟩ = ⟨b, c⟩ = D/2` and
`⟨c, a⟩ = -D/2` with `D > 0`, and the weight is `-D⁴/8`.

**Scope restriction (flavor-dependent exponents):** the flavors of the baryons on each link are
fixed. The theorem says nothing about the weight summed over these flavors at fixed exponents
`n, n̄`. The factor of each link that does not depend on the fields, which is positive, is left
out. See `docs/paper-gaps/bw17_scalar_qcd_flavor_exponents.tex` and
`docs/conjectures/positivity_claims.md`.
-/

open MeasureTheory Complex ComplexConjugate

namespace LGT.ScalarBaryons

variable {F : Type*} [Fintype F]

/-- The scalar quark fields at a site: a complex number for every flavor and color. -/
abbrev Field (F : Type*) : Type _ := F → Fin 3 → ℂ

/-- The baryon field `d_{fgh} = det(φ^f | φ^g | φ^h)`. -/
noncomputable def baryon (f g h : F) (φ : Field F) : ℂ := (Matrix.of ![φ f, φ g, φ h]).det

/-- The Gaussian factor of a site, with `κ = m² + 2 d`. -/
noncomputable def gauss (κ : ℝ) (φ : Field F) : ℝ := Real.exp (-κ * ∑ f, ∑ a, ‖φ f a‖ ^ 2)

/-- A baryon with the flavors `f, g, h` that hops from `source` to `target`. -/
structure Hop (V F : Type*) where
  /-- The site from which the baryon hops. -/
  source : V
  /-- The site to which the baryon hops. -/
  target : V
  /-- The first flavor. -/
  f : F
  /-- The second flavor. -/
  g : F
  /-- The third flavor. -/
  h : F

/-- **The weight of a configuration of baryon hops** with given flavors, after the integration over
the scalar fields. A hop contributes `d_{fgh}(target) d_{fgh}(source)^*`. Positive factors that do
not depend on the fields are left out. -/
noncomputable def weight {V : Type*} [Fintype V] (κ : ℝ) (l : List (Hop V F)) : ℂ :=
  ∫ φ : V → Field F, (∏ x, (gauss κ (φ x) : ℂ)) *
    (l.map fun e ↦ baryon e.f e.g e.h (φ e.target) * conj (baryon e.f e.g e.h (φ e.source))).prod

/-! ### Integrals over the fields of a site -/

omit [Fintype F] in
theorem baryon_eq (f g h : F) (φ : Field F) : baryon f g h φ =
    φ f 0 * φ g 1 * φ h 2 - φ f 0 * φ g 2 * φ h 1 - φ f 1 * φ g 0 * φ h 2 +
      φ f 1 * φ g 2 * φ h 0 + φ f 2 * φ g 0 * φ h 1 - φ f 2 * φ g 1 * φ h 0 := by
  rw [baryon, Matrix.det_fin_three]
  simp

omit [Fintype F] in
@[fun_prop]
theorem continuous_baryon (f g h : F) : Continuous (baryon f g h) := by
  simp only [funext (baryon_eq f g h)]
  fun_prop

@[fun_prop]
theorem continuous_gauss (κ : ℝ) : Continuous (gauss (F := F) κ) := by
  unfold gauss
  fun_prop

/-- The Gaussian factor of one component of the field is integrable. -/
theorem integrable_exp_neg_mul_sq_norm {κ : ℝ} (hκ : 0 < κ) :
    Integrable fun z : ℂ ↦ Real.exp (-κ * ‖z‖ ^ 2) := by
  have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := ℂ) (b := κ)
    (by simpa using hκ) 0 0).norm
  refine h.congr (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [Complex.norm_exp]
  norm_num [← Complex.ofReal_pow]

theorem integrable_gauss {κ : ℝ} (hκ : 0 < κ) : Integrable (gauss (F := F) κ) := by
  have h2 : Integrable fun v : Fin 3 → ℂ ↦ ∏ a, Real.exp (-κ * ‖v a‖ ^ 2) :=
    Integrable.fintype_prod (f := fun _ z ↦ Real.exp (-κ * ‖z‖ ^ 2))
      fun _ ↦ integrable_exp_neg_mul_sq_norm hκ
  have h3 : Integrable fun φ : Field F ↦ ∏ f, ∏ a, Real.exp (-κ * ‖φ f a‖ ^ 2) :=
    Integrable.fintype_prod (f := fun (_ : F) (v : Fin 3 → ℂ) ↦ ∏ a, Real.exp (-κ * ‖v a‖ ^ 2))
      fun _ ↦ h2
  have h4 : gauss (F := F) κ = fun φ ↦ ∏ f, ∏ a, Real.exp (-κ * ‖φ f a‖ ^ 2) := by
    funext φ
    simp only [gauss, ← Real.exp_sum, Finset.mul_sum]
  rw [h4]
  exact h3

theorem norm_baryon_le (f g h : F) (φ : Field F) :
    ‖baryon f g h φ‖ ≤ 6 * (1 + ∑ f, ∑ a, ‖φ f a‖ ^ 2) ^ 3 := by
  set s := ∑ f, ∑ a, ‖φ f a‖ ^ 2 with hs
  have hc (f : F) (a : Fin 3) : ‖φ f a‖ ≤ 1 + s := by
    have h1 : ‖φ f a‖ ^ 2 ≤ s :=
      (Finset.single_le_sum (f := fun a ↦ ‖φ f a‖ ^ 2) (fun _ _ ↦ by positivity)
        (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun f ↦ ∑ a, ‖φ f a‖ ^ 2) (fun _ _ ↦ by positivity)
          (Finset.mem_univ f))
    nlinarith [sq_nonneg (‖φ f a‖ - 1)]
  have h0 : 0 ≤ 1 + s := (norm_nonneg _).trans (hc f 0)
  have h3 (a b c : Fin 3) : ‖φ f a * φ g b * φ h c‖ ≤ (1 + s) ^ 3 := by
    rw [norm_mul, norm_mul, pow_succ, pow_two]
    gcongr <;> exact hc _ _
  rw [baryon_eq]
  refine (norm_sub_le _ _).trans ?_
  have e1 := norm_add_le (φ f 0 * φ g 1 * φ h 2 - φ f 0 * φ g 2 * φ h 1 - φ f 1 * φ g 0 * φ h 2 +
    φ f 1 * φ g 2 * φ h 0) (φ f 2 * φ g 0 * φ h 1)
  have e2 := norm_add_le (φ f 0 * φ g 1 * φ h 2 - φ f 0 * φ g 2 * φ h 1 - φ f 1 * φ g 0 * φ h 2)
    (φ f 1 * φ g 2 * φ h 0)
  have e3 := norm_sub_le (φ f 0 * φ g 1 * φ h 2 - φ f 0 * φ g 2 * φ h 1) (φ f 1 * φ g 0 * φ h 2)
  have e4 := norm_sub_le (φ f 0 * φ g 1 * φ h 2) (φ f 0 * φ g 2 * φ h 1)
  linarith [h3 0 1 2, h3 0 2 1, h3 1 0 2, h3 1 2 0, h3 2 0 1, h3 2 1 0]

/-- Two baryons at a site. -/
noncomputable def pair (p q : F × F × F) (φ : Field F) : ℂ :=
  baryon p.1 p.2.1 p.2.2 φ * baryon q.1 q.2.1 q.2.2 φ

omit [Fintype F] in
@[fun_prop]
theorem continuous_pair (p q : F × F × F) : Continuous (pair p q) := by
  unfold pair; fun_prop

theorem norm_pair_le (p q : F × F × F) (φ : Field F) :
    ‖pair p q φ‖ ≤ 36 * (1 + ∑ f, ∑ a, ‖φ f a‖ ^ 2) ^ 6 := by
  rw [pair, norm_mul]
  refine (mul_le_mul (norm_baryon_le _ _ _ _) (norm_baryon_le _ _ _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (norm_baryon_le p.1 p.2.1 p.2.2 φ))).trans (le_of_eq (by ring))

/-- The Gaussian integral of `u v^*` at a site. -/
noncomputable def overlap (κ : ℝ) (u v : Field F → ℂ) : ℂ :=
  ∫ φ, (gauss κ φ : ℂ) * (u φ * conj (v φ))

theorem integrable_overlap {κ : ℝ} (hκ : 0 < κ) (p q p' q' : F × F × F) :
    Integrable fun φ ↦ (gauss κ φ : ℂ) * (pair p q φ * conj (pair p' q' φ)) := by
  -- `(1 + s) ^ 12 exp(-κ s) ≤ C exp(-κ s / 2)`
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ s : ℝ, 0 ≤ s → (1 + s) ^ 12 ≤ C * Real.exp (κ / 2 * s) := by
    refine ⟨Nat.factorial 12 / (κ / 2) ^ 12 * Real.exp (κ / 2), fun s hs ↦ ?_⟩
    have h := Real.pow_div_factorial_le_exp (κ / 2 * (1 + s)) (by positivity) 12
    rw [mul_pow, div_le_iff₀ (by positivity)] at h
    rw [mul_assoc, ← Real.exp_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
      show κ / 2 + κ / 2 * s = κ / 2 * (1 + s) by ring]
    linarith
  refine ((integrable_gauss (F := F) (half_pos hκ)).const_mul (1296 * C)).mono'
    (by fun_prop) (Filter.Eventually.of_forall fun φ ↦ ?_)
  have hs : 0 ≤ ∑ f, ∑ a, ‖φ f a‖ ^ 2 := by positivity
  have h1 := norm_pair_le p q φ
  have h2 := norm_pair_le p' q' φ
  have h3 := hC _ hs
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ gauss κ φ from (Real.exp_pos _).le)]
  unfold gauss
  generalize ∑ f, ∑ a, ‖φ f a‖ ^ 2 = s at *
  calc Real.exp (-κ * s) * (‖pair p q φ‖ * ‖pair p' q' φ‖)
      ≤ Real.exp (-κ * s) * ((36 * (1 + s) ^ 6) * (36 * (1 + s) ^ 6)) := by gcongr
    _ = 1296 * (Real.exp (-κ * s) * (1 + s) ^ 12) := by ring
    _ ≤ 1296 * (Real.exp (-κ * s) * (C * Real.exp (κ / 2 * s))) := by gcongr
    _ = 1296 * C * (Real.exp (-κ * s) * Real.exp (κ / 2 * s)) := by ring
    _ = 1296 * C * Real.exp (-(κ / 2) * s) := by rw [← Real.exp_add]; ring_nf

/-- The integral does not change if the flavors are permuted. -/
theorem overlap_perm (κ : ℝ) (u v : Field F → ℂ) (e : Equiv.Perm F) :
    overlap κ (fun φ ↦ u (φ ∘ e)) (fun φ ↦ v (φ ∘ e)) = overlap κ u v := by
  have h := (volume_preserving_arrowCongr' e.symm (MeasurableEquiv.refl (Fin 3 → ℂ))
    (MeasurePreserving.id _)).integral_comp'
    (fun φ : Field F ↦ (gauss κ φ : ℂ) * (u φ * conj (v φ)))
  rw [overlap, overlap, ← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
  have h1 : (MeasurableEquiv.arrowCongr' e.symm (MeasurableEquiv.refl (Fin 3 → ℂ))) φ = φ ∘ e := rfl
  have h2 : gauss κ (φ ∘ e) = gauss κ φ := by
    simp only [gauss, Function.comp_apply]
    rw [Equiv.sum_comp e fun f ↦ ∑ a, ‖φ f a‖ ^ 2]
  simp only [h1, h2]

/-! ### Three pairs of baryons with a linear relation -/

section Pairs

variable (ι : Fin 5 ↪ F)

/-- `d_{125} d_{345}`, with the five flavors numbered from `0`. -/
noncomputable def pairA : Field F → ℂ := pair (ι 0, ι 1, ι 4) (ι 2, ι 3, ι 4)

/-- `d_{135} d_{245}`. -/
noncomputable def pairB : Field F → ℂ := pair (ι 0, ι 2, ι 4) (ι 1, ι 3, ι 4)

/-- `d_{145} d_{235}`. -/
noncomputable def pairC : Field F → ℂ := pair (ι 0, ι 3, ι 4) (ι 1, ι 2, ι 4)

omit [Fintype F] in
/-- The Plücker relation `d_{145} d_{235} = d_{135} d_{245} - d_{125} d_{345}`. -/
theorem pairC_eq (φ : Field F) : pairC ι φ = pairB ι φ - pairA ι φ := by
  simp only [pairA, pairB, pairC, pair, baryon_eq]
  ring

variable {κ : ℝ}

theorem overlap_BB : overlap κ (pairB ι) (pairB ι) = overlap κ (pairA ι) (pairA ι) := by
  classical
  rw [← overlap_perm κ (pairA ι) (pairA ι) (Equiv.swap (ι 1) (ι 2))]
  have h : (fun φ : Field F ↦ pairA ι (φ ∘ Equiv.swap (ι 1) (ι 2))) = pairB ι := by
    funext φ
    simp [pairA, pairB, pair, baryon, Equiv.swap_apply_def, ι.injective.eq_iff]
  rw [h]

theorem overlap_BA : overlap κ (pairB ι) (pairA ι) = overlap κ (pairA ι) (pairB ι) := by
  classical
  rw [← overlap_perm κ (pairA ι) (pairB ι) (Equiv.swap (ι 1) (ι 2))]
  have h : (fun φ : Field F ↦ pairA ι (φ ∘ Equiv.swap (ι 1) (ι 2))) = pairB ι := by
    funext φ
    simp [pairA, pairB, pair, baryon, Equiv.swap_apply_def, ι.injective.eq_iff]
  have h' : (fun φ : Field F ↦ pairB ι (φ ∘ Equiv.swap (ι 1) (ι 2))) = pairA ι := by
    funext φ
    simp [pairA, pairB, pair, baryon, Equiv.swap_apply_def, ι.injective.eq_iff]
  rw [h, h']

theorem overlap_CC : overlap κ (pairC ι) (pairC ι) = overlap κ (pairA ι) (pairA ι) := by
  classical
  rw [← overlap_perm κ (pairA ι) (pairA ι) (Equiv.swap (ι 1) (ι 3))]
  have h (φ : Field F) : pairA ι (φ ∘ Equiv.swap (ι 1) (ι 3)) = -pairC ι φ := by
    simp [pairA, pairC, pair, baryon_eq, Equiv.swap_apply_def, ι.injective.eq_iff]
    ring
  simp only [h, overlap, map_neg, neg_mul_neg]

theorem overlap_C_left (hκ : 0 < κ) (p q : F × F × F) : overlap κ (pairC ι) (pair p q) =
    overlap κ (pairB ι) (pair p q) - overlap κ (pairA ι) (pair p q) := by
  unfold overlap
  rw [← integral_sub]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    simp only [pairC_eq]
    ring
  · exact integrable_overlap hκ _ _ _ _
  · exact integrable_overlap hκ _ _ _ _

theorem overlap_C_right (hκ : 0 < κ) (p q : F × F × F) : overlap κ (pair p q) (pairC ι) =
    overlap κ (pair p q) (pairB ι) - overlap κ (pair p q) (pairA ι) := by
  unfold overlap
  rw [← integral_sub]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
    simp only [pairC_eq, map_sub]
    ring
  · exact integrable_overlap hκ _ _ _ _
  · exact integrable_overlap hκ _ _ _ _

/-- The overlap of `d_{125} d_{345}` and `d_{135} d_{245}` is half of the norm. -/
theorem overlap_AB (hκ : 0 < κ) :
    overlap κ (pairA ι) (pairB ι) = overlap κ (pairA ι) (pairA ι) / 2 := by
  have h1 := overlap_C_left ι hκ (ι 0, ι 3, ι 4) (ι 1, ι 2, ι 4)
  have h2 := overlap_C_right ι hκ (ι 0, ι 1, ι 4) (ι 2, ι 3, ι 4)
  have h3 := overlap_C_right ι hκ (ι 0, ι 2, ι 4) (ι 1, ι 3, ι 4)
  change overlap κ (pairC ι) (pairC ι) = overlap κ (pairB ι) (pairC ι) -
    overlap κ (pairA ι) (pairC ι) at h1
  change overlap κ (pairA ι) (pairC ι) = overlap κ (pairA ι) (pairB ι) -
    overlap κ (pairA ι) (pairA ι) at h2
  change overlap κ (pairB ι) (pairC ι) = overlap κ (pairB ι) (pairB ι) -
    overlap κ (pairB ι) (pairA ι) at h3
  rw [h2, h3, overlap_CC, overlap_BB, overlap_BA] at h1
  linear_combination (1 / 2 : ℂ) * h1

theorem overlap_BC (hκ : 0 < κ) :
    overlap κ (pairB ι) (pairC ι) = overlap κ (pairA ι) (pairA ι) / 2 := by
  have h3 := overlap_C_right ι hκ (ι 0, ι 2, ι 4) (ι 1, ι 3, ι 4)
  change overlap κ (pairB ι) (pairC ι) = overlap κ (pairB ι) (pairB ι) -
    overlap κ (pairB ι) (pairA ι) at h3
  rw [h3, overlap_BB, overlap_BA, overlap_AB ι hκ]
  ring

/-- The overlap of `d_{145} d_{235}` and `d_{125} d_{345}` has the other sign. -/
theorem overlap_CA (hκ : 0 < κ) :
    overlap κ (pairC ι) (pairA ι) = -(overlap κ (pairA ι) (pairA ι) / 2) := by
  have h1 := overlap_C_left ι hκ (ι 0, ι 1, ι 4) (ι 2, ι 3, ι 4)
  change overlap κ (pairC ι) (pairA ι) = overlap κ (pairB ι) (pairA ι) -
    overlap κ (pairA ι) (pairA ι) at h1
  rw [h1, overlap_BA, overlap_AB ι hκ]
  ring

theorem overlap_AA_pos (hκ : 0 < κ) :
    ∃ D : ℝ, 0 < D ∧ overlap κ (pairA ι) (pairA ι) = D := by
  classical
  let f (φ : Field F) : ℝ := gauss κ φ * ‖pairA ι φ‖ ^ 2
  have hf (φ : Field F) : (gauss κ φ : ℂ) * (pairA ι φ * conj (pairA ι φ)) = f φ := by
    simp only [f, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  have hint : Integrable f := by
    have h := (integrable_overlap (F := F) hκ (ι 0, ι 1, ι 4) (ι 2, ι 3, ι 4) (ι 0, ι 1, ι 4)
      (ι 2, ι 3, ι 4)).re
    refine h.congr (Filter.Eventually.of_forall fun φ ↦ ?_)
    exact (congrArg Complex.re (hf φ)).trans (Complex.ofReal_re _)
  have hcont : Continuous f := by
    have : Continuous (pairA ι) := continuous_pair _ _
    fun_prop
  have : (volume : Measure (Fin 3 → ℂ)).IsOpenPosMeasure := inferInstance
  have : (volume : Measure (Field F)).IsOpenPosMeasure := Measure.pi.isOpenPosMeasure _
  refine ⟨∫ φ, f φ, ?_, ?_⟩
  · refine (integral_pos_iff_support_of_nonneg (fun φ ↦ ?_) hint).mpr
      (hcont.isOpen_support.measure_pos _ ?_)
    · exact mul_nonneg (Real.exp_pos _).le (by positivity)
    · -- the flavors `0, 2` in the first color, `1, 3` in the second, `4` in the third
      let φ : Field F := fun f a ↦
        if (f = ι 0 ∨ f = ι 2) ∧ a = 0 ∨ (f = ι 1 ∨ f = ι 3) ∧ a = 1 ∨ f = ι 4 ∧ a = 2 then 1 else 0
      refine ⟨φ, ?_⟩
      have h : pairA ι φ = 1 := by
        simp [pairA, pair, baryon_eq, φ, ι.injective.eq_iff]
      rw [Function.mem_support]
      simp only [f, h, norm_one, one_pow, mul_one]
      exact (Real.exp_pos _).ne'
  · rw [overlap, ← integral_complex_ofReal]
    exact integral_congr_ae (Filter.Eventually.of_forall hf)

end Pairs

/-! ### The plaquette -/

/-- The baryon hops on the links of a square with the sites `0, 1, 2, 3`. Two baryons run around the
square. Their flavors are `125, 345` on the first link, `135, 245` on the second and `145, 235` on
the last two links. -/
def plaquette (ι : Fin 5 ↪ F) : List (Hop (Fin 4) F) :=
  [⟨0, 1, ι 0, ι 1, ι 4⟩, ⟨0, 1, ι 2, ι 3, ι 4⟩, ⟨1, 2, ι 0, ι 2, ι 4⟩, ⟨1, 2, ι 1, ι 3, ι 4⟩,
    ⟨2, 3, ι 0, ι 3, ι 4⟩, ⟨2, 3, ι 1, ι 2, ι 4⟩, ⟨3, 0, ι 0, ι 3, ι 4⟩, ⟨3, 0, ι 1, ι 2, ι 4⟩]

theorem weight_plaquette_eq (κ : ℝ) (ι : Fin 5 ↪ F) : weight κ (plaquette ι) =
    overlap κ (pairC ι) (pairA ι) * overlap κ (pairA ι) (pairB ι) *
      overlap κ (pairB ι) (pairC ι) * overlap κ (pairC ι) (pairC ι) := by
  let u : Fin 4 → Field F → ℂ := ![pairC ι, pairA ι, pairB ι, pairC ι]
  let v : Fin 4 → Field F → ℂ := ![pairA ι, pairB ι, pairC ι, pairC ι]
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℂ)
    fun (x : Fin 4) (φ : Field F) ↦ (gauss κ φ : ℂ) * (u x φ * conj (v x φ))
  rw [Fin.prod_univ_four] at h
  refine Eq.trans ?_ h
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ ↦ ?_)
  simp only [Fin.prod_univ_four, plaquette, u, v, pairA, pairB, pairC, pair, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, map_mul, Matrix.cons_val]
  ring

/-- **A negative weight for scalar QCD with `N_f ≥ 5` flavors.** Two baryons that run around a
plaquette, with given flavors on every link, have a negative weight for every `κ = m² + 2 d > 0`. -/
theorem weight_plaquette_neg {κ : ℝ} (hκ : 0 < κ) (ι : Fin 5 ↪ F) :
    ∃ w : ℝ, w < 0 ∧ weight κ (plaquette ι) = w := by
  obtain ⟨D, hD, h⟩ := overlap_AA_pos ι hκ
  refine ⟨-(D ^ 4 / 8), by have := pow_pos hD 4; linarith, ?_⟩
  rw [weight_plaquette_eq, overlap_CA ι hκ, overlap_AB ι hκ, overlap_BC ι hκ, overlap_CC, h]
  push_cast
  ring

end LGT.ScalarBaryons
