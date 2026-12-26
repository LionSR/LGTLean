/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic

/-!
# Spin models of a positive kernel, and their reflection positivity

Let `μ` be a probability measure on `X`, and `K(x, y) = ∫ κ(x, u) κ(y, u) dμ(u) ≥ 0` a kernel with
`∫ K(x, y) dμ(y) = 1` (`LGT.IsLinkKernel`). On a finite graph the function

`W(g) = Π_{(x, y)} K(g_x, g_y)`

of the configurations `g : V → X` is the weight of a classical spin model. For `X` a compact group
and `K(g, h) = Σ_λ e^{-s C_λ} χ_λ(g) χ_λ(h)*` it is the trace of a gauge transformation `g` and of
the Boltzmann factor of the electric energy.

Let `R` be a reflection of the graph that exchanges `H` and its complement, such that a link between
`H` and its complement connects `x` and `R x`. Then `∫ W(g) F(g) F(g ∘ R)* dg ≥ 0` for every
bounded function `F` of the variables in `H` (`LGT.IsLinkKernel.reflection_positive`). The function
may also depend on the variables `u` of the links between `H` and its complement, before the
integration over them (`LGT.IsLinkKernel.reflection_square`).

The file mentions no gauge theory and belongs in QICLean.
-/

open MeasureTheory Finset
open scoped ComplexConjugate

noncomputable section

namespace LGT

variable {X V E : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {K κ : X → X → ℝ}

/-- **A positive kernel with a square root**, normalized to one. -/
structure IsLinkKernel (μ : Measure X) (K κ : X → X → ℝ) : Prop where
  measurable : Measurable (Function.uncurry κ)
  bounded : ∃ C, ∀ x u, |κ x u| ≤ C
  factor : ∀ x y, K x y = ∫ u, κ x u * κ y u ∂μ
  nonneg : ∀ x y, 0 ≤ K x y
  integral_eq_one : ∀ x, ∫ y, K x y ∂μ = 1

namespace IsLinkKernel

variable (hK : IsLinkKernel μ K κ)

include hK

omit [IsProbabilityMeasure μ] in
theorem symm (x y : X) : K x y = K y x := by
  rw [hK.factor, hK.factor]
  exact integral_congr_ae (.of_forall fun u ↦ mul_comm _ _)

theorem measurable_kernel : Measurable (Function.uncurry K) := by
  have h1 : StronglyMeasurable fun p : (X × X) × X ↦ κ p.1.1 p.2 * κ p.1.2 p.2 :=
    ((hK.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (hK.measurable.comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).stronglyMeasurable
  have h2 := h1.integral_prod_right' (ν := μ)
  have h3 : Function.uncurry K = fun p : X × X ↦ ∫ u, κ p.1 u * κ p.2 u ∂μ :=
    funext fun p ↦ hK.factor p.1 p.2
  rw [h3]
  exact h2.measurable

omit hK in
/-- The weight of a configuration: the product of the kernel over the links. -/
def _root_.LGT.kernelWeight [Fintype E] (K : X → X → ℝ) (src dst : E → V) (g : V → X) : ℝ :=
  ∏ e, K (g (src e)) (g (dst e))

omit [IsProbabilityMeasure μ] in
theorem kernelWeight_nonneg [Fintype E] (src dst : E → V) (g : V → X) :
    0 ≤ kernelWeight K src dst g := prod_nonneg fun _ _ ↦ hK.nonneg _ _

omit hK in
theorem _root_.LGT.measurable_comp_eval {A : X → X → ℝ} (hA : Measurable (Function.uncurry A))
    (x y : V) : Measurable fun g : V → X ↦ A (g x) (g y) := by
  have h1 : Measurable fun g : V → X ↦ (g x, g y) :=
    (measurable_pi_apply x).prodMk (measurable_pi_apply y)
  exact hA.comp h1

theorem measurable_kernelWeight [Fintype E] (src dst : E → V) :
    Measurable (kernelWeight K src dst) := by
  exact Finset.measurable_prod _ fun e _ ↦ measurable_comp_eval hK.measurable_kernel _ _

end IsLinkKernel

/-- **Independence of the variables of two complementary sets.** -/
theorem integral_mul_of_depends [Fintype V] {H : V → Prop} [DecidablePred H] {Φ Ψ : (V → X) → ℂ}
    (hΦ : ∀ g g', (∀ x, H x → g x = g' x) → Φ g = Φ g')
    (hΨ : ∀ g g', (∀ x, ¬ H x → g x = g' x) → Ψ g = Ψ g') :
    ∫ g, Φ g * Ψ g ∂Measure.pi (fun _ : V ↦ μ) =
      (∫ g, Φ g ∂Measure.pi fun _ : V ↦ μ) * ∫ g, Ψ g ∂Measure.pi fun _ : V ↦ μ := by
  have : Nonempty X := μ.nonempty_of_neZero
  obtain ⟨g₀⟩ : Nonempty (V → X) := inferInstance
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V ↦ X) H with he
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : V ↦ μ) H
  have hes : ∀ a b x, e.symm (a, b) x = if h : H x then a ⟨x, h⟩ else b ⟨x, h⟩ := fun a b x ↦ rfl
  set Φ' : ({x // H x} → X) → ℂ := fun a ↦ Φ (e.symm (a, fun x ↦ g₀ x)) with hΦ'
  set Ψ' : ({x // ¬ H x} → X) → ℂ := fun b ↦ Ψ (e.symm (fun x ↦ g₀ x, b)) with hΨ'
  have h1 : ∀ p, Φ (e.symm p) = Φ' p.1 := fun p ↦ hΦ _ _ fun x hx ↦ by
    change e.symm (p.1, p.2) x = e.symm (p.1, _) x
    rw [hes, hes, dite_eq_left hx, dite_eq_left hx]
  have h2 : ∀ p, Ψ (e.symm p) = Ψ' p.2 := fun p ↦ hΨ _ _ fun x hx ↦ by
    change e.symm (p.1, p.2) x = e.symm (_, p.2) x
    rw [hes, hes, dite_eq_right hx, dite_eq_right hx]
  have key : ∀ f : (V → X) → ℂ, ∫ g, f g ∂Measure.pi (fun _ : V ↦ μ) =
      ∫ p, f (e.symm p) ∂((Measure.pi fun _ : {x // H x} ↦ μ).prod
        (Measure.pi fun _ : {x // ¬ H x} ↦ μ)) := fun f ↦
    ((hmp.symm e).integral_comp e.symm.measurableEmbedding f).symm
  rw [key, key, key]
  simp only [h1, h2]
  rw [integral_prod_mul, integral_fun_fst, integral_fun_snd]
  simp

/-- The product measure is invariant under permutations of the variables. -/
theorem integral_comp_perm [Fintype V] (R : Equiv.Perm V) (Φ : (V → X) → ℂ) :
    ∫ g, Φ (g ∘ R) ∂Measure.pi (fun _ : V ↦ μ) = ∫ g, Φ g ∂Measure.pi fun _ : V ↦ μ := by
  have h1 := measurePreserving_piCongrLeft (fun _ : V ↦ μ) R.symm
  refine (Eq.trans ?_ (h1.integral_comp (MeasurableEquiv.measurableEmbedding _) Φ))
  refine integral_congr_ae (.of_forall fun g ↦ congrArg Φ (funext fun x ↦ ?_))
  have h2 := Equiv.piCongrLeft_apply_apply (fun _ : V ↦ X) R.symm g (R x)
  rw [Equiv.symm_apply_apply] at h2
  exact h2.symm

/-- **A reflection of a graph** that exchanges `H` and its complement. A link between them connects
a vertex and its image. -/
structure IsLinkReflection (src dst : E → V) (R : Equiv.Perm V) (ρ : Equiv.Perm E) (H : V → Prop) :
    Prop where
  involutive : ∀ x, R (R x) = x
  exchange : ∀ x, H (R x) ↔ ¬ H x
  cross : ∀ e, ¬ (H (src e) ↔ H (dst e)) → dst e = R (src e)
  link : ∀ e, (src (ρ e) = R (src e) ∧ dst (ρ e) = R (dst e)) ∨
    (src (ρ e) = R (dst e) ∧ dst (ρ e) = R (src e))

namespace IsLinkKernel

variable (hK : IsLinkKernel μ K κ) [Fintype E]

include hK

open scoped Classical in
omit [IsProbabilityMeasure μ] in
/-- The weight as a product over the links in `H`, their images, and the links between `H` and its
complement. -/
theorem kernelWeight_eq {src dst : E → V} {R : Equiv.Perm V} {ρ : Equiv.Perm E} {H : V → Prop}
    (hR : IsLinkReflection src dst R ρ H) (g : V → X) :
    kernelWeight K src dst g =
      (∏ e, if H (src e) ∧ H (dst e) then K (g (src e)) (g (dst e)) else 1) *
        (∏ e, if H (src e) ∧ H (dst e) then K ((g ∘ R) (src e)) ((g ∘ R) (dst e)) else 1) *
          ∏ e, if ¬ (H (src e) ↔ H (dst e)) then
            K (g (if H (src e) then src e else dst e))
              ((g ∘ R) (if H (src e) then src e else dst e)) else 1 := by
  have h1 : (∏ e, if H (src e) ∧ H (dst e) then K ((g ∘ R) (src e)) ((g ∘ R) (dst e)) else 1) =
      ∏ e, if ¬ H (src e) ∧ ¬ H (dst e) then K (g (src e)) (g (dst e)) else 1 := by
    rw [← Equiv.prod_comp ρ fun e ↦ if ¬ H (src e) ∧ ¬ H (dst e) then
      K (g (src e)) (g (dst e)) else 1]
    refine prod_congr rfl fun e _ ↦ ?_
    rcases hR.link e with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp only [h1, h2, hR.exchange, not_not, Function.comp_apply]
    · simp only [h1, h2, hR.exchange, not_not, Function.comp_apply, hK.symm (g (R (dst e))),
        and_comm (a := H (dst e))]
  rw [h1, kernelWeight, ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun e _ ↦ ?_
  by_cases hs : H (src e) <;> by_cases hd : H (dst e)
  · simp [hs, hd]
  · have h2 := hR.cross e (by simp [hs, hd])
    simp [hs, hd, ← h2]
  · have h2 := hR.cross e (by simp [hs, hd])
    have h3 : R (dst e) = src e := by rw [h2, hR.involutive]
    simp [hs, hd, h3, hK.symm (g (dst e))]
  · simp [hs, hd]

variable [Fintype V]

omit hK in
open scoped Classical in
/-- The product of the kernel over the links in `H`. -/
def _root_.LGT.halfWeight (K : X → X → ℝ) (src dst : E → V) (H : V → Prop) (g : V → X) : ℝ :=
  ∏ e, if H (src e) ∧ H (dst e) then K (g (src e)) (g (dst e)) else 1

omit hK in
open scoped Classical in
/-- The end in `H` of a link between `H` and its complement. -/
def _root_.LGT.cutEnd (src dst : E → V) (H : V → Prop) (e : E) : V :=
  if H (src e) then src e else dst e

omit hK in
open scoped Classical in
/-- The product of the square roots of the kernel over the links between `H` and its complement. -/
def _root_.LGT.cutRoot (κ : X → X → ℝ) (src dst : E → V) (H : V → Prop) (g : V → X) (u : E → X) :
    ℝ :=
  ∏ e, if ¬ (H (src e) ↔ H (dst e)) then κ (g (cutEnd src dst H e)) (u e) else 1

omit [Fintype E] [Fintype V] in
theorem bounded_kernel : ∃ C, ∀ x y, |K x y| ≤ C := by
  obtain ⟨Cκ, hCκ⟩ := hK.bounded
  refine ⟨Cκ * Cκ, fun x y ↦ ?_⟩
  rw [hK.factor, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := Cκ * Cκ) (.of_forall fun u ↦ ?_)).trans
    (by simp)
  rw [norm_mul]
  exact mul_le_mul (hCκ _ _) (hCκ _ _) (norm_nonneg _) ((abs_nonneg _).trans (hCκ x u))

omit [Fintype V] in
theorem measurable_halfWeight (src dst : E → V) (H : V → Prop) :
    Measurable (halfWeight K src dst H) := Finset.measurable_prod _ fun e _ ↦ by
  split_ifs
  · exact measurable_comp_eval hK.measurable_kernel _ _
  · exact measurable_const

omit [IsProbabilityMeasure μ] [Fintype V] in
theorem measurable_cutRoot (src dst : E → V) (H : V → Prop) :
    Measurable fun p : (V → X) × (E → X) ↦ cutRoot κ src dst H p.1 p.2 :=
  Finset.measurable_prod _ fun e _ ↦ by
    split_ifs
    · exact measurable_const
    · have h1 : Measurable fun p : (V → X) × (E → X) ↦ (p.1 (cutEnd src dst H e), p.2 e) :=
        ((measurable_pi_apply _).comp measurable_fst).prodMk
          ((measurable_pi_apply e).comp measurable_snd)
      exact hK.measurable.comp h1

omit [Fintype V] in
theorem bounded_halfWeight (src dst : E → V) (H : V → Prop) :
    ∃ C, 0 ≤ C ∧ ∀ g, |halfWeight K src dst H g| ≤ C := by
  obtain ⟨C, hC⟩ := hK.bounded_kernel
  refine ⟨max C 1 ^ Fintype.card E, by positivity, fun g ↦ ?_⟩
  rw [halfWeight, abs_prod]
  refine (prod_le_prod₀ (fun e _ ↦ abs_nonneg _) fun e _ ↦ ?_).trans_eq
    ((prod_const _).trans (by rw [card_univ]))
  split_ifs
  · exact (hC _ _).trans (le_max_left _ _)
  · simp

omit [IsProbabilityMeasure μ] [Fintype V] in
theorem bounded_cutRoot (src dst : E → V) (H : V → Prop) :
    ∃ C, 0 ≤ C ∧ ∀ g u, |cutRoot κ src dst H g u| ≤ C := by
  obtain ⟨C, hC⟩ := hK.bounded
  refine ⟨max C 1 ^ Fintype.card E, by positivity, fun g u ↦ ?_⟩
  rw [cutRoot, abs_prod]
  refine (prod_le_prod₀ (fun e _ ↦ abs_nonneg _) fun e _ ↦ ?_).trans_eq
    ((prod_const _).trans (by rw [card_univ]))
  split_ifs
  · simp
  · exact (hC _ _).trans (le_max_left _ _)

/-- **Reflection positivity before the integration over the variables of the cut links.** The
function may depend on these variables `u`. -/
theorem reflection_square {src dst : E → V} {R : Equiv.Perm V} {ρ : Equiv.Perm E} {H : V → Prop}
    (hR : IsLinkReflection src dst R ρ H) {F : (E → X) → (V → X) → ℂ}
    (hFm : Measurable fun p : (V → X) × (E → X) ↦ F p.2 p.1) (hFb : ∃ C, ∀ u g, ‖F u g‖ ≤ C)
    (hF : ∀ u g g', (∀ x, H x → g x = g' x) → F u g = F u g') :
    ∃ r : ℝ, 0 ≤ r ∧ ∫ g, ∫ u, ((halfWeight K src dst H g * halfWeight K src dst H (g ∘ R) *
        (cutRoot κ src dst H g u * cutRoot κ src dst H (g ∘ R) u) : ℝ) : ℂ) *
      (F u g * conj (F u (g ∘ R))) ∂Measure.pi (fun _ : E ↦ μ) ∂Measure.pi (fun _ : V ↦ μ) = r := by
  classical
  obtain ⟨CF, hCF⟩ := hFb
  obtain ⟨Ca, hCa0, hab⟩ := hK.bounded_halfWeight src dst H
  obtain ⟨Cb, hCb0, hbb⟩ := hK.bounded_cutRoot src dst H
  set a := halfWeight K src dst H with ha
  set b := cutRoot κ src dst H with hb
  set Φ : (E → X) → (V → X) → ℂ := fun u g ↦ (a g : ℂ) * F u g * (b g u : ℂ) with hΦ
  have ham : Measurable a := hK.measurable_halfWeight src dst H
  have hbm : Measurable fun p : (V → X) × (E → X) ↦ b p.1 p.2 := hK.measurable_cutRoot src dst H
  have hΦm : Measurable fun p : (V → X) × (E → X) ↦ Φ p.2 p.1 :=
    ((Complex.measurable_ofReal.comp (ham.comp measurable_fst)).mul hFm).mul
      (Complex.measurable_ofReal.comp hbm)
  have hRm : Measurable fun g : V → X ↦ g ∘ R :=
    Measurable.of_eval fun x ↦ measurable_pi_apply (R x)
  have hΦb : ∀ u g, ‖Φ u g‖ ≤ Ca * CF * Cb := fun u g ↦ by
    have h0 : 0 ≤ CF := (norm_nonneg _).trans (hCF u g)
    rw [hΦ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
    exact mul_le_mul (mul_le_mul (hab g) (hCF u g) (norm_nonneg _) hCa0) (hbb g u)
      (norm_nonneg _) (by positivity)
  have hpoint : ∀ g u, ((a g * a (g ∘ R) * (b g u * b (g ∘ R) u) : ℝ) : ℂ) *
      (F u g * conj (F u (g ∘ R))) = Φ u g * conj (Φ u (g ∘ R)) := fun g u ↦ by
    simp only [hΦ, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  have hloc : ∀ u g g', (∀ x, H x → g x = g' x) → Φ u g = Φ u g' := fun u g g' h ↦ by
    have h1 : a g = a g' := prod_congr rfl fun e _ ↦ by
      split_ifs with he
      · rw [h _ he.1, h _ he.2]
      · rfl
    have h2 : b g u = b g' u := prod_congr rfl fun e _ ↦ by
      split_ifs with he
      · rfl
      · have h3 : H (cutEnd src dst H e) := by
          rw [cutEnd]
          split_ifs with hs
          · exact hs
          · by_contra hd
            exact he (by simp [hs, hd])
        rw [h _ h3]
    rw [hΦ]
    dsimp only
    rw [h1, h2, hF u g g' h]
  have hint : Integrable (fun p : (V → X) × (E → X) ↦ Φ p.2 p.1 * conj (Φ p.2 (p.1 ∘ R)))
      ((Measure.pi fun _ : V ↦ μ).prod (Measure.pi fun _ : E ↦ μ)) := by
    set C := Ca * CF * Cb with hC
    refine Integrable.of_bound (C := C * C) ?_ (.of_forall fun p ↦ ?_)
    · refine (hΦm.mul (Complex.continuous_conj.measurable.comp
        (hΦm.comp ((hRm.comp measurable_fst).prodMk measurable_snd)))).aestronglyMeasurable
    · rw [norm_mul, RCLike.norm_conj]
      exact mul_le_mul (hΦb _ _) (hΦb _ _) (norm_nonneg _) ((norm_nonneg _).trans (hΦb p.2 p.1))
  refine ⟨∫ u, ‖∫ g, Φ u g ∂Measure.pi (fun _ : V ↦ μ)‖ ^ 2 ∂Measure.pi fun _ : E ↦ μ,
    integral_nonneg fun _ ↦ sq_nonneg _, ?_⟩
  simp only [hpoint]
  rw [integral_integral_swap hint, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  have h1 : ∀ g g' : V → X, (∀ x, ¬ H x → g x = g' x) →
      conj (Φ u (g ∘ R)) = conj (Φ u (g' ∘ R)) := fun g g' h ↦
    congrArg _ (hloc u _ _ fun x hx ↦ h (R x) fun h2 ↦ (hR.exchange x).1 h2 hx)
  rw [integral_mul_of_depends (H := H) (Ψ := fun g ↦ conj (Φ u (g ∘ R))) (hloc u) h1,
    integral_comp_perm R fun g ↦ conj (Φ u g), integral_conj, Complex.mul_conj']
  push_cast
  rfl

omit [Fintype V] in
/-- The weight is the integral over the variables of the cut links. -/
theorem kernelWeight_eq_integral {src dst : E → V} {R : Equiv.Perm V} {ρ : Equiv.Perm E}
    {H : V → Prop} (hR : IsLinkReflection src dst R ρ H) (g : V → X) :
    kernelWeight K src dst g = halfWeight K src dst H g * halfWeight K src dst H (g ∘ R) *
      ∫ u, cutRoot κ src dst H g u * cutRoot κ src dst H (g ∘ R) u
        ∂Measure.pi fun _ : E ↦ μ := by
  classical
  have h1 : ∀ u, cutRoot κ src dst H g u * cutRoot κ src dst H (g ∘ R) u =
      ∏ e, (if ¬ (H (src e) ↔ H (dst e)) then κ (g (cutEnd src dst H e)) (u e) *
        κ ((g ∘ R) (cutEnd src dst H e)) (u e) else 1) := fun u ↦ by
    rw [cutRoot, cutRoot, ← prod_mul_distrib]
    exact prod_congr rfl fun e _ ↦ by split_ifs <;> simp
  rw [hK.kernelWeight_eq hR]
  congr 1
  simp only [h1]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun _ : E ↦ μ)
    fun e x ↦ if ¬ (H (src e) ↔ H (dst e)) then κ (g (cutEnd src dst H e)) x *
      κ ((g ∘ R) (cutEnd src dst H e)) x else 1]
  refine prod_congr rfl fun e _ ↦ ?_
  by_cases he : H (src e) ↔ H (dst e)
  · simp [he]
  · simp only [he, not_false_eq_true, ite_true]
    exact hK.factor _ _

/-- **Reflection positivity.** -/
theorem reflection_positive {src dst : E → V} {R : Equiv.Perm V} {ρ : Equiv.Perm E} {H : V → Prop}
    (hR : IsLinkReflection src dst R ρ H) {F : (V → X) → ℂ} (hFm : Measurable F)
    (hFb : ∃ C, ∀ g, ‖F g‖ ≤ C) (hF : ∀ g g', (∀ x, H x → g x = g' x) → F g = F g') :
    ∃ r : ℝ, 0 ≤ r ∧ ∫ g, (kernelWeight K src dst g : ℂ) * (F g * conj (F (g ∘ R)))
      ∂Measure.pi (fun _ : V ↦ μ) = r := by
  obtain ⟨C, hC⟩ := hFb
  obtain ⟨r, hr, h⟩ := hK.reflection_square hR (F := fun _ ↦ F) (hFm.comp measurable_fst)
    ⟨C, fun _ ↦ hC⟩ fun _ ↦ hF
  refine ⟨r, hr, h ▸ integral_congr_ae (.of_forall fun g ↦ ?_)⟩
  dsimp only
  rw [integral_mul_const, integral_complex_ofReal, integral_const_mul,
    ← hK.kernelWeight_eq_integral hR]

end IsLinkKernel

end LGT
