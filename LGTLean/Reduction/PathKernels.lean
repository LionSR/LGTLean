/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KernelDomination
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Kernels as integrals over paths

Let `Y` be a probability space, `E` a finite set of links, and let configurations be functions
`E → Y`. A kernel of configurations *is given by paths* if

`K(x, y) = ∫ Π_e k_e(x_e, y_e, ω_e) Π_p f_p(ω) dω`, `k_e ≥ 0`, `e^{-c_p} ≤ f_p ≤ e^{c_p}`,

with independent variables `ω_e` of the links in a probability space, and `f_p` a function of the
variables of the links in `T p` (`LGT.IsPathKernel`). The number `q_e(x, y) = ∫ k_e(x, y, ω) dω` is
the mass of a link.

The product of such a kernel with a function `Π_p w_p(z)`, `e^{-c'_p} ≤ w_p ≤ e^{c'_p}`, of the
links in `T p`, and a product kernel `Π_e q'_e(z_e, y_e)` is again given by paths, with the masses
`∫ q_e(x, z) q'_e(z, y) dz` and the bounds `c + c'` (`LGT.IsPathKernel.step`): the intermediate
point `z_e` is added to the path. So the kernels of the operators `(A B)^n A`, with a product kernel
`A` and a multiplication operator `B`, are given by paths (`LGT.HasKernel.exists_isPathKernel`). For
the heat kernel of a group and `B = e^{-h V}` these are the paths of the product formula for
`e^{-t H}`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory

noncomputable section

namespace LGT

universe u

variable {E P : Type*} [Fintype E] [Fintype P] {Y : Type u} [MeasurableSpace Y] {μ : Measure Y}
  [IsProbabilityMeasure μ]

/-- **A kernel given by paths.** -/
def IsPathKernel (T : P → Finset E) (q : E → Y → Y → ℝ) (c : P → ℝ) (K : (E → Y) → (E → Y) → ℝ) :
    Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (_ : IsProbabilityMeasure ρ)
    (k : E → Y → Y → Ω → ℝ) (f : P → (E → Ω) → ℝ),
    (∀ e, Measurable fun p : Y × Y × Ω ↦ k e p.1 p.2.1 p.2.2) ∧ (∀ e x y ω, 0 ≤ k e x y ω) ∧
    (∃ C, ∀ e x y ω, k e x y ω ≤ C) ∧ (∀ e x y, ∫ ω, k e x y ω ∂ρ = q e x y) ∧
    (∀ p, Measurable (f p)) ∧ (∀ p ω ω', (∀ e ∈ T p, ω e = ω' e) → f p ω = f p ω') ∧
    (∀ p ω, Real.exp (-c p) ≤ f p ω ∧ f p ω ≤ Real.exp (c p)) ∧
    ∀ x y, K x y = ∫ ω, (∏ e, k e (x e) (y e) (ω e)) * ∏ p, f p ω ∂Measure.pi fun _ : E ↦ ρ

/-- A product kernel is given by paths without intermediate points. -/
theorem IsPathKernel.base (T : P → Finset E) {q : E → Y → Y → ℝ}
    (hq : ∀ e, Measurable (Function.uncurry (q e))) (hq0 : ∀ e x y, 0 ≤ q e x y)
    (hqC : ∃ C, ∀ e x y, q e x y ≤ C) :
    IsPathKernel T q 0 fun x y ↦ ∏ e, q e (x e) (y e) := by
  obtain ⟨C, hC⟩ := hqC
  refine ⟨PUnit, inferInstance, Measure.dirac PUnit.unit, inferInstance, fun e x y _ ↦ q e x y,
    fun _ _ ↦ 1, fun e ↦ (hq e).comp (measurable_fst.prodMk measurable_snd.fst),
    fun e x y _ ↦ hq0 e x y, ⟨C, fun e x y _ ↦ hC e x y⟩, fun e x y ↦ by simp,
    fun p ↦ measurable_const, fun _ _ _ _ ↦ rfl, fun p ω ↦ by simp, fun x y ↦ by simp⟩

/-- **One more point of the paths.** -/
theorem IsPathKernel.step {T : P → Finset E} {q q' : E → Y → Y → ℝ} {c c' : P → ℝ}
    {K : (E → Y) → (E → Y) → ℝ} (h : IsPathKernel T q c K) {w : P → (E → Y) → ℝ}
    (hw : ∀ p, Measurable (w p)) (hwT : ∀ p z z', (∀ e ∈ T p, z e = z' e) → w p z = w p z')
    (hwc : ∀ p z, Real.exp (-c' p) ≤ w p z ∧ w p z ≤ Real.exp (c' p))
    (hq : ∀ e, Measurable (Function.uncurry (q' e))) (hq0 : ∀ e x y, 0 ≤ q' e x y)
    (hqC : ∃ C, ∀ e x y, q' e x y ≤ C) :
    IsPathKernel T (fun e x y ↦ ∫ z, q e x z * q' e z y ∂μ) (c + c') fun x y ↦
      ∫ z, K x z * ((∏ p, w p z) * ∏ e, q' e (z e) (y e)) ∂Measure.pi fun _ : E ↦ μ := by
  classical
  obtain ⟨Ω, _, ρ, _, k, f, hk, hk0, ⟨C, hC⟩, hkq, hf, hfT, hfc, hK⟩ := h
  obtain ⟨C', hC'⟩ := hqC
  -- bounds
  have hf0 : ∀ p ω, 0 ≤ f p ω := fun p ω ↦ (Real.exp_pos _).le.trans (hfc p ω).1
  have hw0 : ∀ p z, 0 ≤ w p z := fun p z ↦ (Real.exp_pos _).le.trans (hwc p z).1
  refine ⟨Ω × Y, inferInstance, ρ.prod μ, inferInstance, fun e x y ζ ↦ k e x ζ.2 ζ.1 * q' e ζ.2 y,
    fun p ζ ↦ f p (fun e ↦ (ζ e).1) * w p fun e ↦ (ζ e).2, fun e ↦ ?_,
    fun e x y ζ ↦ mul_nonneg (hk0 _ _ _ _) (hq0 _ _ _), ⟨C * C', fun e x y ζ ↦
      mul_le_mul (hC _ _ _ _) (hC' _ _ _) (hq0 _ _ _) ((hk0 e x ζ.2 ζ.1).trans (hC _ _ _ _))⟩,
    fun e x y ↦ ?_, fun p ↦ ?_, fun p ζ ζ' h ↦ ?_, fun p ζ ↦ ?_, fun x y ↦ ?_⟩
  · exact ((hk e).comp (measurable_fst.prodMk (measurable_snd.snd.snd.prodMk
      measurable_snd.snd.fst))).mul ((hq e).comp (measurable_snd.snd.snd.prodMk measurable_snd.fst))
  · have hm : Measurable fun ζ : Ω × Y ↦ k e x ζ.2 ζ.1 * q' e ζ.2 y :=
      ((hk e).comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))).mul
        ((hq e).comp (measurable_snd.prodMk measurable_const))
    rw [integral_prod_symm _ (Integrable.of_bound hm.aestronglyMeasurable (C * C')
      (.of_forall fun ζ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hk0 _ _ _ _) (hq0 _ _ _))]
        exact mul_le_mul (hC _ _ _ _) (hC' _ _ _) (hq0 _ _ _)
          ((hk0 e x ζ.2 ζ.1).trans (hC _ _ _ _))))]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    change ∫ ω, k e x z ω * q' e z y ∂ρ = q e x z * q' e z y
    rw [integral_mul_const, hkq]
  · have h1 : Measurable fun ζ : E → Ω × Y ↦ fun e ↦ (ζ e).1 := by fun_prop
    have h2 : Measurable fun ζ : E → Ω × Y ↦ fun e ↦ (ζ e).2 := by fun_prop
    exact ((hf p).comp h1).mul ((hw p).comp h2)
  · beta_reduce
    rw [hfT p _ (fun e ↦ (ζ' e).1) fun e he ↦ congrArg Prod.fst (h e he),
      hwT p _ (fun e ↦ (ζ' e).2) fun e he ↦ congrArg Prod.snd (h e he)]
  · rw [Pi.add_apply, neg_add, Real.exp_add, Real.exp_add]
    exact ⟨mul_le_mul (hfc _ _).1 (hwc _ _).1 (Real.exp_pos _).le (hf0 _ _),
      mul_le_mul (hfc _ _).2 (hwc _ _).2 (hw0 _ _) (Real.exp_pos _).le⟩
  · -- the integral over the paths
    set F : (E → Ω) × (E → Y) → ℝ := fun ζ ↦ ((∏ e, k e (x e) (ζ.2 e) (ζ.1 e)) * ∏ p, f p ζ.1) *
      ((∏ p, w p ζ.2) * ∏ e, q' e (ζ.2 e) (y e)) with hF
    have hFm : Measurable F := by
      refine Measurable.mul (Measurable.mul (Finset.measurable_prod _ fun e _ ↦ ?_)
        (Finset.measurable_prod _ fun p _ ↦ (hf p).comp measurable_fst))
        (Measurable.mul (Finset.measurable_prod _ fun p _ ↦ (hw p).comp measurable_snd)
          (Finset.measurable_prod _ fun e _ ↦ ?_))
      · have h1 : Measurable fun ζ : (E → Ω) × (E → Y) ↦ (x e, ζ.2 e, ζ.1 e) := by fun_prop
        exact (hk e).comp h1
      · have h1 : Measurable fun ζ : (E → Ω) × (E → Y) ↦ (ζ.2 e, y e) := by fun_prop
        exact (hq e).comp h1
    have hFi : Integrable F ((Measure.pi fun _ : E ↦ ρ).prod (Measure.pi fun _ : E ↦ μ)) := by
      refine Integrable.of_bound hFm.aestronglyMeasurable
        (((∏ _e : E, C) * ∏ p, Real.exp (c p)) * ((∏ p, Real.exp (c' p)) * ∏ _e : E, C'))
        (.of_forall fun ζ ↦ ?_)
      have a1 : 0 ≤ ∏ e, k e (x e) (ζ.2 e) (ζ.1 e) := Finset.prod_nonneg fun _ _ ↦ hk0 _ _ _ _
      have a2 : 0 ≤ ∏ p, f p ζ.1 := Finset.prod_nonneg fun _ _ ↦ hf0 _ _
      have a3 : 0 ≤ ∏ p, w p ζ.2 := Finset.prod_nonneg fun _ _ ↦ hw0 _ _
      have a4 : 0 ≤ ∏ e, q' e (ζ.2 e) (y e) := Finset.prod_nonneg fun _ _ ↦ hq0 _ _ _
      have b1 : ∏ e, k e (x e) (ζ.2 e) (ζ.1 e) ≤ ∏ _e : E, C :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hk0 _ _ _ _) fun _ _ ↦ hC _ _ _ _
      have b2 : ∏ p, f p ζ.1 ≤ ∏ p, Real.exp (c p) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hf0 _ _) fun _ _ ↦ (hfc _ _).2
      have b3 : ∏ p, w p ζ.2 ≤ ∏ p, Real.exp (c' p) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hw0 _ _) fun _ _ ↦ (hwc _ _).2
      have b4 : ∏ e, q' e (ζ.2 e) (y e) ≤ ∏ _e : E, C' :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hq0 _ _ _) fun _ _ ↦ hC' _ _ _
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg a1 a2) (mul_nonneg a3 a4))]
      exact mul_le_mul (mul_le_mul b1 b2 a2 (a1.trans b1)) (mul_le_mul b3 b4 a4 (a3.trans b3))
        (mul_nonneg a3 a4) (mul_nonneg (a1.trans b1) (a2.trans b2))
    have h1 := (measurePreserving_arrowProdEquivProdArrow Ω Y E (fun _ ↦ ρ)
      fun _ ↦ μ).integral_comp' F
    have h2 : ∀ ζ : E → Ω × Y, F (MeasurableEquiv.arrowProdEquivProdArrow Ω Y E ζ) =
        (∏ e, (k e (x e) (ζ e).2 (ζ e).1 * q' e (ζ e).2 (y e))) *
          ∏ p, (f p (fun e ↦ (ζ e).1) * w p fun e ↦ (ζ e).2) := fun ζ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      change ((∏ e, k e (x e) (ζ e).2 (ζ e).1) * ∏ p, f p fun e ↦ (ζ e).1) *
        ((∏ p, w p fun e ↦ (ζ e).2) * ∏ e, q' e (ζ e).2 (y e)) = _
      ring
    simp only [h2] at h1
    rw [h1, integral_prod_symm _ hFi]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    beta_reduce
    rw [hF, hK, ← integral_mul_const]

/-- **The kernels of `(A B)^n A` are given by paths**, for an operator `A` with a product kernel and
the multiplication `B` by `Π_p w_p`. The masses `q n` of the links are the powers of the kernels of
`A`. -/
theorem HasKernel.exists_isPathKernel {𝓗 : Type*} [NormedAddCommGroup 𝓗] [InnerProductSpace ℂ 𝓗]
    {J : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)} {A B : 𝓗 →L[ℂ] 𝓗} (T : P → Finset E)
    {q : ℕ → E → Y → Y → ℝ} (hA : HasKernel J A fun x y ↦ ∏ e, q 0 e (x e) (y e))
    (hq : ∀ e, Measurable (Function.uncurry (q 0 e))) (hq0 : ∀ e x y, 0 ≤ q 0 e x y)
    (hqC : ∃ C, ∀ e x y, q 0 e x y ≤ C)
    (hqs : ∀ n e x y, q (n + 1) e x y = ∫ z, q n e x z * q 0 e z y ∂μ) {w : P → (E → Y) → ℝ}
    {c : P → ℝ} (hw : ∀ p, Measurable (w p))
    (hwT : ∀ p z z', (∀ e ∈ T p, z e = z' e) → w p z = w p z')
    (hwc : ∀ p z, Real.exp (-c p) ≤ w p z ∧ w p z ≤ Real.exp (c p))
    (hB : ∀ f, J (B f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun z ↦ ((∏ p, w p z : ℝ) : ℂ) * J f z)
    (n : ℕ) : ∃ K, HasKernel J ((A * B) ^ n * A) K ∧ IsPathKernel T (q n) (n • c) K := by
  induction n with
  | zero =>
    refine ⟨_, by simpa using hA, ?_⟩
    rw [zero_smul]
    exact .base T hq hq0 hqC
  | succ n ih =>
    obtain ⟨K, hK, hKp⟩ := ih
    refine ⟨fun x y ↦ ∫ z, K x z * ((∏ p, w p z) * ∏ e, q 0 e (z e) (y e))
      ∂Measure.pi fun _ : E ↦ μ, ?_, ?_⟩
    rotate_left 1
    · have h1 := hKp.step (μ := μ) hw hwT hwc hq hq0 hqC
      rw [← succ_nsmul] at h1
      have h2 : q (n + 1) = fun e x y ↦ ∫ z, q n e x z * q 0 e z y ∂μ :=
        funext fun e ↦ funext fun x ↦ funext fun y ↦ hqs n e x y
      rw [h2]
      exact h1
    · have h1 := hK.mul hA (b := fun z ↦ ∏ p, w p z) (C := ∏ p, Real.exp (c p))
        (Finset.measurable_prod _ fun p _ ↦ hw p) (fun z ↦ by
          have h0 : ∀ p, 0 ≤ w p z := fun p ↦ (Real.exp_pos _).le.trans (hwc p z).1
          rw [abs_of_nonneg (Finset.prod_nonneg fun p _ ↦ h0 p)]
          exact Finset.prod_le_prod₀ (fun p _ ↦ h0 p) fun p _ ↦ (hwc p z).2) hB
      have h2 : (A * B) ^ (n + 1) * A = (A * B) ^ n * A * B * A := by
        rw [pow_succ, ← mul_assoc]
      rw [h2]
      exact h1

end LGT

end
