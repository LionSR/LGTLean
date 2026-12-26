/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.ProductVacuum.PolymerSources
import Mathlib.Probability.Independence.Integration

/-!
# Decay of the correlation of two charges in a classical model with paths

Spins `g_v` with a probability measure `μ` at the vertices of a finite graph, and for every link `e`
an internal variable `ω_e` with a probability measure `ρ`, for example a path. The weight is

`W(g) = ∫ Π_{e : v → w} κ_e(g_v, g_w, ω_e) Π_p (1 + f_p(ω)) dω` (`LGT.pathWeight`),

with `κ_e ≥ 0`, `|∫ κ_e(x, y, ω) dω - 1| ≤ δ`, and functions `f_p` of the internal variables of the
links in `T p`, `|f_p| ≤ θ` (`LGT.IsPathWeight`). The functions `κ_e` themselves need not be close
to constants. Let a map `z` of the spins preserve `μ` and all `κ_e`, and let `φ` and `ψ` be
multiplied by numbers `≠ 1` under `z`. For small `δ` and `θ`

`|∫ φ(g_x) ψ(g_y) W(g) dg| ≤ C e^{-ℓ} ∫ W(g) dg`, `ℓ` the distance of `x` and `y`,

with an absolute constant `C` (`LGT.IsPathWeight.norm_integral_charges_le`).

*Proof.* `W` is expanded in the `f_p` and in the masses of the links minus one
(`LGT.IsPathWeight.pathWeight_eq_sum`). With small multiples of `φ` and `ψ` as sources this is a
polymer expansion with two sources (`LGT.ProductVacuum.norm_sourceSum_mul_sub_le`). The terms with
one charge vanish.

This file mentions no gauge theory; it belongs in QICLean.
-/

open Finset MeasureTheory ManyBody

set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false
set_option linter.unusedSectionVars false

noncomputable section

namespace LGT

/-! ### Functions of different variables -/

section Independence

variable {I X : Type*} [Fintype I] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]

/-- **The integral of a product of functions of different variables** is the product of the
integrals. -/
theorem integral_mul_of_disjoint {S T : Finset I} (hST : Disjoint S T) {F F' : (I → X) → ℂ}
    (hF : Measurable F) (hF' : Measurable F') (hS : ∀ x y, (∀ i ∈ S, x i = y i) → F x = F y)
    (hT : ∀ x y, (∀ i ∈ T, x i = y i) → F' x = F' y) :
    ∫ x, F x * F' x ∂Measure.pi (fun _ : I ↦ μ) =
      (∫ x, F x ∂Measure.pi fun _ : I ↦ μ) * ∫ x, F' x ∂Measure.pi fun _ : I ↦ μ := by
  classical
  obtain ⟨x₀⟩ : Nonempty X := μ.nonempty_of_neZero
  set π := Measure.pi fun _ : I ↦ μ with hπ
  have h1 : ProbabilityTheory.iIndepFun (fun (i : I) (x : I → X) ↦ x i) π :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ x ↦ x) fun _ ↦ aemeasurable_id
  have h2 := h1.indepFun_finset S T hST fun i ↦ measurable_pi_apply i
  let ext : ∀ A : Finset I, (A → X) → I → X := fun A z i ↦ if h : i ∈ A then z ⟨i, h⟩ else x₀
  have hext : ∀ A, Measurable (ext A) := fun A ↦ Measurable.of_eval fun i ↦ by
    by_cases h : i ∈ A
    · simpa [ext, h] using measurable_pi_apply (⟨i, h⟩ : A)
    · simp [ext, h]
  have h3 : ProbabilityTheory.IndepFun F F' π := by
    have h4 := h2.comp (hF.comp (hext S)) (hF'.comp (hext T))
    have h5 : (F ∘ ext S) ∘ (fun (a : I → X) (i : S) ↦ a i) = F := funext fun x ↦
      hS _ _ fun i hi ↦ by simp [ext, hi]
    have h6 : (F' ∘ ext T) ∘ (fun (a : I → X) (i : T) ↦ a i) = F' := funext fun x ↦
      hT _ _ fun i hi ↦ by simp [ext, hi]
    rwa [h5, h6] at h4
  exact h3.integral_fun_mul_eq_mul_integral hF.aestronglyMeasurable hF'.aestronglyMeasurable

/-- The integral of a product of functions of single variables. -/
theorem integral_prod_mem [DecidableEq I] (S : Finset I) (h : I → X → ℂ) :
    ∫ x, ∏ i ∈ S, h i (x i) ∂Measure.pi (fun _ : I ↦ μ) = ∏ i ∈ S, ∫ x, h i x ∂μ := by
  have h1 := integral_fintype_prod_eq_prod (μ := fun _ : I ↦ μ)
    (fun i x ↦ if i ∈ S then h i x else 1)
  have h2 : ∀ x : I → X, ∏ i, (if i ∈ S then h i (x i) else 1) = ∏ i ∈ S, h i (x i) := fun x ↦ by
    rw [prod_ite_mem, univ_inter]
  simp only [h2] at h1
  rw [h1, ← prod_filter_mul_prod_filter_not univ (· ∈ S)]
  have h3 : ∏ i with i ∉ S, ∫ x, (if i ∈ S then h i x else 1) ∂μ = 1 :=
    prod_eq_one fun i hi ↦ by simp [(mem_filter.1 hi).2]
  rw [h3, mul_one, filter_mem_eq_inter, univ_inter]
  exact prod_congr rfl fun i hi ↦ by simp [hi]

end Independence

/-! ### Links with paths -/

variable {V E P X Ω : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype P]
  [DecidableEq P] [MeasurableSpace X] [MeasurableSpace Ω]

/-- **Weights of links with internal variables, and small factors.** Every link has a weight
`κ_e(x, y, ω) ≥ 0` that depends on the spins at its ends and on an internal variable `ω`, with a
mass `∫ κ_e(x, y, ω) dω` close to one; every `p` has a function `f_p` of the internal variables of
the links in `T p` with `|f_p| ≤ θ`. -/
structure IsPathWeight (ρ : Measure Ω) (k : E → X → X → Ω → ℝ) (f : P → (E → Ω) → ℝ)
    (T : P → Finset E) (δ θ : ℝ) : Prop where
  measurable_link : ∀ e, Measurable fun p : X × X × Ω ↦ k e p.1 p.2.1 p.2.2
  nonneg : ∀ e x y ω, 0 ≤ k e x y ω
  bounded : ∃ C, ∀ e x y ω, k e x y ω ≤ C
  mass : ∀ e x y, |∫ ω, k e x y ω ∂ρ - 1| ≤ δ
  measurable_term : ∀ p, Measurable (f p)
  local_term : ∀ p ω ω', (∀ e ∈ T p, ω e = ω' e) → f p ω = f p ω'
  abs_le : ∀ p ω, |f p ω| ≤ θ

/-- **The weight of the spins**: the internal variables are integrated. -/
def pathWeight (ρ : Measure Ω) [SigmaFinite ρ] (src dst : E → V) (k : E → X → X → Ω → ℝ)
    (f : P → (E → Ω) → ℝ) (g : V → X) : ℝ :=
  ∫ ω, (∏ e, k e (g (src e)) (g (dst e)) (ω e)) * ∏ p, (1 + f p ω) ∂Measure.pi fun _ : E ↦ ρ

variable (src dst : E → V) (k : E → X → X → Ω → ℝ) (f : P → (E → Ω) → ℝ) (T : P → Finset E)

/-- The part of the weight with the factors `f_p`, `p ∈ D`, on the links of `D`. -/
def pathPart (ρ : Measure Ω) [SigmaFinite ρ] (D : Finset P) (g : V → X) : ℂ :=
  ∫ ω, (∏ e ∈ D.biUnion T, (k e (g (src e)) (g (dst e)) (ω e) : ℂ)) * ∏ p ∈ D, (f p ω : ℂ)
    ∂Measure.pi fun _ : E ↦ ρ

/-- The mass of a link, minus one. -/
def excess (ρ : Measure Ω) (e : E) (g : V → X) : ℂ :=
  (∫ ω, (k e (g (src e)) (g (dst e)) ω : ℂ) ∂ρ) - 1

variable {src dst k f T} {ρ : Measure Ω} [IsProbabilityMeasure ρ] {δ θ : ℝ}
  (H : IsPathWeight ρ k f T δ θ)

include H

namespace IsPathWeight

theorem measurable_link_comp {Z : Type*} [MeasurableSpace Z] (e : E) {a b : Z → X} {c : Z → Ω}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable fun z ↦ k e (a z) (b z) (c z) :=
  (H.measurable_link e).comp (ha.prodMk (hb.prodMk hc))

theorem measurable_link_eval (e : E) (g : V → X) :
    Measurable fun ω : Ω ↦ (k e (g (src e)) (g (dst e)) ω : ℂ) :=
  Complex.measurable_ofReal.comp ((H.measurable_link e).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

theorem measurable_part (D : Finset P) (g : V → X) (A : Finset E) : Measurable fun ω : E → Ω ↦
    (∏ e ∈ A, (k e (g (src e)) (g (dst e)) (ω e) : ℂ)) * ∏ p ∈ D, (f p ω : ℂ) := by
  refine Measurable.mul (Finset.measurable_fun_prod _ fun e _ ↦ ?_)
    (Finset.measurable_fun_prod _ fun p _ ↦ Complex.measurable_ofReal.comp (H.measurable_term p))
  exact (H.measurable_link_eval e g).comp (measurable_pi_apply e)

/-- The parts of sets without a common link multiply. -/
theorem pathPart_union {D D' : Finset P} (hD : Disjoint (D.biUnion T) (D'.biUnion T))
    (hd : Disjoint D D') (g : V → X) : pathPart src dst k f T ρ (D ∪ D') g =
      pathPart src dst k f T ρ D g * pathPart src dst k f T ρ D' g := by
  have hdep : ∀ D : Finset P, ∀ ω ω' : E → Ω, (∀ e ∈ D.biUnion T, ω e = ω' e) →
      (∏ e ∈ D.biUnion T, (k e (g (src e)) (g (dst e)) (ω e) : ℂ)) * ∏ p ∈ D, (f p ω : ℂ) =
        (∏ e ∈ D.biUnion T, (k e (g (src e)) (g (dst e)) (ω' e) : ℂ)) * ∏ p ∈ D, (f p ω' : ℂ) :=
    fun D ω ω' h ↦ by
      congr 1
      · exact prod_congr rfl fun e he ↦ by rw [h e he]
      · exact prod_congr rfl fun p hp ↦ by
          rw [H.local_term p ω ω' fun e he ↦ h e (mem_biUnion.2 ⟨p, hp, he⟩)]
  rw [pathPart, pathPart, pathPart, ← integral_mul_of_disjoint hD (H.measurable_part D g _)
    (H.measurable_part D' g _) (hdep D) (hdep D')]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  beta_reduce
  rw [union_biUnion, prod_union hD, prod_union hd]
  ring

/-- **The expansion of the weight.** -/
theorem pathWeight_eq_sum (g : V → X) : (pathWeight ρ src dst k f g : ℂ) =
    ∑ D : Finset P, ∑ A ∈ (D.biUnion T)ᶜ.powerset,
      pathPart src dst k f T ρ D g * ∏ e ∈ A, excess src dst k ρ e g := by
  classical
  -- the masses of the links without a factor
  have h1 : ∀ D : Finset P, ∫ ω, (∏ e, (k e (g (src e)) (g (dst e)) (ω e) : ℂ)) *
      ∏ p ∈ D, (f p ω : ℂ) ∂(Measure.pi fun _ : E ↦ ρ) = pathPart src dst k f T ρ D g *
        ∏ e ∈ (D.biUnion T)ᶜ, (1 + excess src dst k ρ e g) := fun D ↦ by
    have h2 : ∏ e ∈ (D.biUnion T)ᶜ, (1 + excess src dst k ρ e g) =
        ∫ ω, ∏ e ∈ (D.biUnion T)ᶜ, (k e (g (src e)) (g (dst e)) (ω e) : ℂ)
          ∂(Measure.pi fun _ : E ↦ ρ) := by
      rw [integral_prod_mem _ fun e ω ↦ (k e (g (src e)) (g (dst e)) ω : ℂ)]
      exact prod_congr rfl fun e _ ↦ by rw [excess, add_sub_cancel]
    have hm := H.measurable_part (src := src) (dst := dst) ∅ g (D.biUnion T)ᶜ
    simp only [prod_empty, mul_one] at hm
    rw [h2, pathPart, ← integral_mul_of_disjoint (disjoint_compl_right (a := D.biUnion T))
      (H.measurable_part D g _) hm (fun ω ω' h ↦ by
        congr 1
        · exact prod_congr rfl fun e he ↦ by rw [h e he]
        · exact prod_congr rfl fun p hp ↦ by
            rw [H.local_term p ω ω' fun e he ↦ h e (mem_biUnion.2 ⟨p, hp, he⟩)])
      fun ω ω' h ↦ prod_congr rfl fun e he ↦ by rw [h e he]]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    beta_reduce
    rw [← prod_mul_prod_compl (D.biUnion T)]
    ring
  have hint : ∀ D : Finset P, Integrable (fun ω : E → Ω ↦
      (∏ e, (k e (g (src e)) (g (dst e)) (ω e) : ℂ)) * ∏ p ∈ D, (f p ω : ℂ))
        (Measure.pi fun _ : E ↦ ρ) := fun D ↦ by
    obtain ⟨C, hC⟩ := H.bounded
    refine Integrable.of_bound (H.measurable_part D g univ).aestronglyMeasurable
      ((∏ _e : E, C) * ∏ _p ∈ D, θ) (.of_forall fun ω ↦ ?_)
    rw [norm_mul, norm_prod, norm_prod]
    have h3 : ∀ e, ‖(k e (g (src e)) (g (dst e)) (ω e) : ℂ)‖ ≤ C := fun e ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (H.nonneg _ _ _ _)]
      exact hC _ _ _ _
    have h4 : ∀ p, ‖(f p ω : ℂ)‖ ≤ θ := fun p ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact H.abs_le _ _
    exact mul_le_mul (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun e _ ↦ h3 e)
      (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ h4 p)
      (prod_nonneg fun _ _ ↦ norm_nonneg _)
      (prod_nonneg fun e _ ↦ (norm_nonneg _).trans (h3 e))
  have h5 : (pathWeight ρ src dst k f g : ℂ) = ∫ ω, ∑ D : Finset P,
      (∏ e, (k e (g (src e)) (g (dst e)) (ω e) : ℂ)) * ∏ p ∈ D, (f p ω : ℂ)
        ∂(Measure.pi fun _ : E ↦ ρ) := by
    rw [pathWeight, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    beta_reduce
    rw [← mul_sum]
    push_cast
    rw [prod_one_add, powerset_univ]
  rw [h5, integral_finsetSum _ fun D _ ↦ hint D]
  refine sum_congr rfl fun D _ ↦ ?_
  rw [h1, prod_one_add, mul_sum]

theorem measurable_excess (e : E) : Measurable (excess (V := V) src dst k ρ e) := by
  refine Measurable.sub ?_ measurable_const
  have h1 : Measurable fun p : (V → X) × Ω ↦ (k e (p.1 (src e)) (p.1 (dst e)) p.2 : ℂ) :=
    Complex.measurable_ofReal.comp (H.measurable_link_comp e
      ((measurable_pi_apply (src e)).comp measurable_fst)
      ((measurable_pi_apply (dst e)).comp measurable_fst) measurable_snd)
  exact h1.stronglyMeasurable.integral_prod_right.measurable

theorem measurable_pathPart (D : Finset P) :
    Measurable (pathPart (V := V) src dst k f T ρ D) := by
  have h1 : Measurable fun p : (V → X) × (E → Ω) ↦
      (∏ e ∈ D.biUnion T, (k e (p.1 (src e)) (p.1 (dst e)) (p.2 e) : ℂ)) *
        ∏ q ∈ D, (f q p.2 : ℂ) := by
    refine Measurable.mul (Finset.measurable_fun_prod _ fun e _ ↦ ?_)
      (Finset.measurable_fun_prod _ fun q _ ↦
        Complex.measurable_ofReal.comp ((H.measurable_term q).comp measurable_snd))
    exact Complex.measurable_ofReal.comp (H.measurable_link_comp e
      ((measurable_pi_apply (src e)).comp measurable_fst)
      ((measurable_pi_apply (dst e)).comp measurable_fst)
      ((measurable_pi_apply e).comp measurable_snd))
  exact h1.stronglyMeasurable.integral_prod_right.measurable

theorem norm_excess_le (e : E) (g : V → X) : ‖excess src dst k ρ e g‖ ≤ δ := by
  rw [excess, integral_complex_ofReal, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact H.mass _ _ _

theorem norm_pathPart_le (hδ : δ ≤ 1) (hθ : 0 ≤ θ) (D : Finset P) (g : V → X) :
    ‖pathPart src dst k f T ρ D g‖ ≤ ∏ p ∈ D, (θ * 2 ^ #(T p)) := by
  classical
  obtain ⟨C, hC⟩ := H.bounded
  have h1 : ∀ ω : E → Ω, ‖(∏ e ∈ D.biUnion T, (k e (g (src e)) (g (dst e)) (ω e) : ℂ)) *
      ∏ p ∈ D, (f p ω : ℂ)‖ ≤ (∏ e ∈ D.biUnion T, k e (g (src e)) (g (dst e)) (ω e)) *
        θ ^ #D := fun ω ↦ by
    rw [norm_mul, norm_prod, norm_prod]
    have h2 : ∀ e, ‖(k e (g (src e)) (g (dst e)) (ω e) : ℂ)‖ = k e (g (src e)) (g (dst e)) (ω e) :=
      fun e ↦ by rw [Complex.norm_real, Real.norm_of_nonneg (H.nonneg _ _ _ _)]
    simp only [h2]
    refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun e _ ↦ H.nonneg _ _ _ _)
    rw [← prod_const]
    refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun p _ ↦ ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact H.abs_le _ _
  have h3 : Measurable fun ω : E → Ω ↦ ∏ e ∈ D.biUnion T, k e (g (src e)) (g (dst e)) (ω e) :=
    Finset.measurable_fun_prod _ fun e _ ↦ H.measurable_link_comp e measurable_const
      measurable_const (measurable_pi_apply e)
  have h4 : Integrable (fun ω : E → Ω ↦ ∏ e ∈ D.biUnion T, k e (g (src e)) (g (dst e)) (ω e))
      (Measure.pi fun _ : E ↦ ρ) := by
    refine Integrable.of_bound h3.aestronglyMeasurable (∏ _e ∈ D.biUnion T, C)
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (prod_nonneg fun e _ ↦ H.nonneg _ _ _ _)]
    exact prod_le_prod₀ (fun _ _ ↦ H.nonneg _ _ _ _) fun e _ ↦ hC _ _ _ _
  refine (norm_integral_le_of_norm_le (h4.mul_const _) (.of_forall h1)).trans ?_
  rw [integral_mul_const]
  have h5 : ∫ ω, ∏ e ∈ D.biUnion T, k e (g (src e)) (g (dst e)) (ω e)
      ∂(Measure.pi fun _ : E ↦ ρ) ≤ 2 ^ #(D.biUnion T) := by
    have h6 := integral_prod_mem (μ := ρ) (D.biUnion T)
      fun e ω ↦ (k e (g (src e)) (g (dst e)) ω : ℂ)
    have h7 : ∫ ω, ∏ e ∈ D.biUnion T, k e (g (src e)) (g (dst e)) (ω e)
        ∂(Measure.pi fun _ : E ↦ ρ) = ∏ e ∈ D.biUnion T, ∫ ω, k e (g (src e)) (g (dst e)) ω ∂ρ := by
      have h8 : (fun ω : E → Ω ↦ ∏ e ∈ D.biUnion T, (k e (g (src e)) (g (dst e)) (ω e) : ℂ)) =
          fun ω ↦ ((∏ e ∈ D.biUnion T, k e (g (src e)) (g (dst e)) (ω e) : ℝ) : ℂ) :=
        funext fun ω ↦ by push_cast; rfl
      rw [h8, integral_complex_ofReal] at h6
      simp only [integral_complex_ofReal] at h6
      exact_mod_cast h6
    rw [h7, ← prod_const]
    refine prod_le_prod₀ (fun e _ ↦ integral_nonneg fun _ ↦ H.nonneg _ _ _ _) fun e _ ↦ ?_
    linarith [(_root_.abs_le.1 (H.mass e (g (src e)) (g (dst e)))).2]
  calc _ ≤ 2 ^ #(D.biUnion T) * θ ^ #D := by gcongr
    _ ≤ 2 ^ (∑ p ∈ D, #(T p)) * θ ^ #D := by
        gcongr
        · norm_num
        · exact card_biUnion_le
    _ = _ := by rw [prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, mul_comm]

omit H [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq P] [IsProbabilityMeasure ρ]
  [MeasurableSpace X] [Fintype P] [DecidableEq E] in
theorem excess_congr (e : E) {g g' : V → X} (h : g (src e) = g' (src e))
    (h' : g (dst e) = g' (dst e)) : excess src dst k ρ e g = excess src dst k ρ e g' := by
  rw [excess, excess, h, h']

omit H in
theorem pathPart_congr {D : Finset P} {g g' : V → X}
    (h : ∀ e ∈ D.biUnion T, g (src e) = g' (src e) ∧ g (dst e) = g' (dst e)) :
    pathPart src dst k f T ρ D g = pathPart src dst k f T ρ D g' := by
  rw [pathPart, pathPart]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  beta_reduce
  congr 1
  exact prod_congr rfl fun e he ↦ by rw [(h e he).1, (h e he).2]

/-! ### The polymers -/

omit H in
/-- The vertices of a polymer: a factor `f_p`, a link, or a charge at the vertex `pt i`. -/
def _root_.LGT.pathCells (src dst : E → V) (T : P → Finset E) (pt : Fin 2 → V) :
    P ⊕ (E ⊕ Fin 2) → Finset V :=
  Sum.elim (fun p ↦ (T p).biUnion fun e ↦ {src e, dst e})
    (Sum.elim (fun e ↦ {src e, dst e}) fun i ↦ {pt i})

omit H in
/-- The function of the spins of a set of polymers. -/
def _root_.LGT.pathFun (src dst : E → V) (k : E → X → X → Ω → ℝ) (f : P → (E → Ω) → ℝ)
    (T : P → Finset E) (ρ : Measure Ω) [SigmaFinite ρ] (pt : Fin 2 → V) (φ : Fin 2 → X → ℂ)
    (C : Finset (P ⊕ (E ⊕ Fin 2))) (g : V → X) : ℂ :=
  pathPart src dst k f T ρ C.toLeft g * (∏ e ∈ C.toRight.toLeft, excess src dst k ρ e g) *
    ∏ i ∈ C.toRight.toRight, φ i (g (pt i))

omit H in
/-- The number of a set of polymers. -/
def _root_.LGT.pathActivity (μ : Measure X) [SigmaFinite μ] (src dst : E → V)
    (k : E → X → X → Ω → ℝ) (f : P → (E → Ω) → ℝ) (T : P → Finset E) (ρ : Measure Ω)
    [SigmaFinite ρ] (pt : Fin 2 → V) (φ : Fin 2 → X → ℂ) (C : Finset (P ⊕ (E ⊕ Fin 2))) : ℂ :=
  if Disjoint C.toRight.toLeft (C.toLeft.biUnion T) then
    ∫ g, pathFun src dst k f T ρ pt φ C g ∂Measure.pi fun _ : V ↦ μ else 0

variable {μ : Measure X} [IsProbabilityMeasure μ] {pt : Fin 2 → V} {φ : Fin 2 → X → ℂ}

theorem measurable_pathFun (hφ : ∀ i, Measurable (φ i)) (C : Finset (P ⊕ (E ⊕ Fin 2))) :
    Measurable (pathFun src dst k f T ρ pt φ C) :=
  ((H.measurable_pathPart _).mul (Finset.measurable_fun_prod _ fun e _ ↦
    H.measurable_excess e)).mul (Finset.measurable_fun_prod _ fun i _ ↦
      (hφ i).comp (measurable_pi_apply _))

omit H in
theorem pathFun_congr {C : Finset (P ⊕ (E ⊕ Fin 2))} {g g' : V → X}
    (h : ∀ v ∈ C.biUnion (pathCells src dst T pt), g v = g' v) :
    pathFun src dst k f T ρ pt φ C g = pathFun src dst k f T ρ pt φ C g' := by
  have h1 : ∀ e ∈ C.toLeft.biUnion T, g (src e) = g' (src e) ∧ g (dst e) = g' (dst e) :=
    fun e he ↦ by
      obtain ⟨p, hp, hep⟩ := mem_biUnion.1 he
      have h2 : ∀ v ∈ ({src e, dst e} : Finset V), g v = g' v := fun v hv ↦
        h v (mem_biUnion.2 ⟨.inl p, mem_toLeft.1 hp, mem_biUnion.2 ⟨e, hep, hv⟩⟩)
      exact ⟨h2 _ (by simp), h2 _ (by simp)⟩
  rw [pathFun, pathFun, pathPart_congr h1]
  congr 1
  · congr 1
    refine prod_congr rfl fun e he ↦ ?_
    have h2 : ∀ v ∈ ({src e, dst e} : Finset V), g v = g' v := fun v hv ↦
      h v (mem_biUnion.2 ⟨.inr (.inl e), mem_toRight.1 (mem_toLeft.1 he), hv⟩)
    exact excess_congr e (h2 _ (by simp)) (h2 _ (by simp))
  · refine prod_congr rfl fun i hi ↦ ?_
    rw [h _ (mem_biUnion.2 ⟨.inr (.inr i), mem_toRight.1 (mem_toRight.1 hi), mem_singleton_self _⟩)]

/-- **The numbers are multiplicative.** -/
theorem pathActivity_union (hφ : ∀ i, Measurable (φ i)) (hT : ∀ p, (T p).Nonempty)
    {C C' : Finset (P ⊕ (E ⊕ Fin 2))}
    (hC : Disjoint (C.biUnion (pathCells src dst T pt)) (C'.biUnion (pathCells src dst T pt))) :
    pathActivity μ src dst k f T ρ pt φ (C ∪ C') =
      pathActivity μ src dst k f T ρ pt φ C * pathActivity μ src dst k f T ρ pt φ C' := by
  -- sets of polymers without a common vertex have no common link
  have hlink : ∀ {C : Finset (P ⊕ (E ⊕ Fin 2))} {e : E},
      e ∈ C.toLeft.biUnion T ∨ e ∈ C.toRight.toLeft →
        src e ∈ C.biUnion (pathCells src dst T pt) := fun {C e} he ↦ by
    rcases he with he | he
    · obtain ⟨p, hp, hep⟩ := mem_biUnion.1 he
      exact mem_biUnion.2 ⟨.inl p, mem_toLeft.1 hp, mem_biUnion.2 ⟨e, hep, by simp⟩⟩
    · exact mem_biUnion.2 ⟨.inr (.inl e), mem_toRight.1 (mem_toLeft.1 he),
        by simp [pathCells]⟩
  have hd : ∀ {A B : Finset E}, (∀ e ∈ A, e ∈ C.toLeft.biUnion T ∨ e ∈ C.toRight.toLeft) →
      (∀ e ∈ B, e ∈ C'.toLeft.biUnion T ∨ e ∈ C'.toRight.toLeft) → Disjoint A B :=
    fun {A B} hA hB ↦ disjoint_left.2 fun e he he' ↦
      disjoint_left.1 hC (hlink (hA e he)) (hlink (hB e he'))
  have d1 : Disjoint (C.toLeft.biUnion T) (C'.toLeft.biUnion T) :=
    hd (fun e he ↦ .inl he) fun e he ↦ .inl he
  have d2 : Disjoint C.toRight.toLeft C'.toRight.toLeft :=
    hd (fun e he ↦ .inr he) fun e he ↦ .inr he
  have d3 : Disjoint C.toRight.toLeft (C'.toLeft.biUnion T) :=
    hd (fun e he ↦ .inr he) fun e he ↦ .inl he
  have d4 : Disjoint (C.toLeft.biUnion T) C'.toRight.toLeft :=
    hd (fun e he ↦ .inl he) fun e he ↦ .inr he
  have d5 : Disjoint C.toLeft C'.toLeft := disjoint_left.2 fun p hp hp' ↦ by
    obtain ⟨e, he⟩ := hT p
    exact disjoint_left.1 d1 (mem_biUnion.2 ⟨p, hp, he⟩) (mem_biUnion.2 ⟨p, hp', he⟩)
  have d6 : Disjoint C.toRight.toRight C'.toRight.toRight := disjoint_left.2 fun i hi hi' ↦
    disjoint_left.1 hC
      (mem_biUnion.2 ⟨.inr (.inr i), mem_toRight.1 (mem_toRight.1 hi), mem_singleton_self _⟩)
      (mem_biUnion.2 ⟨.inr (.inr i), mem_toRight.1 (mem_toRight.1 hi'), mem_singleton_self _⟩)
  have hadm : Disjoint (C ∪ C').toRight.toLeft ((C ∪ C').toLeft.biUnion T) ↔
      Disjoint C.toRight.toLeft (C.toLeft.biUnion T) ∧
        Disjoint C'.toRight.toLeft (C'.toLeft.biUnion T) := by
    rw [toRight_union, toLeft_union, toLeft_union, union_biUnion, disjoint_union_left,
      disjoint_union_right, disjoint_union_right]
    exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, d3⟩, d4.symm, h.2⟩⟩
  rw [pathActivity, pathActivity, pathActivity]
  by_cases h1 : Disjoint C.toRight.toLeft (C.toLeft.biUnion T)
  swap
  · rw [ite_eq_right fun h2 ↦ h1 (hadm.1 h2).1, ite_eq_right h1, zero_mul]
  by_cases h2 : Disjoint C'.toRight.toLeft (C'.toLeft.biUnion T)
  swap
  · rw [ite_eq_right fun h3 ↦ h2 (hadm.1 h3).2, ite_eq_right h2, mul_zero]
  rw [ite_eq_left (hadm.2 ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2,
    ← integral_mul_of_disjoint hC (H.measurable_pathFun hφ C) (H.measurable_pathFun hφ C')
      (fun g g' h ↦ pathFun_congr h) fun g g' h ↦ pathFun_congr h]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  beta_reduce
  rw [pathFun, pathFun, pathFun, toRight_union, toLeft_union, toLeft_union, toRight_union,
    H.pathPart_union d1 d5, prod_union d2, prod_union d6]
  ring

omit H in
/-- The bound of a polymer. -/
def _root_.LGT.pathBound (T : P → Finset E) (δ θ t : ℝ) : P ⊕ (E ⊕ Fin 2) → ℝ :=
  Sum.elim (fun p ↦ θ * 2 ^ #(T p)) (Sum.elim (fun _ ↦ δ) fun _ ↦ t)

theorem norm_pathFun_le (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hθ : 0 ≤ θ) {t : ℝ} (_ht : 0 ≤ t)
    (hφt : ∀ i x, ‖φ i x‖ ≤ t) (C : Finset (P ⊕ (E ⊕ Fin 2))) (g : V → X) :
    ‖pathFun src dst k f T ρ pt φ C g‖ ≤ ∏ γ ∈ C, pathBound T δ θ t γ := by
  have h1 : ∏ γ ∈ C, pathBound T δ θ t γ = (∏ p ∈ C.toLeft, (θ * 2 ^ #(T p))) *
      ((∏ _e ∈ C.toRight.toLeft, δ) * ∏ _i ∈ C.toRight.toRight, t) := by
    conv_lhs => rw [← toLeft_disjSum_toRight (u := C), prod_disjSum,
      ← toLeft_disjSum_toRight (u := C.toRight), prod_disjSum]
    rfl
  rw [h1, pathFun, norm_mul, norm_mul, mul_assoc, norm_prod, norm_prod]
  refine mul_le_mul (H.norm_pathPart_le hδ hθ _ _) (mul_le_mul
    (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun e _ ↦ H.norm_excess_le e g)
    (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hφt i _)
    (prod_nonneg fun _ _ ↦ norm_nonneg _) (prod_nonneg fun _ _ ↦ hδ0))
    (mul_nonneg (prod_nonneg fun _ _ ↦ norm_nonneg _) (prod_nonneg fun _ _ ↦ norm_nonneg _))
    (prod_nonneg fun _ _ ↦ by positivity)

theorem norm_pathActivity_le (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hθ : 0 ≤ θ) {t : ℝ} (ht : 0 ≤ t)
    (hφt : ∀ i x, ‖φ i x‖ ≤ t) (C : Finset (P ⊕ (E ⊕ Fin 2))) :
    ‖pathActivity μ src dst k f T ρ pt φ C‖ ≤ ∏ γ ∈ C, pathBound T δ θ t γ := by
  have h0 : 0 ≤ ∏ γ ∈ C, pathBound T δ θ t γ := by
    refine prod_nonneg ?_
    rintro (p | e | i) _
    exacts [mul_nonneg hθ (by positivity), hδ0, ht]
  rw [pathActivity]
  split_ifs
  · refine (norm_integral_le_of_norm_le_const (.of_forall fun g ↦
      H.norm_pathFun_le hδ0 hδ hθ ht hφt C g)).trans_eq ?_
    simp
  · rwa [norm_zero]

theorem pathActivity_empty : pathActivity μ src dst k f T ρ pt φ ∅ = 1 := by
  have h0 : (∅ : Finset (P ⊕ (E ⊕ Fin 2))).toRight.toLeft = ∅ := by ext; simp
  have h1 : ∀ g : V → X, pathFun src dst k f T ρ pt φ ∅ g = 1 := fun g ↦ by
    have h2 : pathPart src dst k f T ρ ∅ g = 1 := by
      simp [pathPart]
    have h3 : (∅ : Finset (P ⊕ (E ⊕ Fin 2))).toLeft = ∅ := by ext; simp
    have h4 : (∅ : Finset (P ⊕ (E ⊕ Fin 2))).toRight = ∅ := by ext; simp
    have h5 : (∅ : Finset (E ⊕ Fin 2)).toLeft = ∅ := by ext; simp
    have h6 : (∅ : Finset (E ⊕ Fin 2)).toRight = ∅ := by ext; simp
    rw [pathFun, h3, h4, h5, h6, h2, prod_empty, prod_empty, one_mul, one_mul]
  rw [pathActivity, h0, ite_eq_left (disjoint_empty_left _)]
  simp [h1]

/-- The integral of the weight with the charges in `I`. -/
theorem sum_pathActivity (hφ : ∀ i, Measurable (φ i)) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hθ : 0 ≤ θ)
    {t : ℝ} (ht : 0 ≤ t) (hφt : ∀ i x, ‖φ i x‖ ≤ t) (I : Finset (Fin 2)) :
    ∑ D : Finset P, ∑ A : Finset E, pathActivity μ src dst k f T ρ pt φ
      (D.disjSum (A.disjSum I)) = ∫ g, (pathWeight ρ src dst k f g : ℂ) *
        ∏ i ∈ I, φ i (g (pt i)) ∂Measure.pi fun _ : V ↦ μ := by
  have hint : ∀ C, Integrable (pathFun src dst k f T ρ pt φ C) (Measure.pi fun _ : V ↦ μ) :=
    fun C ↦ Integrable.of_bound (H.measurable_pathFun hφ C).aestronglyMeasurable _
      (.of_forall fun g ↦ H.norm_pathFun_le hδ0 hδ hθ ht hφt C g)
  have h1 : ∀ g : V → X, (pathWeight ρ src dst k f g : ℂ) * ∏ i ∈ I, φ i (g (pt i)) =
      ∑ D : Finset P, ∑ A ∈ (D.biUnion T)ᶜ.powerset,
        pathFun src dst k f T ρ pt φ (D.disjSum (A.disjSum I)) g := fun g ↦ by
    rw [H.pathWeight_eq_sum, sum_mul]
    refine sum_congr rfl fun D _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun A _ ↦ ?_
    rw [pathFun, toLeft_disjSum, toRight_disjSum, toLeft_disjSum, toRight_disjSum]
  simp only [h1]
  rw [integral_finsetSum _ fun D _ ↦ integrable_finsetSum _ fun A _ ↦ hint _]
  refine sum_congr rfl fun D _ ↦ ?_
  rw [integral_finsetSum _ fun A _ ↦ hint _, ← sum_subset (subset_univ (D.biUnion T)ᶜ.powerset)]
  · refine sum_congr rfl fun A hA ↦ ?_
    rw [pathActivity, ite_eq_left]
    rw [toRight_disjSum, toLeft_disjSum, toLeft_disjSum]
    exact disjoint_left.2 fun e he he' ↦ mem_compl.1 (mem_powerset.1 hA he) he'
  · intro A _ hA
    rw [pathActivity, ite_eq_right]
    rw [toRight_disjSum, toLeft_disjSum, toLeft_disjSum]
    exact fun h ↦ hA (mem_powerset.2 fun e he ↦ mem_compl.2 (disjoint_left.1 h he))

theorem measurable_pathWeight : Measurable (pathWeight (V := V) ρ src dst k f) := by
  have h1 : Measurable fun p : (V → X) × (E → Ω) ↦
      (∏ e, k e (p.1 (src e)) (p.1 (dst e)) (p.2 e)) * ∏ q, (1 + f q p.2) := by
    refine Measurable.mul (Finset.measurable_fun_prod _ fun e _ ↦ ?_)
      (Finset.measurable_fun_prod _ fun q _ ↦
        measurable_const.add ((H.measurable_term q).comp measurable_snd))
    exact H.measurable_link_comp e ((measurable_pi_apply (src e)).comp measurable_fst)
      ((measurable_pi_apply (dst e)).comp measurable_fst)
      ((measurable_pi_apply e).comp measurable_snd)
  exact h1.stronglyMeasurable.integral_prod_right.measurable

theorem pathWeight_nonneg (hθ : θ ≤ 1) (g : V → X) : 0 ≤ pathWeight ρ src dst k f g :=
  integral_nonneg fun ω ↦ mul_nonneg (prod_nonneg fun e _ ↦ H.nonneg _ _ _ _)
    (prod_nonneg fun p _ ↦ by linarith [(_root_.abs_le.1 (H.abs_le p ω)).1])

theorem exists_pathWeight_le (hθ : θ ≤ 1) : ∃ C, ∀ g : V → X, pathWeight ρ src dst k f g ≤ C := by
  obtain ⟨C, hC⟩ := H.bounded
  refine ⟨(∏ _e : E, C) * ∏ _p : P, 2, fun g ↦ ?_⟩
  have hb : ∀ ω : E → Ω, ‖(∏ e, k e (g (src e)) (g (dst e)) (ω e)) * ∏ p, (1 + f p ω)‖ ≤
      (∏ _e : E, C) * ∏ _p : P, 2 := fun ω ↦ by
    have h2 : ∀ p, 0 ≤ 1 + f p ω ∧ 1 + f p ω ≤ 2 := fun p ↦ by
      obtain ⟨h3, h4⟩ := _root_.abs_le.1 (H.abs_le p ω)
      constructor <;> linarith
    rw [Real.norm_of_nonneg (mul_nonneg (prod_nonneg fun e _ ↦ H.nonneg _ _ _ _)
      (prod_nonneg fun p _ ↦ (h2 p).1))]
    exact mul_le_mul (prod_le_prod₀ (fun _ _ ↦ H.nonneg _ _ _ _) fun e _ ↦ hC _ _ _ _)
      (prod_le_prod₀ (fun p _ ↦ (h2 p).1) fun p _ ↦ (h2 p).2) (prod_nonneg fun p _ ↦ (h2 p).1)
      (prod_nonneg fun e _ ↦ (H.nonneg e (g (src e)) (g (dst e)) (ω e)).trans (hC _ _ _ _))
  have h3 := norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : E ↦ ρ) (.of_forall hb)
  rw [probReal_univ, mul_one] at h3
  exact (le_abs_self _).trans h3

/-- **Decay of the correlation of two charges.** Let `z` act on the spins, preserve their measure
and the weights of the links, `κ_e(z x, z y, ω) = κ_e(x, y, ω)`, and let `φ(z x) = a φ(x)`,
`ψ(z x) = a' ψ(x)` with `a, a' ≠ 1` and `|φ|, |ψ| ≤ 1`. Let every `T p` have at most four links, let
at most `n₁` of the factors `f_p` and `n₂` links meet a vertex, and let `θ` and `δ` be small. Then

`|∫ φ(g_x) ψ(g_y) W(g) dg| ≤ C e^{-ℓ} ∫ W(g) dg`

with the distance `ℓ` of `x` and `y` and an absolute constant `C`. -/
theorem norm_integral_charges_le {φ ψ : X → ℂ} (hφ : Measurable φ) (hψ : Measurable ψ)
    (hφ1 : ∀ x, ‖φ x‖ ≤ 1) (hψ1 : ∀ x, ‖ψ x‖ ≤ 1) {z : X → X} (hz : MeasurePreserving z μ μ)
    (hkz : ∀ e x y ω, k e (z x) (z y) ω = k e x y ω) {a a' : ℂ} (ha : a ≠ 1) (ha' : a' ≠ 1)
    (hφz : ∀ x, φ (z x) = a * φ x) (hψz : ∀ x, ψ (z x) = a' * ψ x)
    (hT0 : ∀ p, (T p).Nonempty) (hT4 : ∀ p, #(T p) ≤ 4) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1) (hθ0 : 0 ≤ θ)
    (hθ : θ ≤ 1) {n₁ n₂ : ℕ}
    (hn₁ : ∀ w, #{p | w ∈ (T p).biUnion fun e ↦ {src e, dst e}} ≤ n₁)
    (hn₂ : ∀ w, #{e | src e = w ∨ dst e = w} ≤ n₂)
    (h₁ : n₁ * (θ * (2 ^ 4 * Real.exp 32)) ≤ 1 / 64) (h₂ : n₂ * (δ * Real.exp 8) ≤ 1 / 64)
    {x y : V} {d : V → ℕ} {ℓ : ℕ} (hd : ∀ e, d (src e) ≤ d (dst e) + 1 ∧ d (dst e) ≤ d (src e) + 1)
    (hdT : ∀ p, IsGapless d ((T p).biUnion fun e ↦ {src e, dst e})) (hdy : d y = 0)
    (hdx : ℓ ≤ d x) :
    ‖∫ g, φ (g x) * ψ (g y) * (pathWeight ρ src dst k f g : ℂ) ∂Measure.pi fun _ : V ↦ μ‖ ≤
      32 * Real.exp 3 * (64 * Real.exp 4) ^ 2 * Real.exp (-ℓ) *
        ∫ g, pathWeight ρ src dst k f g ∂Measure.pi fun _ : V ↦ μ := by
  classical
  set π := Measure.pi fun _ : V ↦ μ with hπ
  set W : (V → X) → ℂ := fun g ↦ (pathWeight ρ src dst k f g : ℂ) with hW
  set t : ℝ := (64 * Real.exp 4)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have hte : t * (64 * Real.exp 4) = 1 := inv_mul_cancel₀ (by positivity)
  set Φ : Fin 2 → X → ℂ := ![fun x ↦ t * φ x, fun x ↦ t * ψ x] with hΦ
  set q : Fin 2 → V := ![x, y] with hq
  have hΦm : ∀ i, Measurable (Φ i) := fun i ↦ by
    fin_cases i
    exacts [hφ.const_mul _, hψ.const_mul _]
  have hΦt : ∀ i x, ‖Φ i x‖ ≤ t := fun i x ↦ by
    have h1 : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖(t : ℂ) * w‖ ≤ t := fun w hw ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
      exact mul_le_of_le_one_right ht0.le hw
    fin_cases i
    exacts [h1 _ (hφ1 x), h1 _ (hψ1 x)]
  set A := pathActivity μ src dst k f T ρ q Φ with hA
  set I : Finset (Fin 2) → ℂ := fun I ↦ ∫ g, W g * ∏ i ∈ I, Φ i (g (q i)) ∂π with hI
  set s₀ : P ⊕ (E ⊕ Fin 2) := .inr (.inr 0) with hs₀
  set s₁ : P ⊕ (E ⊕ Fin 2) := .inr (.inr 1) with hs₁
  have hsum : ∀ (p₀ p₁ : Prop) [Decidable p₀] [Decidable p₁],
      ∑ C, ProductVacuum.sourceActivity A s₀ s₁ p₀ p₁ C =
        ∑ J : Finset (Fin 2), if (0 ∈ J → p₀) ∧ (1 ∈ J → p₁) then I J else 0 := fun p₀ p₁ _ _ ↦ by
    rw [sum_finset_polymers]
    refine sum_congr rfl fun J _ ↦ ?_
    have h1 : ∀ (D : Finset P) (B : Finset E), (s₀ ∈ D.disjSum (B.disjSum J) ↔ 0 ∈ J) ∧
        (s₁ ∈ D.disjSum (B.disjSum J) ↔ 1 ∈ J) := fun D B ↦ by simp [hs₀, hs₁]
    simp only [ProductVacuum.sourceActivity, h1]
    split_ifs
    · exact H.sum_pathActivity hΦm hδ0 hδ hθ0 ht0.le hΦt J
    · simp
  -- the smallness of the polymers
  have hsmall : ∀ w, ∑ γ with w ∈ pathCells src dst T q γ, pathBound T δ θ t γ *
      Real.exp (4 * #(pathCells src dst T q γ)) ≤ 1 / 16 := fun w ↦ by
    rw [sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, ← sum_filter, ← sum_filter,
      ← sum_filter]
    have e1 : ∑ p with w ∈ pathCells src dst T q (.inl p), pathBound T δ θ t (.inl p) *
        Real.exp (4 * #(pathCells src dst T q (.inl p))) ≤ 1 / 64 := by
      refine (sum_le_card_nsmul _ _ (θ * (2 ^ 4 * Real.exp 32)) fun p _ ↦ ?_).trans ?_
      · change θ * 2 ^ #(T p) * Real.exp (4 * #((T p).biUnion fun e ↦ {src e, dst e})) ≤ _
        have h3 : #((T p).biUnion fun e ↦ ({src e, dst e} : Finset V)) ≤ 8 :=
          (card_biUnion_le_card_mul _ _ 2 fun e _ ↦ card_le_two).trans
            (by have := hT4 p; omega)
        have h4 : (#((T p).biUnion fun e ↦ ({src e, dst e} : Finset V)) : ℝ) ≤ 8 := by
          exact_mod_cast h3
        rw [mul_assoc]
        gcongr
        · norm_num
        · exact hT4 p
        · linarith
      · rw [nsmul_eq_mul]
        exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hn₁ w)) (by positivity)).trans h₁
    have e2 : ∑ e with w ∈ pathCells src dst T q (.inr (.inl e)), pathBound T δ θ t
        (.inr (.inl e)) * Real.exp (4 * #(pathCells src dst T q (.inr (.inl e)))) ≤ 1 / 64 := by
      refine (sum_le_card_nsmul _ _ (δ * Real.exp 8) fun e _ ↦ ?_).trans ?_
      · change δ * Real.exp (4 * #({src e, dst e} : Finset V)) ≤ _
        have h4 : (#({src e, dst e} : Finset V) : ℝ) ≤ 2 := by exact_mod_cast card_le_two
        gcongr
        linarith
      · rw [nsmul_eq_mul]
        refine (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity)).trans h₂
        refine (card_le_card fun e he ↦ ?_).trans (hn₂ w)
        have h5 := (mem_filter.1 he).2
        simp only [pathCells, Sum.elim_inr, Sum.elim_inl, mem_insert, mem_singleton] at h5
        exact mem_filter.2 ⟨mem_univ _, h5.imp Eq.symm Eq.symm⟩
    have e3 : ∑ i : Fin 2 with w ∈ pathCells src dst T q (.inr (.inr i)), pathBound T δ θ t
        (.inr (.inr i)) * Real.exp (4 * #(pathCells src dst T q (.inr (.inr i)))) ≤ 1 / 32 := by
      have h5 : ∀ i : Fin 2, pathBound T δ θ t (.inr (.inr i)) *
          Real.exp (4 * #(pathCells src dst T q (.inr (.inr i)))) = 1 / 64 := fun i ↦ by
        change t * Real.exp (4 * #({q i} : Finset V)) = _
        rw [card_singleton, Nat.cast_one, mul_one]
        linarith
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ ↦ by
        rw [h5]; norm_num).trans ?_
      rw [Fin.sum_univ_two, h5, h5]
      norm_num
    exact (add_le_add e1 (add_le_add e2 e3)).trans (by norm_num)
  have key := ProductVacuum.norm_sourceSum_mul_sub_le (J := pathCells src dst T q)
    (v := pathBound T δ θ t) (A := A) (s₀ := s₀) (s₁ := s₁) (x := x) (y := y) rfl rfl
    (by
      rintro (p | e | i)
      · obtain ⟨e, he⟩ := hT0 p
        exact ⟨src e, mem_biUnion.2 ⟨e, he, by simp⟩⟩
      · exact ⟨src e, by simp [pathCells]⟩
      · exact ⟨q i, by simp [pathCells]⟩)
    (by
      rintro (p | e | i)
      exacts [mul_nonneg hθ0 (by positivity), hδ0, ht0.le])
    H.pathActivity_empty (fun C C' hC ↦ H.pathActivity_union hΦm hT0 hC)
    (H.norm_pathActivity_le hδ0 hδ hθ0 ht0.le hΦt) hsmall (d := d) (ℓ := ℓ)
    (by
      have h7 : ∀ v : V, IsGapless d {v} := fun v a ha b hb n h3 h4 ↦ by
        rw [mem_singleton.1 ha] at h3
        rw [mem_singleton.1 hb] at h4
        exact ⟨v, mem_singleton_self v, by omega⟩
      rintro (p | e | i)
      · exact hdT p
      · intro a ha b hb n h3 h4
        have h5 := hd e
        simp only [pathCells, Sum.elim_inr, Sum.elim_inl, mem_insert, mem_singleton] at ha hb ⊢
        have h6 : n = d a ∨ n = d b := by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> omega
        rcases h6 with rfl | rfl
        exacts [⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩]
      · exact h7 (q i)) hdy hdx
  -- the integrals with one charge vanish
  have hmp : MeasurePreserving (fun (g : V → X) v ↦ z (g v)) π π :=
    measurePreserving_pi _ _ fun _ ↦ hz
  have hWz : ∀ g : V → X, W (fun v ↦ z (g v)) = W g := fun g ↦ by
    simp only [hW, pathWeight, hkz]
  have hWm : Measurable W := Complex.measurable_ofReal.comp H.measurable_pathWeight
  have hzero : ∀ {χ : X → ℂ} {c : ℂ} (v : V), Measurable χ → c ≠ 1 → (∀ x, χ (z x) = c * χ x) →
      ∫ g, W g * χ (g v) ∂π = 0 := fun {χ c} v hχ hc hχz ↦ by
    have hm : Measurable fun g : V → X ↦ W g * χ (g v) := hWm.mul (hχ.comp (measurable_pi_apply v))
    have h1 : ∫ g, W (fun v ↦ z (g v)) * χ (z (g v)) ∂π = ∫ g, W g * χ (g v) ∂π := by
      rw [← integral_map (φ := fun (g : V → X) v ↦ z (g v)) (f := fun g ↦ W g * χ (g v))
        hmp.measurable.aemeasurable hm.aestronglyMeasurable, hmp.map_eq]
    simp only [hWz, hχz] at h1
    have h2 : ∀ g : V → X, W g * (c * χ (g v)) = c * (W g * χ (g v)) := fun g ↦ by ring
    simp only [h2] at h1
    rw [integral_const_mul] at h1
    have h3 : (c - 1) * ∫ g, W g * χ (g v) ∂π = 0 := by rw [sub_mul, h1, one_mul, sub_self]
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hc)
  have hI0 : I {0} = 0 := by
    simp only [hI, prod_singleton]
    exact hzero x (hΦm 0) ha fun x ↦ by simp [hΦ, hφz]; ring
  have hI1 : I {1} = 0 := by
    simp only [hI, prod_singleton]
    exact hzero y (hΦm 1) ha' fun x ↦ by simp [hΦ, hψz]; ring
  have hI2 : I {0, 1} = t ^ 2 * ∫ g, φ (g x) * ψ (g y) * W g ∂π := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    beta_reduce
    rw [prod_pair (by decide)]
    simp only [hΦ, hq, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  set Z := ∫ g, pathWeight ρ src dst k f g ∂π with hZ
  have hI3 : I ∅ = (Z : ℂ) := by
    simp only [hI, prod_empty, mul_one, hW]
    exact integral_complex_ofReal
  have hun : (univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by decide
  have hfour : ∀ (p₀ p₁ : Prop) [Decidable p₀] [Decidable p₁],
      ∑ C, ProductVacuum.sourceActivity A s₀ s₁ p₀ p₁ C =
        (Z : ℂ) + if p₀ ∧ p₁ then I {0, 1} else 0 := fun p₀ p₁ _ _ ↦ by
    rw [hsum, hun, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide), hI0, hI1,
      hI3]
    simp
  rw [hfour, hfour, hfour, hfour] at key
  simp only [and_self, and_false, false_and, ite_true, ite_false, add_zero] at key
  have hZ0 : 0 ≤ Z := integral_nonneg fun g ↦ H.pathWeight_nonneg hθ g
  have hZn : ‖(Z : ℂ)‖ = Z := by rw [Complex.norm_real, Real.norm_of_nonneg hZ0]
  have hkey : ‖I {0, 1}‖ * Z ≤ 32 * Real.exp 3 * Real.exp (-ℓ) * (Z * Z) := by
    rw [← hZn, ← norm_mul]
    refine le_trans (le_of_eq (congrArg norm ?_)) key
    ring
  have hN : ‖I {0, 1}‖ = t ^ 2 * ‖∫ g, φ (g x) * ψ (g y) * W g ∂π‖ := by
    rw [hI2, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  set N := ‖∫ g, φ (g x) * ψ (g y) * W g ∂π‖ with hNdef
  rcases hZ0.eq_or_lt with h0 | h0
  · -- the weight vanishes
    have h1 : N ≤ Z := by
      obtain ⟨C, hC⟩ := H.exists_pathWeight_le (src := src) (dst := dst) hθ
      refine norm_integral_le_of_norm_le (Integrable.of_bound
        H.measurable_pathWeight.aestronglyMeasurable C (.of_forall fun g ↦ ?_))
        (.of_forall fun g ↦ ?_)
      · rw [Real.norm_of_nonneg (H.pathWeight_nonneg hθ g)]
        exact hC g
      · rw [norm_mul, norm_mul, hW]
        dsimp only
        rw [Complex.norm_real, Real.norm_of_nonneg (H.pathWeight_nonneg hθ g)]
        exact mul_le_of_le_one_left (H.pathWeight_nonneg hθ g)
          ((mul_le_mul (hφ1 _) (hψ1 _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    rw [← h0, mul_zero]
    exact h1.trans h0.ge
  · have h1 : t ^ 2 * N ≤ 32 * Real.exp 3 * Real.exp (-ℓ) * Z := by
      refine le_of_mul_le_mul_right ?_ h0
      rw [← hN]
      exact hkey.trans_eq (by ring)
    calc N = (64 * Real.exp 4) ^ 2 * (t ^ 2 * N) := by
          rw [← mul_assoc, ← mul_pow, mul_comm (64 * Real.exp 4) t, hte, one_pow, one_mul]
      _ ≤ (64 * Real.exp 4) ^ 2 * (32 * Real.exp 3 * Real.exp (-ℓ) * Z) := by gcongr
      _ = _ := by ring

end IsPathWeight

end LGT

end
