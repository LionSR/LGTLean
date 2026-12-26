/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LGTLean.Net.KernelReflection

/-!
# Decay of correlations for kernels close to one

Spins `g_v ∈ X`, `v ∈ V`, with a probability measure `μ` on `X` and the weight
`W(g) = Π_e K_e(g_v, g_w)` over the links `e : v → w` of a finite graph, with `|K_e - 1| ≤ δ`. Let
`z : X → X` preserve `μ` and all `K_e`, `K_e(z x, z y) = K_e(x, y)`, and let `φ(z x) = ω φ(x)` with
`ω ≠ 1`. Then

`|∫ φ(g_x) ψ(g_y) W(g) dg| ≤ 4 q^{ℓ(x)} ∫ W(g) dg`, for `|φ|, |ψ| ≤ 1`,

if every vertex belongs to at most `k` links, `(1 + 4 δ)^k ≤ 1 + q`, `q ≤ 1`, `(1 - δ)^k ≥ 1/2`, and
`ℓ : V → ℕ` has `ℓ(y) = 0` and changes by at most one along a link
(`LGT.norm_integral_mul_prod_le`).

*Proof.* Let `Φ` be a function of the spins in a set `S` that is multiplied by `ω` when `z` acts on
the spins in `S`, and let the links that are still in the weight meet `S` only in `R ⊆ S`. Expand
the product of `K_e = 1 + (K_e - 1)` over the links `B` that meet `R`. The term without a factor
`K_e - 1` vanishes by the symmetry, if `y ∉ S`. The other terms, with the factors of a set
`∅ ≠ D ⊆ B`, are at most `δ^{|D|}` times an integral of the same kind, with the at most `|D|` new
ends of the links of `D` for `R`. Removing the links `B` from the weight costs `(1 - δ)^{-|B|}`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Finset

noncomputable section

namespace LGT

variable {V E X : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]

/-- The map `z` on the spins in `S`. -/
def rotateOn (z : X → X) (S : Finset V) (g : V → X) (v : V) : X := if v ∈ S then z (g v) else g v

omit [DecidableEq V] in
theorem measurePreserving_rotateOn {z : X → X} (hz : MeasurePreserving z μ μ) (S : Finset V)
    [DecidableEq V] : MeasurePreserving (rotateOn z S) (Measure.pi fun _ : V ↦ μ)
      (Measure.pi fun _ : V ↦ μ) := by
  refine measurePreserving_pi (fun _ ↦ μ) (fun _ ↦ μ)
    (f := fun v x ↦ if v ∈ S then z x else x) fun v ↦ ?_
  by_cases hv : v ∈ S
  · simpa [hv] using hz
  · simp only [hv, ite_false]
    exact MeasurePreserving.id μ

/-- The elementary inequality of the expansion. -/
theorem expansion_factor_le {δ q : ℝ} {k m r : ℕ} (hδ : 0 ≤ δ) (hδ1 : δ < 1) (hq : 0 ≤ q)
    (hq1 : q ≤ 1) (h1 : (1 + 4 * δ) ^ k ≤ 1 + q) (h2 : 1 / 2 ≤ (1 - δ) ^ k) (hr : r ≤ k * m) :
    (1 + 4 * δ) ^ r - 1 ≤ q * 4 ^ m * (1 - δ) ^ r := by
  have h3 : (1 + 4 * δ) ^ r ≤ (1 + q) ^ m := by
    calc _ ≤ (1 + 4 * δ) ^ (k * m) := pow_le_pow_right₀ (by linarith) hr
      _ = ((1 + 4 * δ) ^ k) ^ m := pow_mul _ _ _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) h1 m
  have h4 : (1 / 2 : ℝ) ^ m ≤ (1 - δ) ^ r := by
    calc _ ≤ ((1 - δ) ^ k) ^ m := pow_le_pow_left₀ (by norm_num) h2 m
      _ = (1 - δ) ^ (k * m) := (pow_mul _ _ _).symm
      _ ≤ _ := pow_le_pow_of_le_one (by linarith) (by linarith) hr
  have h5 : ∀ m : ℕ, (1 + q) ^ m ≤ 1 + q * (2 ^ m - 1) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have h6 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ one_le_two
      calc (1 + q) ^ (m + 1) = (1 + q) ^ m * (1 + q) := pow_succ _ _
        _ ≤ (1 + q * (2 ^ m - 1)) * (1 + q) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ ≤ _ := by
            rw [pow_succ]
            nlinarith [mul_nonneg hq (sub_nonneg.2 h6), mul_nonneg (mul_nonneg hq (sub_nonneg.2 h6))
              (sub_nonneg.2 hq1)]
  have h6 : (4 : ℝ) ^ m * (1 / 2) ^ m = 2 ^ m := by
    rw [← mul_pow]
    norm_num
  calc _ ≤ q * 2 ^ m := by nlinarith [h5 m]
    _ = q * 4 ^ m * (1 / 2) ^ m := by rw [mul_assoc, h6]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

variable {K : E → X → X → ℝ} {src dst : E → V} {δ q : ℝ} {k : ℕ}

/-- The weight of a set of links. -/
def linkWeight (K : E → X → X → ℝ) (src dst : E → V) (A : Finset E) (g : V → X) : ℝ :=
  ∏ e ∈ A, K e (g (src e)) (g (dst e))

variable (hKm : ∀ e, Measurable (Function.uncurry (K e))) (hK : ∀ e x y, |K e x y - 1| ≤ δ)

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] in
include hKm in
theorem measurable_linkWeight (A : Finset E) : Measurable (linkWeight K src dst A) :=
  Finset.measurable_fun_prod A fun e _ ↦ measurable_comp_eval (hKm e) (src e) (dst e)

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E] [MeasurableSpace X] in
include hK in
theorem linkWeight_mem (hδ1 : δ < 1) (A : Finset E) (g : V → X) :
    0 ≤ linkWeight K src dst A g ∧ linkWeight K src dst A g ≤ (1 + δ) ^ A.card ∧
      (1 - δ) ^ A.card ≤ linkWeight K src dst A g := by
  have h1 : ∀ e x y, 1 - δ ≤ K e x y ∧ K e x y ≤ 1 + δ := fun e x y ↦ by
    have := abs_le.1 (hK e x y)
    constructor <;> linarith
  refine ⟨prod_nonneg fun e _ ↦ by linarith [(h1 e (g (src e)) (g (dst e))).1], ?_, ?_⟩
  · rw [← prod_const]
    exact prod_le_prod₀ (fun e _ ↦ by linarith [(h1 e (g (src e)) (g (dst e))).1])
      fun e _ ↦ (h1 e _ _).2
  · rw [← prod_const]
    exact prod_le_prod₀ (fun e _ ↦ by linarith) fun e _ ↦ (h1 e _ _).1

include hKm hK

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem integrable_linkWeight (hδ1 : δ < 1) (A : Finset E) :
    Integrable (linkWeight K src dst A) (Measure.pi fun _ : V ↦ μ) :=
  Integrable.of_bound (measurable_linkWeight hKm A).aestronglyMeasurable ((1 + δ) ^ A.card)
    (.of_forall fun g ↦ by
      obtain ⟨h1, h2, -⟩ := linkWeight_mem (src := src) (dst := dst) hK hδ1 A g
      rwa [Real.norm_of_nonneg h1])

omit [DecidableEq V] [Fintype E] in
/-- Removing links from the weight. -/
theorem integral_linkWeight_sdiff_le (hδ1 : δ < 1) {A B : Finset E} (hB : B ⊆ A) :
    (1 - δ) ^ B.card * ∫ g, linkWeight K src dst (A \ B) g ∂Measure.pi (fun _ : V ↦ μ) ≤
      ∫ g, linkWeight K src dst A g ∂Measure.pi fun _ : V ↦ μ := by
  rw [← integral_const_mul]
  refine integral_mono ((integrable_linkWeight μ hKm hK hδ1 _).const_mul _)
    (integrable_linkWeight μ hKm hK hδ1 _) fun g ↦ ?_
  have h1 := (linkWeight_mem (src := src) (dst := dst) hK hδ1 B g).2.2
  have h2 := (linkWeight_mem (src := src) (dst := dst) hK hδ1 (A \ B) g).1
  calc _ ≤ linkWeight K src dst B g * linkWeight K src dst (A \ B) g :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by rw [mul_comm]; exact prod_sdiff hB

/-- **The expansion around a set of spins.** -/
theorem norm_integral_charged_le (hδ : 0 < δ) (hδ1 : δ < 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (h1 : (1 + 4 * δ) ^ k ≤ 1 + q) (h2 : 1 / 2 ≤ (1 - δ) ^ k)
    (hdeg : ∀ v, (univ.filter fun e ↦ src e = v ∨ dst e = v).card ≤ k)
    {z : X → X} (hz : MeasurePreserving z μ μ) (hKz : ∀ e x y, K e (z x) (z y) = K e x y)
    {ω : ℂ} (hω : ω ≠ 1) {ℓ : V → ℕ} {y : V} (hy : ℓ y = 0)
    (hℓ : ∀ e, ℓ (src e) ≤ ℓ (dst e) + 1 ∧ ℓ (dst e) ≤ ℓ (src e) + 1)
    {ψ : X → ℂ} (hψm : Measurable ψ) (hψ : ∀ x, ‖ψ x‖ ≤ 1) :
    ∀ (A : Finset E) (S R : Finset V) (Φ : (V → X) → ℂ) (m : ℕ), R ⊆ S →
      (y ∈ S → y ∈ R) → (∀ e ∈ A, (src e ∈ S → src e ∈ R) ∧ (dst e ∈ S → dst e ∈ R)) →
      (∀ v ∈ R, m ≤ ℓ v) → Measurable Φ → (∀ g, ‖Φ g‖ ≤ 1) →
      (∀ g g', (∀ v ∈ S, g v = g' v) → Φ g = Φ g') → (∀ g, Φ (rotateOn z S g) = ω * Φ g) →
        ‖∫ g, Φ g * ψ (g y) * (linkWeight K src dst A g : ℂ) ∂Measure.pi fun _ : V ↦ μ‖ ≤
          4 ^ R.card * q ^ m * ∫ g, linkWeight K src dst A g ∂Measure.pi fun _ : V ↦ μ := by
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
  intro S R Φ m hRS hyS hAS hmR hΦm hΦ1 hdep hΦz
  have hZ0 : ∀ A : Finset E, 0 ≤ ∫ g, linkWeight K src dst A g ∂Measure.pi fun _ : V ↦ μ :=
    fun A ↦ integral_nonneg fun g ↦ (linkWeight_mem hK hδ1 A g).1
  have hWm := measurable_linkWeight (src := src) (dst := dst) hKm
  have hψy : Measurable fun g : V → X ↦ ψ (g y) := hψm.comp (measurable_pi_apply y)
  -- the integral of a bounded function with the weight
  have htriv : ∀ (A : Finset E) (F : (V → X) → ℂ), (∀ g, ‖F g‖ ≤ 1) →
      ‖∫ g, F g * (linkWeight K src dst A g : ℂ) ∂Measure.pi fun _ : V ↦ μ‖ ≤
        ∫ g, linkWeight K src dst A g ∂Measure.pi fun _ : V ↦ μ := fun A F hF ↦ by
    refine norm_integral_le_of_norm_le (integrable_linkWeight μ hKm hK hδ1 A)
      (.of_forall fun g ↦ ?_)
    have h3 := (linkWeight_mem (src := src) (dst := dst) hK hδ1 A g).1
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
    exact mul_le_of_le_one_left h3 (hF g)
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [pow_zero, mul_one]
    refine (htriv A (fun g ↦ Φ g * ψ (g y)) fun g ↦ ?_).trans
      (le_mul_of_one_le_left (hZ0 A) (one_le_pow₀ (by norm_num)))
    rw [norm_mul]
    exact mul_le_one₀ (hΦ1 g) (norm_nonneg _) (hψ _)
  have hyS' : y ∉ S := fun h ↦ by
    have := hmR y (hyS h)
    omega
  set B := A.filter fun e ↦ src e ∈ R ∨ dst e ∈ R with hB
  have hBA : B ⊆ A := filter_subset _ _
  have hBcard : B.card ≤ k * R.card := by
    have h3 : B ⊆ R.biUnion fun v ↦ univ.filter fun e ↦ src e = v ∨ dst e = v := fun e he ↦ by
      rw [mem_biUnion]
      rcases (mem_filter.1 he).2 with h | h
      · exact ⟨_, h, mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩⟩
      · exact ⟨_, h, mem_filter.2 ⟨mem_univ _, Or.inr rfl⟩⟩
    refine (card_le_card h3).trans (card_biUnion_le.trans ?_)
    refine (sum_le_card_nsmul _ _ k fun v _ ↦ hdeg v).trans_eq ?_
    rw [smul_eq_mul, mul_comm]
  have hAB : ∀ e ∈ A \ B, src e ∉ S ∧ dst e ∉ S := fun e he ↦ by
    obtain ⟨h3, h4⟩ := mem_sdiff.1 he
    have h5 : ¬ (src e ∈ R ∨ dst e ∈ R) := fun h ↦ h4 (mem_filter.2 ⟨h3, h⟩)
    exact ⟨fun h ↦ h5 (Or.inl ((hAS e h3).1 h)), fun h ↦ h5 (Or.inr ((hAS e h3).2 h))⟩
  set r : Finset E → (V → X) → ℝ := fun D g ↦ ∏ e ∈ D, (K e (g (src e)) (g (dst e)) - 1) with hr
  have hrm : ∀ D, Measurable (r D) := fun D ↦ Finset.measurable_fun_prod D fun e _ ↦
    (measurable_comp_eval (hKm e) (src e) (dst e)).sub_const 1
  have hr1 : ∀ D g, |r D g| ≤ δ ^ D.card := fun D g ↦ by
    rw [hr, abs_prod, ← prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun e _ ↦ hK e _ _
  set I : Finset E → ℂ := fun D ↦ ∫ g, Φ g * (r D g : ℂ) * ψ (g y) *
    (linkWeight K src dst (A \ B) g : ℂ) ∂Measure.pi fun _ : V ↦ μ with hI
  have hsum : ∫ g, Φ g * ψ (g y) * (linkWeight K src dst A g : ℂ) ∂Measure.pi (fun _ : V ↦ μ) =
      ∑ D ∈ B.powerset, I D := by
    rw [hI, ← integral_finsetSum]
    · refine integral_congr_ae (.of_forall fun g ↦ ?_)
      have h3 : linkWeight K src dst A g =
          linkWeight K src dst (A \ B) g * ∑ D ∈ B.powerset, r D g := by
        rw [hr, ← prod_one_add, linkWeight, ← prod_sdiff hBA]
        congr 1
        exact prod_congr rfl fun e _ ↦ by ring
      beta_reduce
      rw [h3]
      push_cast
      rw [mul_sum, mul_sum]
      exact sum_congr rfl fun D _ ↦ by ring
    · intro D _
      refine Integrable.of_bound (C := δ ^ D.card * (1 + δ) ^ (A \ B).card)
        ((((hΦm.mul (Complex.measurable_ofReal.comp (hrm D))).mul hψy).mul
          (Complex.measurable_ofReal.comp (hWm _))).aestronglyMeasurable) (.of_forall fun g ↦ ?_)
      obtain ⟨h3, h4, -⟩ := linkWeight_mem (src := src) (dst := dst) hK hδ1 (A \ B) g
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_of_nonneg h3]
      refine mul_le_mul ?_ h4 h3 (by positivity)
      calc _ ≤ 1 * δ ^ D.card * 1 := by
            gcongr
            exacts [hΦ1 g, hr1 D g, hψ _]
        _ = _ := by ring
  -- the term without a factor vanishes
  have hI0 : I ∅ = 0 := by
    have hrot := measurePreserving_rotateOn μ hz S
    have h3 : I ∅ = ω * I ∅ := by
      have h4 : Measurable fun g ↦ Φ g * (r ∅ g : ℂ) * ψ (g y) *
          (linkWeight K src dst (A \ B) g : ℂ) :=
        ((hΦm.mul (Complex.measurable_ofReal.comp (hrm ∅))).mul hψy).mul
          (Complex.measurable_ofReal.comp (hWm _))
      have h5 := integral_map (μ := Measure.pi fun _ : V ↦ μ) hrot.measurable.aemeasurable
        (f := fun g ↦ Φ g * (r ∅ g : ℂ) * ψ (g y) * (linkWeight K src dst (A \ B) g : ℂ))
        h4.aestronglyMeasurable
      rw [hrot.map_eq] at h5
      refine h5.trans ?_
      rw [hI, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      have h6 : linkWeight K src dst (A \ B) (rotateOn z S g) = linkWeight K src dst (A \ B) g :=
        prod_congr rfl fun e he ↦ by
          obtain ⟨h7, h8⟩ := hAB e he
          rw [rotateOn, rotateOn, ite_eq_right h7, ite_eq_right h8]
      have h7 : rotateOn z S g y = g y := ite_eq_right hyS'
      have h8 : ∀ g, r ∅ g = 1 := fun g ↦ prod_empty
      beta_reduce
      rw [h6, h7, hΦz, h8, h8]
      ring
    have h4 : (1 - ω) * I ∅ = 0 := by linear_combination h3
    exact (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hω.symm)
  -- the other terms
  have hID : ∀ D ∈ B.powerset, D ≠ ∅ → ‖I D‖ ≤ (4 * δ) ^ D.card * (q ^ (m - 1) *
      ∫ g, linkWeight K src dst (A \ B) g ∂Measure.pi fun _ : V ↦ μ) := fun D hD hD0 ↦ by
    have hDB := mem_powerset.1 hD
    have hBne : B.Nonempty := (nonempty_iff_ne_empty.2 hD0).mono hDB
    set S' := S ∪ (D.image src ∪ D.image dst) with hS'
    set R' := (D.image src ∪ D.image dst) \ S with hR'
    set Φ' : (V → X) → ℂ := fun g ↦ Φ g * ((r D g / δ ^ D.card : ℝ) : ℂ) with hΦ'
    have hδD : 0 < δ ^ D.card := pow_pos hδ _
    have hR'card : R'.card ≤ D.card := by
      have h3 : R' ⊆ D.image fun e ↦ if src e ∈ S then dst e else src e := fun v hv ↦ by
        obtain ⟨h4, h5⟩ := mem_sdiff.1 hv
        rw [mem_image]
        rcases mem_union.1 h4 with h | h
        · obtain ⟨e, he, rfl⟩ := mem_image.1 h
          exact ⟨e, he, ite_eq_right h5⟩
        · obtain ⟨e, he, rfl⟩ := mem_image.1 h
          refine ⟨e, he, ite_eq_left ?_⟩
          rcases (mem_filter.1 (hDB he)).2 with h | h
          · exact hRS h
          · exact absurd (hRS h) h5
      exact (card_le_card h3).trans card_image_le
    have hind := ih (A \ B) (sdiff_ssubset hBA hBne) S' R' Φ' (m - 1)
      (fun v hv ↦ mem_union_right _ (mem_sdiff.1 hv).1)
      (fun h ↦ mem_sdiff.2 ⟨(mem_union.1 h).resolve_left hyS', hyS'⟩)
      (fun e he ↦ ⟨fun h ↦ mem_sdiff.2 ⟨(mem_union.1 h).resolve_left (hAB e he).1, (hAB e he).1⟩,
        fun h ↦ mem_sdiff.2 ⟨(mem_union.1 h).resolve_left (hAB e he).2, (hAB e he).2⟩⟩)
      (fun v hv ↦ by
        obtain ⟨h4, h5⟩ := mem_sdiff.1 hv
        rcases mem_union.1 h4 with h | h
        · obtain ⟨e, he, rfl⟩ := mem_image.1 h
          rcases (mem_filter.1 (hDB he)).2 with h | h
          · exact absurd (hRS h) h5
          · have h6 := hmR _ h
            have h7 := (hℓ e).2
            omega
        · obtain ⟨e, he, rfl⟩ := mem_image.1 h
          rcases (mem_filter.1 (hDB he)).2 with h | h
          · have h6 := hmR _ h
            have h7 := (hℓ e).1
            omega
          · exact absurd (hRS h) h5)
      (hΦm.mul (Complex.measurable_ofReal.comp ((hrm D).div_const _)))
      (fun g ↦ by
        rw [hΦ', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hδD]
        exact mul_le_one₀ (hΦ1 g) (by positivity) ((div_le_one hδD).2 (hr1 D g)))
      (fun g g' h ↦ by
        have h4 : r D g = r D g' := prod_congr rfl fun e he ↦ by
          rw [h _ (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ he))),
            h _ (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ he)))]
        rw [hΦ']
        beta_reduce
        rw [hdep g g' fun v hv ↦ h v (mem_union_left _ hv), h4])
      (fun g ↦ by
        have h4 : r D (rotateOn z S' g) = r D g := prod_congr rfl fun e he ↦ by
          rw [rotateOn, rotateOn,
            ite_eq_left (mem_union_right _ (mem_union_left _ (mem_image_of_mem _ he))),
            ite_eq_left (mem_union_right _ (mem_union_right _ (mem_image_of_mem _ he))), hKz]
        have h5 : Φ (rotateOn z S' g) = Φ (rotateOn z S g) := hdep _ _ fun v hv ↦ by
          rw [rotateOn, rotateOn, ite_eq_left (mem_union_left _ hv), ite_eq_left hv]
        rw [hΦ']
        beta_reduce
        rw [h4, h5, hΦz, mul_assoc])
    have h3 : I D = ((δ ^ D.card : ℝ) : ℂ) * ∫ g, Φ' g * ψ (g y) *
        (linkWeight K src dst (A \ B) g : ℂ) ∂Measure.pi fun _ : V ↦ μ := by
      rw [hI, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun g ↦ ?_)
      have h4 : (r D g : ℂ) = ((δ ^ D.card : ℝ) : ℂ) * ((r D g / δ ^ D.card : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hδD.ne']
      beta_reduce
      rw [hΦ', h4]
      ring
    rw [h3, norm_mul, Complex.norm_real, Real.norm_of_nonneg hδD.le]
    calc _ ≤ δ ^ D.card * (4 ^ D.card * q ^ (m - 1) *
          ∫ g, linkWeight K src dst (A \ B) g ∂Measure.pi fun _ : V ↦ μ) := by
          refine mul_le_mul_of_nonneg_left (hind.trans ?_) hδD.le
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) hR'card) (by positivity)) (hZ0 _)
      _ = _ := by rw [mul_pow]; ring
  -- the sum
  have hbin : ∑ D ∈ B.powerset, (4 * δ) ^ D.card = (1 + 4 * δ) ^ B.card := by
    rw [← prod_const, prod_one_add]
    exact sum_congr rfl fun D _ ↦ (prod_const _).symm
  have hempty : ∅ ∈ B.powerset := empty_mem_powerset _
  set Y := ∫ g, linkWeight K src dst (A \ B) g ∂Measure.pi fun _ : V ↦ μ with hY
  rw [hsum, ← add_sum_erase _ _ hempty, hI0, zero_add]
  calc _ ≤ ∑ D ∈ B.powerset.erase ∅, (4 * δ) ^ D.card * (q ^ (m - 1) * Y) :=
        norm_sum_le_of_le _ fun D hD ↦ hID D (mem_erase.1 hD).2 (mem_erase.1 hD).1
    _ = ((1 + 4 * δ) ^ B.card - 1) * (q ^ (m - 1) * Y) := by
        rw [← sum_mul, ← hbin, ← add_sum_erase _ _ hempty, card_empty, pow_zero,
          add_sub_cancel_left]
    _ ≤ q * 4 ^ R.card * (1 - δ) ^ B.card * (q ^ (m - 1) * Y) :=
        mul_le_mul_of_nonneg_right (expansion_factor_le hδ.le hδ1 hq hq1 h1 h2 hBcard)
          (mul_nonneg (pow_nonneg hq _) (hZ0 _))
    _ = 4 ^ R.card * q ^ m * ((1 - δ) ^ B.card * Y) := by
        obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ]
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (integral_linkWeight_sdiff_le μ hKm hK hδ1 hBA)
        (mul_nonneg (by positivity) (pow_nonneg hq _))

/-- **Decay of correlations for kernels close to one.** Let every vertex belong to at most `k`
links, `|K_e - 1| ≤ δ` with `(1 + 4 δ)^k ≤ 1 + q`, `q ≤ 1` and `(1 - δ)^k ≥ 1/2`, and let `z`
preserve the measure and the kernels. If `φ(z x) = ω φ(x)` with `ω ≠ 1`, the correlation of `φ(g_x)`
with any function of `g_y` is at most `4 q^{ℓ(x)}`, for a function `ℓ` of the vertices with
`ℓ(y) = 0` that changes by at most one along a link. -/
theorem norm_integral_mul_prod_le (hδ : 0 < δ) (hδ1 : δ < 1) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (h1 : (1 + 4 * δ) ^ k ≤ 1 + q) (h2 : 1 / 2 ≤ (1 - δ) ^ k)
    (hdeg : ∀ v, (univ.filter fun e ↦ src e = v ∨ dst e = v).card ≤ k)
    {z : X → X} (hz : MeasurePreserving z μ μ) (hKz : ∀ e x y, K e (z x) (z y) = K e x y)
    {ω : ℂ} (hω : ω ≠ 1) {ℓ : V → ℕ} {y : V} (hy : ℓ y = 0)
    (hℓ : ∀ e, ℓ (src e) ≤ ℓ (dst e) + 1 ∧ ℓ (dst e) ≤ ℓ (src e) + 1)
    {φ ψ : X → ℂ} (hφm : Measurable φ) (hφ : ∀ x, ‖φ x‖ ≤ 1) (hφz : ∀ x, φ (z x) = ω * φ x)
    (hψm : Measurable ψ) (hψ : ∀ x, ‖ψ x‖ ≤ 1) (x : V) :
    ‖∫ g, φ (g x) * ψ (g y) * (linkWeight K src dst univ g : ℂ) ∂Measure.pi fun _ : V ↦ μ‖ ≤
      4 * q ^ ℓ x * ∫ g, linkWeight K src dst univ g ∂Measure.pi fun _ : V ↦ μ := by
  have h := norm_integral_charged_le μ hKm hK hδ hδ1 hq hq1 h1 h2 hdeg hz hKz hω hy hℓ hψm hψ univ
    {x} {x} (fun g ↦ φ (g x)) (ℓ x) subset_rfl id (fun e _ ↦ ⟨id, id⟩)
    (fun v hv ↦ (congrArg ℓ (mem_singleton.1 hv)).ge) (hφm.comp (measurable_pi_apply x))
    (fun g ↦ hφ _) (fun g g' h ↦ congrArg φ (h x (mem_singleton_self x)))
    (fun g ↦ by rw [rotateOn, ite_eq_left (mem_singleton_self x), hφz])
  rwa [card_singleton, pow_one] at h

end LGT
