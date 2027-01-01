/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.KernelDomination
import LGTLean.Net.SurfaceExpansion
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Probability.Independence.Integration

/-!
# Kernels given by paths with charges, and an area law

Let `Y` be a probability space with a map `z` that preserves the measure, `E` a finite set of links
and `m ≥ 1`. A family of positive functions `w_{p,j}` of the configurations `E → Y`, `j ∈ ℤ/m`,
*has the charges* `∂_p(e) ∈ ℤ/m` if the map `z` applied to the variable of `e` changes `w_{p,j}`
into `w_{p,j+∂_p(e)}` (`LGT.IsChargedWeight`). For a gauge theory with a central element `z` this is
`w_{p,j}(U) = exp (-h (β ζ^j tr U_p + h.c.))`.

The kernels `K(x, y)` of the products `(A B)^n A`, with a product kernel `A` and the multiplication
`B` by `Π_p w_{p,0}`, are integrals over paths of the links with positive weights
(`LGTLean/Reduction/PathKernels.lean`). Here the action of `z` on the paths and the charges of the
magnetic factors are recorded too (`LGT.IsChargedPathKernel`), and the result is

`|∫∫ Q(x, y) K(y, a(x)) Φ(x) dx dy| ≤ M r^A 2^{|supp Φ|} ∫∫ Q(x, y) K(y, a(x)) dx dy`,

`Q(x, y) = Π_e q_e(x_e, y_e)`,

for a function `Φ`, `|Φ| ≤ M`, with a charge at the links that needs at least `A` of the `p` to be
compensated, if the magnetic factors are close to one
(`LGT.IsChargedPathKernel.norm_integral_le`). The constants depend neither on `n` nor on the number
of the links, and nothing is assumed on the size of the kernels `q_e`.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Finset

noncomputable section

namespace LGT

universe u

/-! ### Products of measures with densities -/

section Density

variable {E X : Type*} [Fintype E] [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

theorem pi_withDensity {d : E → X → ENNReal} (hd : ∀ e, Measurable (d e))
    [∀ e, SigmaFinite (ν.withDensity (d e))] :
    Measure.pi (fun e ↦ ν.withDensity (d e)) =
      (Measure.pi fun _ : E ↦ ν).withDensity fun x ↦ ∏ e, d e (x e) := by
  classical
  refine Measure.pi_eq fun s hs ↦ ?_
  have h1 : ∀ x : E → X, (Set.univ.pi s).indicator (fun x ↦ ∏ e, d e (x e)) x =
      ∏ e, (s e).indicator (d e) (x e) := fun x ↦ by
    by_cases h : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem h]
      exact prod_congr rfl fun e _ ↦ (Set.indicator_of_mem (h e (Set.mem_univ e)) _).symm
    · rw [Set.indicator_of_notMem h]
      obtain ⟨e, he⟩ : ∃ e, x e ∉ s e := by
        by_contra! h2
        exact h fun e _ ↦ h2 e
      exact (prod_eq_zero (mem_univ e) (Set.indicator_of_notMem he _)).symm
  have h2 : ProbabilityTheory.iIndepFun (fun (e : E) (x : E → X) ↦ (s e).indicator (d e) (x e))
      (Measure.pi fun _ : E ↦ ν) :=
    ProbabilityTheory.iIndepFun_pi (X := fun e ↦ (s e).indicator (d e))
      fun e ↦ ((hd e).indicator (hs e)).aemeasurable
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs), lintegral_congr h1,
    ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun univ _ h2
      fun e ↦ ((hd e).indicator (hs e)).comp (measurable_pi_apply e)]
  refine prod_congr rfl fun e _ ↦ ?_
  rw [withDensity_apply _ (hs e), ← lintegral_indicator (hs e),
    ← (measurePreserving_eval (fun _ : E ↦ ν) e).lintegral_comp ((hd e).indicator (hs e))]

/-- The integral for the product of the measures `d_e ν`. -/
theorem integral_pi_withDensity {d : E → X → ℝ} (hd : ∀ e, Measurable (d e))
    (hd0 : ∀ e x, 0 ≤ d e x) [∀ e, SigmaFinite (ν.withDensity fun x ↦ ENNReal.ofReal (d e x))]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (E → X) → F) :
    ∫ x, f x ∂Measure.pi (fun e ↦ ν.withDensity fun x ↦ ENNReal.ofReal (d e x)) =
      ∫ x, (∏ e, d e (x e)) • f x ∂Measure.pi fun _ : E ↦ ν := by
  rw [pi_withDensity fun e ↦ (hd e).ennreal_ofReal, integral_withDensity_eq_integral_toReal_smul]
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    beta_reduce
    rw [ENNReal.toReal_prod]
    congr 1
    exact prod_congr rfl fun e _ ↦ ENNReal.toReal_ofReal (hd0 _ _)
  · exact Finset.measurable_prod _ fun e _ ↦ (hd e).ennreal_ofReal.comp (measurable_pi_apply e)
  · exact .of_forall fun x ↦ ENNReal.prod_lt_top fun e _ ↦ ENNReal.ofReal_lt_top

end Density

variable {E P : Type*} [Fintype E] [DecidableEq E] [Fintype P] {m : ℕ}

/-! ### Weights with charges -/

/-- **A family of positive functions with charges**: the map `z` applied to the variable of `e`
changes `w_{p,j}` into `w_{p,j+∂_p(e)}`. -/
structure IsChargedWeight {Y : Type*} [MeasurableSpace Y] (z : Y → Y) (T : P → Finset E)
    (bd : P → E → ZMod m) (c : P → ℝ) (w : P → ZMod m → (E → Y) → ℝ) : Prop where
  measurable : ∀ p j, Measurable (w p j)
  local_eq : ∀ p j x y, (∀ e ∈ T p, x e = y e) → w p j x = w p j y
  twist : ∀ p j e x, w p j (twistAt z e x) = w p (j + bd p e) x
  mem : ∀ p j x, Real.exp (-c p) ≤ w p j x ∧ w p j x ≤ Real.exp (c p)

namespace IsChargedWeight

variable {Y : Type*} [MeasurableSpace Y] {z : Y → Y} {T : P → Finset E} {bd : P → E → ZMod m}
  {c c' : P → ℝ} {w w' : P → ZMod m → (E → Y) → ℝ}

omit [Fintype E] [Fintype P] in
theorem pos (h : IsChargedWeight z T bd c w) (p : P) (j : ZMod m) (x : E → Y) : 0 < w p j x :=
  (Real.exp_pos _).trans_le (h.mem p j x).1

omit [Fintype E] [Fintype P] in
/-- The product of weights of the two components of a pair. -/
theorem prod {Y' : Type*} [MeasurableSpace Y'] {z' : Y' → Y'} {w' : P → ZMod m → (E → Y') → ℝ}
    (h : IsChargedWeight z T bd c w) (h' : IsChargedWeight z' T bd c' w') :
    IsChargedWeight (Prod.map z z') T bd (c + c') fun p j (x : E → Y × Y') ↦
      w p j (fun e ↦ (x e).1) * w' p j fun e ↦ (x e).2 where
  measurable p j := by
    have h1 : Measurable fun x : E → Y × Y' ↦ fun e ↦ (x e).1 := by fun_prop
    have h2 : Measurable fun x : E → Y × Y' ↦ fun e ↦ (x e).2 := by fun_prop
    exact ((h.measurable p j).comp h1).mul ((h'.measurable p j).comp h2)
  local_eq p j x y hxy := by
    rw [h.local_eq p j _ (fun e ↦ (y e).1) fun e he ↦ congrArg Prod.fst (hxy e he),
      h'.local_eq p j _ (fun e ↦ (y e).2) fun e he ↦ congrArg Prod.snd (hxy e he)]
  twist p j e x := by
    have h1 : (fun e' ↦ (twistAt (Prod.map z z') e x e').1) = twistAt z e fun e' ↦ (x e').1 := by
      funext e'
      by_cases he : e' = e
      · subst he
        simp [twistAt]
      · simp [twistAt, he]
    have h2 : (fun e' ↦ (twistAt (Prod.map z z') e x e').2) = twistAt z' e fun e' ↦ (x e').2 := by
      funext e'
      by_cases he : e' = e
      · subst he
        simp [twistAt]
      · simp [twistAt, he]
    rw [h1, h2, h.twist, h'.twist]
  mem p j x := by
    rw [Pi.add_apply, neg_add, Real.exp_add, Real.exp_add]
    exact ⟨mul_le_mul (h.mem _ _ _).1 (h'.mem _ _ _).1 (Real.exp_pos _).le (h.pos _ _ _).le,
      mul_le_mul (h.mem _ _ _).2 (h'.mem _ _ _).2 (h'.pos _ _ _).le (Real.exp_pos _).le⟩

variable [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)

/-- The part of the weight with the charge `a`. -/
def part (_ : IsPrimitiveRoot ζ m) (w : P → ZMod m → (E → Y) → ℝ) (hζ' : ζ ^ m = 1) (p : P)
    (a : ZMod m) (x : E → Y) : ℂ :=
  (m : ℂ)⁻¹ * ∑ l : ZMod m, AddChar.zmodChar m hζ' (-(a * l)) * ((w p l x - 1 : ℝ) : ℂ)

theorem norm_zmodChar_eq_one (l : ZMod m) : ‖AddChar.zmodChar m hζ.pow_eq_one l‖ = 1 := by
  rw [AddChar.zmodChar_apply, norm_pow, hζ.norm'_eq_one (NeZero.ne m), one_pow]

omit [Fintype E] [Fintype P] in
/-- **A coupling by weights with charges** for measures that the map preserves. -/
theorem isSurfaceCoupling [DecidableEq P] (h : IsChargedWeight z T bd c w)
    {c₀ : ℝ} (hc₀ : ∀ p, c p ≤ c₀) (hbd : ∀ p, ∀ e ∉ T p, bd p e = 0) {μ : E → Measure Y}
    (hμ : ∀ e, MeasurePreserving z (μ e) (μ e)) :
    IsSurfaceCoupling μ z (AddChar.zmodChar m hζ.pow_eq_one) bd T (fun p ↦ w p 0)
      (part hζ w hζ.pow_eq_one) (Real.exp c₀ - 1) (Real.exp c₀) where
  preserving := hμ
  faithful a ha := by
    rw [AddChar.zmodChar_apply, ← pow_zero ζ] at ha
    exact (ZMod.val_eq_zero a).1 (hζ.pow_inj (ZMod.val_lt a) (NeZero.pos m) ha)
  measurable_F p := h.measurable p 0
  measurable_f p a := by
    refine Measurable.const_mul (Finset.measurable_fun_sum _ fun l _ ↦ Measurable.const_mul
      (Complex.measurable_ofReal.comp ((h.measurable p l).sub_const 1)) _) _
  boundary := hbd
  pos p x := h.pos p 0 x
  one_le p x := by
    calc (1 : ℝ) = Real.exp (c p) * Real.exp (-c p) := by rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul (Real.exp_le_exp.2 (hc₀ p)) (h.mem p 0 x).1 (Real.exp_pos _).le
        (Real.exp_pos _).le
  bounded := ⟨Real.exp c₀, fun p x ↦ (h.mem p 0 x).2.trans (Real.exp_le_exp.2 (hc₀ p))⟩
  eq p x := by
    have hm : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
    have hprim := AddChar.zmodChar_primitive_of_primitive_root m hζ
    simp only [part, ← mul_sum]
    rw [sum_comm]
    have h1 : ∀ l : ZMod m, ∑ a, AddChar.zmodChar m hζ.pow_eq_one (-(a * l)) =
        if l = 0 then (m : ℂ) else 0 := fun l ↦ by
      have h2 := AddChar.sum_mulShift (R := ZMod m) (-l) hprim
      simp only [neg_eq_zero, ZMod.card, mul_neg] at h2
      rw [h2]
      split_ifs <;> simp
    simp only [← sum_mul, h1, ite_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [inv_mul_cancel_left₀ hm]
    push_cast
    ring
  local_f p a x y hxy := by
    unfold part
    simp only [h.local_eq p _ x y hxy]
  charge p a e x := by
    simp only [part, h.twist]
    rw [mul_left_comm]
    congr 1
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (bd p e)) _ _ fun l ↦ ?_
    rw [Equiv.coe_addRight, ← mul_assoc, ← AddChar.map_add_eq_mul]
    congr 3
    ring
  norm_le p a x := by
    have hm : (0 : ℝ) < m := Nat.cast_pos.2 (NeZero.pos m)
    rw [part, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hm]
    refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ ↦ Real.exp c₀ - 1) fun l _ ↦
      ?_).trans (le_of_eq ?_))
    · rw [norm_mul, norm_zmodChar_eq_one hζ, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_le]
      obtain ⟨h1, h2⟩ := h.mem p l x
      have h3 := Real.exp_le_exp.2 (hc₀ p)
      have h4 := Real.add_one_le_exp (-c p)
      have h5 := Real.add_one_le_exp (c p)
      constructor <;> linarith
    · rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]

end IsChargedWeight

/-! ### Kernels given by paths -/

variable {Y : Type u} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ]

/-- **A kernel given by paths with charges.** The paths of a link `e` between `x` and `y` have the
weights `k_e(x, y, ω)` with the integral `q_e(x, y)`. -/
def IsChargedPathKernel (z : Y → Y) (T : P → Finset E) (bd : P → E → ZMod m) (q : E → Y → Y → ℝ)
    (c : P → ℝ) (K : (E → Y) → (E → Y) → ℝ) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (ρ : Measure Ω)
    (_ : IsProbabilityMeasure ρ) (τ : Ω → Ω)
    (k : E → Y → Y → Ω → ℝ) (f : P → ZMod m → (E → Ω) → ℝ), MeasurePreserving τ ρ ρ ∧
    τ^[m] = id ∧ (∀ e x y, ∫ ω, k e x y ω ∂ρ = q e x y) ∧
    (∀ e, Measurable fun p : Y × Y × Ω ↦ k e p.1 p.2.1 p.2.2) ∧ (∀ e x y ω, 0 ≤ k e x y ω) ∧
    (∃ C, ∀ e x y ω, k e x y ω ≤ C) ∧ (∀ e x y ω, k e (z x) (z y) (τ ω) = k e x y ω) ∧
    IsChargedWeight τ T bd c f ∧
    ∀ x y, K x y = ∫ ω, (∏ e, k e (x e) (y e) (ω e)) * ∏ p, f p 0 ω ∂Measure.pi fun _ : E ↦ ρ

/-- A product kernel is given by paths without intermediate points. -/
theorem IsChargedPathKernel.base (z : Y → Y) (T : P → Finset E) (bd : P → E → ZMod m)
    {q : E → Y → Y → ℝ} (hq : ∀ e, Measurable (Function.uncurry (q e))) (hq0 : ∀ e x y, 0 ≤ q e x y)
    (hqC : ∃ C, ∀ e x y, q e x y ≤ C) (hqz : ∀ e x y, q e (z x) (z y) = q e x y) :
    IsChargedPathKernel z T bd q 0 fun x y ↦ ∏ e, q e (x e) (y e) := by
  obtain ⟨C, hC⟩ := hqC
  refine ⟨PUnit, inferInstance, inferInstance, Measure.dirac PUnit.unit, inferInstance, id,
    fun e x y _ ↦ q e x y, fun _ _ _ ↦ 1, .id _, Function.iterate_id _, fun e x y ↦ by simp,
    fun e ↦ (hq e).comp (measurable_fst.prodMk measurable_snd.fst),
    fun e x y _ ↦ hq0 e x y, ⟨C, fun e x y _ ↦ hC e x y⟩, fun e x y _ ↦ hqz e x y,
    ⟨fun p j ↦ measurable_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun p j ω ↦ by simp⟩,
    fun x y ↦ by simp⟩

/-- **One more point of the paths.** -/
theorem IsChargedPathKernel.step [StandardBorelSpace Y] {z : Y → Y} (hzm : z^[m] = id)
    (hz : MeasurePreserving z μ μ) {T : P → Finset E}
    {bd : P → E → ZMod m} {q q' q'' : E → Y → Y → ℝ} {c c' : P → ℝ}
    {K : (E → Y) → (E → Y) → ℝ} (h : IsChargedPathKernel z T bd q c K)
    {w : P → ZMod m → (E → Y) → ℝ}
    (hw : IsChargedWeight z T bd c' w) (hq : ∀ e, Measurable (Function.uncurry (q' e)))
    (hq0 : ∀ e x y, 0 ≤ q' e x y) (hqC : ∃ C, ∀ e x y, q' e x y ≤ C)
    (hqz : ∀ e x y, q' e (z x) (z y) = q' e x y)
    (hqq : ∀ e x y, ∫ u, q e x u * q' e u y ∂μ = q'' e x y) :
    IsChargedPathKernel z T bd q'' (c + c') fun x y ↦
      ∫ u, K x u * ((∏ p, w p 0 u) * ∏ e, q' e (u e) (y e)) ∂Measure.pi fun _ : E ↦ μ := by
  classical
  obtain ⟨Ω, _, _, ρ, _, τ, k, f, hτ, hτm, hkq, hk, hk0, ⟨C, hC⟩, hkz, hf, hK⟩ := h
  obtain ⟨C', hC'⟩ := hqC
  refine ⟨Ω × Y, inferInstance, inferInstance, ρ.prod μ, inferInstance, Prod.map τ z,
    fun e x y ζ ↦ k e x ζ.2 ζ.1 * q' e ζ.2 y,
    fun p j ζ ↦ f p j (fun e ↦ (ζ e).1) * w p j fun e ↦ (ζ e).2, hτ.prod hz,
    by rw [Prod.map_iterate, hτm, hzm, Prod.map_id], fun e x y ↦ ?_, fun e ↦ ?_,
    fun e x y ζ ↦ mul_nonneg (hk0 _ _ _ _) (hq0 _ _ _), ⟨C * C', fun e x y ζ ↦
      mul_le_mul (hC _ _ _ _) (hC' _ _ _) (hq0 _ _ _) ((hk0 e x ζ.2 ζ.1).trans (hC _ _ _ _))⟩,
    fun e x y ζ ↦ by simp only [Prod.map_fst, Prod.map_snd, hkz, hqz], hf.prod hw, fun x y ↦ ?_⟩
  · have h1 : Measurable fun ζ : Ω × Y ↦ k e x ζ.2 ζ.1 * q' e ζ.2 y :=
      ((hk e).comp (measurable_const.prodMk (measurable_snd.prodMk measurable_fst))).mul
        ((hq e).comp (measurable_snd.prodMk measurable_const))
    rw [integral_prod_symm _ (Integrable.of_bound (C := C * C') h1.aestronglyMeasurable
      (.of_forall fun ζ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hk0 _ _ _ _) (hq0 _ _ _))]
        exact mul_le_mul (hC _ _ _ _) (hC' _ _ _) (hq0 _ _ _)
          ((hk0 e x ζ.2 ζ.1).trans (hC _ _ _ _)))), ← hqq]
    simp only [integral_mul_const, hkq]
  · exact ((hk e).comp (measurable_fst.prodMk (measurable_snd.snd.snd.prodMk
      measurable_snd.snd.fst))).mul ((hq e).comp (measurable_snd.snd.snd.prodMk measurable_snd.fst))
  · -- the integral over the paths
    set F : (E → Ω) × (E → Y) → ℝ := fun ζ ↦ ((∏ e, k e (x e) (ζ.2 e) (ζ.1 e)) * ∏ p, f p 0 ζ.1) *
      ((∏ p, w p 0 ζ.2) * ∏ e, q' e (ζ.2 e) (y e)) with hF
    have hFm : Measurable F := by
      refine Measurable.mul (Measurable.mul (Finset.measurable_prod _ fun e _ ↦ ?_)
        (Finset.measurable_prod _ fun p _ ↦ (hf.measurable p 0).comp measurable_fst))
        (Measurable.mul (Finset.measurable_prod _ fun p _ ↦ (hw.measurable p 0).comp measurable_snd)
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
      have a2 : 0 ≤ ∏ p, f p 0 ζ.1 := Finset.prod_nonneg fun _ _ ↦ (hf.pos _ _ _).le
      have a3 : 0 ≤ ∏ p, w p 0 ζ.2 := Finset.prod_nonneg fun _ _ ↦ (hw.pos _ _ _).le
      have a4 : 0 ≤ ∏ e, q' e (ζ.2 e) (y e) := Finset.prod_nonneg fun _ _ ↦ hq0 _ _ _
      have b1 : ∏ e, k e (x e) (ζ.2 e) (ζ.1 e) ≤ ∏ _e : E, C :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hk0 _ _ _ _) fun _ _ ↦ hC _ _ _ _
      have b2 : ∏ p, f p 0 ζ.1 ≤ ∏ p, Real.exp (c p) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (hf.pos _ _ _).le) fun _ _ ↦ (hf.mem _ _ _).2
      have b3 : ∏ p, w p 0 ζ.2 ≤ ∏ p, Real.exp (c' p) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (hw.pos _ _ _).le) fun _ _ ↦ (hw.mem _ _ _).2
      have b4 : ∏ e, q' e (ζ.2 e) (y e) ≤ ∏ _e : E, C' :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hq0 _ _ _) fun _ _ ↦ hC' _ _ _
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg a1 a2) (mul_nonneg a3 a4))]
      exact mul_le_mul (mul_le_mul b1 b2 a2 (a1.trans b1)) (mul_le_mul b3 b4 a4 (a3.trans b3))
        (mul_nonneg a3 a4) (mul_nonneg (a1.trans b1) (a2.trans b2))
    have h1 := (measurePreserving_arrowProdEquivProdArrow Ω Y E (fun _ ↦ ρ)
      fun _ ↦ μ).integral_comp' F
    have h2 : ∀ ζ : E → Ω × Y, F (MeasurableEquiv.arrowProdEquivProdArrow Ω Y E ζ) =
        (∏ e, (k e (x e) (ζ e).2 (ζ e).1 * q' e (ζ e).2 (y e))) *
          ∏ p, (f p 0 (fun e ↦ (ζ e).1) * w p 0 fun e ↦ (ζ e).2) := fun ζ ↦ by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      change ((∏ e, k e (x e) (ζ e).2 (ζ e).1) * ∏ p, f p 0 fun e ↦ (ζ e).1) *
        ((∏ p, w p 0 fun e ↦ (ζ e).2) * ∏ e, q' e (ζ e).2 (y e)) = _
      ring
    simp only [h2] at h1
    rw [h1, integral_prod_symm _ hFi]
    refine integral_congr_ae (.of_forall fun u ↦ ?_)
    beta_reduce
    rw [hF, hK, ← integral_mul_const]

omit [DecidableEq E] in
/-- A kernel in front of an integral over the intermediate points. -/
theorem integral_kernel_assoc {K₁ K : (E → Y) → (E → Y) → ℝ} {r : (E → Y) → ℝ}
    (h₁ : Measurable (Function.uncurry K₁)) (h : Measurable (Function.uncurry K))
    (hr : Measurable r) {C₁ C R : ℝ} (hC₁ : ∀ x y, |K₁ x y| ≤ C₁) (hC : ∀ x y, |K x y| ≤ C)
    (hR : ∀ y, |r y| ≤ R) (x : E → Y) :
    ∫ v, K₁ x v * ∫ u, K v u * r u ∂Measure.pi (fun _ : E ↦ μ) ∂Measure.pi (fun _ : E ↦ μ) =
      ∫ u, (∫ v, K₁ x v * K v u ∂Measure.pi fun _ : E ↦ μ) * r u ∂Measure.pi fun _ : E ↦ μ := by
  have h1 : ∀ v, K₁ x v * ∫ u, K v u * r u ∂Measure.pi (fun _ : E ↦ μ) =
      ∫ u, K₁ x v * K v u * r u ∂Measure.pi (fun _ : E ↦ μ) := fun v ↦ by
    rw [← integral_const_mul]
    simp only [mul_assoc]
  simp only [h1, ← integral_mul_const]
  refine integral_integral_swap (Integrable.of_bound (C := C₁ * C * R) ?_ (.of_forall fun ζ ↦ ?_))
  · exact (((h₁.comp (measurable_const.prodMk measurable_fst)).mul h).mul
      (hr.comp measurable_snd)).aestronglyMeasurable
  · simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h2 := (abs_nonneg _).trans (hC₁ x x)
    have h3 := (abs_nonneg _).trans (hC x x)
    exact mul_le_mul (mul_le_mul (hC₁ _ _) (hC _ _) (abs_nonneg _) h2) (hR _) (abs_nonneg _)
      (mul_nonneg h2 h3)

/-- **The kernels of `(A B)^n A` are given by paths with charges**, for an operator `A` with a
product kernel and the multiplication `B` by `Π_p w_{p,0}`, also with a product kernel `q₁` in
front. The integrals of the weights of the paths are the iterated kernels of the links. -/
theorem HasKernel.exists_isChargedPathKernel [StandardBorelSpace Y] {𝓗 : Type*}
    [NormedAddCommGroup 𝓗]
    [InnerProductSpace ℂ 𝓗] {J : 𝓗 ≃ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun _ : E ↦ μ)} {A B : 𝓗 →L[ℂ] 𝓗}
    {z : Y → Y} (hzm : z^[m] = id) (hz : MeasurePreserving z μ μ) {T : P → Finset E}
    {bd : P → E → ZMod m}
    {q : E → Y → Y → ℝ} (hA : HasKernel J A fun x y ↦ ∏ e, q e (x e) (y e))
    (hq : ∀ e, Measurable (Function.uncurry (q e))) (hq0 : ∀ e x y, 0 ≤ q e x y)
    (hqC : ∃ C, ∀ e x y, q e x y ≤ C) (hqz : ∀ e x y, q e (z x) (z y) = q e x y)
    {w : P → ZMod m → (E → Y) → ℝ} {c : P → ℝ} (hw : IsChargedWeight z T bd c w)
    (hB : ∀ f, J (B f) =ᵐ[Measure.pi fun _ : E ↦ μ] fun u ↦ ((∏ p, w p 0 u : ℝ) : ℂ) * J f u)
    {Q Q' : ℕ → E → Y → Y → ℝ} (hQ0 : Q 0 = q)
    (hQ : ∀ n e x y, ∫ u, Q n e x u * q e u y ∂μ = Q (n + 1) e x y) {q₁ : E → Y → Y → ℝ}
    (hq₁ : ∀ e, Measurable (Function.uncurry (q₁ e))) {C₁ : ℝ} (hq₁C : ∀ x y : E → Y,
      |∏ e, q₁ e (x e) (y e)| ≤ C₁)
    (hQ'0 : ∀ e x y, ∫ u, q₁ e x u * q e u y ∂μ = Q' 0 e x y)
    (hQ' : ∀ n e x y, ∫ u, Q' n e x u * q e u y ∂μ = Q' (n + 1) e x y)
    (hQ'm : ∀ e, Measurable (Function.uncurry (Q' 0 e))) (hQ'p : ∀ e x y, 0 ≤ Q' 0 e x y)
    (hQ'C : ∃ C, ∀ e x y, Q' 0 e x y ≤ C) (hQ'z : ∀ e x y, Q' 0 e (z x) (z y) = Q' 0 e x y)
    (n : ℕ) : ∃ K, HasKernel J ((A * B) ^ n * A) K ∧
      IsChargedPathKernel z T bd (Q n) (n • c) K ∧
      IsChargedPathKernel z T bd (Q' n) (n • c) fun x y ↦
        ∫ v, (∏ e, q₁ e (x e) (v e)) * K v y ∂Measure.pi fun _ : E ↦ μ := by
  have hq₁m : Measurable (Function.uncurry fun x y : E → Y ↦ ∏ e, q₁ e (x e) (y e)) :=
    Finset.measurable_prod _ fun e _ ↦ by
      have h1 : Measurable fun a : (E → Y) × (E → Y) ↦ (a.1 e, a.2 e) := by fun_prop
      exact (hq₁ e).comp h1
  induction n with
  | zero =>
    refine ⟨_, by simpa using hA, ?_, ?_⟩
    · rw [zero_smul, hQ0]
      exact .base z T bd hq hq0 hqC hqz
    · rw [zero_smul]
      convert IsChargedPathKernel.base z T bd hQ'm hQ'p hQ'C hQ'z using 3 with x y
      simp only [← Finset.prod_mul_distrib]
      rw [integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun e u ↦ q₁ e (x e) u * q e u (y e))]
      exact Finset.prod_congr rfl fun e _ ↦ hQ'0 e _ _
  | succ n ih =>
    obtain ⟨K, hK, hKp, hKq⟩ := ih
    refine ⟨fun x y ↦ ∫ u, K x u * ((∏ p, w p 0 u) * ∏ e, q e (u e) (y e))
      ∂Measure.pi fun _ : E ↦ μ, ?_, ?_, ?_⟩
    rotate_left 1
    · have h1 := hKp.step (μ := μ) hzm hz hw hq hq0 hqC hqz (hQ n)
      rwa [← succ_nsmul] at h1
    · have h1 := hKq.step (μ := μ) hzm hz hw hq hq0 hqC hqz (hQ' n)
      rw [← succ_nsmul] at h1
      convert h1 using 3 with x y
      obtain ⟨C, hC⟩ := hK.bounded
      obtain ⟨C', hC'⟩ := hA.bounded
      refine integral_kernel_assoc hq₁m hK.measurable (Measurable.mul
        (Finset.measurable_prod _ fun p _ ↦ hw.measurable p 0)
        (hA.measurable.comp (measurable_id.prodMk measurable_const))) hq₁C hC
        (R := (∏ p, Real.exp (c p)) * C') (fun u ↦ ?_) x
      change |(∏ p, w p 0 u) * ∏ e, q e (u e) (y e)| ≤ _
      rw [abs_mul]
      refine mul_le_mul ?_ (hC' _ _) (abs_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
      rw [abs_of_nonneg (Finset.prod_nonneg fun p _ ↦ (hw.pos p 0 u).le)]
      exact Finset.prod_le_prod₀ (fun p _ ↦ (hw.pos p 0 u).le) fun p _ ↦ (hw.mem p 0 u).2
    · have h1 := hK.mul hA (b := fun u ↦ ∏ p, w p 0 u) (C := ∏ p, Real.exp (c p))
        (Finset.measurable_prod _ fun p _ ↦ hw.measurable p 0) (fun u ↦ by
          rw [abs_of_nonneg (Finset.prod_nonneg fun p _ ↦ (hw.pos p 0 u).le)]
          exact Finset.prod_le_prod₀ (fun p _ ↦ (hw.pos p 0 u).le) fun p _ ↦ (hw.mem p 0 u).2) hB
      have h2 : (A * B) ^ (n + 1) * A = (A * B) ^ n * A * B * A := by
        rw [pow_succ, ← mul_assoc]
      rw [h2]
      exact h1

/-! ### The area law -/

section AreaLaw

variable {z : Y → Y} {T : P → Finset E} {bd : P → E → ZMod m} {c : P → ℝ}
  {K : (E → Y) → (E → Y) → ℝ}

omit [IsProbabilityMeasure μ] [DecidableEq E] in
/-- The integral over the triples of the links. -/
theorem integral_pi_triple [SigmaFinite μ] {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω}
    [SigmaFinite ρ] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ((E → Y) × (E → Y)) × (E → Ω) → F}
    (hf : Integrable f (((Measure.pi fun _ : E ↦ μ).prod (Measure.pi fun _ : E ↦ μ)).prod
      (Measure.pi fun _ : E ↦ ρ))) :
    ∫ ξ : E → (Y × Y) × Ω, f ((fun e ↦ (ξ e).1.1, fun e ↦ (ξ e).1.2), fun e ↦ (ξ e).2)
        ∂Measure.pi (fun _ : E ↦ (μ.prod μ).prod ρ) =
      ∫ x, ∫ y, ∫ ω, f ((x, y), ω) ∂Measure.pi (fun _ : E ↦ ρ) ∂Measure.pi (fun _ : E ↦ μ)
        ∂Measure.pi (fun _ : E ↦ μ) := by
  have h1 := measurePreserving_arrowProdEquivProdArrow (Y × Y) Ω E (fun _ ↦ μ.prod μ) fun _ ↦ ρ
  have h2 := (measurePreserving_arrowProdEquivProdArrow Y Y E (fun _ ↦ μ) fun _ ↦ μ).prod
    (MeasurePreserving.id (Measure.pi fun _ : E ↦ ρ))
  have h4 := (MeasurableEquiv.prodCongr (MeasurableEquiv.arrowProdEquivProdArrow Y Y E)
    (MeasurableEquiv.refl (E → Ω))).measurableEmbedding.comp
      (MeasurableEquiv.arrowProdEquivProdArrow (Y × Y) Ω E).measurableEmbedding
  have h3 := (h2.comp h1).integral_comp (g := f) h4
  rw [← integral_prod (f := fun q : (E → Y) × (E → Y) ↦ ∫ ω, f (q, ω) ∂Measure.pi fun _ : E ↦ ρ)
    hf.integral_prod_left, ← integral_prod _ hf, ← h3]
  rfl

variable [NeZero m] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m)

/-- **The area law for a kernel given by paths with charges.** Let every `p` contain at most `l`
links and every link lie in at most `κ` of them, let the magnetic factors be between `e^{-c₀}` and
`e^{c₀}` with small `c₀`, and let `a_e` be maps of `Y` that commute with `z`. Let `Φ`, `|Φ| ≤ M`,
have the charge `d(e)`, `d(e) = 0` for `e ∉ S`, such that at least `A` of the `p` are needed to
compensate the charge. Then the integral of `Π_e q_e(x_e, y_e) K(y, a(x)) Φ(x)` is at most
`M r^A 2^{|S|}` times that without `Φ`. -/
theorem IsChargedPathKernel.norm_integral_le [DecidableEq P] (hz : MeasurePreserving z μ μ)
    {q₀ : E → Y → Y → ℝ} (h : IsChargedPathKernel z T bd q₀ c K) {c₀ : ℝ} (hc0 : 0 ≤ c₀)
    (hc₀ : ∀ p, c p ≤ c₀) (hbd : ∀ p, ∀ e ∉ T p, bd p e = 0) {q : E → Y → Y → ℝ}
    (hq : ∀ e, Measurable (Function.uncurry (q e))) (hq0 : ∀ e x y, 0 ≤ q e x y)
    (hqC : ∃ C, ∀ e x y, q e x y ≤ C) (hqz : ∀ e x y, q e (z x) (z y) = q e x y)
    {a : E → Y → Y} (ha : ∀ e, Measurable (a e)) (haz : ∀ e x, a e (z x) = z (a e x))
    {Φ : (E → Y) → ℂ} (hΦ : Measurable Φ) {M : ℝ} (hM : ∀ x, ‖Φ x‖ ≤ M) {d : E → ZMod m}
    (hd : ∀ e x, Φ (twistAt z e x) = AddChar.zmodChar m hζ.pow_eq_one (d e) * Φ x) {S : Finset E}
    (hS : ∀ e ∉ S, d e = 0) {A : ℕ}
    (hA : ∀ j : P → ZMod m, (∀ e, d e + ∑ p, j p * bd p e = 0) → A ≤ #{p | j p ≠ 0}) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1) {κ l : ℕ} (hκ : ∀ e, #{p | e ∈ T p} ≤ κ) (hl : ∀ p, #(T p) ≤ l)
    (hcond : (Real.exp c₀ * (1 + m * ((Real.exp c₀ - 1) * 2 ^ l / r))) ^ κ ≤ 2) :
    ‖∫ x, ∫ y, ((∏ e, q e (x e) (y e)) * K y (fun e ↦ a e (x e))) • Φ x
        ∂Measure.pi (fun _ : E ↦ μ) ∂Measure.pi (fun _ : E ↦ μ)‖ ≤
      M * (r ^ A * 2 ^ #S) * ∫ x, ∫ y, (∏ e, q e (x e) (y e)) * K y (fun e ↦ a e (x e))
        ∂Measure.pi (fun _ : E ↦ μ) ∂Measure.pi (fun _ : E ↦ μ) := by
  obtain ⟨Ω, _, _, ρ, _, τ, k, f, hτ, -, -, hk, hk0, ⟨C, hC⟩, hkz, hf, hK⟩ := h
  obtain ⟨C', hC'⟩ := hqC
  -- the measures of the links
  set δ : E → (Y × Y) × Ω → ℝ := fun e ξ ↦ q e ξ.1.1 ξ.1.2 * k e ξ.1.2 (a e ξ.1.1) ξ.2 with hδ
  have hδm : ∀ e, Measurable (δ e) := fun e ↦ ((hq e).comp measurable_fst).mul
    ((hk e).comp (measurable_fst.snd.prodMk
      (((ha e).comp measurable_fst.fst).prodMk measurable_snd)))
  have hδ0 : ∀ e ξ, 0 ≤ δ e ξ := fun e ξ ↦ mul_nonneg (hq0 _ _ _) (hk0 _ _ _ _)
  have hδC : ∀ e ξ, δ e ξ ≤ C' * C := fun e ξ ↦ mul_le_mul (hC' _ _ _) (hC _ _ _ _)
    (hk0 _ _ _ _) ((hq0 e ξ.1.1 ξ.1.2).trans (hC' _ _ _))
  set ν : Measure ((Y × Y) × Ω) := (μ.prod μ).prod ρ with hν
  set σ : (Y × Y) × Ω → (Y × Y) × Ω := Prod.map (Prod.map z z) τ with hσ
  have hσν : MeasurePreserving σ ν ν := (hz.prod hz).prod hτ
  have hδσ : ∀ e ξ, δ e (σ ξ) = δ e ξ := fun e ξ ↦ by
    change q e (z ξ.1.1) (z ξ.1.2) * k e (z ξ.1.2) (a e (z ξ.1.1)) (τ ξ.2) = _
    rw [hqz, haz, hkz]
  set π : E → Measure ((Y × Y) × Ω) := fun e ↦ ν.withDensity fun ξ ↦ ENNReal.ofReal (δ e ξ) with hπ
  have hπf : ∀ e, IsFiniteMeasure (π e) := fun e ↦ by
    refine isFiniteMeasure_withDensity (ne_of_lt ?_)
    refine (lintegral_mono fun ξ ↦ ENNReal.ofReal_le_ofReal (hδC e ξ)).trans_lt ?_
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.ofReal_lt_top
  have hπσ : ∀ e, MeasurePreserving σ (π e) (π e) := fun e ↦ by
    refine ⟨hσν.measurable, Measure.ext fun s hs ↦ ?_⟩
    rw [Measure.map_apply hσν.measurable hs, withDensity_apply _ (hσν.measurable hs),
      withDensity_apply _ hs, ← hσν.setLIntegral_comp_preimage hs (hδm e).ennreal_ofReal]
    exact lintegral_congr fun ξ ↦ by rw [hδσ]
  -- the weights of the plaquettes
  have hw : IsChargedWeight σ T bd c fun p j (ξ : E → (Y × Y) × Ω) ↦ f p j fun e ↦ (ξ e).2 := by
    have h1 : IsChargedWeight (Prod.map z z) T bd 0
        fun (_ : P) (_ : ZMod m) (_ : E → Y × Y) ↦ (1 : ℝ) :=
      ⟨fun _ _ ↦ measurable_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩
    simpa only [zero_add, one_mul] using h1.prod hf
  have hsc := hw.isSurfaceCoupling hζ hc₀ hbd hπσ
  -- the integrals over the links
  have hint : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
      [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] (Ψ : (E → Y) → F),
      Measurable Ψ → ∀ M' : ℝ, (∀ x, ‖Ψ x‖ ≤ M') →
      ∫ ξ, (∏ p, f p 0 fun e ↦ (ξ e).2) • Ψ (fun e ↦ (ξ e).1.1) ∂Measure.pi π =
        ∫ x, ∫ y, ((∏ e, q e (x e) (y e)) * K y (fun e ↦ a e (x e))) • Ψ x
          ∂Measure.pi (fun _ : E ↦ μ) ∂Measure.pi (fun _ : E ↦ μ) := fun Ψ hΨ M' hΨM ↦ by
    rw [hπ, integral_pi_withDensity hδm hδ0]
    set g : ((E → Y) × (E → Y)) × (E → Ω) → _ := fun ξ ↦ ((∏ e, δ e ((ξ.1.1 e, ξ.1.2 e), ξ.2 e)) *
      ∏ p, f p 0 ξ.2) • Ψ ξ.1.1 with hg
    have hgm : Measurable fun ξ : ((E → Y) × (E → Y)) × (E → Ω) ↦
        (∏ e, δ e ((ξ.1.1 e, ξ.1.2 e), ξ.2 e)) * ∏ p, f p 0 ξ.2 := by
      refine Measurable.mul (Finset.measurable_prod _ fun e _ ↦ (hδm e).comp ?_)
        (Finset.measurable_prod _ fun p _ ↦ (hf.measurable p 0).comp measurable_snd)
      fun_prop
    have hgi : Integrable g (((Measure.pi fun _ : E ↦ μ).prod (Measure.pi fun _ : E ↦ μ)).prod
        (Measure.pi fun _ : E ↦ ρ)) := by
      refine Integrable.of_bound (hgm.smul (hΨ.comp measurable_fst.fst)).aestronglyMeasurable
        (((∏ _e : E, C' * C) * ∏ p, Real.exp (c p)) * M') (.of_forall fun ξ ↦ ?_)
      have a1 : 0 ≤ ∏ e, δ e ((ξ.1.1 e, ξ.1.2 e), ξ.2 e) := prod_nonneg fun _ _ ↦ hδ0 _ _
      have a2 : 0 ≤ ∏ p, f p 0 ξ.2 := prod_nonneg fun _ _ ↦ (hf.pos _ _ _).le
      have b1 : ∏ e, δ e ((ξ.1.1 e, ξ.1.2 e), ξ.2 e) ≤ ∏ _e : E, C' * C :=
        Finset.prod_le_prod₀ (fun _ _ ↦ hδ0 _ _) fun _ _ ↦ hδC _ _
      have b2 : ∏ p, f p 0 ξ.2 ≤ ∏ p, Real.exp (c p) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ (hf.pos _ _ _).le) fun _ _ ↦ (hf.mem _ _ _).2
      rw [hg, norm_smul, Real.norm_of_nonneg (mul_nonneg a1 a2)]
      exact mul_le_mul (mul_le_mul b1 b2 a2 (a1.trans b1)) (hΨM _) (norm_nonneg _)
        (mul_nonneg (a1.trans b1) (a2.trans b2))
    have h1 := integral_pi_triple hgi
    rw [← hν] at h1
    calc _ = ∫ ξ : E → (Y × Y) × Ω, g ((fun e ↦ (ξ e).1.1, fun e ↦ (ξ e).1.2), fun e ↦ (ξ e).2)
          ∂Measure.pi (fun _ : E ↦ ν) := by
          refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
          simp only [hg, smul_smul]
      _ = _ := by
        rw [h1]
        refine integral_congr_ae (.of_forall fun x ↦ integral_congr_ae (.of_forall fun y ↦ ?_))
        simp only [hg]
        rw [integral_smul_const, hK, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        simp only [hδ, prod_mul_distrib]
        ring
  have key := hsc.norm_integral_mul_surface_le (K := 2) hr0 hr1 one_le_two
    (sub_nonneg.2 (Real.one_le_exp hc0)) (Real.one_le_exp hc0) hκ hl
    (by rwa [ZMod.card]) _ univ le_rfl S S subset_rfl (fun _ _ _ _ he ↦ he)
    (fun ξ ↦ Φ fun e ↦ (ξ e).1.1) d A M (hΦ.comp (by fun_prop)) (fun ξ ↦ hM _)
    (fun e ξ ↦ by
      have h3 : (fun e' ↦ (twistAt σ e ξ e').1.1) = twistAt z e fun e' ↦ (ξ e').1.1 := by
        funext e'
        by_cases h : e' = e
        · subst h
          simp [twistAt, hσ]
        · simp [twistAt, h]
      rw [h3, hd]) hS hA
  have h4 := hint Φ hΦ M hM
  have h5 := hint (fun _ ↦ (1 : ℝ)) measurable_const 1 fun _ ↦ by simp
  simp only [smul_eq_mul, mul_one] at h5
  rw [← h4, ← h5]
  refine le_trans (le_of_eq ?_) key
  congr 1
  exact integral_congr_ae (.of_forall fun ξ ↦ by
    beta_reduce
    rw [Complex.real_smul, mul_comm])

end AreaLaw

end LGT

end
