/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Net.AngleMonotone

/-!
# An order of the weights of models of angles

* `LGT.IsAngleWeight` — a continuous nonnegative weight on a commutative group, positive at one, and
  admissible for Ginibre's inequality. Products, pull-backs under homomorphisms and integrals over
  some of the angles (`LGT.IsAngleWeight.marginal`) are such weights.
* `LGT.IsLessOrdered w w'` — in every model of angles with a factor `w` the means of the admissible
  functions do not decrease when `w` is replaced by `w'`. The relation is transitive, and is
  preserved by products, pull-backs and **integrals over some of the angles**
  (`LGT.IsLessOrdered.marginal`).
* The heat kernel of the circle with the larger time, and `e^{J cos θ}` with the smaller `J ≥ 0`,
  are less ordered (`LGT.IsLessOrdered.circleHeat`, `LGT.IsLessOrdered.exp_re`).

So the kernels of the products `(A B)^n A` of a product formula can be compared by induction over
the number of steps, without a formula for the integrals over the paths.

This file mentions no gauge theory; it belongs in QICLean.
-/

open MeasureTheory Finset Filter Matrix
open scoped Topology

noncomputable section

namespace LGT

namespace IsPosKernel

variable {X Y : Type*}

/-- The quadratic form of a kernel of positive type. -/
theorem sum_nonneg {k : X → X → ℝ} (h : IsPosKernel k) {ι : Type*} [Fintype ι] (x : ι → X)
    (c : ι → ℝ) : 0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j) := by
  set e := Fintype.equivFin ι with he
  have h1 := (h _ (x ∘ e.symm)).dotProduct_mulVec_nonneg (c ∘ e.symm)
  simp only [dotProduct, mulVec, of_apply, star_trivial, Function.comp_apply, mul_sum] at h1
  rw [Equiv.sum_comp e.symm fun i ↦ ∑ j, c i * (k (x i) (x (e.symm j)) * c (e.symm j))] at h1
  refine h1.trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
  rw [Equiv.sum_comp e.symm fun j ↦ c i * (k (x i) (x j) * c j)]
  exact sum_congr rfl fun j _ ↦ by ring

theorem of_sum_nonneg {k : X → X → ℝ} (hs : ∀ x y, k x y = k y x)
    (h : ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j)) :
    IsPosKernel k := fun n x ↦ by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.ext fun i j ↦ hs (x j) (x i)) fun c ↦ ?_
  simp only [dotProduct, mulVec, of_apply, star_trivial, mul_sum]
  exact (h n x c).trans (le_of_eq (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring))

/-- **The integral over some of the variables** preserves the positive type. -/
theorem marginal [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {ν : Measure Y}
    [IsProbabilityMeasure ν] {k : X × Y → X × Y → ℝ} (h : IsPosKernel k)
    (hc : Continuous (Function.uncurry k)) :
    IsPosKernel fun x x' ↦ ∫ p : Y × Y, k (x, p.1) (x', p.2) ∂ν.prod ν := by
  have hcx : ∀ x x', Continuous fun p : Y × Y ↦ k (x, p.1) (x', p.2) := fun x x' ↦ by
    have h1 : Continuous fun p : Y × Y ↦ (((x, p.1), (x', p.2)) : (X × Y) × (X × Y)) :=
      (continuous_const.prodMk continuous_fst).prodMk (continuous_const.prodMk continuous_snd)
    exact hc.comp h1
  have hi : ∀ x x', Integrable (fun p : Y × Y ↦ k (x, p.1) (x', p.2)) (ν.prod ν) := fun x x' ↦
    (hcx x x').integrable_of_hasCompactSupport (.of_compactSpace _)
  refine of_sum_nonneg (fun x x' ↦ ?_) fun n x c ↦ ?_
  · rw [← integral_prod_swap]
    exact integral_congr_ae (.of_forall fun p ↦ h.symm _ _)
  · have h1 : IsPosKernel fun u v : Y ↦ ∑ i, ∑ j, c i * c j * k (x i, u) (x j, v) := by
      refine of_sum_nonneg (fun u v ↦ ?_) fun m u d ↦ ?_
      · rw [sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by rw [h.symm, mul_comm (c _)]
      · have h2 := h.sum_nonneg (fun q : Fin m × Fin n ↦ (x q.2, u q.1)) fun q ↦ d q.1 * c q.2
        refine h2.trans (le_of_eq ?_)
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun a _ ↦ ?_
        simp only [Fintype.sum_prod_type]
        rw [sum_comm]
        refine sum_congr rfl fun b _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun i _ ↦ ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ ↦ by ring
    have h2c : Continuous fun p : Y × Y ↦ ∑ i, ∑ j, c i * c j * k (x i, p.1) (x j, p.2) :=
      continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
        continuous_const.mul (hcx _ _)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn h2c.continuousOn
    have h3 := h1.integral_nonneg (μ := ν) h2c.measurable fun u v ↦ hC (u, v) (Set.mem_univ _)
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hi _ _).const_mul _] at h3
    refine h3.trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
    rw [integral_finsetSum _ fun j _ ↦ (hi _ _).const_mul _]
    exact sum_congr rfl fun j _ ↦ integral_const_mul _ _

end IsPosKernel

/-! ### Weights -/

/-- **A weight of a model of angles**: continuous, nonnegative, positive at one, and a weight of
Ginibre's inequality. -/
structure IsAngleWeight {Γ : Type*} [CommGroup Γ] [TopologicalSpace Γ] (w : Γ → ℝ) : Prop where
  continuous : Continuous w
  nonneg : ∀ x, 0 ≤ w x
  one_pos : 0 < w 1
  ginibre : IsGinibreWeight w

namespace IsAngleWeight

section Basic

variable {Γ Γ' : Type*} [CommGroup Γ] [TopologicalSpace Γ] [CommGroup Γ'] [TopologicalSpace Γ']
  {w w' : Γ → ℝ}

theorem one : IsAngleWeight fun _ : Γ ↦ (1 : ℝ) :=
  ⟨continuous_const, fun _ ↦ zero_le_one, zero_lt_one, .const 1⟩

theorem mul (h : IsAngleWeight w) (h' : IsAngleWeight w') : IsAngleWeight fun x ↦ w x * w' x :=
  ⟨h.continuous.mul h'.continuous, fun x ↦ mul_nonneg (h.nonneg x) (h'.nonneg x),
    mul_pos h.one_pos h'.one_pos, h.ginibre.mul h'.ginibre⟩

theorem prod {ι : Type*} (s : Finset ι) {w : ι → Γ → ℝ} (h : ∀ i, IsAngleWeight (w i)) :
    IsAngleWeight fun x ↦ ∏ i ∈ s, w i x :=
  ⟨continuous_finsetProd _ fun i _ ↦ (h i).continuous, fun x ↦ prod_nonneg fun i _ ↦
    (h i).nonneg x, prod_pos fun i _ ↦ (h i).one_pos, .prod _ fun i ↦ (h i).ginibre⟩

theorem comp (h : IsAngleWeight w) {φ : Γ' →* Γ} (hφ : Continuous φ) :
    IsAngleWeight fun x ↦ w (φ x) :=
  ⟨h.continuous.comp hφ, fun x ↦ h.nonneg _, by rw [map_one]; exact h.one_pos, h.ginibre.comp φ⟩

end Basic

theorem circleHeat {s : ℝ} (hs : 0 < s) : IsAngleWeight (circleHeat s) :=
  ⟨continuous_circleHeat hs, circleHeat_nonneg hs, circleHeat_one_pos hs,
    isGinibreWeight_circleHeat hs⟩

theorem exp_re {J : ℝ} (hJ : 0 ≤ J) : IsAngleWeight fun x : Circle ↦ Real.exp (J * (x : ℂ).re) :=
  ⟨Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp
    continuous_subtypeVal)), fun _ ↦ (Real.exp_pos _).le, Real.exp_pos _,
    isGinibreWeight_exp_re hJ⟩

section Integral

variable {Γ : Type*} [CommGroup Γ] [TopologicalSpace Γ] [CompactSpace Γ] [MeasurableSpace Γ]
  [BorelSpace Γ] {w : Γ → ℝ}

theorem integrable (h : IsAngleWeight w) (μ : Measure Γ) [IsFiniteMeasure μ] : Integrable w μ :=
  h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem integral_pos (h : IsAngleWeight w) (μ : Measure Γ) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] : 0 < ∫ x, w x ∂μ :=
  h.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _) h.nonneg
    h.one_pos.ne'

/-- **The integral over some of the angles** of a weight is a weight. -/
theorem marginal {Γ' : Type*} [CommGroup Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
    [FirstCountableTopology Γ'] [LocallyCompactSpace Γ']
    [SecondCountableTopology Γ] [IsTopologicalGroup Γ] {μ : Measure Γ} [μ.IsHaarMeasure]
    [IsProbabilityMeasure μ] (hsq : ∀ z : Γ, ∃ y, y * y = z) {W : Γ' × Γ → ℝ}
    (h : IsAngleWeight W) : IsAngleWeight fun x ↦ ∫ u, W (x, u) ∂μ := by
  have hx : ∀ x, Continuous fun u ↦ W (x, u) := fun x ↦
    h.continuous.comp (continuous_const.prodMk continuous_id)
  have hi : ∀ x, Integrable (fun u ↦ W (x, u)) μ := fun x ↦
    (hx x).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine ⟨?_, fun x ↦ integral_nonneg fun u ↦ h.nonneg _, ?_, ?_⟩
  · have h1 := continuous_parametric_integral_of_continuous (μ := μ) (s := Set.univ)
      (f := fun x u ↦ W (x, u)) h.continuous isCompact_univ
    simpa only [Measure.restrict_univ] using h1
  · exact (hx 1).integral_pos_of_hasCompactSupport_nonneg_ne_zero (.of_compactSpace _)
      (fun u ↦ h.nonneg _) (x := 1) h.one_pos.ne'
  · set k : Γ' × Γ → Γ' × Γ → ℝ := fun p q ↦ W (p * q) * W (p * q⁻¹) with hk
    have hkc : Continuous (Function.uncurry k) :=
      (h.continuous.comp (continuous_fst.mul continuous_snd)).mul
        (h.continuous.comp (continuous_fst.mul continuous_snd.inv))
    have h1 : IsPosKernel k := h.ginibre
    have h2 := h1.marginal (ν := μ) hkc
    rw [IsGinibreWeight]
    convert h2 using 3 with x y
    set G : Γ × Γ → ℝ := fun p ↦ W (x * y, p.1) * W (x * y⁻¹, p.2) with hG
    have hmp := measurePreserving_mul_mul_inv (μ := μ) hsq
    have hGc : Continuous G := ((hx (x * y)).comp continuous_fst).mul
      ((hx (x * y⁻¹)).comp continuous_snd)
    have h3 := integral_map (μ := μ.prod μ) hmp.measurable.aemeasurable (f := G)
      hGc.aestronglyMeasurable
    rw [hmp.map_eq] at h3
    rw [← integral_prod_mul]
    exact h3

end Integral

end IsAngleWeight

/-! ### Comparison -/

/-- **More order**: `w'` orders the angles more than `w` if in every model of angles with a factor
`w` the means of the functions of Ginibre's inequality do not decrease when `w` is replaced by
`w'`. -/
def IsLessOrdered {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] (w w' : Γ → ℝ) : Prop :=
  ∀ (Δ : Type) [CommGroup Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]
    [SecondCountableTopology Δ] [MeasurableSpace Δ] [BorelSpace Δ] (m : Measure Δ)
    [m.IsHaarMeasure] [IsProbabilityMeasure m], (∀ z : Δ, ∃ y, y * y = z) →
    ∀ (φ : Δ →* Γ), Continuous φ → ∀ v f : Δ → ℝ, IsAngleWeight v → Continuous f →
      IsGinibreFun f → (∫ x, f x * (v x * w (φ x)) ∂m) * ∫ x, v x * w' (φ x) ∂m ≤
        (∫ x, f x * (v x * w' (φ x)) ∂m) * ∫ x, v x * w (φ x) ∂m

namespace IsLessOrdered

variable {Γ Γ' : Type} [CommGroup Γ] [TopologicalSpace Γ] [CommGroup Γ'] [TopologicalSpace Γ']
  {w w' w'' u u' : Γ → ℝ}

theorem refl (w : Γ → ℝ) : IsLessOrdered w w :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ le_rfl

theorem comp (h : IsLessOrdered w w') {ψ : Γ' →* Γ} (hψ : Continuous ψ) :
    IsLessOrdered (fun x ↦ w (ψ x)) fun x ↦ w' (ψ x) :=
  fun Δ _ _ _ _ _ _ _ m _ _ hsq φ hφ v f hv hfc hf ↦
    h Δ m hsq (ψ.comp φ) (hψ.comp hφ) v f hv hfc hf

/-- Three ratios. -/
theorem mul_le_of_mul_le {a b c a' b' c' : ℝ} (hb : 0 < b') (ha : 0 ≤ a') (hc : 0 ≤ c')
    (h1 : a * b' ≤ b * a') (h2 : b * c' ≤ c * b') : a * c' ≤ c * a' := by
  refine le_of_mul_le_mul_right ?_ hb
  nlinarith [mul_le_mul_of_nonneg_right h1 hc, mul_le_mul_of_nonneg_right h2 ha]

theorem trans (h : IsLessOrdered w w') (h' : IsLessOrdered w' w'') (hw : IsAngleWeight w)
    (hw' : IsAngleWeight w') (hw'' : IsAngleWeight w'') : IsLessOrdered w w'' :=
  fun Δ _ _ _ _ _ _ _ m _ _ hsq φ hφ v f hv hfc hf ↦
    mul_le_of_mul_le ((hv.mul (hw'.comp hφ)).integral_pos m)
      ((hv.mul (hw.comp hφ)).integral_pos m).le ((hv.mul (hw''.comp hφ)).integral_pos m).le
      (h Δ m hsq φ hφ v f hv hfc hf) (h' Δ m hsq φ hφ v f hv hfc hf)

theorem mul_right (h : IsLessOrdered w w') (hu : IsAngleWeight u) :
    IsLessOrdered (fun x ↦ w x * u x) fun x ↦ w' x * u x :=
  fun Δ _ _ _ _ _ _ _ m _ _ hsq φ hφ v f hv hfc hf ↦ by
    have h1 := h Δ m hsq φ hφ (fun x ↦ v x * u (φ x)) f (hv.mul (hu.comp hφ)) hfc hf
    have e1 : ∀ (w : Γ → ℝ) (x : Δ),
        v x * u (φ x) * w (φ x) = v x * (w (φ x) * u (φ x)) := fun w x ↦ by ring
    simpa only [e1] using h1

theorem mul (h : IsLessOrdered w w') (h' : IsLessOrdered u u') (hw : IsAngleWeight w)
    (hw' : IsAngleWeight w') (hu : IsAngleWeight u) (hu' : IsAngleWeight u') :
    IsLessOrdered (fun x ↦ w x * u x) fun x ↦ w' x * u' x := by
  refine (h.mul_right hu).trans ?_ (hw.mul hu) (hw'.mul hu) (hw'.mul hu')
  have h1 := h'.mul_right hw'
  simpa only [mul_comm] using h1

theorem prod {ι : Type*} (s : Finset ι) {w w' : ι → Γ → ℝ} (h : ∀ i, IsLessOrdered (w i) (w' i))
    (hw : ∀ i, IsAngleWeight (w i)) (hw' : ∀ i, IsAngleWeight (w' i)) :
    IsLessOrdered (fun x ↦ ∏ i ∈ s, w i x) fun x ↦ ∏ i ∈ s, w' i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using refl fun _ : Γ ↦ (1 : ℝ)
  | insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih (hw i) (hw' i) (.prod _ hw) (.prod _ hw')

/-- **The heat kernel orders less for larger times.** -/
theorem circleHeat {s s' : ℝ} (hs' : 0 < s') (h : s' ≤ s) :
    IsLessOrdered (circleHeat s) (circleHeat s') := by
  rcases h.eq_or_lt with rfl | h
  · exact refl _
  intro Δ _ _ _ _ _ _ _ m _ _ hsq φ hφ v f hv hfc hf
  have h1 := integral_mul_le_of_heat (μ := m) hsq hv.continuous hv.ginibre hfc hf
    (fun _ : Unit ↦ φ) (fun _ ↦ hφ) (s := fun _ ↦ s') (δ := fun _ ↦ s - s') (fun _ ↦ hs')
    fun _ ↦ sub_pos.2 h
  simpa only [univ_unique, prod_singleton, add_sub_cancel] using h1

/-- **The cosine orders more for larger couplings.** -/
theorem exp_re {J J' : ℝ} (hJ : 0 ≤ J) (h : J ≤ J') : IsLessOrdered
    (fun x : Circle ↦ Real.exp (J * (x : ℂ).re)) fun x ↦ Real.exp (J' * (x : ℂ).re) := by
  intro Δ _ _ _ _ _ _ _ m _ _ hsq φ hφ v f hv hfc hf
  have h0 := hv.mul ((IsAngleWeight.exp_re hJ).comp hφ)
  have h1 := integral_mul_le_of_cos (μ := m) hsq h0.continuous h0.ginibre hfc hf
    (fun _ : Unit ↦ φ) (fun _ ↦ hφ) (δ := fun _ ↦ J' - J) fun _ ↦ sub_nonneg.2 h
  have e1 : ∀ x : Δ, v x * Real.exp (J * (φ x : ℂ).re) * Real.exp ((J' - J) * (φ x : ℂ).re) =
      v x * Real.exp (J' * (φ x : ℂ).re) := fun x ↦ by
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simpa only [univ_unique, prod_singleton, e1] using h1

/-- **The integral over some of the angles** preserves the order. -/
theorem marginal [IsTopologicalGroup Γ] [CompactSpace Γ] [SecondCountableTopology Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] {μ : Measure Γ} [μ.IsHaarMeasure] [IsProbabilityMeasure μ]
    (hsq : ∀ z : Γ, ∃ y, y * y = z) {W W' : Γ' × Γ → ℝ} (h : IsLessOrdered W W')
    (hW : Continuous W) (hW' : Continuous W') :
    IsLessOrdered (fun x ↦ ∫ u, W (x, u) ∂μ) fun x ↦ ∫ u, W' (x, u) ∂μ := by
  intro Δ _ _ _ _ _ _ _ m _ _ hsqΔ φ hφ v f hv hfc hf
  have hsq' : ∀ z : Δ × Γ, ∃ y, y * y = z := by
    rintro ⟨a, b⟩
    obtain ⟨a', ha⟩ := hsqΔ a
    obtain ⟨b', hb⟩ := hsq b
    exact ⟨(a', b'), Prod.ext ha hb⟩
  have hψ : Continuous (φ.prodMap (MonoidHom.id Γ)) :=
    (hφ.comp continuous_fst).prodMk continuous_snd
  have h1 := h (Δ × Γ) (m.prod μ) hsq' (φ.prodMap (MonoidHom.id Γ)) hψ (fun p ↦ v p.1)
    (fun p ↦ f p.1) (hv.comp (φ := MonoidHom.fst Δ Γ) continuous_fst) (hfc.comp continuous_fst)
    (hf.comp (MonoidHom.fst Δ Γ))
  have hint : ∀ {W : Γ' × Γ → ℝ}, Continuous W → ∀ g : Δ → ℝ, Continuous g →
      ∫ p : Δ × Γ, g p.1 * W (φ p.1, p.2) ∂m.prod μ = ∫ x, g x * ∫ u, W (φ x, u) ∂μ ∂m :=
    fun {W} hW g hg ↦ by
      have hi : Integrable (fun p : Δ × Γ ↦ g p.1 * W (φ p.1, p.2)) (m.prod μ) :=
        ((hg.comp continuous_fst).mul (hW.comp hψ)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      rw [integral_prod _ hi]
      exact integral_congr_ae (.of_forall fun x ↦ integral_const_mul (g x) fun u ↦ W (φ x, u))
  have e1 := hint hW (fun x ↦ f x * v x) (hfc.mul hv.continuous)
  have e2 := hint hW' (fun x ↦ f x * v x) (hfc.mul hv.continuous)
  have e3 := hint hW v hv.continuous
  have e4 := hint hW' v hv.continuous
  simp only [mul_assoc] at e1 e2
  rw [← e1, ← e2, ← e3, ← e4]
  exact h1

end IsLessOrdered

end LGT

end
