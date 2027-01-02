/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.PureGauge.CompactTwoField
import LGTLean.Net.KernelCoupling

/-!
# Matter variables and the unitary gauge for a compact group

Let `G` be a compact group, with a variable `U_e` on every link of a graph and a matter variable
`φ_v` at every vertex. Every configuration is `(φ · W, φ)` for a configuration `W` of the links
alone, `φ · W` the gauge transform (`LGT.CompactGroup.dress`), and this map preserves the measure.
A new value of `U_e` is a multiplication of `W_e`, and a new value of `φ_v` is a gauge
transformation of `W` at `v`.

* `LGT.CompactGroup.updateGain_link_le`, `LGT.CompactGroup.updateGain_vertex_le`: a function `F ≥ 0`
  of both kinds of variables gives the function `f(W) = (∫ F(φ · W, φ)² dφ) ^ (1/2)` of the links
  (`LGT.CompactGroup.undress`), whose mean products are at least those of `F`.
* `LGT.CompactGroup.updateGain_link_withMatter`, `LGT.CompactGroup.updateGain_vertex_withMatter`: a
  function of the links gives the function `F(φ · W, φ) = f(W)` with the same mean products.

So the lowest energy of the theory with matter variables is that of the links with a charge term.
For a finite group this is `LGT.MatterVariables.lowest_eq`.
-/

open MeasureTheory Function Finset
open scoped ENNReal

noncomputable section

namespace LGT.CompactGroup

open GroupElement (gaugeAct)

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] {V E : Type*} [DecidableEq V]
  [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)

/-- **The configuration with the links `φ · W` and the matter variables `φ`.** -/
def dress (φ : V → G) (W : E → G) : E ⊕ V → G := Sum.elim (gaugeAct (Λ := Λ) φ W) φ

omit [CompactSpace G] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem measurable_dress : Measurable fun p : (V → G) × (E → G) ↦ dress Λ p.1 p.2 := by
  refine measurable_pi_iff.2 fun u ↦ ?_
  rcases u with e | v
  · have h1 : ∀ v, Measurable fun p : (V → G) × (E → G) ↦ p.1 v := fun v ↦
      (measurable_pi_apply v).comp measurable_fst
    exact ((h1 _).mul ((measurable_pi_apply e).comp measurable_snd)).mul (h1 _).inv
  · exact (measurable_pi_apply v).comp measurable_fst

omit [DecidableEq V] [DecidableEq E] in
theorem measurePreserving_dress : MeasurePreserving (fun p : (V → G) × (E → G) ↦ dress Λ p.1 p.2)
    ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ)) (Measure.pi fun _ : E ⊕ V ↦ μ) := by
  have h1 : MeasurePreserving (fun p : (V → G) × (E → G) ↦ (p.1, gaugeAct (Λ := Λ) p.1 p.2))
      ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ))
      ((Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ)) :=
    (MeasurePreserving.id _).skew_product (g := fun φ W ↦ gaugeAct (Λ := Λ) φ W)
      (measurable_pi_iff.2 fun e ↦ (measurable_pi_apply (Sum.inl e)).comp (measurable_dress Λ))
      (.of_forall fun φ ↦ (measurePreserving_gaugeAct μ Λ φ).map_eq)
  have h2 := (measurePreserving_sumPiEquivProdPi_symm fun _ : E ⊕ V ↦ μ).comp
    ((Measure.measurePreserving_swap (μ := Measure.pi fun _ : V ↦ μ)
      (ν := Measure.pi fun _ : E ↦ μ)).comp h1)
  convert h2 using 1
  funext p u
  rcases u with e | v <;> rfl

variable {Λ}

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [Fintype V] [Fintype E] in
/-- A multiplication of `W_e` is a new value of `U_e`. -/
theorem dress_mulSingle (φ : V → G) (W : E → G) (e : E) (k : G) :
    dress Λ φ (Pi.mulSingle e k * W) =
      update (dress Λ φ W) (.inl e) (φ (Λ.src e) * k * (W e * (φ (Λ.dst e))⁻¹)) := by
  funext u
  rcases u with e' | v
  · by_cases h : e' = e
    · subst h
      simp [dress, gaugeAct, mul_assoc]
    · simp [dress, gaugeAct, h]
  · simp [dress]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [Fintype V] [Fintype E] in
/-- A gauge transformation of `W` is a new value of `φ_v`. -/
theorem dress_gaugeAct (φ : V → G) (W : E → G) (v : V) (k : G) :
    dress Λ (φ * Pi.mulSingle v k⁻¹) (gaugeAct (Λ := Λ) (Pi.mulSingle v k) W) =
      update (dress Λ φ W) (.inr v) (φ v * k⁻¹) := by
  have h1 : φ * Pi.mulSingle v k⁻¹ * Pi.mulSingle v k = φ := by
    rw [mul_assoc, ← Pi.mulSingle_mul, inv_mul_cancel, Pi.mulSingle_one, mul_one]
  funext u
  rcases u with e | w
  · simp [dress, GroupElement.gaugeAct_gaugeAct, h1]
  · by_cases h : w = v
    · subst h; simp [dress]
    · simp [dress, h]

section Gains

variable {F : (E ⊕ V → G) → ℝ≥0∞}

/-- The mean product for a link, in the unitary gauge. -/
theorem updateGain_link (hF : Measurable F) (e : E) : updateGain μ (.inl e) F =
    ∫⁻ p : (V → G) × (E → G), ∫⁻ k, F (dress Λ p.1 p.2) *
      F (dress Λ p.1 (Pi.mulSingle e k * p.2)) ∂μ
        ∂(Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ) := by
  have hup : Measurable fun p : (E ⊕ V → G) × G ↦ F p.1 * F (update p.1 (.inl e) p.2) :=
    (hF.comp measurable_fst).mul (hF.comp measurable_update')
  rw [updateGain, ← (measurePreserving_dress μ Λ).lintegral_comp hup.lintegral_prod_right']
  refine lintegral_congr fun p ↦ ?_
  have h1 := (measurePreserving_mul_right μ (p.2 e * (p.1 (Λ.dst e))⁻¹)).comp
    (measurePreserving_mul_left μ (p.1 (Λ.src e)))
  simp only [dress_mulSingle]
  exact (h1.lintegral_comp (hup.comp (measurable_prodMk_left (x := dress Λ p.1 p.2)))).symm

/-- The mean product for a vertex, in the unitary gauge. -/
theorem updateGain_vertex (hF : Measurable F) (v : V) : updateGain μ (.inr v) F =
    ∫⁻ p : (V → G) × (E → G), ∫⁻ k, F (dress Λ p.1 p.2) *
      F (dress Λ (p.1 * Pi.mulSingle v k⁻¹) (gaugeAct (Λ := Λ) (Pi.mulSingle v k) p.2)) ∂μ
        ∂(Measure.pi fun _ ↦ μ).prod (Measure.pi fun _ ↦ μ) := by
  have hup : Measurable fun p : (E ⊕ V → G) × G ↦ F p.1 * F (update p.1 (.inr v) p.2) :=
    (hF.comp measurable_fst).mul (hF.comp measurable_update')
  rw [updateGain, ← (measurePreserving_dress μ Λ).lintegral_comp hup.lintegral_prod_right']
  refine lintegral_congr fun p ↦ ?_
  have h1 := (measurePreserving_mul_left μ (p.1 v)).comp (Measure.measurePreserving_inv μ)
  simp only [dress_gaugeAct]
  exact (h1.lintegral_comp (hup.comp (measurable_prodMk_left (x := dress Λ p.1 p.2)))).symm

/-- **The function of the links** that belongs to a function of the links and the vertices. -/
def undress (F : (E ⊕ V → G) → ℝ≥0∞) (W : E → G) : ℝ≥0∞ :=
  (∫⁻ φ, F (dress Λ φ W) ^ 2 ∂Measure.pi fun _ ↦ μ) ^ (1 / 2 : ℝ)

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
theorem measurable_undress (hF : Measurable F) : Measurable (undress (Λ := Λ) μ F) :=
  ((hF.comp (measurable_dress Λ)).pow_const 2).lintegral_prod_left'.pow_const _

omit [DecidableEq V] [DecidableEq E] in
/-- An integral of a function of both kinds of variables. -/
theorem lintegral_dress {u : (E ⊕ V → G) → ℝ≥0∞} (hu : Measurable u) :
    ∫⁻ U, u U ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ W, ∫⁻ φ, u (dress Λ φ W) ∂(Measure.pi fun _ ↦ μ) ∂Measure.pi fun _ ↦ μ := by
  rw [← (measurePreserving_dress μ Λ).lintegral_comp hu]
  exact lintegral_prod_symm _ (hu.comp (measurable_dress Λ)).aemeasurable

omit [DecidableEq V] [DecidableEq E] in
theorem lintegral_sq_undress (hF : Measurable F) :
    ∫⁻ W, undress (Λ := Λ) μ F W ^ 2 ∂(Measure.pi fun _ ↦ μ) =
      ∫⁻ U, F U ^ 2 ∂Measure.pi fun _ ↦ μ := by
  rw [lintegral_dress (Λ := Λ) μ (hF.pow_const 2)]
  exact lintegral_congr fun W ↦ sq_sqrt _

omit [DecidableEq V] [DecidableEq E] in
/-- The constraints. -/
theorem setLIntegral_sq_undress (hF : Measurable F) {S : Set (E → G)} {S' : Set (E ⊕ V → G)}
    (hS : MeasurableSet S) (hS' : MeasurableSet S') (h : ∀ φ W, dress Λ φ W ∈ S' → W ∈ S) :
    ∫⁻ U in S', F U ^ 2 ∂(Measure.pi fun _ ↦ μ) ≤
      ∫⁻ W in S, undress (Λ := Λ) μ F W ^ 2 ∂Measure.pi fun _ ↦ μ := by
  rw [← lintegral_indicator hS', ← lintegral_indicator hS,
    lintegral_dress (Λ := Λ) μ ((hF.pow_const 2).indicator hS')]
  refine lintegral_mono fun W ↦ ?_
  by_cases hW : W ∈ S
  · rw [Set.indicator_of_mem hW, undress, sq_sqrt]
    exact lintegral_mono fun φ ↦ Set.indicator_le_self' (fun _ _ ↦ bot_le) _
  · rw [Set.indicator_of_notMem hW, lintegral_congr fun φ ↦
      Set.indicator_of_notMem (fun h' ↦ hW (h φ W h')) _, lintegral_zero]

omit [SecondCountableTopology G] in
/-- An integral over the configurations and one more value, in another order. -/
theorem lintegral_prod_swap_right {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {α : Measure A} {β : Measure B} [SFinite α] [SFinite β] {u : A → B → G → ℝ≥0∞}
    (hu : Measurable fun q : (A × B) × G ↦ u q.1.1 q.1.2 q.2) :
    ∫⁻ p : A × B, ∫⁻ k, u p.1 p.2 k ∂μ ∂α.prod β = ∫⁻ k, ∫⁻ W, ∫⁻ φ, u φ W k ∂α ∂β ∂μ := by
  rw [lintegral_lintegral_swap hu.aemeasurable]
  refine lintegral_congr fun k ↦ ?_
  exact lintegral_prod_symm (fun p : A × B ↦ u p.1 p.2 k)
    (hu.comp (measurable_id.prodMk measurable_const)).aemeasurable

/-- The mean product of a function of the links and its transforms by multiplications of `U_e`. -/
def linkGain (e : E) (f : (E → G) → ℝ≥0∞) : ℝ≥0∞ :=
  averageGain (Measure.pi fun _ : E ↦ μ) μ (fun k U ↦ Pi.mulSingle e k * U) f

variable (Λ) in
/-- The mean product of a function of the links and its gauge transforms at `v`. -/
def vertexGain (v : V) (f : (E → G) → ℝ≥0∞) : ℝ≥0∞ :=
  averageGain (Measure.pi fun _ : E ↦ μ) μ (fun k U ↦ gaugeAct (Λ := Λ) (Pi.mulSingle v k) U) f

omit [CompactSpace G] [DecidableEq V] [Fintype V] [Fintype E] in
theorem measurable_link_integrand (hF : Measurable F) (e : E) :
    Measurable fun q : ((V → G) × (E → G)) × G ↦ F (dress Λ q.1.1 q.1.2) *
      F (dress Λ q.1.1 (Pi.mulSingle e q.2 * q.1.2)) :=
  (hF.comp ((measurable_dress Λ).comp measurable_fst)).mul (hF.comp ((measurable_dress Λ).comp
    ((measurable_fst.comp measurable_fst).prodMk ((measurable_linkAct e).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))))

omit [CompactSpace G] [DecidableEq E] [Fintype V] [Fintype E] in
theorem measurable_vertex_integrand (hF : Measurable F) (v : V) :
    Measurable fun q : ((V → G) × (E → G)) × G ↦ F (dress Λ q.1.1 q.1.2) *
      F (dress Λ (q.1.1 * Pi.mulSingle v q.2⁻¹)
        (gaugeAct (Λ := Λ) (Pi.mulSingle v q.2) q.1.2)) := by
  have h1 : Measurable fun q : ((V → G) × (E → G)) × G ↦ q.1.1 * Pi.mulSingle v q.2⁻¹ := by
    refine measurable_pi_iff.2 fun w ↦ ((measurable_pi_apply w).comp
      (measurable_fst.comp measurable_fst)).mul ?_
    by_cases h : w = v
    · subst h
      have h2 : Measurable fun q : ((V → G) × (E → G)) × G ↦ q.2⁻¹ := measurable_snd.inv
      simpa using h2
    · simp [Pi.mulSingle_eq_of_ne h]
  exact (hF.comp ((measurable_dress Λ).comp measurable_fst)).mul (hF.comp ((measurable_dress Λ).comp
    (h1.prodMk ((measurable_vertexAct (Λ := Λ) v).comp
      (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))))

/-- The mean product for a link, with the integral over the gauge transformations first. -/
theorem updateGain_link' (hF : Measurable F) (e : E) : updateGain μ (.inl e) F =
    ∫⁻ k, ∫⁻ W, ∫⁻ φ, F (dress Λ φ W) * F (dress Λ φ (Pi.mulSingle e k * W))
      ∂(Measure.pi fun _ ↦ μ) ∂(Measure.pi fun _ ↦ μ) ∂μ := by
  have h1 := lintegral_prod_swap_right (α := Measure.pi fun _ : V ↦ μ)
    (β := Measure.pi fun _ : E ↦ μ) μ (u := fun (φ : V → G) (W : E → G) (k : G) ↦ F (dress Λ φ W) *
      F (dress Λ φ (Pi.mulSingle e k * W))) (measurable_link_integrand hF e)
  exact (updateGain_link (Λ := Λ) μ hF e).trans h1

/-- The mean product for a vertex, with the integral over the gauge transformations first. -/
theorem updateGain_vertex' (hF : Measurable F) (v : V) : updateGain μ (.inr v) F =
    ∫⁻ k, ∫⁻ W, ∫⁻ φ, F (dress Λ φ W) * F (dress Λ (φ * Pi.mulSingle v k⁻¹)
      (gaugeAct (Λ := Λ) (Pi.mulSingle v k) W))
        ∂(Measure.pi fun _ ↦ μ) ∂(Measure.pi fun _ ↦ μ) ∂μ := by
  have h1 := lintegral_prod_swap_right (α := Measure.pi fun _ : V ↦ μ)
    (β := Measure.pi fun _ : E ↦ μ) μ (u := fun (φ : V → G) (W : E → G) (k : G) ↦ F (dress Λ φ W) *
      F (dress Λ (φ * Pi.mulSingle v k⁻¹) (gaugeAct (Λ := Λ) (Pi.mulSingle v k) W)))
        (by exact measurable_vertex_integrand (Λ := Λ) hF v)
  exact (updateGain_vertex (Λ := Λ) μ hF v).trans h1

/-- **A new value of a link** in the unitary gauge. -/
theorem updateGain_link_le (hF : Measurable F) (e : E) :
    updateGain μ (.inl e) F ≤ linkGain μ e (undress (Λ := Λ) μ F) := by
  have hm : ∀ W : E → G, Measurable fun φ : V → G ↦ F (dress Λ φ W) := fun W ↦
    hF.comp ((measurable_dress Λ).comp measurable_prodMk_right)
  rw [updateGain_link' (Λ := Λ) μ hF, linkGain, averageGain]
  refine lintegral_mono fun k ↦ lintegral_mono fun W ↦ ?_
  exact lintegral_mul_le_sqrt (hm W).aemeasurable (hm (Pi.mulSingle e k * W)).aemeasurable

/-- **A new value of a matter variable** in the unitary gauge. -/
theorem updateGain_vertex_le (hF : Measurable F) (v : V) :
    updateGain μ (.inr v) F ≤ vertexGain μ Λ v (undress (Λ := Λ) μ F) := by
  have hm : ∀ W : E → G, Measurable fun φ : V → G ↦ F (dress Λ φ W) := fun W ↦
    hF.comp ((measurable_dress Λ).comp measurable_prodMk_right)
  rw [updateGain_vertex' (Λ := Λ) μ hF, vertexGain, averageGain]
  refine lintegral_mono fun k ↦ lintegral_mono fun W ↦ ?_
  have h1 := measurePreserving_mul_right (Measure.pi fun _ : V ↦ μ) (Pi.mulSingle v k⁻¹)
  refine (lintegral_mul_le_sqrt (hm _).aemeasurable
    ((hm _).comp h1.measurable).aemeasurable).trans (le_of_eq ?_)
  have h2 := h1.lintegral_comp ((hm (gaugeAct (Λ := Λ) (Pi.mulSingle v k) W)).pow_const 2)
  exact congrArg (fun a ↦ undress (Λ := Λ) μ F W * a ^ (1 / 2 : ℝ)) h2

/-! ### Functions of the links -/

variable {f : (E → G) → ℝ≥0∞}

variable (Λ) in
/-- The function `F(φ · W, φ) = f(W)`. -/
def withMatter (f : (E → G) → ℝ≥0∞) (U : E ⊕ V → G) : ℝ≥0∞ :=
  f (gaugeAct (Λ := Λ) (fun v ↦ U (.inr v))⁻¹ fun e ↦ U (.inl e))

omit [TopologicalSpace
  G] [IsTopologicalGroup
  G] [CompactSpace
  G] [SecondCountableTopology
  G] [MeasurableSpace G] [BorelSpace G] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem withMatter_dress (φ : V → G) (W : E → G) : withMatter Λ f (dress Λ φ W) = f W := by
  have h1 : (fun v ↦ dress Λ φ W (.inr v)) = φ := rfl
  have h2 : (fun e ↦ dress Λ φ W (.inl e)) = gaugeAct (Λ := Λ) φ W := rfl
  rw [withMatter, h1, h2, GroupElement.gaugeAct_gaugeAct, inv_mul_cancel, GroupElement.gaugeAct_one]

omit [CompactSpace G] [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] in
theorem measurable_withMatter (hf : Measurable f) : Measurable (withMatter Λ f) := by
  refine hf.comp (measurable_pi_iff.2 fun e ↦ ?_)
  have h1 : ∀ v, Measurable fun U : E ⊕ V → G ↦ (U (.inr v))⁻¹ := fun v ↦
    (measurable_pi_apply (Sum.inr v)).inv
  exact ((h1 _).mul (measurable_pi_apply (Sum.inl e))).mul (h1 _).inv

omit [DecidableEq V] [DecidableEq E] in
theorem lintegral_sq_withMatter (hf : Measurable f) :
    ∫⁻ U, withMatter Λ f U ^ 2 ∂(Measure.pi fun _ ↦ μ) = ∫⁻ W, f W ^ 2 ∂Measure.pi fun _ ↦ μ := by
  rw [lintegral_dress (Λ := Λ) μ ((measurable_withMatter hf).pow_const 2)]
  simp only [withMatter_dress, lintegral_const, measure_univ, mul_one]

omit [DecidableEq V] [DecidableEq E] in
theorem setLIntegral_sq_withMatter (hf : Measurable f) {S : Set (E → G)} {S' : Set (E ⊕ V → G)}
    (hS : MeasurableSet S) (hS' : MeasurableSet S') (h : ∀ φ W, W ∈ S → dress Λ φ W ∈ S') :
    ∫⁻ W in S, f W ^ 2 ∂(Measure.pi fun _ ↦ μ) ≤
      ∫⁻ U in S', withMatter Λ f U ^ 2 ∂Measure.pi fun _ ↦ μ := by
  rw [← lintegral_indicator hS', ← lintegral_indicator hS,
    lintegral_dress (Λ := Λ) μ (((measurable_withMatter hf).pow_const 2).indicator hS')]
  refine lintegral_mono fun W ↦ ?_
  by_cases hW : W ∈ S
  · rw [Set.indicator_of_mem hW, lintegral_congr fun φ ↦ Set.indicator_of_mem (h φ W hW) _]
    simp only [withMatter_dress, lintegral_const, measure_univ, mul_one, le_refl]
  · rw [Set.indicator_of_notMem hW]
    exact bot_le

theorem updateGain_link_withMatter (hf : Measurable f) (e : E) :
    updateGain μ (.inl e) (withMatter Λ f) = linkGain μ e f := by
  rw [updateGain_link' (Λ := Λ) μ (measurable_withMatter hf)]
  simp only [withMatter_dress, lintegral_const, measure_univ, mul_one]
  rfl

theorem updateGain_vertex_withMatter (hf : Measurable f) (v : V) :
    updateGain μ (.inr v) (withMatter Λ f) = vertexGain μ Λ v f := by
  rw [updateGain_vertex' (Λ := Λ) μ (measurable_withMatter hf)]
  simp only [withMatter_dress, lintegral_const, measure_univ, mul_one]
  rfl

end Gains

end LGT.CompactGroup

end
