/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.Linearization.SignAverage
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Integrals over products of unit spheres and coordinate reflections

`sphereMeasure ι` is the rotation invariant probability measure on the unit sphere of
`EuclideanSpace ℝ ι`, the normalized surface measure of Mathlib. Its second moments follow from
its invariance under permutations of the coordinates (`integral_sq_sphereMeasure`).

`IsDisc.integral_linearization` integrates the sign average of `LGTLean/Models/Linearization/SignAverage.lean`
against an integrable function `g` of the links that is invariant under the reflection in every
coordinate hyperplane. The links are points of a unit sphere whose coordinates are labelled by a
subset of `A`; this covers `SU(2)` and `S⁷`, where all of `A` occurs, and `S²`, where the real
part is missing (M. Skopenkov, arXiv:2012.02591, Propositions `prop-linearization` and
`th-split-S2`).
-/

open Finset MeasureTheory
open scoped Pointwise

namespace LGT.Euclidean

/-- The unit sphere in the Euclidean space with coordinates labelled by `ι`. -/
abbrev UnitSphere (ι : Type*) [Fintype ι] : Type _ := Metric.sphere (0 : EuclideanSpace ℝ ι) 1

section Sphere

variable {ι : Type*} [Fintype ι]

/-- A linear isometry acts on the unit sphere. -/
def sphereMap (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) (x : UnitSphere ι) :
    UnitSphere ι :=
  ⟨L x.1, by simp⟩

variable (ι) in
/-- The rotation invariant probability measure on the unit sphere. -/
noncomputable def sphereMeasure : Measure (UnitSphere ι) :=
  ((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere

instance [Nonempty ι] : IsProbabilityMeasure (sphereMeasure ι) := by
  refine ⟨?_⟩
  rw [sphereMeasure, Measure.smul_apply, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ (measure_ne_top _ _)
  rw [Ne, Measure.measure_univ_eq_zero]
  exact Measure.toSphere_ne_zero _

/-- The measure `sphereMeasure` is invariant under linear isometries. -/
theorem measurePreserving_sphereMap (L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι) :
    MeasurePreserving (sphereMap L) (sphereMeasure ι) (sphereMeasure ι) := by
  have hm : Measurable (sphereMap L) :=
    (L.continuous.comp continuous_subtype_val).measurable.subtype_mk
  refine MeasurePreserving.smul_measure ⟨hm, ?_⟩ _
  ext s hs
  rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs), Measure.toSphere_apply' _ hs]
  congr 1
  have : Set.Ioo (0 : ℝ) 1 • ((↑) '' (sphereMap L ⁻¹' s) : Set (EuclideanSpace ℝ ι)) =
      L ⁻¹' (Set.Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
    ext y
    simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨r, hr, _, ⟨_, hx, rfl⟩, (L.map_smul r x.1).symm⟩
    · rintro ⟨r, hr, _, ⟨x, hx, rfl⟩, h⟩
      refine ⟨r, hr, _, ⟨sphereMap L.symm x, ?_, rfl⟩, ?_⟩
      · have : sphereMap L (sphereMap L.symm x) = x := Subtype.ext (L.apply_symm_apply x.1)
        rwa [this]
      · apply L.injective
        rw [L.map_smul, ← h]
        exact congrArg (r • ·) (L.apply_symm_apply x.1)
  rw [this]
  exact L.measurePreserving.measure_preimage_equiv (f := L.toMeasurableEquiv) _

/-- The linear isometry that multiplies each coordinate by a sign. -/
noncomputable def signIso (s : ι → ℤˣ) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
  LinearIsometryEquiv.piLpCongrRight 2 fun i =>
    if s i = 1 then LinearIsometryEquiv.refl ℝ ℝ else LinearIsometryEquiv.neg ℝ

theorem signIso_apply (s : ι → ℤˣ) (x : EuclideanSpace ℝ ι) (i : ι) :
    signIso s x i = ((s i : ℤ) : ℝ) * x i := by
  rcases Int.units_eq_one_or (s i) with h | h <;> simp [signIso, h]

variable [DecidableEq ι]

/-- The reflection of the unit sphere in the coordinate hyperplane `x i = 0`. -/
noncomputable def reflectCoord (i : ι) : UnitSphere ι → UnitSphere ι :=
  sphereMap (signIso (Pi.mulSingle i (-1)))

theorem reflectCoord_apply (i k : ι) (x : UnitSphere ι) :
    (reflectCoord i x).1 k = if k = i then -x.1 k else x.1 k := by
  change signIso _ x.1 k = _
  rw [signIso_apply]
  by_cases h : k = i
  · subst h; simp
  · simp [h]

omit [DecidableEq ι] in
theorem continuous_coord (i : ι) : Continuous fun x : UnitSphere ι => x.1 i :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).continuous.comp continuous_subtype_val

omit [DecidableEq ι] in
/-- The second moments of the uniform measure on the sphere. -/
theorem integral_sq_sphereMeasure [Nonempty ι] (i : ι) :
    ∫ x : UnitSphere ι, x.1 i ^ 2 ∂sphereMeasure ι = (Fintype.card ι : ℝ)⁻¹ := by
  classical
  have hsymm (k : ι) : ∫ x : UnitSphere ι, x.1 k ^ 2 ∂sphereMeasure ι =
      ∫ x : UnitSphere ι, x.1 i ^ 2 ∂sphereMeasure ι := by
    let L : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i k)
    have hL := measurePreserving_sphereMap L
    have h := integral_map (μ := sphereMeasure ι) (f := fun x : UnitSphere ι => x.1 i ^ 2)
      hL.measurable.aemeasurable
      ((continuous_coord i).pow 2).aestronglyMeasurable
    rw [hL.map_eq] at h
    rw [h]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp [sphereMap, L, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]
  have hsum : ∑ k, ∫ x : UnitSphere ι, x.1 k ^ 2 ∂sphereMeasure ι = 1 := by
    have hi (k : ι) : Integrable (fun x : UnitSphere ι => x.1 k ^ 2) (sphereMeasure ι) :=
      ((continuous_coord k).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← integral_finsetSum _ fun k _ => hi k]
    have (x : UnitSphere ι) : ∑ k, x.1 k ^ 2 = 1 := by
      have h := EuclideanSpace.real_norm_sq_eq x.1
      rw [mem_sphere_zero_iff_norm.mp x.2] at h
      rw [← h, one_pow]
    simp [this]
  simp only [hsymm, sum_const, card_univ, nsmul_eq_mul] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

end Sphere

namespace OrientedTriangulation

variable {V E F A ι : Type*} (T : OrientedTriangulation V E F)
variable [Fintype F] [DecidableEq E] [Fintype ι] [DecidableEq A]

/-- The coordinates of a link, labelled by `A`; those outside the range of `j` vanish. -/
noncomputable def coord (j : ι → A) (x : UnitSphere ι) (a : A) : ℝ :=
  ∑ i, if j i = a then x.1 i else 0

/-- A field of links: a point of the sphere on every nonboundary edge. -/
abbrev LinkField (ι : Type*) [Fintype ι] : Type _ := {e // T.InnerEdge e} → UnitSphere ι

/-- The coordinates of all links: those of `U` on the nonboundary edges, `b` on the boundary. -/
noncomputable def linkCoord (j : ι → A) (b : E → A → ℝ) (U : T.LinkField ι) (e : E) (a : A) : ℝ :=
  if h : T.InnerEdge e then coord j (U ⟨e, h⟩) a else b e a

/-- The product of the uniform measures on the nonboundary edges. -/
noncomputable def linkMeasure [Fintype E] (ι : Type*) [Fintype ι] : Measure (T.LinkField ι) :=
  Measure.pi fun _ => sphereMeasure ι

instance [Fintype E] [Nonempty ι] : IsProbabilityMeasure (T.linkMeasure ι) := by
  unfold linkMeasure; infer_instance

/-- Invariance under the reflection in each coordinate hyperplane, the hypothesis on the observable
in arXiv:2012.02591, Proposition `prop-linearization-intro`. -/
def ReflectionInvariant [DecidableEq ι] (g : T.LinkField ι → ℝ) : Prop :=
  ∀ e i U, g (Function.update U e (reflectCoord i (U e))) = g U

variable {T}

theorem coord_sphereMap_signIso {j : ι → A} (s : A → ℤˣ) (x : UnitSphere ι) (a : A) :
    coord j (sphereMap (signIso (s ∘ j)) x) a = ((s a : ℤ) : ℝ) * coord j x a := by
  rw [coord, coord, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : j i = a
  · simp [sphereMap, signIso_apply, h]
  · simp [h]

theorem linkCoord_of_inner (j : ι → A) (b : E → A → ℝ) (U : T.LinkField ι) {e : E}
    (h : T.InnerEdge e) (a : A) : T.linkCoord j b U e a = coord j (U ⟨e, h⟩) a := by
  rw [linkCoord, dite_eq_left h]

theorem linkCoord_of_not_inner (j : ι → A) (b : E → A → ℝ) (U : T.LinkField ι) {e : E}
    (h : ¬ T.InnerEdge e) (a : A) : T.linkCoord j b U e a = b e a := by
  rw [linkCoord, dite_eq_right h]

theorem continuous_linkCoord (j : ι → A) (b : E → A → ℝ) (e : E) (a : A) :
    Continuous fun U : T.LinkField ι => T.linkCoord j b U e a := by
  by_cases h : T.InnerEdge e
  · simp only [linkCoord_of_inner j b _ h, coord]
    refine continuous_finsetSum _ fun i _ => ?_
    by_cases hi : j i = a
    · simp only [hi, ite_true]
      exact (continuous_coord i).comp (continuous_apply _)
    · simp only [hi, ite_false]
      exact continuous_const
  · simp only [linkCoord_of_not_inner j b _ h]
    exact continuous_const

omit [DecidableEq A] in
theorem ReflectionInvariant.signs [Finite E] [DecidableEq ι] {g : T.LinkField ι → ℝ}
    (hg : T.ReflectionInvariant g) (s : {e // T.InnerEdge e} → ι → ℤˣ) :
    ∀ U, g (fun e => sphereMap (signIso (s e)) (U e)) = g U := by
  have := Fintype.ofFinite E
  have hone (x : UnitSphere ι) : sphereMap (signIso (1 : ι → ℤˣ)) x = x := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    exact (signIso_apply _ _ _).trans (by simp)
  have hmul (s t : ι → ℤˣ) (x : UnitSphere ι) : sphereMap (signIso (s * t)) x =
      sphereMap (signIso s) (sphereMap (signIso t) x) := by
    refine Subtype.ext (PiLp.ext fun i => ?_)
    change signIso (s * t) x.1 i = signIso s (signIso t x.1) i
    simp only [signIso_apply, Pi.mul_apply, Units.val_mul, Int.cast_mul, mul_assoc]
  refine Pi.mulSingle_induction (fun s : {e // T.InnerEdge e} → ι → ℤˣ =>
    ∀ U, g (fun e => sphereMap (signIso (s e)) (U e)) = g U) s ?_ ?_ ?_
  · intro U; simp only [Pi.one_apply, hone]
  · intro s t hs ht U
    simp only [Pi.mul_apply, hmul]
    rw [hs, ht]
  · intro e m
    refine Pi.mulSingle_induction (fun m : ι → ℤˣ => ∀ U, g (fun e' =>
      sphereMap (signIso ((Pi.mulSingle e m : {e // T.InnerEdge e} → ι → ℤˣ) e')) (U e')) = g U)
      m ?_ ?_ ?_
    · intro U; simp only [Pi.mulSingle_one, Pi.one_apply, hone]
    · intro s t hs ht U
      simp only [Pi.mulSingle_mul, Pi.mul_apply, hmul]
      rw [hs, ht]
    · intro i z U
      rcases Int.units_eq_one_or z with rfl | rfl
      · simp only [Pi.mulSingle_one, Pi.one_apply, hone]
      · rw [← hg e i U]
        congr 1
        funext e'
        by_cases h : e' = e
        · subst h; simp [reflectCoord]
        · simp [h, hone]

variable [Fintype A]

theorem continuous_prod_faceVal (σ : A → A → A → ℝ) (β : ℝ) (j : ι → A) (b : E → A → ℝ) :
    Continuous fun U : T.LinkField ι =>
      ∏ f, (1 + β * T.faceVal σ (T.linkCoord j b U) f) := by
  unfold faceVal
  have := fun e a => continuous_linkCoord (T := T) j b e a
  fun_prop

omit [DecidableEq A] [Fintype A] in
theorem integrable_mul_of_continuous [Fintype E] [Nonempty ι] {g P : T.LinkField ι → ℝ}
    (hg : Integrable g (T.linkMeasure ι)) (hP : Continuous P) :
    Integrable (fun U => g U * P U) (T.linkMeasure ι) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hP.continuousOn
  exact hg.mul_bdd (c := C) hP.aestronglyMeasurable (.of_forall fun U => hC U trivial)

/-- **Integration of the product over the faces against a reflection invariant function.** Only
the constant term and the terms with squared coordinates on all nonboundary edges survive. -/
theorem IsDisc.integral_linearization [Fintype V] [Fintype E] [Nonempty ι] [DecidableEq ι]
    (hT : T.IsDisc) (σ : A → A → A → ℝ) (β : ℝ) (j : ι → A) (b : E → A → ℝ) {g : T.LinkField ι → ℝ}
    (hg : Integrable g (T.linkMeasure ι)) (hinv : T.ReflectionInvariant g) :
    ∫ U, g U * ∏ f, (1 + β * T.faceVal σ (T.linkCoord j b U) f) ∂T.linkMeasure ι =
      ∫ U, g U * (1 + β ^ Fintype.card F * ∑ u : E → A, T.faceSign σ u *
        ∏ e, T.linkCoord j b U e (u e) ^ (T.flags e).card) ∂T.linkMeasure ι := by
  set P : T.LinkField ι → ℝ := fun U => ∏ f, (1 + β * T.faceVal σ (T.linkCoord j b U) f) with hP
  have hcont : Continuous P := continuous_prod_faceVal σ β j b
  let act (ε : {e // T.InnerEdge e} → A → ℤˣ) (U : T.LinkField ι) : T.LinkField ι :=
    fun e => sphereMap (signIso (ε e ∘ j)) (U e)
  have hact (ε) : MeasurePreserving (act ε) (T.linkMeasure ι) (T.linkMeasure ι) :=
    measurePreserving_pi _ _ fun e => measurePreserving_sphereMap _
  have hsig (ε U) : T.linkCoord j b (act ε U) = T.signed ε (T.linkCoord j b U) := by
    funext e a
    by_cases h : T.InnerEdge e
    · rw [signed, sgn_of_inner ε h, linkCoord_of_inner j b _ h,
        linkCoord_of_inner j b _ h]
      exact coord_sphereMap_signIso _ _ _
    · rw [signed, sgn_of_not_inner ε h, linkCoord_of_not_inner j b _ h,
        linkCoord_of_not_inner j b _ h, one_mul]
  have hcactε (ε) : Continuous (act ε) :=
    continuous_pi fun e => ((signIso _).continuous.comp
      (continuous_subtype_val.comp (continuous_apply e))).subtype_mk _
  have hone (ε) : ∫ U, g U * P U ∂T.linkMeasure ι =
      ∫ U, g U * P (act ε U) ∂T.linkMeasure ι := by
    have hi := integrable_mul_of_continuous hg hcont
    have h := integral_map (hact ε).measurable.aemeasurable
      (f := fun U => g U * P U) (by rw [(hact ε).map_eq]; exact hi.aestronglyMeasurable)
    rw [(hact ε).map_eq] at h
    rw [h]
    refine integral_congr_ae (.of_forall fun U => ?_)
    change g (act ε U) * _ = _
    rw [show g (act ε U) = g U from hinv.signs (fun e => ε e ∘ j) U]
  set N := Fintype.card ({e // T.InnerEdge e} → A → ℤˣ) with hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hsum : (N : ℝ) * ∫ U, g U * P U ∂T.linkMeasure ι =
      ∑ ε : {e // T.InnerEdge e} → A → ℤˣ, ∫ U, g U * P (act ε U) ∂T.linkMeasure ι := by
    rw [← sum_congr rfl fun ε _ => hone ε, sum_const, card_univ, nsmul_eq_mul]
  have hi (ε) : Integrable (fun U => g U * P (act ε U)) (T.linkMeasure ι) :=
    integrable_mul_of_continuous hg (hcont.comp (hcactε ε))
  rw [← integral_finsetSum _ fun ε _ => hi ε] at hsum
  apply mul_left_cancel₀ hN0
  rw [hsum, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [hP, hsig]
  rw [← mul_sum, hT.sum_sgn_prod_one_add]
  ring

end OrientedTriangulation

end LGT.Euclidean
