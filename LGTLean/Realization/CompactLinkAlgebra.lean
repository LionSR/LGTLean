/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.CompactLinkVariable
import LGTLean.Realization.FibreOperator

/-!
# The operators of a link on vector-valued functions of the gauge field

Let `G` be a compact group with Haar measure `μ` of total mass one, `E` a finite set of links and
`H` a complex Hilbert space, the space of the matter. This file constructs the algebra of the
operators of a link `e` on `L²(G^E; H)`, for the product `D𝒢 = ∏_e dμ(𝒢(e))` of the Haar measures.

The algebra `LGT.CompactGroup.linkAlgebra` is the double commutant of the multiplications by
continuous functions of `𝒢(e)` and of the left and right translations of `𝒢(e)`. It contains the
electric operators, which are integrals of translations
(`LGTLean/Realization/CompactElectric.lean`). The algebras of two links commute because their
generators do (`LGT.CompactGroup.commute_linkAlgebra`), and so does the algebra of a link with the
operators of the matter (`LGT.CompactGroup.commute_linkAlgebra_constOp`).

For `H = ℂ` and one link these are the operators of `LGT.CompactGroup.gaugeLink`
(`LGTLean/Realization/CompactLinkVariable.lean`).

The measure is the product measure on the product `σ`-algebra, so that no countability of `G` is
assumed.

Source: Zohar and Cirac, arXiv:1710.11013, `MC.tex`, lines 55–60, 75–76 and 153–155.

## Main definitions

* `LGT.CompactGroup.linkFun`, `LGT.CompactGroup.linkShiftOp` — multiplications and translations.
* `LGT.CompactGroup.linkAlgebra`, `LGT.CompactGroup.matterLink` — the algebra of a link and its
  gauge link.
-/

open Matrix MeasureTheory ManyBody ManyBody.FibreL2
open scoped ENNReal InnerProductSpace

noncomputable section

namespace LGT

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  {V E : Type*} [Fintype E] (H : Type*) [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-! ### The operators of a link -/

omit [Group G] [IsTopologicalGroup G] in
/-- The multiplication by a continuous function of `𝒢(e)` is essentially bounded. -/
theorem memLp_linkFun (e : E) (φ : C(G, ℂ)) :
    MemLp (fun g : E → G ↦ φ (g e) • (1 : H →L[ℂ] H)) ∞ (Measure.pi fun _ : E ↦ μ) := by
  have h : MemLp (fun x : G ↦ φ x) ∞ μ :=
    memLp_top_of_bound φ.continuous.aestronglyMeasurable ‖φ‖ (.of_forall φ.norm_coe_le_norm)
  exact MemLp.smul (p := ∞) (q := ∞) (f := fun _ : E → G ↦ (1 : H →L[ℂ] H))
    (φ := fun g : E → G ↦ φ (g e))
    (h.comp_measurePreserving (measurePreserving_eval (fun _ : E ↦ μ) e)) (memLp_top_const _)

/-- The multiplication by a continuous function of the group element of the link `e`. -/
def linkFun (e : E) (φ : C(G, ℂ)) :
    Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp H 2 (Measure.pi fun _ : E ↦ μ) :=
  fibreOp _ (memLp_linkFun μ H e φ)

omit [Group G] [IsTopologicalGroup G] in
theorem coeFn_linkFun (e : E) (φ : C(G, ℂ)) (Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)) :
    linkFun μ H e φ Ψ =ᵐ[Measure.pi fun _ : E ↦ μ] fun g ↦ φ (g e) • Ψ g :=
  coeFn_fibreOp _ _ Ψ

omit [Group G] [IsTopologicalGroup G] in
theorem linkFun_mul (e : E) (φ χ : C(G, ℂ)) :
    linkFun μ H e φ * linkFun μ H e χ = linkFun μ H e (φ * χ) := by
  rw [linkFun, linkFun, fibreOp_mul]
  refine fibreOp_congr (.of_forall fun g ↦ ?_) _ _
  simp [mul_smul, smul_comm (χ (g e))]

omit [Group G] [IsTopologicalGroup G] in
theorem linkFun_one (e : E) : linkFun μ H e (1 : C(G, ℂ)) = 1 :=
  ContinuousLinearMap.ext fun Ψ ↦ Lp.ext <| (coeFn_linkFun μ H e 1 Ψ).trans
    (.of_forall fun _ ↦ one_smul ℂ _)

omit [Group G] [IsTopologicalGroup G] in
theorem linkFun_smul (e : E) (z : ℂ) (φ : C(G, ℂ)) :
    linkFun μ H e (z • φ) = z • linkFun μ H e φ := by
  refine ContinuousLinearMap.ext fun Ψ ↦ Lp.ext ?_
  rw [smul_apply]
  filter_upwards [coeFn_linkFun μ H e (z • φ) Ψ, coeFn_linkFun μ H e φ Ψ,
    Lp.coeFn_smul z (linkFun μ H e φ Ψ)] with g h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_smul]
  rfl

omit [Group G] [IsTopologicalGroup G] in
theorem linkFun_sum {κ : Type*} (s : Finset κ) (e : E) (φ : κ → C(G, ℂ)) :
    linkFun μ H e (∑ i ∈ s, φ i) = ∑ i ∈ s, linkFun μ H e (φ i) := by
  simp only [linkFun]
  rw [fibreOp_sum]
  refine fibreOp_congr (.of_forall fun g ↦ ?_) _ _
  simp [Finset.sum_smul]

variable [DecidableEq E]

/-- The left and right translation of the group element of one link: `𝒢(e) ↦ a 𝒢(e) b`. -/
def linkShift (e : E) (a b : G) (g : E → G) : E → G :=
  Function.update g e (a * g e * b)

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [Fintype E] in
theorem linkShift_comp (e : E) (a b a' b' : G) :
    linkShift e a b ∘ linkShift e a' b' = linkShift e (a * a') (b' * b) := by
  funext g
  simp [linkShift, mul_assoc]

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] [Fintype E] in
theorem linkShift_comm {e e' : E} (h : e ≠ e') (a b a' b' : G) :
    linkShift e a b ∘ linkShift e' a' b' = linkShift e' a' b' ∘ linkShift e a b := by
  funext g
  simp only [linkShift, Function.comp_apply, Function.update_of_ne h, Function.update_of_ne h.symm]
  exact Function.update_comm h.symm _ _ _

variable [μ.IsMulLeftInvariant]

theorem measurePreserving_linkShift (e : E) (a b : G) :
    MeasurePreserving (linkShift e a b) (Measure.pi fun _ : E ↦ μ) (Measure.pi fun _ : E ↦ μ) := by
  have h := measurePreserving_pi (fun _ : E ↦ μ) (fun _ : E ↦ μ)
    (f := fun e' x ↦ if e' = e then a * x * b else x) fun e' ↦ by
      by_cases h : e' = e
      · simp only [h, ite_true]
        exact (measurePreserving_mul_right μ b).comp (measurePreserving_mul_left μ a)
      · simp only [h, ite_false]
        exact MeasurePreserving.id μ
  convert h using 1
  funext g e'
  by_cases h : e' = e
  · subst h
    simp [linkShift]
  · simp [linkShift, h]

/-- **The translations of a link**, `(Θᴸ_h Θᴿ_k Ψ)(𝒢) = Ψ(𝒢[e ↦ h⁻¹ 𝒢(e) k])`. -/
def linkShiftOp (e : E) : G × G →*
    (Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp H 2 (Measure.pi fun _ : E ↦ μ)) where
  toFun h := translateOp (linkShift e h.1⁻¹ h.2) (measurePreserving_linkShift μ e _ _)
  map_one' := by
    rw [← translateOp_id]
    exact translateOp_congr (funext fun g ↦ by simp [linkShift]) _ _
  map_mul' h k := by
    rw [translateOp_mul]
    exact translateOp_congr (by
      rw [linkShift_comp, Prod.fst_mul, Prod.snd_mul, _root_.mul_inv_rev]) _ _

theorem coeFn_linkShiftOp (e : E) (h : G × G) (Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)) :
    linkShiftOp μ H e h Ψ =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun g ↦ Ψ (Function.update g e (h.1⁻¹ * g e * h.2)) :=
  coeFn_translateOp _ _ Ψ

theorem linkShiftOp_mul_linkFun (e : E) (h : G × G) (φ : C(G, ℂ)) :
    linkShiftOp μ H e h * linkFun μ H e φ =
      linkFun μ H e (φ.comp ⟨fun x ↦ h.1⁻¹ * x * h.2, by fun_prop⟩) * linkShiftOp μ H e h := by
  refine (translateOp_mul_fibreOp _ _).trans (congrArg (· * _) ?_)
  exact fibreOp_congr (.of_forall fun g ↦ by simp [linkShift]) _ _

/-- The generators of the algebra of a link. -/
def linkGenerators (e : E) :
    Set (Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp H 2 (Measure.pi fun _ : E ↦ μ)) :=
  Set.range (linkFun μ H e) ∪ Set.range (linkShiftOp μ H e)

/-- **The algebra of the operators of a link**: the double commutant of the multiplications by
continuous functions of the group element of the link and of its translations. -/
def linkAlgebra (e : E) : Subalgebra ℂ
    (Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp H 2 (Measure.pi fun _ : E ↦ μ)) :=
  Subalgebra.centralizer ℂ (Subalgebra.centralizer ℂ (linkGenerators μ H e) : Set _)

theorem mem_linkAlgebra_of_mem {e : E}
    {A : Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp H 2 (Measure.pi fun _ : E ↦ μ)}
    (h : A ∈ linkGenerators μ H e) : A ∈ linkAlgebra μ H e :=
  Set.subset_centralizer_centralizer h

theorem commute_linkGenerators {e e' : E} (h : e ≠ e')
    {A B : Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp H 2 (Measure.pi fun _ : E ↦ μ)}
    (hA : A ∈ linkGenerators μ H e) (hB : B ∈ linkGenerators μ H e') : Commute A B := by
  have key : ∀ {e e' : E}, e ≠ e' → ∀ (h : G × G) (φ : C(G, ℂ)),
      Commute (linkShiftOp μ H e h) (linkFun μ H e' φ) := fun {e e'} he h φ ↦ by
    refine (translateOp_mul_fibreOp _ _).trans (congrArg (· * _) ?_)
    exact fibreOp_congr (.of_forall fun g ↦ by simp [linkShift, Function.update_of_ne he.symm]) _ _
  rcases hA with ⟨φ, rfl⟩ | ⟨a, rfl⟩ <;> rcases hB with ⟨χ, rfl⟩ | ⟨b, rfl⟩
  · refine commute_fibreOp _ _ fun g ↦ ?_
    exact ((Commute.one_left _).smul_left _).smul_right _
  · exact (key h.symm b φ).symm
  · exact key h a χ
  · change translateOp _ _ * translateOp _ _ = translateOp _ _ * translateOp _ _
    rw [translateOp_mul, translateOp_mul]
    exact translateOp_congr (linkShift_comm h.symm _ _ _ _) _ _

/-- **The operators of different links commute.** -/
theorem commute_linkAlgebra {e e' : E} (h : e ≠ e')
    {A B : Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp H 2 (Measure.pi fun _ : E ↦ μ)}
    (hA : A ∈ linkAlgebra μ H e) (hB : B ∈ linkAlgebra μ H e') : Commute A B := by
  have h1 : ∀ C ∈ linkGenerators μ H e', C ∈ Subalgebra.centralizer ℂ (linkGenerators μ H e) :=
    fun C hC ↦ (Subalgebra.mem_centralizer_iff ℂ).mpr fun D hD ↦
      (commute_linkGenerators μ H h hD hC).eq
  have h2 : A ∈ Subalgebra.centralizer ℂ (linkGenerators μ H e') :=
    (Subalgebra.mem_centralizer_iff ℂ).mpr fun C hC ↦
      (Subalgebra.mem_centralizer_iff ℂ).mp hA C (h1 C hC)
  exact (Subalgebra.mem_centralizer_iff ℂ).mp hB A h2

/-- **The operators of a link commute with the operators of the matter.** -/
theorem commute_linkAlgebra_constOp {e : E}
    {A : Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp H 2 (Measure.pi fun _ : E ↦ μ)}
    (hA : A ∈ linkAlgebra μ H e) (B : H →L[ℂ] H) : Commute A (constOp _ B) := by
  refine ((Subalgebra.mem_centralizer_iff ℂ).mp hA _
    ((Subalgebra.mem_centralizer_iff ℂ).mpr ?_)).symm
  rintro _ (⟨φ, rfl⟩ | ⟨a, rfl⟩)
  · refine (commute_fibreOp _ _ fun g ↦ ?_).eq
    exact (Commute.one_left _).smul_left _
  · exact translateOp_mul_fibreOp _ _

variable {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ} (hD : Continuous D)

/-- The generators as elements of the algebra of the link. -/
def linkFunMem (e : E) (φ : C(G, ℂ)) : linkAlgebra μ H e :=
  ⟨linkFun μ H e φ, mem_linkAlgebra_of_mem μ H (.inl ⟨φ, rfl⟩)⟩

/-- The translations as elements of the algebra of the link. -/
def linkShiftMem (e : E) : G × G →* linkAlgebra μ H e :=
  (linkShiftOp μ H e).codRestrict (linkAlgebra μ H e) fun h ↦
    mem_linkAlgebra_of_mem μ H (.inr ⟨h, rfl⟩)

omit [DecidableEq n] in
private theorem linkFunMem_mul_sum (e : E) (F : n → C(G, ℂ)) (F' : n → C(G, ℂ)) :
    ∑ k, linkFunMem μ H e (F k) * linkFunMem μ H e (F' k) =
      linkFunMem μ H e (∑ k, F k * F' k) := by
  refine Subtype.ext ?_
  rw [AddSubmonoidClass.coe_finsetSum]
  change ∑ k, linkFun μ H e (F k) * linkFun μ H e (F' k) = linkFun μ H e _
  simp only [linkFun_mul, linkFun_sum]

/-- **The gauge link in the algebra of the link `e`** on `L²(G^E; H)`: the translations of `𝒢(e)`
and the link variable `U_{ab}`, multiplication by `D(𝒢(e))_{ab}`. Source: arXiv:1710.11013, lines
75–76 and 153–155. -/
def matterLink (e : E) : GaugeLink D (linkAlgebra μ H e) :=
  GaugeLink.ofInverse
    (((linkShiftMem μ H e).comp (MonoidHom.inl G G)).toHomUnits)
    (((linkShiftMem μ H e).comp (MonoidHom.inr G G)).toHomUnits)
    (fun g h ↦ Commute.units_of_val ((show Commute ((g, 1) : G × G) (1, h) from
      Prod.commute_iff.mpr ⟨Commute.one_right _, Commute.one_left _⟩).map (linkShiftMem μ H e)))
    (of fun a b ↦ linkFunMem μ H e (matrixCoeff D hD a b))
    (of fun a b ↦ linkFunMem μ H e ((matrixCoeff D hD a b).comp ⟨(·⁻¹), continuous_inv⟩))
    (by
      refine Matrix.ext fun a b ↦ ?_
      simp only [Matrix.mul_apply, of_apply, linkFunMem_mul_sum]
      rw [Matrix.one_apply]
      refine Subtype.ext ?_
      split_ifs with h
      · refine Eq.trans (congrArg (linkFun μ H e) ?_) (linkFun_one μ H e)
        ext g
        simp [← Matrix.mul_apply, ← map_mul, h]
      · refine Eq.trans (congrArg (linkFun μ H e) (a₂ := (0 : ℂ) • 1) ?_)
          ((linkFun_smul μ H e 0 1).trans (zero_smul ℂ _))
        ext g
        simp [← Matrix.mul_apply, ← map_mul, h])
    (by
      refine Matrix.ext fun a b ↦ ?_
      simp only [Matrix.mul_apply, of_apply, linkFunMem_mul_sum]
      rw [Matrix.one_apply]
      refine Subtype.ext ?_
      split_ifs with h
      · refine Eq.trans (congrArg (linkFun μ H e) ?_) (linkFun_one μ H e)
        ext g
        simp [← Matrix.mul_apply, ← map_mul, h]
      · refine Eq.trans (congrArg (linkFun μ H e) (a₂ := (0 : ℂ) • 1) ?_)
          ((linkFun_smul μ H e 0 1).trans (zero_smul ℂ _))
        ext g
        simp [← Matrix.mul_apply, ← map_mul, h])
    (fun g ↦ by
      refine Matrix.ext fun a b ↦ conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) (Subtype.ext ?_)
      change linkShiftOp μ H e (g, 1) * linkFun μ H e _ = _ * linkShiftOp μ H e (g, 1)
      rw [linkShiftOp_mul_linkFun]
      congr 1
      rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
      change _ = ∑ k, algebraMap ℂ (Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ]
        Lp H 2 (Measure.pi fun _ : E ↦ μ)) (D g⁻¹ a k) * linkFun μ H e (matrixCoeff D hD k b)
      simp only [← Algebra.smul_def, ← linkFun_smul, ← linkFun_sum]
      congr 1
      ext x
      simp [Matrix.mul_apply])
    (fun g ↦ by
      refine Matrix.ext fun a b ↦ conjAlgEquiv_eq_of_mul_eq (𝕜 := ℂ) (Subtype.ext ?_)
      change linkShiftOp μ H e (1, g) * linkFun μ H e _ = _ * linkShiftOp μ H e (1, g)
      rw [linkShiftOp_mul_linkFun]
      congr 1
      rw [Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
      change _ = ∑ k, linkFun μ H e (matrixCoeff D hD a k) * algebraMap ℂ
        (Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp H 2 (Measure.pi fun _ : E ↦ μ)) (D g k b)
      simp only [← Algebra.commutes, ← Algebra.smul_def, ← linkFun_smul, ← linkFun_sum]
      congr 1
      ext x
      simp [Matrix.mul_apply, mul_comm])

end CompactGroup

end LGT

end
