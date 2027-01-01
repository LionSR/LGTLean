/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.PureGaugeLevels
import LGTLean.Models.YangMills.VertexLegs
import LGTLean.Rep.VertexSupport

/-!
# The sectors of the gauge-invariant square-summable states of the links

Let `b` be the basis of the matrix elements of the irreducible representations `R_J` of a compact
group. A configuration of the links consists of a labelling `j : E → ι` by representations and of
two indices at every link. The gauge transformations preserve `j`, and act on the coefficients of a
state with the labels `j` by `LGT.sectorGauge` for the complex conjugate representations.

* `LGT.YangMills.sectorCoeff_mem_invariants`: the coefficients of a gauge-invariant state in every
  sector are invariant.
* `LGT.YangMills.sectorVector_mem_invariantLinks`: invariant coefficients give a gauge-invariant
  state.

So the results on the invariant arrays of a sector, such as their dimension
`∏_v dim Inv_v(j)` (`LGT.finrank_invariants_sectorGauge`), hold for the states in `ℓ²`.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.FluxTail LGT.ProductVacuum LGT.RepFunctions
open scoped InnerProductSpace lp Kronecker

noncomputable section

namespace LGT

namespace YangMills

open MatterSites

/-- The value of the image of a vector as a sum over the matrix elements. -/
theorem apply_eq_tsum_ketL2 {X : Type*} (U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)) (ψ : ℓ²(X, ℂ)) (x : X) :
    U ψ x = ∑' y, U (ketL2 y) x * ψ y := by
  rw [← inner_ketL2 x (U ψ), ← ContinuousLinearMap.adjoint_inner_left, lp.inner_eq_tsum]
  refine tsum_congr fun y ↦ ?_
  rw [RCLike.inner_apply, mul_comm, ← inner_ketL2 y, inner_conj_symm,
    ContinuousLinearMap.adjoint_inner_left, inner_ketL2]

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {hD : Continuous D} {hU : ∀ g, D g ∈ Matrix.unitaryGroup n ℂ}
  {ι' : Type*} [Fintype ι'] {T : ι' → lieAlgebra D}
  {ι : Type*} {d : ι → Type*} [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] {R : IrrepFamily G d}
  {b : Module.Basis (Σ J, d J × d J) ℂ (Space D)} {ev : (Σ J, d J × d J) → ℝ}
  {o : Σ J, d J × d J} {c₀ : ℝ} {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
  [DecidableEq E] {Λ : Lattice V E}

variable (R) in
/-- The complex conjugate representations. -/
def conjFamily (J : ι) : G →* Matrix (d J) (d J) ℂ := conjRep (R.rep J)

/-- The matrix elements of the translations of a link in one representation. -/
theorem repr_leftRight (hR : IsIrrepBasis R b) (g h : G) (J : ι) (i i' c c' : d J) :
    b.repr ((leftHom D g * rightHom D h) (b ⟨J, i', c'⟩)) ⟨J, i, c⟩ =
      R.rep J g i i' * star (R.rep J h c c') := by
  classical
  let L : Space D →ₗ[ℂ] ℂ := b.coord ⟨J, i, c⟩
  have hL : ∀ i₁ c₁, L (b ⟨J, i₁, c₁⟩) = if i₁ = i ∧ c₁ = c then 1 else 0 := fun i₁ c₁ ↦ by
    change b.repr (b ⟨J, i₁, c₁⟩) ⟨J, i, c⟩ = _
    rw [Module.Basis.repr_self, Finsupp.single_apply]
    exact if_congr (by simp [eq_comm]) rfl rfl
  change L (leftHom D g (rightHom D h (b ⟨J, i', c'⟩))) = _
  rw [hR.rightHom_apply, map_sum, map_sum, Finset.sum_eq_single c]
  · rw [map_smul, map_smul, hR.leftHom_apply, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, hL, ite_eq_left ⟨rfl, rfl⟩, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]
    · intro i₁ _ hi
      rw [map_smul, hL, ite_eq_right fun h ↦ hi h.1, smul_zero]
    · exact fun h ↦ (h (Finset.mem_univ _)).elim
  · intro c₁ _ hc
    rw [map_smul, map_smul, hR.leftHom_apply, map_sum, Finset.sum_eq_zero, smul_zero]
    intro i₁ _
    rw [map_smul, hL, ite_eq_right fun h ↦ hc h.2, smul_zero]
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

/-- The configuration with the labels `j` and the indices `a`. -/
def sectorConfig (j : E → ι) (a : ∀ e, d (j e) × d (j e)) : E → Σ J, d J × d J :=
  fun e ↦ ⟨j e, a e⟩

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype E] [DecidableEq E] in
theorem sectorConfig_injective (j : E → ι) :
    Function.Injective (sectorConfig (d := d) j) := fun a a' h ↦ funext fun e ↦ by
  have h1 := congrFun h e
  simpa [sectorConfig] using h1

omit [∀ J, Fintype (d J)] [∀ J, DecidableEq (d J)] [Fintype E] [DecidableEq E] in
/-- A configuration has the labels `j` if and only if it is one of the sector. -/
theorem exists_sectorConfig_eq (x : E → Σ J, d J × d J) :
    ∃ a, sectorConfig (fun e ↦ (x e).1) a = x := ⟨fun e ↦ (x e).2, rfl⟩

/-- **The coefficients of a state in the sector `j`.** -/
def sectorCoeff (j : E → ι) (ψ : ConfigL2 E (Σ J, d J × d J)) (a : ∀ e, d (j e) × d (j e)) : ℂ :=
  ψ (sectorConfig j a)

/-- **The state with given coefficients in the sector `j`.** -/
def sectorVector (j : E → ι) : ((∀ e, d (j e) × d (j e)) → ℂ) →ₗ[ℂ]
    ConfigL2 E (Σ J, d J × d J) :=
  Fintype.linearCombination ℂ fun a ↦ ketL2 (sectorConfig j a)

omit [∀ J, DecidableEq (d J)] in
theorem sectorVector_apply_config (j : E → ι) (f : (∀ e, d (j e) × d (j e)) → ℂ)
    (a : ∀ e, d (j e) × d (j e)) : sectorVector j f (sectorConfig j a) = f a := by
  classical
  rw [sectorVector, Fintype.linearCombination_apply, FunLike.coe_sum, Finset.sum_apply,
    Finset.sum_eq_single a]
  · rw [FunLike.coe_smul, Pi.smul_apply, ketL2_apply, ite_eq_left rfl, smul_eq_mul, mul_one]
  · intro a' _ ha
    rw [FunLike.coe_smul, Pi.smul_apply, ketL2_apply, ite_eq_right, smul_zero]
    exact fun h ↦ ha (sectorConfig_injective j h).symm
  · exact fun h ↦ (h (Finset.mem_univ _)).elim

omit [∀ J, DecidableEq (d J)] in
theorem sectorVector_apply_of_ne (j : E → ι) (f : (∀ e, d (j e) × d (j e)) → ℂ)
    {x : E → Σ J, d J × d J} (hx : (fun e ↦ (x e).1) ≠ j) : sectorVector j f x = 0 := by
  classical
  rw [sectorVector, Fintype.linearCombination_apply, FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun a _ ↦ ?_
  rw [FunLike.coe_smul, Pi.smul_apply, ketL2_apply, ite_eq_right, smul_zero]
  rintro rfl
  exact hx rfl

omit [∀ J, DecidableEq (d J)] in
theorem sectorVector_injective (j : E → ι) :
    Function.Injective (sectorVector (d := d) j) := fun f f' h ↦ funext fun a ↦ by
  rw [← sectorVector_apply_config j f, h, sectorVector_apply_config]

variable (hb : IsLinkBasis μ hD hU T b ev o c₀) (hR : IsIrrepBasis R b)

include hb hR

/-- The matrix elements of a gauge transformation in a sector. -/
theorem linksGaugeL2_sectorConfig (g : V → G) (j : E → ι) (a a' : ∀ e, d (j e) × d (j e)) :
    linksGaugeL2 b Λ g (ketL2 (sectorConfig j a')) (sectorConfig j a) =
      sectorGauge (conjFamily R) Λ j g a a' := by
  rw [linksGaugeL2_ketL2 hb, sectorGauge_apply, piKronecker_apply]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  change b.repr ((leftHom D (g (Λ.src e)) * rightHom D (g (Λ.dst e)))
    (b ⟨j e, (a' e).1, (a' e).2⟩)) ⟨j e, (a e).1, (a e).2⟩ = _
  rw [repr_leftRight hR, Matrix.kroneckerMap_apply, dualHom_apply, Matrix.transpose_apply]
  have h1 : star (R.rep (j e) (g (Λ.src e))⁻¹ (a' e).1 (a e).1) =
      R.rep (j e) (g (Λ.src e)) (a e).1 (a' e).1 := R.star_rep_inv (j e) _ _ _
  exact congrArg (· * star (R.rep (j e) (g (Λ.dst e)) (a e).2 (a' e).2)) h1.symm

/-- **The gauge transformations act on the coefficients of a sector.** -/
theorem sectorCoeff_linksGaugeL2 (g : V → G) (j : E → ι) (ψ : ConfigL2 E (Σ J, d J × d J)) :
    sectorCoeff j (linksGaugeL2 b Λ g ψ) =
      sectorGauge (conjFamily R) Λ j g *ᵥ sectorCoeff j ψ := by
  funext a
  rw [sectorCoeff, apply_eq_tsum_ketL2, Matrix.mulVec, dotProduct]
  have h1 : ∀ y, y ∉ Set.range (sectorConfig (d := d) j) →
      linksGaugeL2 b Λ g (ketL2 y) (sectorConfig j a) * ψ y = 0 := fun y hy ↦ by
    rw [linksGaugeL2_ketL2 hb]
    by_contra h0
    refine hy ?_
    have h2 : ∀ e, j e = (y e).1 := fun e ↦ fst_eq_of_repr_leftRight_ne_zero hR _ _
      (Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h0) e (Finset.mem_univ e))
    obtain rfl : j = fun e ↦ (y e).1 := funext h2
    exact exists_sectorConfig_eq y
  rw [← (sectorConfig_injective (d := d) j).tsum_eq (Function.support_subset_iff'.2 h1),
    tsum_fintype]
  exact Finset.sum_congr rfl fun a' _ ↦ by
    rw [linksGaugeL2_sectorConfig hb hR]
    rfl

/-- **The coefficients of a gauge-invariant state are invariant in every sector.** -/
theorem sectorCoeff_mem_invariants {ψ : ConfigL2 E (Σ J, d J × d J)}
    (hψ : ψ ∈ invariantLinks b Λ) (j : E → ι) :
    sectorCoeff j ψ ∈ (mulVecRepresentation (sectorGauge (conjFamily R) Λ j)).invariants :=
  fun g ↦ by
    rw [mulVecRepresentation_apply, ← sectorCoeff_linksGaugeL2 hb hR, mem_invariantLinks.1 hψ g]

/-- **Invariant coefficients give a gauge-invariant state.** -/
theorem sectorVector_mem_invariantLinks {j : E → ι} {f : (∀ e, d (j e) × d (j e)) → ℂ}
    (hf : f ∈ (mulVecRepresentation (sectorGauge (conjFamily R) Λ j)).invariants) :
    sectorVector j f ∈ invariantLinks b Λ := by
  refine mem_invariantLinks.2 fun g ↦ lp.ext (funext fun x ↦ ?_)
  have h0 : ∀ j', sectorCoeff j' (linksGaugeL2 b Λ g (sectorVector j f)) =
      sectorCoeff j' (sectorVector j f) := fun j' ↦ by
    rw [sectorCoeff_linksGaugeL2 hb hR]
    by_cases h : j' = j
    · subst h
      have h1 : sectorCoeff j' (sectorVector j' f) = f :=
        funext fun a ↦ sectorVector_apply_config j' f a
      rw [h1]
      exact hf g
    · have h1 : sectorCoeff j' (sectorVector j f) = 0 :=
        funext fun a ↦ sectorVector_apply_of_ne j f h
      rw [h1, Matrix.mulVec_zero]
  obtain ⟨a, ha⟩ := exists_sectorConfig_eq x
  rw [← ha]
  exact congrFun (h0 _) a

end YangMills

end LGT

end
