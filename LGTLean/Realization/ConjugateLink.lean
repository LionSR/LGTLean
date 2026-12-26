/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Realization.RepresentativeFunctionsHaar
import LGTLean.Realization.UnitaryLink
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The exchange of a representation and its dual on the link space

Let `θ` be an endomorphism of the group with `D(θ g) = (D(g)⁻¹)ᵀ`. For a unitary representation this
is the complex conjugate matrix; for `SU(N)` and `U(N)` in the defining representation `θ` is the
entrywise complex conjugation (`LGT.RepFunctions.specialUnitaryConj`). The operator
`f ↦ f ∘ θ` of the link space, `LGT.RepFunctions.dualLink`, is linear, not antilinear. It

* is an involution and multiplicative;
* exchanges `U_{ab}` and `(U†)_{ba}` (`LGT.RepFunctions.dualLink_mul_linkU`);
* commutes with the electric energy (`LGT.RepFunctions.commute_dualLink_casimir`);
* preserves the integral and the scalar product of `L²(G)`
  (`LGT.RepFunctions.integral_dualLink`, `LGT.RepFunctions.haarInner_dualLink`), hence it is
  unitary;
* intertwines the translations by `θ g` and by `g`.

It is the action of the charge conjugation on the gauge field of a link
(`LGTLean/Reduction/ChargeConjugation.lean`). The statements are the library's own.
-/

open Matrix ManyBody MeasureTheory

noncomputable section

namespace LGT

namespace RepFunctions

section Algebra

variable {𝕜 : Type*} [Field 𝕜] {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n]
  {D : G →* Matrix n n 𝕜}

/-- **An endomorphism of the group that exchanges the representation and its dual**,
`D(θ g) = (D(g)⁻¹)ᵀ`. -/
def IsDualHom (D : G →* Matrix n n 𝕜) (θ : G →* G) : Prop :=
  ∀ g, D (θ g) = (D g⁻¹)ᵀ

variable {θ : G →* G}

theorem IsDualHom.apply (h : IsDualHom D θ) (g : G) (a b : n) : D (θ g) a b = D g⁻¹ b a := by
  rw [h g, transpose_apply]

theorem IsDualHom.apply_inv (h : IsDualHom D θ) (g : G) (a b : n) :
    D (θ g)⁻¹ a b = D g b a := by
  rw [← map_inv, h.apply, inv_inv]

theorem IsDualHom.apply_apply (h : IsDualHom D θ) (g : G) : D (θ (θ g)) = D g := by
  ext a b
  rw [h.apply, h.apply_inv]

/-- **The exchange of the representation and its dual on the link space**, `f ↦ f ∘ θ`. -/
def dualLinkHom (h : IsDualHom D θ) : Space D →ₐ[𝕜] Space D :=
  precomp θ
    (fun a b ↦ by
      rw [show (fun g ↦ D (θ g) a b) = (coeffInv D b a).val from funext fun g ↦ h.apply g a b]
      exact Subtype.property _)
    fun a b ↦ by
      rw [show (fun g ↦ D (θ g)⁻¹ a b) = (coeff D b a).val from funext fun g ↦ h.apply_inv g a b]
      exact Subtype.property _

@[simp]
theorem dualLinkHom_apply (h : IsDualHom D θ) (f : Space D) (g : G) :
    (dualLinkHom h f).val g = f.val (θ g) :=
  rfl

theorem dualLinkHom_coeff (h : IsDualHom D θ) (a b : n) :
    dualLinkHom h (coeff D a b) = coeffInv D b a :=
  ext fun g ↦ h.apply g a b

theorem dualLinkHom_coeffInv (h : IsDualHom D θ) (a b : n) :
    dualLinkHom h (coeffInv D a b) = coeff D b a :=
  ext fun g ↦ h.apply_inv g a b

theorem dualLinkHom_dualLinkHom (h : IsDualHom D θ) (f : Space D) :
    dualLinkHom h (dualLinkHom h f) = f :=
  ext fun g ↦ apply_eq_of_map_eq (h.apply_apply g) f

/-- The exchange of the representation and its dual as an operator. -/
def dualLink (h : IsDualHom D θ) : Module.End 𝕜 (Space D) :=
  (dualLinkHom h).toLinearMap

@[simp]
theorem dualLink_apply (h : IsDualHom D θ) (f : Space D) : dualLink h f = dualLinkHom h f :=
  rfl

/-- **The exchange is an involution.** -/
theorem dualLink_mul_self (h : IsDualHom D θ) : dualLink h * dualLink h = 1 :=
  LinearMap.ext fun f ↦ dualLinkHom_dualLinkHom h f

/-- **The link variable goes to the transposed reverse link variable.** -/
theorem dualLink_mul_linkU (h : IsDualHom D θ) (a b : n) :
    dualLink h * linkU D a b = linkUrev D b a * dualLink h :=
  LinearMap.ext fun f ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, linkU_apply, linkUrev_apply, dualLink_apply,
      dualLink_apply, map_mul, dualLinkHom_coeff]

theorem dualLink_mul_linkUrev (h : IsDualHom D θ) (a b : n) :
    dualLink h * linkUrev D a b = linkU D b a * dualLink h :=
  LinearMap.ext fun f ↦ by
    rw [mul_apply_eq_comp, mul_apply_eq_comp, linkU_apply, linkUrev_apply, dualLink_apply,
      dualLink_apply, map_mul, dualLinkHom_coeffInv]

/-- The exchange intertwines the left translations by `θ g` and `g`. -/
theorem dualLink_mul_leftHom (h : IsDualHom D θ) (g : G) :
    dualLink h * leftHom D (θ g) = leftHom D g * dualLink h :=
  LinearMap.ext fun f ↦ ext fun k ↦ by simp

/-- The exchange intertwines the right translations by `θ g` and `g`. -/
theorem dualLink_mul_rightHom (h : IsDualHom D θ) (g : G) :
    dualLink h * rightHom D (θ g) = rightHom D g * dualLink h :=
  LinearMap.ext fun f ↦ ext fun k ↦ by simp

/-! ### The electric field -/

/-- The derivation `γ δ γ` for the exchange `γ`. -/
private def dualDer (h : IsDualHom D θ) (δ : Derivation 𝕜 (Space D) (Space D)) :
    Derivation 𝕜 (Space D) (Space D) :=
  Derivation.mk' (dualLink h ∘ₗ (δ : Space D →ₗ[𝕜] Space D) ∘ₗ dualLink h) fun f f' ↦ by
    simp [dualLinkHom_dualLinkHom]

private theorem dualDer_apply (h : IsDualHom D θ) (δ : Derivation 𝕜 (Space D) (Space D))
    (f : Space D) : dualDer h δ f = dualLinkHom h (δ (dualLinkHom h f)) :=
  rfl

private theorem isLeftGen_dualDer (h : IsDualHom D θ) {X : Matrix n n 𝕜}
    {δ : Derivation 𝕜 (Space D) (Space D)} (hX : IsLeftGen X δ) :
    IsLeftGen (-Xᵀ) (dualDer h δ) where
  coeff a b := by
    rw [dualDer_apply, dualLinkHom_coeff, hX.coeffInv, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [dualLinkHom_coeffInv]
  coeffInv a b := by
    rw [dualDer_apply, dualLinkHom_coeffInv, hX.coeff, map_neg, map_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun c _ ↦ by simp [dualLinkHom_coeff]

/-- The generator `-Xᵀ` of the dual representation. -/
def dualGen (h : IsDualHom D θ) (X : lieAlgebra D) : lieAlgebra D :=
  ⟨-X.valᵀ, _, isLeftGen_dualDer h (isLeftGen_leftDer X)⟩

/-- **The exchange maps the electric field `E_X` to `E_{-Xᵀ}`.** -/
theorem dualLink_mul_leftGen (h : IsDualHom D θ) (X : lieAlgebra D) :
    dualLink h * leftGen D X = leftGen D (dualGen h X) * dualLink h :=
  LinearMap.ext fun f ↦ by
    have h1 : leftDer D (dualGen h X) = dualDer h (leftDer D X) :=
      (isLeftGen_leftDer _).unique (isLeftGen_dualDer h (isLeftGen_leftDer X))
    rw [mul_apply_eq_comp, mul_apply_eq_comp, leftGen_apply, leftGen_apply, h1, dualDer_apply,
      dualLink_apply, dualLink_apply, dualLinkHom_dualLinkHom]

theorem dualGen_dualGen (h : IsDualHom D θ) (X : lieAlgebra D) : dualGen h (dualGen h X) = X :=
  Subtype.ext (by simp [dualGen])

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ι → lieAlgebra D}

omit [Fintype ι] in
/-- The generators of the dual representation are normalized as well. -/
theorem IsColourBasis.dualGen (h : IsDualHom D θ) (hT : IsColourBasis T) :
    IsColourBasis fun a ↦ dualGen h (T a) where
  trace_mul a b := by
    rw [← hT.trace_mul a b, eq_comm, ← trace_transpose, transpose_mul, trace_mul_comm]
    simp [RepFunctions.dualGen]
  span_eq := by
    let L : lieAlgebra D →ₗ[𝕜] lieAlgebra D :=
      { toFun := RepFunctions.dualGen h
        map_add' := fun X Y ↦ Subtype.ext (by simp [RepFunctions.dualGen, add_comm])
        map_smul' := fun r X ↦ Subtype.ext (by simp [RepFunctions.dualGen]) }
    have h1 : Function.Surjective L := fun X ↦ ⟨L X, dualGen_dualGen h X⟩
    rw [show (fun a ↦ RepFunctions.dualGen h (T a)) = L ∘ T from rfl, Set.range_comp,
      ← Submodule.map_span, hT.span_eq, Submodule.map_top, LinearMap.range_eq_top.2 h1]

/-- **The exchange commutes with the electric energy.** -/
theorem commute_dualLink_casimir [CharZero 𝕜] (h : IsDualHom D θ) (hT : IsColourBasis T) :
    Commute (dualLink h) (casimir T) := by
  have h1 : dualLink h * casimir T = casimir (fun a ↦ dualGen h (T a)) * dualLink h := by
    rw [casimir, casimir, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_assoc, dualLink_mul_leftGen, mul_assoc, dualLink_mul_leftGen, mul_assoc]
  rw [casimir_eq_casimir hT (hT.dualGen h)] at h1
  exact h1

end Algebra

/-! ### The scalar product -/

section Haar

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {D : G →* Matrix n n ℂ}
  {θ : G →* G} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  (hD : Continuous D)

/-- **The exchange preserves the integral**, for a continuous surjective `θ`. -/
theorem integral_dualLink (h : IsDualHom D θ) (hθ : Continuous θ) (hs : Function.Surjective θ)
    (f : Space D) : integral μ hD (dualLink h f) = integral μ hD f := by
  have hμ : μ.IsHaarMeasure := by
    refine Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ ?_ ?_ ?_
    · simp
    · simp
    · simp
  have h1 : MeasurePreserving θ μ μ := θ.measurePreserving hθ hs rfl
  have h2 := integral_map (μ := μ) (φ := θ) hθ.measurable.aemeasurable (f := f.val)
    (by rw [h1.map_eq]; exact (integrable μ hD f).aestronglyMeasurable)
  rw [h1.map_eq] at h2
  exact h2.symm

/-- **The exchange is unitary** for the scalar product of `L²(G)`. -/
theorem haarInner_dualLink (hU : ∀ g, D g ∈ unitaryGroup n ℂ) (h : IsDualHom D θ)
    (hθ : Continuous θ) (hs : Function.Surjective θ) (f f' : Space D) :
    haarInner μ hD hU (dualLink h f) (dualLink h f') = haarInner μ hD hU f f' :=
  integral_dualLink μ hD h hθ hs (conj hU f * f')

end Haar

/-! ### `SU(N)` -/

section SpecialUnitary

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (n) in
/-- **The entrywise complex conjugation of `SU(N)`.** -/
def specialUnitaryConj : specialUnitaryGroup n ℂ →* specialUnitaryGroup n ℂ where
  toFun g := ⟨g.valᴴᵀ, by
    have h := mem_specialUnitaryGroup_iff.1 g.property
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · have h1 := mem_unitaryGroup_iff.1 h.1
      rw [star_eq_conjTranspose] at h1 ⊢
      rw [show g.valᴴᵀᴴ = g.valᵀ by ext; simp, ← transpose_mul, h1, transpose_one]
    · rw [det_transpose, det_conjTranspose, h.2, star_one]⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by simp [conjTranspose_mul, transpose_mul])

theorem isDualHom_specialUnitaryConj :
    IsDualHom (specialUnitaryHom n) (specialUnitaryConj n) := fun _ ↦ rfl

theorem specialUnitaryConj_specialUnitaryConj (g : specialUnitaryGroup n ℂ) :
    specialUnitaryConj n (specialUnitaryConj n g) = g :=
  Subtype.ext (isDualHom_specialUnitaryConj.apply_apply g)

theorem continuous_specialUnitaryConj : Continuous (specialUnitaryConj n) :=
  Continuous.subtype_mk continuous_subtypeVal.matrix_conjTranspose.matrix_transpose _

theorem surjective_specialUnitaryConj : Function.Surjective (specialUnitaryConj n) :=
  fun g ↦ ⟨_, specialUnitaryConj_specialUnitaryConj g⟩

end SpecialUnitary

end RepFunctions

end LGT

end
