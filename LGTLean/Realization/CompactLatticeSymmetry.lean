/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.LatticeIsoConfig
import LGTLean.Realization.CompactLinkAlgebra
import LGTLean.Realization.CompactRegularRep

/-!
# Symmetries of the lattice on the gauge field of a compact group

An isomorphism `φ` of lattices, which may reverse links, and an automorphism `α` of the compact
gauge group act on `L²(G^E; H)` by `(S Ψ)(φ𝒢) = Ψ(𝒢)`, with `φ𝒢` the image of the configuration
(`LGT.Lattice.Iso.mapConfig`). The operator is defined because the Haar measure is preserved by
automorphisms and by the inversion. It carries

* the multiplication by a function `f` of the group element of a link `e` to the multiplication by
  `f ∘ α⁻¹` of the group element of `φ e`, or of its inverse where `φ` reverses `e`
  (`LGT.CompactGroup.configOp_mul_linkFun`);
* the translations `Θᴸ_h Θᴿ_k` of the link `e` to `Θᴸ_{α(h)} Θᴿ_{α(k)}` on `φ e`, with the two
  sides exchanged where `φ` reverses `e` (`LGT.CompactGroup.configOp_mul_linkShiftOp`).

For `G = U(1)`, where `Θᴸ_h` and `Θᴿ_k` generate minus the electric field and the electric field,
the electric field of a link is carried to that of its image with the sign `-1` for every reversal
of the orientation and for the charge conjugation `α(z) = z⁻¹`. In arXiv:1507.08837 the rule
`boscc` (lines 1315–1319) for charge conjugation is of this form. The rule `bosrot` (lines
1328–1332) for the rotation, which reverses the links in one of the two directions, omits the sign
there; see `docs/paper-gaps/zbwc15_rotation_electric_field.tex`.

Source: Zohar, Burrello, Wahl and Cirac, arXiv:1507.08837, `U1PEPS.tex`, lines 1312–1345.
-/

open MeasureTheory ManyBody.FibreL2
open scoped ENNReal

noncomputable section

namespace LGT

namespace CompactGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
  [μ.IsMulLeftInvariant] {V E : Type*} [Fintype E] {Λ Λ' : Lattice V E} (φ : Λ.Iso Λ')
  (α : G ≃ₜ* G)

/-- **The image of configurations preserves the Haar measure.** -/
theorem measurePreserving_configEquiv_symm :
    MeasurePreserving (φ.configEquiv α.toMulEquiv).symm (Measure.pi fun _ : E ↦ μ)
      (Measure.pi fun _ : E ↦ μ) := by
  have hμ : μ.IsHaarMeasure := by
    refine Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ ?_ ?_ ?_
    · simp
    · simp
    · simp
  have hα : MeasurePreserving α.symm μ μ :=
    (α.symm.toMulEquiv : G →* G).measurePreserving α.symm.continuous α.symm.surjective rfl
  have h1 := measurePreserving_pi (fun _ : E ↦ μ) (fun _ : E ↦ μ)
    (f := fun e x ↦ if φ.rev e then (α.symm x)⁻¹ else α.symm x) fun e ↦ by
      cases φ.rev e
      · exact hα
      · exact (Measure.measurePreserving_inv μ).comp hα
  have h2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : E ↦ G) φ.link.symm)
      (Measure.pi fun _ : E ↦ μ) (Measure.pi fun _ : E ↦ μ) :=
    measurePreserving_piCongrLeft (fun _ : E ↦ μ) φ.link.symm
  convert h1.comp h2 using 1
  funext g e
  have h3 : MeasurableEquiv.piCongrLeft (fun _ : E ↦ G) φ.link.symm g e = g (φ.link e) := by
    have := MeasurableEquiv.piCongrLeft_apply_apply φ.link.symm (β := fun _ : E ↦ G) g (φ.link e)
    rwa [Equiv.symm_apply_apply] at this
  rw [Function.comp_apply, h3]
  rfl

/-- **The Haar integral over the configurations is invariant** under isomorphisms of lattices and
automorphisms of the gauge group. -/
theorem integral_mapConfig {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : (E → G) → F) :
    ∫ g, f (φ.mapConfig (α.toMulEquiv : G →* G) g) ∂(Measure.pi fun _ : E ↦ μ) =
      ∫ g, f g ∂Measure.pi fun _ : E ↦ μ := by
  let c : (E → G) ≃ᵐ (E → G) :=
    { toEquiv := (φ.configEquiv α.toMulEquiv).symm
      measurable_toFun := (measurePreserving_configEquiv_symm μ φ α).measurable
      measurable_invFun := by
        refine Measurable.of_eval fun e ↦ ?_
        change Measurable fun g : E → G ↦ φ.mapConfig (α.toMulEquiv : G →* G) g e
        unfold Lattice.Iso.mapConfig
        have h : Measurable fun g : E → G ↦ α (g (φ.link.symm e)) :=
          α.continuous.measurable.comp (measurable_pi_apply _)
        cases φ.rev (φ.link.symm e)
        · exact h
        · exact h.inv }
  have h : MeasurePreserving c (Measure.pi fun _ : E ↦ μ) (Measure.pi fun _ : E ↦ μ) :=
    measurePreserving_configEquiv_symm μ φ α
  exact h.symm.integral_comp c.symm.measurableEmbedding f

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The symmetry of the gauge field**, `(S Ψ)(φ𝒢) = Ψ(𝒢)`, for an isomorphism of lattices and an
automorphism of the gauge group. Source: arXiv:1507.08837, lines 1312–1345. -/
def configOp : Lp H 2 (Measure.pi fun _ : E ↦ μ) →L[ℂ] Lp H 2 (Measure.pi fun _ : E ↦ μ) :=
  translateOp _ (measurePreserving_configEquiv_symm μ φ α)

variable {H}

theorem coeFn_configOp (Ψ : Lp H 2 (Measure.pi fun _ : E ↦ μ)) :
    configOp μ φ α H Ψ =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun g ↦ Ψ ((φ.configEquiv α.toMulEquiv).symm g) :=
  coeFn_translateOp _ _ Ψ

theorem configOp_toLp {ψ : (E → G) → H} (hψ : MemLp ψ 2 (Measure.pi fun _ : E ↦ μ)) :
    configOp μ φ α H (hψ.toLp ψ) =ᵐ[Measure.pi fun _ : E ↦ μ]
      fun g ↦ ψ ((φ.configEquiv α.toMulEquiv).symm g) :=
  translateOp_toLp _ _ hψ

/-- The symmetry of the gauge field commutes with the operators of `H`. -/
theorem configOp_mul_constOp (A : H →L[ℂ] H) :
    configOp μ φ α H * constOp _ A = constOp _ A * configOp μ φ α H :=
  translateOp_mul_fibreOp _ _

/-- **The functions of a link are carried to functions of its image**, with the inverse argument
where the orientation is reversed. Source: arXiv:1507.08837, `boscc` and `bosrot`, for the raising
and lowering operators. -/
theorem configOp_mul_linkFun (e : E) (f : C(G, ℂ)) :
    configOp μ φ α H * linkFun μ H e f =
      linkFun μ H (φ.link e) (f.comp (if φ.rev e then
        ⟨fun x ↦ (α.symm x)⁻¹, α.symm.continuous.inv⟩ else ⟨α.symm, α.symm.continuous⟩)) *
          configOp μ φ α H := by
  refine (translateOp_mul_fibreOp _ _).trans (congrArg (· * _) (fibreOp_congr
    (.of_forall fun g ↦ ?_) _ _))
  rw [φ.configEquiv_symm_apply]
  cases φ.rev e <;> rfl

variable [DecidableEq E]

/-- **The translations of a link are carried to those of its image**, with left and right exchanged
where the orientation is reversed. Source: arXiv:1507.08837, `boscc` and `bosrot`, for the electric
field. -/
theorem configOp_mul_linkShiftOp (e : E) (h : G × G) :
    configOp μ φ α H * linkShiftOp μ H e h =
      linkShiftOp μ H (φ.link e) (if φ.rev e then (α h.2, α h.1) else (α h.1, α h.2)) *
        configOp μ φ α H := by
  refine (translateOp_mul _ _).trans
    (Eq.trans (translateOp_congr ?_ _ _) (translateOp_mul _ _).symm)
  funext g e'
  simp only [Function.comp_apply, linkShift, φ.configEquiv_symm_apply]
  by_cases he : e' = e
  · subst he
    simp only [Function.update_self]
    cases φ.rev e' <;> simp [mul_assoc]
  · have he' : φ.link e' ≠ φ.link e := fun h ↦ he (φ.link.injective h)
    simp [Function.update_of_ne he, Function.update_of_ne he', φ.configEquiv_symm_apply]

end CompactGroup

end LGT

end
