/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.PEPS.PlaquetteCoefficient
import LGTLean.Examples.PEPS.SourceSymmetrySU2
import LGTLean.Gauge.Lattices.TorusSublattices

/-!
# Lattice symmetries of the `SU(2)` state on the torus

The state with the matrix `T(t, x, z)` on a torus whose vertices are divided into two sublattices,
`LGT.PlaquetteExpansion.torusState`, for all complex `t, x, z`.

* **Translations.** The translation by `v` fixes the fermionic state, those that exchange the two
  sublattices included. On the gauged state it is a symmetry together with the charge conjugation
  `𝒢(e) ↦ conj 𝒢(e)` if `v₁ + v₂` is odd (`LGT.FermionicPEPS.SU2.torus_translation`,
  `LGT.FermionicPEPS.SU2.torus_translation_gauged`). This holds on every rectangular torus and for
  every matrix `T` that satisfies the Gauss law.
* **Rotations.** The rotation of the matter by `π/2`, with the phase `η` with `η⁴ = -1`, fixes the
  fermionic state; on the gauged state the group elements of the links whose orientation is
  reversed are inverted (`LGT.FermionicPEPS.SU2.torus_rotation`,
  `LGT.FermionicPEPS.SU2.torus_rotation_gauged`).

The Gauss law is `LGT.FermionicPEPS.SU2.staggeredState_projectedState_mem_physical`. Its form for
this state is `LGT.FermionicPEPS.SU2.torus_mem_physical`.

**Local fix (translation of the gauge field):** the printed rule for the translation of the group
elements (lines 977–980) does not conjugate them, while the sentence that follows says that they
have to be conjugated; the operator here does. See
`docs/paper-gaps/zwbc16_translation_conjugation.tex`.

Source: Zohar, Wahl, Burrello and Cirac, arXiv:1607.08115, `SU2PEPS.tex`, lines 126–157, 490–560
and 976–1026.
-/

open Matrix MeasureTheory

noncomputable section

namespace LGT

namespace FermionicPEPS

namespace SU2

open PlaquetteExpansion FermionFock SU2Half SU2Irreps GaugedSU2

set_option synthInstance.maxSize 1000 in
-- The three summands of the modes exceed the default size of the instance problem.
instance (M N : ℕ) : DecidableEq
    (SiteMode (ZMod M × ZMod N) ((ZMod M × ZMod N) × Bool) (Fin 2) (Fin 2)) := inferInstance

/-! ### Translations -/

section Translation

variable {M N : ℕ} [NeZero M] [NeZero N] {even : ZMod M × ZMod N → Prop} [DecidablePred even]
  (hbip : ∀ e, even ((rectangularTorus M N).dst e) ↔ ¬even ((rectangularTorus M N).src e))
  {T : Matrix (Fin 5) (Fin 5) ℂ} (hT : IsLegForm T)

/-- The automorphism of `SU(2)` that accompanies the translation by `v`: the charge conjugation if
the translation exchanges the two sublattices. -/
def translationAut (v : ZMod M × ZMod N) : SU2 ≃ₜ* SU2 :=
  sublatticeAut (decide (Even (v.1.val + v.2.val)))

/-- **The translations are symmetries of the state on a rectangular torus, for every matrix `T`.**
Source: arXiv:1607.08115, lines 126–141 and 976–982. -/
theorem isSymmetry_translation (v : ZMod M × ZMod N) :
    IsSymmetry (rectangularTorusTranslation M N v)
      ((translationAut v).toMulEquiv : SU2 →* SU2)
      (legState (Λ := rectangularTorus M N) Prod.snd hbip hT)
      (legState (Λ := rectangularTorus M N) Prod.snd hbip hT)
      (isoMatrix (rectangularTorusTranslation M N v) 1) (fun _ ↦ 1) fun _ ↦ 1 := by
  have hb : ∀ x, (even ((rectangularTorusTranslation M N v).vertex x) ↔ even x) ↔
      decide (Even (v.1.val + v.2.val)) = true := fun x ↦ by
    rw [decide_eq_true_iff]
    exact even_add_iff_even_iff hbip x v
  rw [translationAut]
  generalize decide (Even (v.1.val + v.2.val)) = b at hb ⊢
  exact isSymmetry_legState_of_rev_eq_false (φ := rectangularTorusTranslation M N v)
    (dir := Prod.snd) (dir' := Prod.snd) (hbip := hbip) (hbip' := hbip) (fun _ ↦ rfl)
    (fun _ ↦ rfl) hb hT

/-- **Translations of the state in a background field.** Source: arXiv:1607.08115, lines
976–982. -/
theorem torus_translation (v : ZMod M × ZMod N) (g : (ZMod M × ZMod N) × Bool → SU2) :
    secondQ (physicalIsoMatrix (rectangularTorusTranslation M N v) 1)
        ((legState (Λ := rectangularTorus M N) Prod.snd hbip hT).projectedState g) =
      (legState (Λ := rectangularTorus M N) Prod.snd hbip hT).projectedState
        ((rectangularTorusTranslation M N v).mapConfig
          ((translationAut v).toMulEquiv : SU2 →* SU2) g) :=
  (isSymmetry_translation hbip hT v).secondQ_projectedState_isoMatrix g

/-- **The fermionic state is invariant under all translations**, those by one site included.
Source: arXiv:1607.08115, lines 129–141. -/
theorem torus_translation_one (v : ZMod M × ZMod N) :
    secondQ (physicalIsoMatrix (rectangularTorusTranslation M N v) 1)
        ((legState (Λ := rectangularTorus M N) Prod.snd hbip hT).projectedState 1) =
      (legState (Λ := rectangularTorus M N) Prod.snd hbip hT).projectedState 1 := by
  refine (torus_translation hbip hT v 1).trans ?_
  rw [Lattice.Iso.mapConfig_one]

/-- **Charge conjugation symmetry of the gauged state**: the translation by `v`, combined with the
complex conjugation of the group elements of all links if `v₁ + v₂` is odd, fixes the state in
`L²(SU(2)^E; Λ)`. Source: arXiv:1607.08115, lines 976–982. -/
theorem torus_translation_gauged (v : ZMod M × ZMod N) :
    latticeOp haarSU2 (rectangularTorusTranslation M N v) (translationAut v)
        (physicalIsoMatrix (rectangularTorusTranslation M N v) 1)
        (((legState (Λ := rectangularTorus M N) Prod.snd hbip hT).memLp_projectedState haarSU2
          (fun _ ↦ continuous_stagger_doublet _) 2).toLp _) =
      ((legState (Λ := rectangularTorus M N) Prod.snd hbip hT).memLp_projectedState haarSU2
        (fun _ ↦ continuous_stagger_doublet _) 2).toLp _ :=
  (isSymmetry_translation hbip hT v).latticeOp_projectedState_isoMatrix haarSU2
    (fun _ ↦ continuous_stagger_doublet _) fun _ ↦ continuous_stagger_doublet _

end Translation

/-! ### Rotations -/

section Rotation

variable {L : ℕ} [NeZero L] {even : ZMod L × ZMod L → Prop} [DecidablePred even]
  (hbip : ∀ e, even ((squareTorus L).dst e) ↔ ¬even ((squareTorus L).src e))
  {η : ℂ}

/-- **The rotation is a symmetry of the state on the square torus.** Source: arXiv:1607.08115,
lines 490–560. -/
theorem isSymmetry_rotation (hη : η ^ 4 = -1) (t x z : ℂ) :
    IsSymmetry (squareTorusRotation L) (MonoidHom.id SU2) (torusState hbip η t x z)
      (torusState hbip η t x z)
      (isoMatrix (squareTorusRotation L) (legSiteMatrix (squareTorus L) Prod.snd fun _ ↦ rotLeg η))
      (fun _ ↦ 1) fun _ ↦ 1 :=
  isSymmetry_sourceState_rotation (fun _ ↦ rfl) (by rintro ⟨x, _ | _⟩ <;> rfl)
    (even_squareTorusRotation hbip) hη t x z

/-- **The rotation of the state in a background field**: the matter is rotated, `ψ†_m(x) ↦
η ψ†_m(Rx)` with `R` the clockwise rotation, and so is the field, with the group elements of the
links whose orientation is reversed inverted. Source: arXiv:1607.08115, lines 984–1026, for the
inverse rotation. -/
theorem torus_rotation (hη : η ^ 4 = -1) (t x z : ℂ) (g : (ZMod L × ZMod L) × Bool → SU2) :
    secondQ (physicalIsoMatrix (squareTorusRotation L) fun _ ↦ η • 1)
        ((torusState hbip η t x z).projectedState g) =
      (torusState hbip η t x z).projectedState
        ((squareTorusRotation L).mapConfig (MonoidHom.id SU2) g) :=
  (isSymmetry_rotation hbip hη t x z).secondQ_projectedState_isoMatrix g

/-- **Rotational invariance of the fermionic state.** Source: arXiv:1607.08115, lines 143–157 and
490–560. -/
theorem torus_rotation_one (hη : η ^ 4 = -1) (t x z : ℂ) :
    secondQ (physicalIsoMatrix (squareTorusRotation L) fun _ ↦ η • 1)
        ((torusState hbip η t x z).projectedState 1) =
      (torusState hbip η t x z).projectedState 1 := by
  refine (torus_rotation hbip hη t x z 1).trans ?_
  rw [Lattice.Iso.mapConfig_one]

/-- **Rotational invariance of the gauged state** in `L²(SU(2)^E; Λ)`. Source: arXiv:1607.08115,
lines 984–1026. -/
theorem torus_rotation_gauged (hη : η ^ 4 = -1) (t x z : ℂ) :
    latticeOp haarSU2 (squareTorusRotation L) (ContinuousMulEquiv.refl SU2)
        (physicalIsoMatrix (squareTorusRotation L) fun _ ↦ η • 1)
        (((torusState hbip η t x z).memLp_projectedState haarSU2
          (fun _ ↦ continuous_stagger_doublet _) 2).toLp _) =
      ((torusState hbip η t x z).memLp_projectedState haarSU2
        (fun _ ↦ continuous_stagger_doublet _) 2).toLp _ :=
  IsSymmetry.latticeOp_projectedState_isoMatrix haarSU2 (α := ContinuousMulEquiv.refl SU2)
    (isSymmetry_rotation hbip hη t x z)
    (fun _ ↦ continuous_stagger_doublet _) fun _ ↦ continuous_stagger_doublet _

/-- **The Gauss law of the state on the torus.** Source: arXiv:1607.08115, lines 944–974. -/
theorem torus_mem_physical (η t x z : ℂ) (k : ℕ) :
    ((torusState hbip η t x z).memLp_projectedState haarSU2
        (fun _ ↦ continuous_stagger_doublet _) 2).toLp (torusState hbip η t x z).projectedState ∈
      (compactSystem (fun _ : (ZMod L × ZMod L) × Bool ↦ Fin 2) (fun _ ↦ Fin 2) (squareTorus L)
        (fun x ↦ stagger (even x) doublet) haarSU2 (continuous_wignerHom k)).physical :=
  staggeredState_projectedState_mem_physical (hbip := hbip)
    (hS := (isLegForm_sourceMatrix η t x z).isSchurForm Prod.snd) k

end Rotation

end SU2

end FermionicPEPS

end LGT

end
