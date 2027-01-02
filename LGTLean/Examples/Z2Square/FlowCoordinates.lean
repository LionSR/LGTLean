/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.AbelianFlow.TwoFields
import LGTLean.Examples.Z2Square.LocalOrderPhases
import LGTLean.Examples.Z2Square.TwoFieldComparison
import LGTLean.Net.SpectralFlow.Coordinates

/-!
# The toric code in two fields as a case of the gauge theory of a finite abelian group

The toric code in two fields, `κ Σ_e (1 - X_e) - b Σ_p W_p - J Σ_v A_v - h Σ_e Z_e` on the `L × L`
torus, is up to an additive constant the Hamiltonian `LGT.AbelianFields.twoFieldMatrix` of the
group `ℤ₂`, which is written with projections, at the couplings `2κ, 2b, 2J, 2h`. We translate the
statements on four low states between the two descriptions. Four orthonormal states `ψ_i` of the
toric code with energies within `C e^{-cL}` and a gap `g` (`LGT.Z2.IsLowStates`) correspond to a
low family of the matrix in the general theory, and the existence of such states is the property
`ToricWindow`. This property is invariant under the change of sign of either field and under the
exchange of the two fields together with `b` and `J`, provided `C e^{-cL} < g`.

If `ToricWindow` holds along the whole ray `(tκ, th)`, `0 < t < 1`, and `8 C e^{-cL} ≤ g`, then
the span `linkCode ψ` of the four states satisfies the estimates of the general theory
(`LGT.AbelianFields.HasDressedCode`): local indistinguishability on large squares, and bounds on
the preparation by circuits, with constants that depend only on `g` and a bound `M` for the
couplings. They are proved there by means of the spectral flow from the toric code without fields.

## Main definitions

* `LGT.Z2.linkCode`: the span of the four states in the space `ℓ²` of the link configurations.
* `LGT.Z2.ToricWindow`: the existence of four low levels with a gap.

## Main results

* `LGT.Z2.isLowStates_iff_family`, `LGT.Z2.IsLowStates.window`, `LGT.Z2.toricWindow_of_abs`: the
  translation and the symmetries.
* `LGT.Z2.IsLowStates.codeBounds`: the estimates for the span.
-/

open Matrix ManyBody.SpectralFlow SpectralFilter
open scoped Matrix.Norms.L2Operator InnerProductSpace

noncomputable section

namespace LGT.Z2

open GroupElement AbelianDuality AbelianFields

variable {L : ℕ} [NeZero L] {κ b J h C c g M : ℝ}

local notation "𝒱" => ZMod L × ZMod L
local notation "ℰ" => (ZMod L × ZMod L) × Bool
local notation "𝓗" => StateSpace (ZMod L × ZMod L) ((ZMod L × ZMod L) × Bool)
local notation "𝒞" => (ZMod L × ZMod L) × Bool → ℤˣ

/-- The span of four states of the links, as a subspace of the space `ℓ²` of the link
configurations. -/
def linkCode (ψ : Fin 4 → 𝓗) : Submodule ℂ (EuclideanSpace ℂ 𝒞) :=
  Submodule.span ℂ (Set.range fun i ↦ WithLp.toLp 2 (linkFun (ψ i)))

theorem stateInner_eq_dot (φ φ' : 𝓗) :
    stateInner L φ φ' = star (linkFun φ) ⬝ᵥ linkFun φ' := stateInner_eq_sum ..

/-- The inner product of two states is that of their wave functions in `ℓ²`. -/
theorem stateInner_eq_inner (φ φ' : 𝓗) :
    stateInner L φ φ' =
      ⟪(WithLp.toLp 2 (linkFun φ) : EuclideanSpace ℂ 𝒞), WithLp.toLp 2 (linkFun φ')⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, stateInner_eq_dot]

/-- Four states are low states of the toric code in two fields, in the sense of `IsLowStates`, if
and only if their wave functions are a low family of the matrix of the general theory at the
couplings `2κ, 2b, 2J, 2h`. -/
theorem isLowStates_iff_family (ψ : Fin 4 → 𝓗) :
    IsLowStates L κ b J h C c g ψ ↔
      ∃ e, IsLowFamily (twoFieldMatrix ℤˣ L (2 * κ) (2 * b) (2 * J) (2 * h))
        (fun i ↦ linkFun (ψ i)) e (C * Real.exp (-(c * L))) g := by
  let K := (b + J + 2 * h) * (L : ℝ) ^ 2
  have h1 (φ : 𝓗) : linkEquiv L (twoFieldHamiltonian L κ b J h φ) =
      twoFieldMatrix ℤˣ L (2 * κ) (2 * b) (2 * J) (2 * h) *ᵥ linkEquiv L φ -
        (K : ℂ) • linkEquiv L φ := by
    rw [twoFieldMatrix_mulVec_eq_operator]
    exact linkFun_twoField_eq κ b J h φ
  simpa only [IsLowStates, stateInner_eq_dot, linkEquiv_apply] using
    (exists_isLowFamily_iff (linkEquiv L) (δ := C * Real.exp (-(c * L))) (g := g) h1 ψ).symm

variable (L) in
/-- On the `L × L` torus the toric code in two fields has four levels within `C e^{-cL}` and a gap
`g`, expressed for the matrix of the general theory at the couplings `2κ, 2b, 2J, 2h`. -/
def ToricWindow (κ b J h C c g : ℝ) : Prop :=
  HasFieldWindow ℤˣ L (2 * κ) (2 * b) (2 * J) (2 * h) (C * Real.exp (-(c * L))) g

/-- The property `ToricWindow` gives four orthonormal low states of the toric code. -/
theorem ToricWindow.states (H : ToricWindow L κ b J h C c g) :
    ∃ ψ, IsLowStates L κ b J h C c g ψ := by
  obtain ⟨e, f, hf⟩ := HasLowWindow.exists_family H
  refine ⟨fun i ↦ (linkEquiv L).symm (f i), (isLowStates_iff_family _).2 ⟨e, ?_⟩⟩
  have h1 : (fun i : Fin 4 ↦ linkFun ((linkEquiv L).symm (f i))) = f :=
    funext fun i ↦ (linkEquiv L).apply_symm_apply _
  rwa [h1]

/-- Four orthonormal low states give the property `ToricWindow`, if `C e^{-cL} < g`. -/
theorem IsLowStates.window {ψ : Fin 4 → 𝓗} (H : IsLowStates L κ b J h C c g ψ)
    (hsmall : C * Real.exp (-(c * L)) < g) : ToricWindow L κ b J h C c g := by
  obtain ⟨_, hf⟩ := (isLowStates_iff_family ψ).1 H
  exact hf.window (twoFieldMatrix_hermitian ℤˣ L ..) hsmall

/-- The property is invariant under the exchange of the two fields together with that of `b` and
`J`. -/
theorem ToricWindow.dual (H : ToricWindow L κ b J h C c g)
    (hsmall : C * Real.exp (-(c * L)) < g) : ToricWindow L h J b κ C c g := by
  obtain ⟨_, h1⟩ := H.states
  exact (h1.map (dualEquiv L) stateInner_dualEquiv
    (twoFieldHamiltonian_dualEquiv κ b J h)).window hsmall

/-- The property is invariant under the change of sign of the second field. -/
theorem ToricWindow.neg_right (H : ToricWindow L κ b J h C c g)
    (hsmall : C * Real.exp (-(c * L)) < g) : ToricWindow L κ b J (-h) C c g := by
  obtain ⟨_, h1⟩ := H.states
  exact h1.flip.window hsmall

/-- The property is invariant under the change of sign of the first field. -/
theorem ToricWindow.neg_left (H : ToricWindow L κ b J h C c g)
    (hsmall : C * Real.exp (-(c * L)) < g) : ToricWindow L (-κ) b J h C c g :=
  ((H.dual hsmall).neg_right hsmall).dual hsmall

/-- The property for the absolute values of the two fields implies it for the fields with any
signs. -/
theorem toricWindow_of_abs (H : ToricWindow L |κ| b J |h| C c g)
    (hsmall : C * Real.exp (-(c * L)) < g) : ToricWindow L κ b J h C c g := by
  have h1 : ToricWindow L |κ| b J h C c g := by
    rcases le_total 0 h with hh | hh
    · rwa [abs_of_nonneg hh] at H
    rw [abs_of_nonpos hh] at H
    simpa only [neg_neg] using H.neg_right hsmall
  rcases le_total 0 κ with hκ | hκ
  · rwa [abs_of_nonneg hκ] at h1
  rw [abs_of_nonpos hκ] at h1
  simpa only [neg_neg] using h1.neg_left hsmall

/-- Let `ψ` be four orthonormal low states at `(κ, b, J, h)`, let `8 C e^{-cL} ≤ g` and
`2 (|κ| + |b| + |J| + |h|) ≤ M`, and let `ToricWindow` hold at `(tκ, b, J, th)` for all
`0 < t < 1`. Then the span of `ψ` satisfies the estimates `HasDressedCode` with the constants `g`
and `M`. -/
theorem IsLowStates.codeBounds {ψ : Fin 4 → 𝓗} (H : IsLowStates L κ b J h C c g ψ)
    (hC : 0 ≤ C) (hg : 0 < g) (hsmall : 8 * (C * Real.exp (-(c * L))) ≤ g)
    (hM : 2 * (|κ| + |b| + |J| + |h|) ≤ M)
    (hw : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ToricWindow L (t * κ) b J (t * h) C c g) :
    HasDressedCode (linkCode ψ) (2 * κ) (2 * b) (2 * J) (2 * h) g M := by
  let : Nontrivial ℤˣ := ⟨⟨1, -1, by decide⟩⟩
  obtain ⟨_, hf⟩ := (isLowStates_iff_family ψ).1 H
  have hr : HasRayGap (G := ℤˣ) (fun i ↦ WithLp.toLp 2 (linkFun (ψ i)))
      (2 * κ) (2 * b) (2 * J) (2 * h) (g / 4) := by
    refine rayGap_of_windows hf (by positivity) hsmall (fun t ht ↦ ?_)
    rw [mul_left_comm t 2, mul_left_comm t 2]
    exact hw t ht
  refine hr.dressedCode hg ?_
  simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

end LGT.Z2

end
