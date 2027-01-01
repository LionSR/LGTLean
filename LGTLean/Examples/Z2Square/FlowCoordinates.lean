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
# The two-field toric code in spectral flow coordinates

The two Hamiltonians differ by a scalar and a factor of two in the couplings, as
in `TwoFieldComparison`. We keep the actual four states and their normalizations.
Changing either sign and exchanging the two fields preserve the spectral window.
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

/-- The code as a subspace of the link Hilbert space with its Euclidean norm. -/
def linkCode (ψ : Fin 4 → 𝓗) : Submodule ℂ (EuclideanSpace ℂ 𝒞) :=
  Submodule.span ℂ (Set.range fun i ↦ WithLp.toLp 2 (linkFun (ψ i)))

theorem stateInner_eq_dot (φ φ' : 𝓗) :
    stateInner L φ φ' = star (linkFun φ) ⬝ᵥ linkFun φ' := stateInner_eq_sum ..

theorem stateInner_eq_inner (φ φ' : 𝓗) :
    stateInner L φ φ' =
      ⟪(WithLp.toLp 2 (linkFun φ) : EuclideanSpace ℂ 𝒞), WithLp.toLp 2 (linkFun φ')⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, stateInner_eq_dot]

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
/-- The four-level spectral window written in the signed fields of the toric code. -/
def ToricWindow (κ b J h C c g : ℝ) : Prop :=
  HasFieldWindow ℤˣ L (2 * κ) (2 * b) (2 * J) (2 * h) (C * Real.exp (-(c * L))) g

theorem ToricWindow.states (H : ToricWindow L κ b J h C c g) :
    ∃ ψ, IsLowStates L κ b J h C c g ψ := by
  obtain ⟨e, f, hf⟩ := HasLowWindow.exists_family H
  refine ⟨fun i ↦ (linkEquiv L).symm (f i), (isLowStates_iff_family _).2 ⟨e, ?_⟩⟩
  have h1 : (fun i : Fin 4 ↦ linkFun ((linkEquiv L).symm (f i))) = f :=
    funext fun i ↦ (linkEquiv L).apply_symm_apply _
  rwa [h1]

theorem IsLowStates.window {ψ : Fin 4 → 𝓗} (H : IsLowStates L κ b J h C c g ψ)
    (hsmall : C * Real.exp (-(c * L)) < g) : ToricWindow L κ b J h C c g := by
  obtain ⟨_, hf⟩ := (isLowStates_iff_family ψ).1 H
  exact hf.window (twoFieldMatrix_hermitian ℤˣ L ..) hsmall

theorem ToricWindow.dual (H : ToricWindow L κ b J h C c g)
    (hsmall : C * Real.exp (-(c * L)) < g) : ToricWindow L h J b κ C c g := by
  obtain ⟨_, h1⟩ := H.states
  exact (h1.map (dualEquiv L) stateInner_dualEquiv
    (twoFieldHamiltonian_dualEquiv κ b J h)).window hsmall

theorem ToricWindow.neg_right (H : ToricWindow L κ b J h C c g)
    (hsmall : C * Real.exp (-(c * L)) < g) : ToricWindow L κ b J (-h) C c g := by
  obtain ⟨_, h1⟩ := H.states
  exact h1.flip.window hsmall

theorem ToricWindow.neg_left (H : ToricWindow L κ b J h C c g)
    (hsmall : C * Real.exp (-(c * L)) < g) : ToricWindow L (-κ) b J h C c g :=
  ((H.dual hsmall).neg_right hsmall).dual hsmall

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

/-- Any choice of orthonormal states in the low band inherits the transport estimates. -/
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
