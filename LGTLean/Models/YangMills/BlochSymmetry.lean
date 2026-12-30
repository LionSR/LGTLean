/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.OrientedBandSymmetry
import LGTLean.Models.YangMills.OrientationReflection
import LGTLean.Reduction.AffineBloch
import LGTLean.Net.HypercubicSymmetry

/-!
# Point group covariance of the plaquette Bloch matrices

The internal basis changes by a permutation and an explicit phase.
These formulas apply both to directed faces and to unoriented faces.
-/

open Matrix ManyBody MeasureTheory LGT.CompactGroup LGT.RepFunctions

noncomputable section

namespace LGT.YangMills

open MatterSites
open scoped InnerProductSpace lp

variable {L D : ℕ}

/-- The additive map of torus points under an axis permutation. -/
def axisLinear (L : ℕ) (σ : Equiv.Perm (Fin D)) :
    (Fin D → ZMod L) ≃+ (Fin D → ZMod L) where
  toEquiv := axisSites L σ
  map_add' _ _ := rfl

/-- The linear part of a reflection. -/
def reflectLinear (L : ℕ) (i : Fin D) : (Fin D → ZMod L) ≃+ (Fin D → ZMod L) where
  toFun := reflectSites L i
  invFun := reflectSites L i
  left_inv := reflectSites_reflectSites i
  right_inv := reflectSites_reflectSites i
  map_add' x y := by
    funext j
    by_cases h : j = i <;> simp [reflectSites, h, add_comm]

theorem reflectLinear_single (i j : Fin D) : (reflectLinear L i).symm (Pi.single j 1) =
    if j = i then -Pi.single j 1 else Pi.single j 1 := by
  change reflectSites L i (Pi.single j 1) = _
  funext k
  by_cases hj : j = i <;> by_cases hk : k = i <;> simp [reflectSites, hj, hk, Ne.symm]

/-- The phase for shifting the corner. -/
def blochReflectionPhase (i : Fin D) (x : Fin D → ℝ) (q : Directions D) : ℂ :=
  if i = q.val.1 ∨ i = q.val.2 then Complex.exp (Complex.I * (-(x i : ℂ))) else 1

theorem blochReflectionPhase_ne (i : Fin D) (x : Fin D → ℝ) (q : Directions D) :
    blochReflectionPhase i x q ≠ 0 := by
  unfold blochReflectionPhase
  split <;> simp

theorem continuous_blochReflectionPhase (i : Fin D) (q : Directions D) :
    Continuous fun x ↦ blochReflectionPhase i x q := by
  unfold blochReflectionPhase
  split <;> fun_prop

@[simp] theorem blochReflectionPhase_zero (i : Fin D) (q : Directions D) :
    blochReflectionPhase i 0 q = 1 := by simp [blochReflectionPhase]

section Torus

variable [NeZero L] {Q : Type*} {ρ : Equiv.Perm Q}
  {t : Matrix ((Fin D → ZMod L) × Q) ((Fin D → ZMod L) × Q) ℂ}
  (hinv : ∀ v x i y j, t (x + v, i) (y + v, j) = t (x, i) (y, j))

include hinv

theorem blochMatrix_axis (σ : Equiv.Perm (Fin D))
    (h : ∀ x p y q, t (axisSites L σ x, ρ p) (axisSites L σ y, ρ q) = t (x, p) (y, q))
    (x : Fin D → ℝ) (hx : IsTorusMomentum L (fun μ ↦ x μ)) :
    IsTorusMomentum L (fun μ ↦ axisMomentum σ x μ) ∧
      IsBlochIntertwiner (blochMatrix t fun μ ↦ x μ)
        (blochMatrix t fun μ ↦ axisMomentum σ x μ) ρ (fun _ ↦ 1) := by
  obtain ⟨χ, hχ⟩ := hx
  let τ := axisLinear L σ
  let χ' := χ.compAddMonoidHom τ.symm.toAddMonoidHom
  have hχ' (j) : χ' (Pi.single j 1) = Complex.exp (Complex.I * axisMomentum σ x j) := by
    change χ (axisSites L σ.symm (Pi.single j 1)) = _
    rw [axisSites_single, hχ]
    rfl
  refine ⟨⟨χ', hχ'⟩, intertwine_blochMatrix hinv τ (fun _ ↦ 0) ?_ hχ hχ' ?_ (by simp)⟩
  · intro x p y q
    simpa using! h x p y q
  · intro z
    change χ (τ.symm (τ z)) = χ z
    rw [τ.symm_apply_apply]

theorem blochMatrix_reflect (dir : Q → Directions D) (i : Fin D)
    (h : ∀ x p y q, t (reflectCorner L i (dir p) x, ρ p) (reflectCorner L i (dir q) y, ρ q) =
      t (x, p) (y, q)) (x : Fin D → ℝ) (hx : IsTorusMomentum L (fun μ ↦ x μ)) :
    IsTorusMomentum L (fun μ ↦ reflectMomentum i x μ) ∧
      IsBlochIntertwiner (blochMatrix t fun μ ↦ x μ)
        (blochMatrix t fun μ ↦ reflectMomentum i x μ) ρ
          (fun p ↦ blochReflectionPhase i x (dir p)) := by
  obtain ⟨χ, hχ⟩ := hx
  let τ := reflectLinear L i
  let χ' := χ.compAddMonoidHom τ.symm.toAddMonoidHom
  have hχ' (j) : χ' (Pi.single j 1) = Complex.exp (Complex.I * reflectMomentum i x j) := by
    change χ ((reflectLinear L i).symm (Pi.single j 1)) = _
    rw [reflectLinear_single]
    by_cases hj : j = i
    · simp [hj, reflectMomentum, AddChar.map_neg_eq_inv, hχ, Complex.exp_neg]
    · simp [hj, reflectMomentum, hχ]
  let d (q : Q) : Fin D → ZMod L :=
    if i = (dir q).val.1 ∨ i = (dir q).val.2 then Pi.single i 1 else 0
  have hd (x : Fin D → ZMod L) (q : Q) : τ x - d q = reflectCorner L i (dir q) x := by
    change reflectSites L i x - d q = _
    unfold d reflectCorner
    split <;> simp
  refine ⟨⟨χ', hχ'⟩, intertwine_blochMatrix hinv τ d (fun y p z q ↦ by rw [hd, hd, h])
    hχ hχ' (fun z ↦ ?_) ?_⟩
  · change χ (τ.symm (τ z)) = χ z
    rw [τ.symm_apply_apply]
  · intro q
    unfold d blochReflectionPhase
    split <;> simp [hχ', reflectMomentum]

end Torus

end LGT.YangMills

end
