/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Bonds
import LGTLean.Examples.IsingBoundary.Stationary

/-!
# An energy eigenvector in the closure of the finite Ising moments

In the character basis Zₓ Zᵧ adds two sources, and Xₓ acts by a sign.
Both operations preserve realizability of the ray after adding a
sufficient multiple of the identity. The stationary principle thus
applies on every finite graph with nonnegative couplings and fields.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E]

local notation "𝕁" => J → ZMod 2

def shiftStep (p : 𝕁) : Module.End ℝ (𝕁 → ℝ) where
  toFun f u := f (u + p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def signStep (x : J) : Module.End ℝ (𝕁 → ℝ) where
  toFun f u := (if u x = 0 then 1 else -1) * f u
  map_add' f g := by funext u; exact mul_add _ _ _
  map_smul' s f := by funext u; exact mul_left_comm _ s _

theorem sum_shift (p : 𝕁) (f : 𝕁 → ℝ) : ∑ u, f (u + p) = ∑ u, f u :=
  Equiv.sum_comp (Equiv.addRight p) f

private theorem shift_symm (p : 𝕁) (f g : 𝕁 → ℝ) :
    f ⬝ᵥ shiftStep p g = shiftStep p f ⬝ᵥ g := by
  change (∑ u, f u * g (u + p)) = ∑ u, f (u + p) * g u
  rw [← sum_shift p]
  simp only [cancel_pair]

private theorem sign_symm (x : J) (f g : 𝕁 → ℝ) :
    f ⬝ᵥ signStep x g = signStep x f ⬝ᵥ g :=
  sum_congr rfl fun _ _ ↦ (mul_left_comm _ _ _).trans (mul_assoc _ _ _).symm

variable (src dst : E → J) (a : E → ℝ) (b : J → ℝ)

/-- The Fourier transform of the negative Ising Hamiltonian, with the
constant terms removed. No assumption on the signs enters the definition. -/
def momentAction : Module.End ℝ (𝕁 → ℝ) :=
  (∑ i, a i • shiftStep (pairCharge (src i) (dst i))) +
   ∑ x, b x • signStep x

theorem momentAction_apply (h : 𝕁 → ℝ) (u : 𝕁) :
    momentAction src dst a b h u =
      (∑ i, a i * h (u + pairCharge (src i) (dst i))) +
      (∑ x, b x * (if u x = 0 then 1 else -1)) * h u := by
  simp only [momentAction, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sum_mul, mul_assoc]
  rfl

theorem momentAction_symm (f g : 𝕁 → ℝ) :
    f ⬝ᵥ momentAction src dst a b g = momentAction src dst a b f ⬝ᵥ g := by
  simp only [momentAction, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    dotProduct_add, add_dotProduct, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul,
    sign_symm, shift_symm]

variable {a b}

theorem exists_moment_eigenvector (ha : ∀ i, 0 ≤ a i) (hb : ∀ x, 0 ≤ b x) :
    ∃ h : 𝕁 → ℝ, IsMoment h ∧ ∃ r : ℝ, momentAction src dst a b h = r • h := by
  let G : E ⊕ J → Module.End ℝ (𝕁 → ℝ) :=
    Sum.elim (fun i ↦ shiftStep (pairCharge (src i) (dst i))) signStep
  let w := Sum.elim a b
  refine exists_stationary {g | Realized g} (isCompact_moment J) Realized.nonempty ?_
    (momentAction src dst a b) (momentAction_symm _ _ _ _) G w ?_ ?_ ?_
  · intro h hh hn
    have h₀ := IsMoment.zero hh
    simp [hn] at h₀
  · rintro (i | x)
    · exact ha i
    exact hb x
  · intro x
    rw [Fintype.sum_sum_type]
    simp only [momentAction, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply]
    rfl
  rintro (i | x) h hh s hs hs'
  · obtain ⟨g, r, hg, hg'⟩ := Realized.add_pair hh (src i) (dst i) hs.le hs'.le
    exact ⟨g, hg, r, funext hg'⟩
  obtain ⟨g, r, hg, hg'⟩ := Realized.move hh x hs.le hs'.le
  exact ⟨g, hg, r, funext hg'⟩

end LGT.Ising.Boundary
