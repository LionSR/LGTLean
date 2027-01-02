/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Bonds
import LGTLean.Examples.IsingBoundary.Stationary

/-!
# The transverse-field Ising Hamiltonian in the basis of spin products

Consider spins on a finite set `J`, edges `i` from `src i` to `dst i` with couplings `a_i` and
transverse fields `b_x`. In the basis of the spin products `∏_{u x = 1} Z_x`, indexed by the
indicator functions `u : J → ZMod 2` of subsets of `J`, the operator
`∑_i a_i Z_{src i} Z_{dst i} + ∑_x b_x X_x` acts on coefficients `h` by `(A h)(u) = ∑_i a_i h(u +
δ_{src i} + δ_{dst i}) + (∑_x b_x (−1)^{u x}) h(u)`; this is `momentAction src dst a b`.

For a finite set `J`, `IsMoment h` says that `h : (J → ZMod 2) → ℝ` is a limit of functions
`u ↦ ⟨∏_{u x = 1} σ_x⟩` given by the spins at `J` in finite zero-field ferromagnetic Ising models
whose vertex sets contain `J`. The index `u` is the indicator function of a subset of `J`, and
`pairCharge x y = δ_x + δ_y` is the pair `{x, y}`.

For nonnegative couplings and fields, `A` has an eigenvector `h` with `IsMoment h`. Indeed the
operators `1 + s Z_x Z_y` and `1 + s X_x`, `0 < s < 1`, map correlation functions of finite
ferromagnets to multiples of such functions, and the set of these functions has a compact closure.

## Main definitions

* `LGT.Ising.Boundary.shiftStep`, `LGT.Ising.Boundary.signStep`: the operators of `Z_x Z_y` and
  `X_x`.
* `LGT.Ising.Boundary.momentAction`: the operator `A`.

## Main results

* `LGT.Ising.Boundary.exists_moment_eigenvector`: an eigenvector that is a limit of correlation
  functions.
-/

open Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (pairCharge)

variable {J E : Type} [Fintype J] [DecidableEq J] [Fintype E]

local notation "𝕁" => J → ZMod 2

/-- Translation by a set `p`: `(shiftStep p f) u = f (u + p)`. For `p = {x, y}` this is `Z_x Z_y` in
the basis of spin products. -/
def shiftStep (p : 𝕁) : Module.End ℝ (𝕁 → ℝ) where
  toFun f u := f (u + p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Multiplication by the sign `(−1)^{u x}`. This is `X_x` in the basis of spin products. -/
def signStep (x : J) : Module.End ℝ (𝕁 → ℝ) where
  toFun f u := (if u x = 0 then 1 else -1) * f u
  map_add' f g := by funext u; exact mul_add _ _ _
  map_smul' s f := by funext u; exact mul_left_comm _ s _

/-- The sum of a function over all sets is invariant under translation. -/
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

/-- The operator `∑_i a_i Z_{src i} Z_{dst i} + ∑_x b_x X_x` in the basis of spin products. This is
minus the transverse-field Ising Hamiltonian without constant terms. The couplings may have any
sign. -/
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

/-- The operator is symmetric for the standard scalar product. -/
theorem momentAction_symm (f g : 𝕁 → ℝ) :
    f ⬝ᵥ momentAction src dst a b g = momentAction src dst a b f ⬝ᵥ g := by
  simp only [momentAction, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    dotProduct_add, add_dotProduct, sum_dotProduct, dotProduct_sum, smul_dotProduct,
      dotProduct_smul,
    sign_symm, shift_symm]

variable {a b}

/-- For couplings `a_i ≥ 0` and fields `b_x ≥ 0` the operator `momentAction src dst a b` has an
eigenvector that is a limit of correlation functions of finite ferromagnetic Ising models. -/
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
