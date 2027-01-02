/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.IsingBoundary.Amplitude
import LGTLean.Examples.IsingBoundary.SlabInfrared

/-!
# Attaching a wave function at a free face

A single temporal step applied to a wave function with nonnegative
spin amplitudes gives a positive combination of spin products.
Griffiths' inequality therefore bounds the free-face pair by the
same pair in the presence of that wave function at the far end.
-/

open LGT.GroupElement (sgn)
open Matrix Finset

noncomputable section

namespace LGT.Ising.Boundary

open GroupElement (sides signEquiv)

variable {J V : Type} [Fintype J] [DecidableEq J] [Fintype V] [DecidableEq V]
  {w : ℝ}

local notation "𝕁" => J → ZMod 2
local notation "𝕌" => J → Multiplicative (ZMod 2)

/-- The vertical bonds joining an observed spin configuration to a
configuration in the basis used by the quantum matrix. -/
def terminalKernel (w : ℝ) (σ : J → ℤˣ) (U : 𝕌) :=
  ∏ j, (1 + w * (((σ j : ℤ) : ℝ) * sgn (U j)))

/-- The factor left on the last slice by the wave function. -/
def tailWeight (w : ℝ) (f : 𝕌 → ℝ) (σ : J → ℤˣ) :=
  ∑ U, terminalKernel w σ U * f U

private theorem terminal_expansion (σ : J → ℤˣ) (U : 𝕌) :
    terminalKernel w σ U =
    ∑ u : 𝕁, (∏ j, if u j = 0 then 1 else w) * chi u σ * chi u (signEquiv ∘ U) := by
  let p (j : J) (z : ZMod 2) := (if z = 0 then 1 else w) *
    (if z = 0 then 1 else ((σ j : ℤ) : ℝ)) * (if z = 0 then 1 else sgn (U j))
  have hk (j) : ∑ z, p j z = 1 + w * (((σ j : ℤ) : ℝ) * sgn (U j)) := by
    have hu : (univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hu, sum_pair zero_ne_one]
    simp [p, mul_assoc]
  refine (sum_prod_eq hk).symm.trans ?_
  exact sum_congr rfl fun u _ ↦ by
    unfold p
    rw [prod_mul_distrib, prod_mul_distrib]
    rfl

omit [DecidableEq V] in
theorem positive_tail (hw : 0 ≤ w) {f : 𝕌 → ℝ} (hf : ∀ u, 0 ≤ amplitude f u) (e : J → V) :
    IsPositive (fun σ : V → ℤˣ ↦ tailWeight w f (σ ∘ e)) := by
  classical
  let c (u : 𝕁) := (∏ j, if u j = 0 then 1 else w) * amplitude f u
  have he (σ : V → ℤˣ) :
      tailWeight w f (σ ∘ e) = ∑ u : 𝕁, c u * chi (push univ e u) σ := by
    simp only [tailWeight, terminal_expansion, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun u _ ↦ ?_
    unfold c
    rw [chi_push, amplitude_apply, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ ↦ by ring
  simp only [he]
  refine IsPositive.sum _ (f := fun u σ ↦ c u * chi (push univ e u) σ) fun u _ ↦
    (GroupElement.isPositive_chi _).smul (mul_nonneg (prod_nonneg fun j _ ↦ ?_) (hf u))
  split
  exacts [zero_le_one, hw]

variable {L N : ℕ} [NeZero L] [NeZero N] {τ : ℝ}

local notation "𝕍" => Fin 2 → ZMod L
local notation "𝔹" => Box (sides L N)
local notation "𝕌ₗ" => (Fin 2 → ZMod L) → Multiplicative (ZMod 2)

theorem tail_monotone (hw : 0 ≤ w) (hw' : w < 1) (ht : 0 ≤ τ) (ht' : τ < 1)
    {f : 𝕌ₗ → ℝ} (hf : ∀ u, 0 ≤ amplitude f u) (p : 𝕍) (s : ZMod N) :
    faceResponse L N w τ 0 p *
      (∑ σ, tailWeight w f (σ ∘ (fun q ↦ pt L N q s)) *
        weight (bsrc _) (bdst _) (slabCoupling L N w τ) σ) ≤
      ∑ σ, spin {pt L N 0 0} σ * spin {pt L N p 0} σ *
        tailWeight w f (σ ∘ (fun q ↦ pt L N q s)) *
        weight (bsrc _) (bdst _) (slabCoupling L N w τ) σ := by
  have hc := sum_mul_sum_le (src := bsrc (sides L N)) (dst := bdst (sides L N))
    (fun e ↦ (slabCoupling_bounds hw hw' ht ht' e).1)
    (fun e ↦ (slabCoupling_bounds hw hw' ht ht' e).2.le)
    ((isPositive_spin {pt L N 0 0}).mul (isPositive_spin {pt L N p 0}))
    (positive_tail hw hf (fun q ↦ pt L N q s))
  rw [faceResponse, slabPair, mean_eq, div_mul_eq_mul_div,
    div_le_iff₀ (slab_pos hw hw' ht ht')]
  exact hc

end LGT.Ising.Boundary
