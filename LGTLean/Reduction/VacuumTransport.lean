/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Reduction.PatternTransport
import LGTLean.Reduction.TwistedGroundState

/-!
# The ground state of a transformed Hamiltonian on a subspace

The statements of `LGTLean/Reduction/PatternTransport.lean` for one ground state on a subspace `K`:

* two Hamiltonians that agree on `K` up to a constant have the same ground state
  (`LGT.FluxTail.IsGappedGroundStateOn.congr_on`);
* a unitary equivalence that preserves `K` transports the ground state
  (`LGT.FluxTail.IsGappedGroundStateOn.of_isEquivalent`), also with a bounded operator that commutes
  with it (`LGT.IsEquivalent.add_commute`), for example a chemical potential.

The file mentions no gauge theory and belongs in QICLean.
-/

open ManyBody LGT.FluxTail
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace FluxTail

variable {X : Type*} {d d₂ : X → ℝ} {T V Q U : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
  {K : Submodule ℂ ℓ²(X, ℂ)} {Ω : ℓ²(X, ℂ)} {E E' Δ : ℝ}

/-- **Two Hamiltonians that agree on `K`** up to the constant `E'`. -/
theorem IsGappedGroundStateOn.congr_on (h : IsGappedGroundStateOn K d₂ V Ω E Δ)
    (hQ : ∀ ψ ∈ K, ∀ x, (d x : ℂ) * ψ x + T ψ x = d₂ x * ψ x + V ψ x + E' * ψ x) :
    IsGappedGroundStateOn K d T Ω (E + E') Δ where
  mem := h.mem
  norm_eq_one := h.norm_eq_one
  eigen x := by
    rw [hQ Ω h.mem x, h.eigen x]
    push_cast
    ring
  gap y hy hfin h0 := by
    have h1 := h.gap y hy hfin h0
    obtain ⟨η, hη⟩ := exists_diag_of_finite (d := d) hfin
    obtain ⟨η₂, hη₂⟩ := exists_diag_of_finite (d := d₂) hfin
    have h2 : η + T y = η₂ + V y + (E' : ℂ) • y := lp.ext (funext fun x ↦ by
      change η x + T y x = η₂ x + V y x + E' * y x
      rw [hη, hη₂, hQ y hy])
    have h3 := congrArg (fun z ↦ (⟪y, z⟫_ℂ).re) h2
    simp only [inner_add_right, Complex.add_re, inner_smul_right, Complex.re_ofReal_mul] at h3
    have h4 : (⟪y, y⟫_ℂ).re = ‖y‖ ^ 2 := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [h4] at h3
    rw [tsum_diag_eq_inner hη₂] at h1
    rw [tsum_diag_eq_inner hη, h3]
    linarith

/-- **The ground state of a transformed Hamiltonian**, see
`LGT.FluxTail.IsGappedGroundSpaceOn.of_isEquivalent`. -/
theorem IsGappedGroundStateOn.of_isEquivalent (h : IsGappedGroundStateOn K d Q Ω E Δ)
    (hU : IsEquivalent d U T Q) (hUK : ∀ ψ ∈ K, U ψ ∈ K)
    (hUK' : ∀ ψ ∈ K, star U ψ ∈ K) {B : ℕ → Set X} (hB : ∀ M, (B M).Finite) (hmono : Monotone B)
    (hex : ∀ x, ∃ M, x ∈ B M) (hBK : ∀ M, ∀ ψ ∈ K, cut (B M) ψ ∈ K) :
    IsGappedGroundStateOn K d T (star U Ω) E Δ := by
  have h1 := (h.isGappedGroundSpaceOn).of_isEquivalent hU hUK hUK' hB hmono hex hBK
  exact ⟨h1.mem (), h1.orthonormal.1 (), h1.eigen (), fun y hy hfin h0 ↦
    h1.gap y hy hfin fun _ ↦ h0⟩

end FluxTail

/-- **A bounded operator that commutes with the transformation** may be added. -/
theorem IsEquivalent.add_commute {X : Type*} {d : X → ℝ} {U A A' R : ℓ²(X, ℂ) →L[ℂ] ℓ²(X, ℂ)}
    (h : IsEquivalent d U A A') (hR : Commute U R) : IsEquivalent d U (A + R) (A' + R) where
  mem_unitary := h.mem_unitary
  isConjugate ψ φ hφ x := by
    have h1 := h.isConjugate ψ φ hφ x
    have h2 : U (R ψ) = R (U ψ) := DFunLike.congr_fun hR.eq ψ
    change U φ x + U (A ψ + R ψ) x = d x * U ψ x + (A' (U ψ) x + R (U ψ) x)
    change U φ x + U (A ψ) x = d x * U ψ x + A' (U ψ) x at h1
    rw [map_add, h2]
    change U φ x + (U (A ψ) x + R (U ψ) x) = _
    linear_combination h1
  exists_star := h.exists_star

end LGT

end
