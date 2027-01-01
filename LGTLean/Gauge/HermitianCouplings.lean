/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTruncation

/-!
# Hermitian couplings of a Kogut–Susskind Hamiltonian

The loops and the hopping terms of a Kogut–Susskind Hamiltonian with fermions form a symmetric
operator if every loop and every path of a hopping term is listed together with its reverse, with
the complex conjugate coupling (`LGT.GaugeSystem.KogutSusskind.IsHermitian`,
`LGT.GaugeSystem.IsUnitary.isAdjoint_sum_couplings`): this is the usual `+ h.c.`.
-/

open Finset ManyBody

noncomputable section

namespace LGT

namespace GaugeSystem

variable {G : Type*} [Group G] {n : Type*} [Fintype n] [DecidableEq n] {V E : Type*}
  {Λ : Lattice V E} {D : G →* Matrix n n ℂ} {AL : E → Type*} {AM : V → Type*} {𝒜 : Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  [Ring 𝒜] [Algebra ℂ 𝒜] {S : GaugeSystem Λ D AL AM 𝒜} {P H : Type*}

/-- **Hermitian couplings**: the loops are permuted by the reversal of the orientation, with the
complex conjugate couplings, and so are the paths of the hopping terms. -/
structure KogutSusskind.IsHermitian (K : S.KogutSusskind P H) : Prop where
  /-- The reversal of the loops. -/
  exists_plaquette : ∃ σ : Equiv.Perm P, ∀ p,
    K.plaquette (σ p) = ⟨(K.plaquette p).1, (K.plaquette p).2.reverse⟩ ∧
      K.plaquetteCoupling (σ p) = star (K.plaquetteCoupling p)
  /-- The reversal of the hopping terms. -/
  exists_hop : ∃ σ : Equiv.Perm H, ∀ h,
    K.hop (σ h) = ⟨(K.hop h).2.1, (K.hop h).1, (K.hop h).2.2.reverse⟩ ∧
      K.hopCoupling (σ h) = star (K.hopCoupling h)

variable {κ M : Type*} [AddCommGroup M] [Module ℂ M] [LinearOrder V] [Fintype V]
  [Fintype P] [Fintype H]
  {S : GaugeSystem Λ D AL AM (Module.End ℂ M)} {τ : ∀ v, AM v} {b : Module.Basis κ ℂ M}
  {K : S.KogutSusskind P H}

/-- **The loops and hopping terms with Hermitian couplings form a symmetric operator.** -/
theorem IsUnitary.isAdjoint_sum_couplings (h : S.IsUnitary τ b) (hK : K.IsHermitian) :
    IsAdjoint b (∑ i : P ⊕ H, K.fermionicTerm τ (.inr (.inr i)))
      (∑ i : P ⊕ H, K.fermionicTerm τ (.inr (.inr i))) := by
  obtain ⟨⟨σ, hσ⟩, ⟨ρ, hρ⟩⟩ := hK
  rw [Fintype.sum_sum_type]
  refine IsAdjoint.add ?_ ?_
  · have h1 : IsAdjoint b (∑ p, K.fermionicTerm τ (.inr (.inr (.inl p))))
        (∑ p, K.fermionicTerm τ (.inr (.inr (.inl (σ p))))) := IsAdjoint.sum _ fun p _ ↦ by
      have h2 := (h.isAdjoint_wilsonLoop (K.plaquette p).2).smul (K.plaquetteCoupling p)
      change IsAdjoint b (K.plaquetteCoupling p • S.wilsonLoop (K.plaquette p).2)
        (K.plaquetteCoupling (σ p) • S.wilsonLoop (K.plaquette (σ p)).2)
      rwa [(hσ p).2, (hσ p).1]
    rwa [Equiv.sum_comp σ fun p ↦ K.fermionicTerm τ (.inr (.inr (.inl p)))] at h1
  · have h1 : IsAdjoint b (∑ i, K.fermionicTerm τ (.inr (.inr (.inr i))))
        (∑ i, K.fermionicTerm τ (.inr (.inr (.inr (ρ i))))) := IsAdjoint.sum _ fun i _ ↦ by
      have h2 := (h.isAdjoint_fermionHopping (K.hop i).2.2).smul (K.hopCoupling i)
      change IsAdjoint b (K.hopCoupling i • S.fermionHopping τ (K.hop i).2.2)
        (K.hopCoupling (ρ i) • S.fermionHopping τ (K.hop (ρ i)).2.2)
      rwa [(hρ i).2, (hρ i).1]
    rwa [Equiv.sum_comp ρ fun i ↦ K.fermionicTerm τ (.inr (.inr (.inr i)))] at h1

end GaugeSystem

end LGT

end
