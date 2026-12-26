/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.YangMills.FermionTerms
import LGTLean.Models.YangMills.MatterLattice
import LGTLean.Net.ThermalFamily

/-!
# The Gibbs state of a lattice gauge theory with one species of fermions

`LGT.YangMills.IsFermionGibbs` says that vectors `ψ_k` and weights `p_k` are the Gibbs state of the
Kogut–Susskind Hamiltonian on the gauge-invariant states, for one species of fermions at every
vertex and a diagonal energy `M_v` of the fermions. `LGT.YangMills.IsGaugeGibbs` is the case without
a mass.
-/

open ManyBody
open scoped lp InnerProductSpace

noncomputable section

namespace LGT

namespace YangMills

open MatterSites RepFunctions GaugeSystem

/-- **The Gibbs state on the gauge-invariant states** of the Hamiltonian
`H = a ∑_e E_e² + ∑_v M_v + ∑_p (β_p tr U_p + h.c.) + ∑_e (t_e ψ†_x U_e ψ_y + h.c.)` with one
species of fermions at the inverse temperature `b₀`: `ψ_k` is an orthonormal basis of the
gauge-invariant states of eigenvectors with the eigenvalues `λ_k`, and `p_k = e^{-b₀ λ_k} / z` with
`∑_k p_k = 1`. The energy `M_v` is a function of the occupied modes at `v`. -/
structure IsFermionGibbs {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {κ V E P η : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] [Fintype P] (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (Λ : Lattice V E)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) (a : ℝ) (r : V ↪ ℕ) (b₀ : ℝ)
    (M : V → Finset n → ℝ) (ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n)) (lam p : η → ℝ) (z : ℝ) :
    Prop where
  /-- The eigenvectors, the eigenvalues and the weights. -/
  thermal : IsThermalFamily (MatterLattice.latticeEnergy ev (fun _ ↦ a) M)
    (∑ i, fermionCoupling b (FermionFock.basis n) Λ (fun _ : V ↦ FermionFock.matter D)
      (fun _ ↦ FermionFock.parity) r plaq β t i) b₀ ψ lam p z
  /-- The vectors are gauge invariant. -/
  physical : ∀ k, ψ k ∈ physicalSubspace b (FermionFock.basis n) Λ
    (fun _ ↦ FermionFock.matter D) o ∅
  /-- The vectors span the gauge-invariant states. -/
  complete : ∀ x ∈ physicalSubspace b (FermionFock.basis n) Λ (fun _ ↦ FermionFock.matter D) o ∅,
    HasSum (fun k ↦ ‖⟪ψ k, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2)

/-- **The Gibbs state on the gauge-invariant states for massless fermions.** -/
abbrev IsGaugeGibbs {G : Type*} [Group G] {n : Type*} [Fintype n] [LinearOrder n]
    {D : G →* Matrix n n ℂ} {κ V E P η : Type*} [DecidableEq V] [DecidableEq E] [Fintype V]
    [Fintype E] [Fintype P] (b : Module.Basis κ ℂ (Space D)) (ev : κ → ℝ) (o : κ) (Λ : Lattice V E)
    (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (t : E → ℂ) (a : ℝ) (r : V ↪ ℕ) (b₀ : ℝ)
    (ψ : η → ConfigL2 (E ⊕ V) (κ × Finset n)) (lam p : η → ℝ) (z : ℝ) : Prop :=
  IsFermionGibbs b ev o Λ plaq β t a r b₀ (fun _ _ ↦ 0) ψ lam p z

end YangMills

end LGT

end
