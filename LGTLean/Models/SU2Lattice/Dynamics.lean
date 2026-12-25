/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.SpinTail
import LGTLean.Reduction.Propagator

/-!
# The dynamics of `SU(2)` lattice gauge theory with fermions, without a cutoff

The Hermitian Kogut–Susskind Hamiltonian `H` of `SU(2)` with fermions on an arbitrary finite lattice
with untruncated links (`LGT.SU2Lattice.Untruncated.hermitianHamiltonian`) is the unbounded diagonal
operator of the electric and mass energies in the representation basis, plus the bounded magnetic
and hopping terms. By `LGTLean/Reduction/Propagator.lean` the dynamics `U(s) = e^{-i s H}` exists
for all times on the whole Hilbert space `ℓ²` (`LGT.SU2Lattice.Untruncated.propagator`), and
`U(s) ψ` is the only solution of the Schrödinger equation for every initial state `ψ` with a
square-summable `H_E ψ`, `H_E` the electric energy
(`LGT.SU2Lattice.Untruncated.existsUnique_solution`). On the states of finite support, where the
library defines `H` with no analysis, the derivative of `U(s) y` is `-i U(s) H y`
(`LGT.SU2Lattice.Untruncated.hasDerivAt_propagator_toL2`). The combinations of eigenvectors in the
bound of the cutoff error, `LGT.SU2Lattice.Untruncated.norm_evolution_sub_cutoff_le`, evolve by
`U(s)` (`LGT.SU2Lattice.Untruncated.propagator_evolution`).

Source of the model: Zohar and Burrello, arXiv:1409.3085v2, lines 460–573. For the dynamics of
Kogut–Susskind Hamiltonians, on infinite lattices as well, see arXiv:1512.06319.

## Main definitions

* `LGT.SU2Lattice.Untruncated.propagator` — the unitary operator `U(s) = e^{-i s H}`.

## Main results

* `LGT.SU2Lattice.Untruncated.existsUnique_solution` — **existence and uniqueness of the dynamics**.
* `LGT.SU2Lattice.Untruncated.hasDerivAt_propagator_toL2` — the generator is the Hamiltonian of the
  library.
* `LGT.SU2Lattice.Untruncated.propagator_evolution` — the evolution of the eigenvectors.
-/

open scoped lp TensorProduct
open ManyBody Matrix

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

open SU2Irreps FluxTail UniformTrotter

variable {G : Type*} [Group G] {D : G →* Matrix (Fin 2) (Fin 2) ℂ} {hD : ∀ g, (D g).det = 1}
  {V E : Type*} [DecidableEq V] [DecidableEq E] {Λ : Lattice V E} [LinearOrder V] [Fintype V]
  [Fintype E] {P : Type*} [Fintype P] {plaq : P → Σ x : V, Λ.Path x x} {β : P → ℂ} {g2 : ℝ}
  {m : V → ℝ} {t : E → ℂ}

variable (D hD Λ plaq β t) in
/-- The bounded operator of the magnetic and hopping terms on `ℓ²` is self-adjoint. -/
theorem isSelfAdjoint_extend_interactionTerm :
    IsSelfAdjoint (extend (orthoBasis V E) (interactionTerm D hD Λ plaq β t)) :=
  isSelfAdjoint_extend (interactionBound_nonneg β t) (isBoundedBy_interactionTerm plaq β t)
    (isAdjoint_interactionTerm plaq β t)

/-- The action of the Hamiltonian on `ℓ²`: the diagonal energies plus a bounded operator. -/
theorem actL2_hermitianHamiltonian
    (ψ : ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ))
    (x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1))) :
    actL2 (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t) ψ x =
      diagEnergy g2 m x * ψ x +
        extend (orthoBasis V E) (interactionTerm D hD Λ plaq β t) ψ x :=
  actL2_eq_of_isAdjoint (interactionBound_nonneg β t) (isBoundedBy_interactionTerm plaq β t)
    (isAdjoint_interactionTerm plaq β t) hermitianHamiltonian_orthoBasis ψ x

variable (D hD Λ plaq β g2 m t) in
/-- **The dynamics of `SU(2)` lattice gauge theory with fermions**, `U(s) = e^{-i s H}` on `ℓ²`,
with no cutoff of the representations. It is a strongly continuous unitary group:
`LGT.propagator_add`, `LGT.continuous_propagator`. -/
abbrev propagator (s : ℝ) :
    ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ) ≃ₗᵢ[ℂ]
      ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ) :=
  LGT.propagator (diagEnergy g2 m) (isSelfAdjoint_extend_interactionTerm D hD Λ plaq β t) s

variable (D hD Λ plaq β t) in
/-- **Existence and uniqueness of the dynamics of `SU(2)` with fermions**, with no cutoff. For every
`ψ ∈ ℓ²` for which `(Σ_e j_e (j_e + 1)) ψ` is square-summable, `j_e` the spin of the representation
on `e`, there is exactly one `u : ℝ → ℓ²` with `u(0) = ψ` and `u'(s) = -i H u(s)` for all `s`; it is
`U(s) ψ`, by `LGT.eq_propagator`. -/
theorem existsUnique_solution (g2 : ℝ) (m : V → ℝ)
    {ψ : ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)}
    (hψ : Summable fun x : (V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)) ↦
      ((∑ e, ((x.2 e).1 : ℝ) / 2 * (((x.2 e).1 : ℝ) / 2 + 1)) * ‖ψ x‖) ^ 2) :
    ∃! u : ℝ → ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ),
      u 0 = ψ ∧
        ∃ h : ℝ → ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ),
          (∀ s, HasDerivAt u (-Complex.I • h s) s) ∧ ∀ s x, h s x =
            actL2 (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t) (u s) x := by
  obtain ⟨φ, hφ⟩ := IsMul.exists_iff.2 hψ
  obtain ⟨χ, hχ⟩ := hφ.exists_of_le (h := diagEnergy g2 m) (C := 2 * ∑ v, |m v|) (C' := |g2| / 2)
    fun x ↦ by
      rw [diagEnergy, ← Finset.mul_sum]
      refine (abs_add_le _ _).trans ((add_comm _ _).trans_le (add_le_add (abs_massTerm_le m _) ?_))
      rw [abs_mul, abs_div, abs_two]
  simpa only [actL2_hermitianHamiltonian] using
    LGT.existsUnique_solution (isSelfAdjoint_extend_interactionTerm D hD Λ plaq β t) hχ

/-- **The generator is the Hamiltonian of the library**: for a state `y` of finite support in the
representation basis, `d/ds U(s) y = -i U(s) H y`. -/
theorem hasDerivAt_propagator_toL2 (y : RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E)
    (s : ℝ) :
    HasDerivAt (fun s ↦ propagator D hD Λ plaq β g2 m t s (toL2 (orthoBasis V E) y))
      (-Complex.I • propagator D hD Λ plaq β g2 m t s
        (toL2 (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t y))) s := by
  refine hasDerivAt_propagator _ (fun x ↦ ?_) s
  rw [hermitianHamiltonian_eq_add, LinearMap.add_apply (diagOp _ _), map_add, lp.coeFn_add,
    Pi.add_apply, toL2_apply, repr_diagOp, extend_toL2 (isBoundedBy_interactionTerm plaq β t)]
  rfl

/-- **The evolution of a combination of eigenvectors** of the untruncated Hamiltonian is its
dynamics `U(s)`. -/
theorem propagator_evolution {ι : Type*} [Fintype ι]
    {ψ : ι → ℓ²((V → Unit ⊕ Fin 2 ⊕ Unit) × (E → Σ K : ℕ, Fin (K + 1) × Fin (K + 1)), ℂ)}
    {ε : ι → ℝ} (hε : ∀ i x, actL2 (orthoBasis V E) (hermitianHamiltonian D hD Λ plaq β g2 m t)
      (ψ i) x = ε i * ψ i x) (c : ι → ℂ) (s : ℝ) :
    propagator D hD Λ plaq β g2 m t s (evolution ψ ε c 0) = evolution ψ ε c s :=
  (eq_propagator _ (hasDerivAt_evolution ψ ε c) (fun s x ↦
    (linear_evolution (fun c x ↦ actL2_sum _ _ c ψ x) hε c s x).trans
      (actL2_hermitianHamiltonian _ x)) s).symm

end Untruncated

end SU2Lattice

end LGT
