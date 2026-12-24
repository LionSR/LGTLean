/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.ChargedScalar.Bounds

/-!
# The domain of the Hamiltonian with a charged scalar field

The Hamiltonian of the abelian gauge theory with a charged scalar field `φ = a + b†` at every vertex
of a finite lattice,

`H = Σ_e f_e(E_e) + Σ_v W_v(n^a_v, n^b_v) + Σ_v r_v (a†_v b†_v + b_v a_v)
  + Σ_p (β_p W_p + h.c.) + Σ_e (t_e φ†_{src e} U_e φ_{dst e} + h.c.)`,

as an operator on the square-summable functions of the occupations and the fluxes, without a
truncation. Let the electric energies have their minimum at the flux `0`, and let
`W_v(m, n) ≥ W_v(0, 0) + μ (m + n)`. If

`2 Σ_e |t_e| + Σ_v |r_v| < μ`,

then `H` is self-adjoint on the domain of the electric and on-site energies
(`LGT.ChargedScalar.isSelfAdjoint_hilbertHamiltonian`), for any flux group and any magnetic
couplings. The condition contains the sum of the couplings of all links and vertices, and the
constants in it are not optimal. It is needed for this description of the domain only: the closure
of `H` on the finite combinations of the product states is self-adjoint for all energies and
couplings, and under the condition it is the operator of this file, see
`LGTLean/Models/ChargedScalar/SelfAdjoint.lean`. The ground state is in
`LGTLean/Models/ChargedScalar/GroundState.lean`.

**Mass terms.** A term `M φ†_v φ_v` at every vertex has `μ = r_v = M`, so the condition fails for
it, even without hopping, and this file does not determine the domain. Together with the kinetic
energy of the field, as in `eq:Hamil3` of arXiv:1909.12657v3 (`supple_bsm_jz.tex`, lines 69–74), one
has `|r_v| < μ`, and a Bogoliubov transformation of the two modes brings the Hamiltonian to a form
with `r_v = 0`, see `LGTLean/Models/ChargedScalar/Bogoliubov.lean`. In that form, `eq:Hamil4`
(lines 83–88), one has `μ = 2 (x ((m/q)² + 2 x))^{1/2}` and
`|t| = x^{3/2} / ((m/q)² + 2 x)^{1/2}`, and the condition for a chain with `L` links is
`L x < (m/q)² + 2 x`.

The theorems are not taken from a source; for the Hamiltonian see
`LGTLean/Models/ChargedScalar/Defs.lean`.

## Main definitions

* `LGT.ChargedScalar.hilbertHamiltonian` — the Hamiltonian on the Hilbert space.
-/

open scoped lp
open ManyBody

noncomputable section

namespace LGT

namespace ChargedScalar

open AbelianFlux PureFlux BoseMatter

variable {G : Type*} [Group G] {F : Type*} [AddCommGroup F]
  (χ : Multiplicative F →* G →* ℂˣ) (u : F) {c : G →* ℂˣ} (hc : χ (Multiplicative.ofAdd u) = c)
  {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] (Λ : Lattice V E)
  (s : V → ℤ) {P : Type*} [Fintype P] (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ)
  (f : E → F → ℝ) (W : V → ℕ → ℕ → ℝ) (r : V → ℝ) (t : E → ℂ)

/-- **The Hamiltonian on the Hilbert space** of the square-summable functions of occupations and
fluxes, without a truncation: the electric and on-site energies with their maximal domain, plus the
operator defined by the hopping, pair and magnetic terms on this domain. -/
def hilbertHamiltonian : ℓ²(Config Bool F V E, ℂ) →ₗ.[ℂ] ℓ²(Config Bool F V E, ℂ) :=
  addOn (diagonalOperator (diagEnergy f W))
    (relExtension (configBasis Bool F V E) (diagEnergy f W)
      (∑ a, flowTerms χ u hc Λ s plaq β r t a))

variable {f W} {μ : ℝ} (hf : ∀ e l, f e 0 ≤ f e l) (hμ : 0 < μ)
  (hW : ∀ v (m n : ℕ), W v 0 0 + μ * (m + n) ≤ W v m n)
  (hloop : ∀ e, Λ.src e ≠ Λ.dst e)
include hf hμ hW hloop

/-- **The Hamiltonian is self-adjoint** on the domain of the electric and on-site energies if
`2 Σ_e |t_e| + Σ_v |r_v|` is less than the growth rate `μ` of the on-site energies. The magnetic
couplings are arbitrary. -/
theorem isSelfAdjoint_hilbertHamiltonian (ht : 2 * ∑ e, ‖t e‖ + ∑ v, |r v| < μ) :
    IsSelfAdjoint (hilbertHamiltonian χ u hc Λ s plaq β f W r t) := by
  have h1 := isRelL2Bounded_flowTerms χ u hc Λ s plaq β r t hf hμ hW hloop
  have hα : 0 ≤ 5 * ∑ e, ‖t e‖ + ∑ v, |r v| + 2 * ∑ p, ‖β p‖ := by positivity
  have hβ : 0 ≤ (2 * ∑ e, ‖t e‖ + ∑ v, |r v|) / μ := by positivity
  exact isSelfAdjoint_addOn_of_sub (isSelfAdjoint_diagonalOperator _)
    (h1.relExtension_symm hα hβ (flowTerms_symm χ u hc Λ s plaq β r t hloop)) hβ
    ((div_lt_one hμ).mpr ht) (h1.norm_relExtension_le hα hβ)

/-- It extends the Hamiltonian on the finite combinations of the product states. -/
theorem toL2_mem_graph_hilbertHamiltonian (x : StateSpace Bool F V E) :
    (toL2 (configBasis Bool F V E) x,
        toL2 (configBasis Bool F V E) (hermitianHamiltonian χ u hc Λ s plaq β f W r t x)) ∈
      (hilbertHamiltonian χ u hc Λ s plaq β f W r t).graph := by
  rw [hermitianHamiltonian_eq]
  exact (isRelL2Bounded_flowTerms χ u hc Λ s plaq β r t hf hμ hW hloop).toL2_mem_graph
    (by positivity) (by positivity) x

end ChargedScalar

end LGT

end
