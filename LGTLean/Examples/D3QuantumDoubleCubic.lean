/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Examples.D3QuantumDouble
import LGTLean.Models.PureGauge.QuantumDoubleHypercubic

/-!
# The magnetic ground space of the `D₃` gauge theory on the cubic torus

The implementation of arXiv:1804.02082 (lines 634–1095) is for the gauge group `D₃` on a cubic
lattice. In the pure gauge theory at vanishing electric coupling, the gauge-invariant ground space
on the periodic cubic lattice `(ℤ_L)^3` consists of the functions on the commuting triples of `D₃`
up to simultaneous conjugation (`LGT.QuantumDouble.finrank_quantumDoubleGroundSpace_hypercubic`).
There are `21` of them: the number of commuting quadruples is `126 = 21 · 6`. In two dimensions
the dimension is eight (`LGT.D3.finrank_quantumDoubleGroundSpace`).

Neither arXiv:1804.02082 nor arXiv:1409.3085 states this dimension; it is computed here.

**Scope restriction (torus):** see `docs/paper-gaps/qd_torus_scope.tex`.

## Main results

* `LGT.D3.card_commutingTriples` — `D₃` has `21` commuting triples up to conjugation.
* `LGT.D3.finrank_quantumDoubleGroundSpace_cubic` — the dimension on the cubic torus is `21`.
* `LGT.D3.finrank_physical_inf_eigenspace_magneticHamiltonian_cubic` — the same for the
  gauge-invariant ground space of the magnetic Hamiltonian `-β Σ_p (W_p + W_p†)` in the
  two-dimensional representation, `β > 0`, with energy `-12 β L³`.
-/

namespace LGT

namespace D3

open QuantumDouble

/-- A commuting quadruple as an element of a fourfold product. -/
def commutingQuadrupleEquiv (G : Type*) [Group G] :
    CommutingTuple (Fin 4) G ≃ {p : G × G × G × G //
      (p.1 * p.2.1 = p.2.1 * p.1 ∧ p.1 * p.2.2.1 = p.2.2.1 * p.1 ∧
        p.1 * p.2.2.2 = p.2.2.2 * p.1) ∧
      (p.2.1 * p.2.2.1 = p.2.2.1 * p.2.1 ∧ p.2.1 * p.2.2.2 = p.2.2.2 * p.2.1) ∧
        p.2.2.1 * p.2.2.2 = p.2.2.2 * p.2.2.1} where
  toFun a := ⟨(a.val 0, a.val 1, a.val 2, a.val 3),
    ⟨⟨a.property _ _, a.property _ _, a.property _ _⟩, ⟨a.property _ _, a.property _ _⟩,
    a.property _ _⟩⟩
  invFun p := ⟨![p.val.1, p.val.2.1, p.val.2.2.1, p.val.2.2.2], by
    obtain ⟨⟨a, b, c, e⟩, ⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆⟩ := p
    intro i j
    fin_cases i <;> fin_cases j
    exacts [rfl, h₁, h₂, h₃, h₁.symm, rfl, h₄, h₅, h₂.symm, h₄.symm, rfl, h₆, h₃.symm, h₅.symm,
      h₆.symm, rfl]⟩
  left_inv a := CommutingTuple.ext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

/-- `D₃` has `126` commuting quadruples. -/
theorem card_commutingQuadruples :
    Nat.card (CommutingTuple (Fin 4) (DihedralGroup 3)) = 126 := by
  rw [Nat.card_congr (commutingQuadrupleEquiv _), Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide +kernel

/-- **`D₃` has `21` commuting triples up to simultaneous conjugation.** -/
theorem card_commutingTriples :
    Nat.card (CommutingTupleClass (Fin 3) (DihedralGroup 3)) = 21 := by
  have h := card_commutingTupleClass_mul_card (DihedralGroup 3) 3
  rw [card_commutingQuadruples, DihedralGroup.nat_card] at h
  omega

variable (𝕜 : Type*) [CommRing 𝕜] [Nontrivial 𝕜] (L : ℕ) [NeZero L]

/-- **The magnetic ground space of the pure `D₃` theory on the `L × L × L` torus has dimension
`21`**, for every `L ≥ 1`. -/
theorem finrank_quantumDoubleGroundSpace_cubic :
    Module.finrank 𝕜 (GroupElement.quantumDoubleGroundSpace 𝕜 (DihedralGroup 3)
      (hypercubicTorus L 3) (hypercubicPlaquettes L 3)) = 21 := by
  rw [finrank_quantumDoubleGroundSpace_hypercubic, card_commutingTriples]

/-- **The gauge-invariant ground space of the magnetic Hamiltonian of `D₃` on the cubic torus**,
in the two-dimensional representation and for `β > 0`, has energy `-12 β L³` and dimension `21`.
Source of the Hamiltonian: arXiv:1804.02082, line 155, and arXiv:1409.3085v2, lines 586–605. -/
theorem finrank_physical_inf_eigenspace_magneticHamiltonian_cubic {β : ℝ} (hβ : 0 < β) :
    Module.finrank ℂ ↥((GroupElement.pureSystem (𝕜 := ℂ) rep (hypercubicTorus L 3)).physical ⊓
      Module.End.eigenspace (M := GroupElement.PureState ℂ (DihedralGroup 3) (Fin 3 → ZMod L)
        ((Fin 3 → ZMod L) × Fin 3))
        (GroupElement.magneticHamiltonian (hypercubicPlaquettes L 3) rep β)
        ((-(12 * β * L ^ 3) : ℝ) : ℂ)) = 21 := by
  have hcard : Fintype.card {μν : Fin 3 × Fin 3 // μν.1 < μν.2} = 3 := by decide
  have h := GroupElement.quantumDoubleGroundSpace_eq_physical_inf_eigenspace_of_re_trace
    (hypercubicPlaquettes L 3) β hβ re_trace_rep_le eq_one_of_re_trace_rep_eq
  have hE : -(2 * β * Fintype.card (Fin 2) *
      Fintype.card ((Fin 3 → ZMod L) × {μν : Fin 3 × Fin 3 // μν.1 < μν.2})) =
        -(12 * β * L ^ 3) := by
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_fun, ZMod.card, hcard]
    push_cast
    ring
  rw [hE] at h
  rw [← h, finrank_quantumDoubleGroundSpace_cubic]

end D3

end LGT
