/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.FluxTube
import LGTLean.Models.FluxMatter.Defs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-!
# Example: the strong-coupling flux tube of compact QED

In the strong-coupling limit the Kogut–Susskind Hamiltonian reduces to its electric part
`H_E = g²/2 Σ_e E_e²`, diagonal in the flux basis. The review places opposite static charges at
two vertices and identifies the ground state of `H_E` in their Gauss-law sector with the flux
tube `W_p |Ω⟩`, a Wilson line along the straight path between them applied to the vacuum of no
flux, with energy `g²/2 · C₂ · R` for charges at distance `R`; `C₂ = 1` for `U(1)`.

On any lattice, for the `U(1)` theory with integer flux (`LGT.FluxMatter.system` with the integer
pairing), this file proves:

* `H_E` multiplies the product basis state of flux `l` by `g²/2 · Σ_e l_e²`;
* the Wilson line of a path applied to a state of no flux gives the state whose flux is the flow
  of the path; for a path that follows no link twice it is an eigenstate of `H_E` with
  eigenvalue `g²/2 · length`, and it is nonzero, a product basis state;
* if moreover a potential of slope at most one rises by the length of the path between its ends
  (a straight path of the square lattice, with the coordinate along it), every flux allowed by
  the Gauss law of the two charges has at least this energy: the flux tube is a ground state of
  `H_E` in the sector.

Source: Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 1086–1157 (the strong-coupling vacuum,
`L² U |0⟩ = U |0⟩` for compact QED, the flux tube `|R₀⟩` and `E₀ = g²/2 · C₂ · R`).

## Main results

* `LGT.StrongCouplingU1.electric_tensorBasis` — `H_E` is diagonal in the flux basis.
* `LGT.StrongCouplingU1.wilsonLine_vacuum` — the flux tube.
* `LGT.StrongCouplingU1.electric_fluxTube` — `H_E |R₀⟩ = g²/2 · R |R₀⟩`.
* `LGT.StrongCouplingU1.fluxTube_ne_zero`, `LGT.StrongCouplingU1.hasEigenvector_electric_fluxTube`
  — the flux tube is nonzero, hence an eigenvector of `H_E`.
* `LGT.StrongCouplingU1.fluxTube_minimal` — the flux tube minimizes the electric energy.
-/

noncomputable section

namespace LGT

namespace StrongCouplingU1

open AbelianFlux FluxMatter

variable {G : Type*} [Group G] (c : G →* ℂˣ) {V E : Type*} [DecidableEq V] [DecidableEq E]
  (Λ : Lattice V E) (s : V → ℤ)

/-- The gauge system of compact QED with integer flux and hard-core matter. -/
abbrev system :=
  FluxMatter.system (integerPairing c) (1 : ℤ) (integerPairing_one c) Λ s

/-- A product basis state: occupations `occ` and integer fluxes `l`. -/
abbrev basisState (occ : V → Bool) (l : E → ℤ) : StateSpace ℂ ℤ V E :=
  tensorBasis ℂ occ l

variable [Fintype E]

/-- The electric Hamiltonian `H_E = g²/2 Σ_e E_e²`. -/
def electric (g2 : ℂ) : Module.End ℂ (StateSpace ℂ ℤ V E) :=
  ∑ e, (system c Λ s).linkEmb e (fluxOperator fun l : ℤ ↦ g2 / 2 * (l : ℂ) ^ 2)

/-- **`H_E` is diagonal in the flux basis**, with eigenvalue `g²/2 Σ_e l_e²`. -/
theorem electric_tensorBasis (g2 : ℂ) (occ : V → Bool) (l : E → ℤ) :
    electric c Λ s g2 (basisState occ l) =
      (g2 / 2 * ((∑ e, l e ^ 2 : ℤ) : ℂ)) • basisState occ l := by
  simp only [electric, LinearMap.sum_apply, fluxOperator_tensorBasis, ← Finset.sum_smul]
  congr 1
  push_cast
  rw [Finset.mul_sum]

omit [Fintype E] in
/-- **The flux tube**: the Wilson line of a path from `x` to `y`, applied to a state of no flux,
gives the state whose flux is the flow of the path. Source: arXiv:1503.02312v2,
lines 1131–1137. -/
theorem wilsonLine_vacuum {x y : V} (p : Λ.Path x y) (occ : V → Bool) :
    (system c Λ s).wilsonLine p () () (basisState occ 0) = basisState occ p.flow := by
  rw [basisState, wilsonLine_tensorBasis]
  congr 1
  funext e
  simp

/-- **The energy of the flux tube**: for a path that follows no link twice,
`H_E W_p |Ω⟩ = g²/2 · length · W_p |Ω⟩`, the energy `g²/2 · C₂ · R` of the source with `C₂ = 1`.
Source: arXiv:1503.02312v2, lines 1144–1150. -/
theorem electric_fluxTube (g2 : ℂ) {x y : V} (p : Λ.Path x y) (hp : p.links.card = p.length)
    (occ : V → Bool) :
    electric c Λ s g2 ((system c Λ s).wilsonLine p () () (basisState occ 0)) =
      (g2 / 2 * p.length) • (system c Λ s).wilsonLine p () () (basisState occ 0) := by
  rw [wilsonLine_vacuum, electric_tensorBasis, p.sum_flow_sq_eq_length hp]
  push_cast
  rfl

omit [DecidableEq V] [DecidableEq E] [Fintype E] in
/-- A product basis state is nonzero. -/
theorem basisState_ne_zero [Finite V] [Finite E] (occ : V → Bool) (l : E → ℤ) :
    basisState occ l ≠ 0 := by
  rw [basisState, ← tensorBasisBasis_apply (occ, l)]
  exact (tensorBasisBasis ℂ _ _).ne_zero _

omit [Fintype E] in
/-- **The flux tube is nonzero**: it is the product basis state whose flux is the flow of the
path. Source: arXiv:1503.02312v2, lines 1131–1137. -/
theorem fluxTube_ne_zero [Finite V] [Finite E] {x y : V} (p : Λ.Path x y) (occ : V → Bool) :
    (system c Λ s).wilsonLine p () () (basisState occ 0) ≠ 0 := by
  rw [wilsonLine_vacuum]
  exact basisState_ne_zero occ _

/-- **The flux tube is an eigenvector of `H_E`**: for a path that follows no link twice,
`W_p |Ω⟩` is a nonzero eigenvector with eigenvalue `g²/2 · length`. Source:
arXiv:1503.02312v2, lines 1131–1150. -/
theorem hasEigenvector_electric_fluxTube [Finite V] (g2 : ℂ) {x y : V} (p : Λ.Path x y)
    (hp : p.links.card = p.length) (occ : V → Bool) :
    Module.End.HasEigenvector (electric c Λ s g2) (g2 / 2 * p.length)
      ((system c Λ s).wilsonLine p () () (basisState occ 0)) :=
  ⟨Module.End.mem_eigenspace_iff.mpr (electric_fluxTube c Λ s g2 p hp occ),
    fluxTube_ne_zero c Λ s p occ⟩

/-- **The flux tube minimizes the electric energy** in the sector of the two charges: if a
potential of slope at most one rises by the length of the path between its ends, every integer
flux of divergence `δ_x - δ_y`, that is every flux allowed by the Gauss law of a charge at `x`
and its opposite at `y`, has electric energy at least that of the flux tube. Source:
arXiv:1503.02312v2, lines 1131–1137. -/
theorem fluxTube_minimal [Finite V] {g2 : ℝ} (hg : 0 ≤ g2) {x y : V} (p : Λ.Path x y)
    (hp : p.links.card = p.length) (φ : V → ℤ) (hφ : ∀ e, |φ (Λ.src e) - φ (Λ.dst e)| ≤ 1)
    (hφp : φ y - φ x = p.length) (l : E → ℤ)
    (hdiv : ∀ v, (∑ e, if Λ.src e = v then l e else 0) - (∑ e, if Λ.dst e = v then l e else 0) =
      (if x = v then 1 else 0) - if y = v then 1 else 0) :
    g2 / 2 * p.length ≤ g2 / 2 * ((∑ e, l e ^ 2 : ℤ) : ℝ) := by
  have h := Lattice.Path.sum_flow_sq_le p hp φ hφ hφp l hdiv
  rw [p.sum_flow_sq_eq_length hp] at h
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity)

end StrongCouplingU1

end LGT

end
