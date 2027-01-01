/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The physical space of `ℤ_N` lattice gauge theory with staggered fermions, `N = 2^η`

The theory lives on the periodic hypercubic lattice with `L^d` sites, `L` even. A link carries an
element of `ℤ_N`, its electric flux; a site is empty or occupied, and carries the staggered charge
`n_v` on the even sublattice and `n_v - 1` on the odd one. The physical space is the common fixed
space of the Gauss operators, which multiply a wave function by
`exp (2πi (charge at v - divergence of the flux at v) / N)`.

Two conjectures of arXiv:2607.14861 are stated.

* Appendix `app:number_physical_states`: "we conjecture that `V = 2` is the only case where `D` is a
  power of `2` with `N > 2`", where `V` is the number of sites and `D` the dimension of the physical
  space.
* Conclusions: "It still remains to be formally shown that non-Clifford operations are actually
  required for `d ≥ 2` and `η > 2`, we conjecture that it is."
-/

open Matrix

namespace LGTComparator.PhysicalDimension

/-! ### The theory -/

/-- The sites of the periodic hypercubic lattice. -/
abbrev Site (L d : ℕ) : Type := Fin d → ZMod L

/-- The links: `(x, μ)` goes from `x` to `x + μ̂`. -/
abbrev Link (L d : ℕ) : Type := Site L d × Fin d

/-- The end of a link. -/
def Link.target {L d : ℕ} (e : Link L d) : Site L d := e.1 + Pi.single e.2 1

/-- The odd sublattice: the sites whose coordinates have an odd sum. For even `L` this does not
depend on the representatives in `{0, …, L - 1}`. -/
def IsOdd {L d : ℕ} (x : Site L d) : Prop := Odd (∑ i, (x i).val)

/-- The configurations: the occupation number of every site and the flux of every link. -/
abbrev Config (L d N : ℕ) : Type := (Site L d → Fin 2) × (Link L d → ZMod N)

section

variable {L d N : ℕ} [NeZero L]

open Classical in
/-- The staggered charge of a site: `n` on the even sublattice and `n - 1` on the odd one. -/
noncomputable def charge (n : Site L d → Fin 2) (v : Site L d) : ZMod N :=
  ((n v : ℕ) : ZMod N) - if IsOdd v then 1 else 0

open Classical in
/-- The divergence of the flux at a site: outgoing minus incoming flux. -/
noncomputable def divergence (l : Link L d → ZMod N) (v : Site L d) : ZMod N :=
  (∑ e, if e.1 = v then l e else 0) - ∑ e : Link L d, if e.target = v then l e else 0

/-- **The Gauss operator** of a site, a diagonal operator on wave functions.
Source: arXiv:2607.14861, equation `eq:Gauss_operators`. -/
noncomputable def gaussOperator [NeZero N] (v : Site L d) : Module.End ℂ (Config L d N → ℂ) :=
  LinearMap.mulLeft ℂ fun x : Config L d N ↦ ZMod.stdAddChar (charge x.1 v - divergence x.2 v)

variable (L d N) in
/-- **The physical space**: the states that every Gauss operator fixes. -/
noncomputable def physicalSpace [NeZero N] : Submodule ℂ (Config L d N → ℂ) :=
  ⨅ v, Module.End.eigenspace (gaussOperator v) 1

end

/-! ### Clifford operators and the binary encoding -/

/-- **The Pauli operator** `X^a Z^v` on qubits labelled by `ι`: `|y⟩ ↦ (-1)^{v · y} |y + a⟩`. -/
def pauli {ι : Type} [Fintype ι] (a v : ι → ZMod 2) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  Matrix.of fun x y ↦ if x = y + a then (-1) ^ (v ⬝ᵥ y).val else 0

/-- **The Clifford operators**: the unitaries that conjugate every Pauli operator to a Pauli
operator up to a phase. -/
def IsClifford {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ) : Prop :=
  U ∈ Matrix.unitaryGroup (ι → ZMod 2) ℂ ∧
    ∀ a v, ∃ (c : ℂ) (a' v' : ι → ZMod 2), U * pauli a v * star U = c • pauli a' v'

/-- The qubits: one for every site and `η` for every link. -/
abbrev Qubit (L d η : ℕ) : Type := Site L d ⊕ Link L d × Fin η

/-- **The binary encoding**: the qubit of a site is its occupation number and the qubits of a link
are the binary digits of its flux.
Source: arXiv:2607.14861, Section `subsec:binary-stabilizer-1d`. -/
def decode {L d η : ℕ} (x : Qubit L d η → ZMod 2) : Config L d (2 ^ η) :=
  (fun v ↦ x (.inl v), fun e ↦ ((∑ k, (x (.inr (e, k))).val * 2 ^ (k : ℕ) : ℕ) : ZMod (2 ^ η)))

/-- **The physical space on the qubits**: the states of the qubits that are physical states of the
gauge theory in the binary encoding. -/
noncomputable def physicalSpaceQubits (L d η : ℕ) [NeZero L] :
    Submodule ℂ ((Qubit L d η → ZMod 2) → ℂ) :=
  (physicalSpace L d (2 ^ η)).map (LinearMap.funLeft ℂ ℂ decode)

/-! ### The statements -/

/-- **The dimension of the physical space is not a power of two** for `N = 2^η ≥ 4` and more than
two sites, in any space dimension `d`. -/
theorem finrank_physicalSpace_ne_two_pow (L d η : ℕ) [NeZero L] (hL : 2 ∣ L) (hV : 2 < L ^ d)
    (hη : 2 ≤ η) (K : ℕ) : Module.finrank ℂ (physicalSpace L d (2 ^ η)) ≠ 2 ^ K := by
  sorry

/-- **Non-Clifford stabilizers are required** for `d ≥ 2` and `η > 2`: no set of Clifford operators
on the qubits has the physical space as its common fixed space. -/
theorem physicalSpaceQubits_ne_clifford_fixed (L d η : ℕ) [NeZero L] (hL : 2 ∣ L) (hd : 2 ≤ d)
    (hη : 2 < η) (S : Set (Matrix (Qubit L d η → ZMod 2) (Qubit L d η → ZMod 2) ℂ))
    (hS : ∀ U ∈ S, IsClifford U) :
    (physicalSpaceQubits L d η : Set ((Qubit L d η → ZMod 2) → ℂ)) ≠
      {ψ | ∀ U ∈ S, U *ᵥ ψ = ψ} := by
  sorry

end LGTComparator.PhysicalDimension
