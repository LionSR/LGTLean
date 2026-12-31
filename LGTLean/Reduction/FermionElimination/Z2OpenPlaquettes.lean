/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Gauge.Lattices.OpenRectanglePlaquettes
import LGTLean.Reduction.FermionElimination.Z2OpenLattice
import LGTLean.Reduction.FermionElimination.Z2Sectors

/-!
# The dual Gauss law at the plaquettes of the open rectangle

The source imposes the dual Gauss law `Gauss3`, `∏_{ℓ ∈ 𝔭} Z_ℓ |Ψ⟩ = |Ψ⟩`, at the plaquettes
`𝔭` of its open lattice: the bulk plaquettes of four links, the boundary plaquettes of three and
the corner plaquettes of two (arXiv:1805.05347, Fig. 3a, lines 399–405). On the open rectangle
`LGT.openRectangle m n`, whose dangling links end at the outside vertex, these are the closed
paths `LGT.openRectanglePlaquette`, and they generate the closed paths
(`LGT.holonomy_eq_of_openRectanglePlaquette`). So the law at the plaquettes gives the law on every
closed path (`LGT.GaugeSystem.tmul_zString_mul_of_openRectanglePlaquette`), and the statements of
`LGTLean/Reduction/FermionElimination/Z2OpenLattice.lean`, which assume it on every closed path,
hold with the law imposed at the plaquettes only, as in the source: `W` maps onto the states
obeying the Gauss laws `Gauss2` at the vertices of the rectangle and `Gauss3` at its plaquettes
(`LGT.GaugeSystem.z2Average_mul_tmul_zeroLoop_mul_openRectangle`, lines 414–436).

The same holds in a sector of a configuration `c` of the auxiliary field: the law
`(∏_{ℓ ∈ 𝔭} Z_ℓ) Ψ = c(𝔭) Ψ` at the plaquettes gives `(∏_{ℓ ∈ p} Z_ℓ) Ψ = c(p) Ψ` on every closed
path. On the open rectangle every such sector is the sector of a configuration flat at the
plaquettes, hence of `|L = 0⟩` up to the operators `A_x`: unlike the torus (line 446) the open
lattice has a single sector.

## Main results

* `LGT.GaugeSystem.tmul_zString_mul_of_openRectanglePlaquette` — the dual Gauss law of a sector
  at the plaquettes gives it on every closed path.
* `LGT.GaugeSystem.tmul_zString_mul_of_openRectanglePlaquette_eq` — the same for `|L = 0⟩`.
* `LGT.GaugeSystem.z2Average_mul_tmul_zeroLoop_mul_openRectangle` — `W` maps onto the enlarged
  physical space defined by the Gauss laws at the vertices and the plaquettes.
* `LGT.GaugeSystem.tmul_zString_openRectanglePlaquette_mul_z2Average_mul_tmul` — the range of
  `W` obeys the dual Gauss law at the plaquettes.
-/

open scoped TensorProduct

noncomputable section

namespace LGT

open Z2Extension

namespace GaugeSystem

variable {G : Type*} [Group G] {N : Type*} [Fintype N] [DecidableEq N] {D : G →* Matrix N N ℂ}
  {m k : ℕ} {AL : OpenRectangleLink m k → Type*} {AM : Option (Fin (m + 1) × Fin (k + 1)) → Type*}
  [∀ e, Ring (AL e)] [∀ e, Algebra ℂ (AL e)] [∀ v, Ring (AM v)] [∀ v, Algebra ℂ (AM v)]
  {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] (GS : GaugeSystem (openRectangle m k) D AL AM 𝒜)
  {τ : ∀ v, AM v} (hJW : ∀ v, (GS.matter v).IsJWString (τ v)) {Q : Type*} [Ring Q]
  [Algebra ℂ Q] (q : OpenRectangleLink m k → Qubit →ₐ[ℂ] Q)
  (hq : Pairwise fun e e' ↦ ∀ a b, Commute (q e a) (q e' b))

include hq in
/-- **The dual Gauss law at the plaquettes gives it on every closed path** of the open rectangle,
in the sector of any configuration `c` of the auxiliary field: a state with
`(∏_{ℓ ∈ 𝔭} Z_ℓ) Ψ = c(𝔭) Ψ` at the bulk, boundary and corner plaquettes `𝔭` of
arXiv:1805.05347, Fig. 3a (lines 399–405), satisfies `(∏_{ℓ ∈ p} Z_ℓ) Ψ = c(p) Ψ` around every
closed path `p`, including those through the outside vertex. -/
theorem tmul_zString_mul_of_openRectanglePlaquette (c : OpenRectangleLink m k → ℤˣ)
    {Ψ : 𝒜 ⊗[ℂ] Q}
    (hΨ : ∀ i, (1 ⊗ₜ zString q (openRectanglePlaquette i).2) * Ψ =
      unitSign ((openRectanglePlaquette i).2.holonomy c) • Ψ)
    {x : Option (Fin (m + 1) × Fin (k + 1))} (p : (openRectangle m k).Path x x) :
    (1 ⊗ₜ zString q p) * Ψ = unitSign (p.holonomy c) • Ψ :=
  tmul_zString_mul_of_generates q hq openRectanglePlaquette c
    (fun _ hz _ r ↦ holonomy_eq_of_openRectanglePlaquette hz r) hΨ p

include hq in
/-- **The dual Gauss law `Gauss3` at the plaquettes gives it on every closed path** of the open
rectangle: a state with `(∏_{ℓ ∈ 𝔭} Z_ℓ) Ψ = Ψ` at the bulk, boundary and corner plaquettes of
arXiv:1805.05347, Fig. 3a (lines 399–405), satisfies `(∏_{ℓ ∈ p} Z_ℓ) Ψ = Ψ` around every closed
path. -/
theorem tmul_zString_mul_of_openRectanglePlaquette_eq {Ψ : 𝒜 ⊗[ℂ] Q}
    (hΨ : ∀ i, (1 ⊗ₜ zString q (openRectanglePlaquette i).2) * Ψ = Ψ)
    {x : Option (Fin (m + 1) × Fin (k + 1))} (p : (openRectangle m k).Path x x) :
    (1 ⊗ₜ zString q p) * Ψ = Ψ := by
  have h := tmul_zString_mul_of_openRectanglePlaquette q hq 1 (Ψ := Ψ)
    (fun i ↦ by rw [Lattice.Path.holonomy_one, hΨ]; simp [unitSign]) p
  rw [h, Lattice.Path.holonomy_one]
  simp [unitSign]

/-- **`W` maps onto the enlarged physical space of the source on the open rectangle**: every
`Ψ'` obeying the `ℤ₂` Gauss laws `Gauss2` at the vertices of the rectangle and the dual Gauss law
`Gauss3` at its bulk, boundary and corner plaquettes satisfies `Ψ' = W (1 ⊗ |L = 0⟩⟨L = 0|) Ψ'`.
This is the source's statement with its hypotheses, arXiv:1805.05347, lines 399–436 and
Fig. 3a. -/
theorem z2Average_mul_tmul_zeroLoop_mul_openRectangle {Ψ : 𝒜 ⊗[ℂ] Q}
    (hG : ∀ s ∈ fixingSet {none}, (GS.z2Gauge hJW q hq s : 𝒜 ⊗[ℂ] Q) * Ψ = Ψ)
    (hP : ∀ i, (1 ⊗ₜ zString q (openRectanglePlaquette i).2) * Ψ = Ψ) :
    GS.z2Average hJW q hq {none} * (1 ⊗ₜ zeroLoop q hq) * Ψ = Ψ :=
  GS.z2Average_mul_tmul_zeroLoop_mul_withOutside hJW q hq (squareRectangle_connected m k)
    (.inl ⟨.inl 0⟩) hG fun _ p ↦ tmul_zString_mul_of_openRectanglePlaquette_eq q hq hP p

/-- **The range of `W` obeys the dual Gauss law at the plaquettes** of the open rectangle:
`(∏_{ℓ ∈ 𝔭} Z_ℓ) W = W` at the bulk, boundary and corner plaquettes of arXiv:1805.05347,
Fig. 3a (`Gauss3`, lines 399–405). -/
theorem tmul_zString_openRectanglePlaquette_mul_z2Average_mul_tmul
    (i : OpenRectanglePlaquette m k) :
    (1 ⊗ₜ zString q (openRectanglePlaquette i).2) *
        (GS.z2Average hJW q hq {none} * (1 ⊗ₜ zeroLoop q hq)) =
      GS.z2Average hJW q hq {none} * (1 ⊗ₜ zeroLoop q hq) :=
  GS.tmul_zString_mul_z2Average_mul_tmul hJW q hq (pauliZ_mul_zeroLoop q hq) _ _

end GaugeSystem

end LGT
