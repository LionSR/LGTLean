/-
Copyright (c) 2026 LGTLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LGTLean contributors
-/
import LGTLean.Models.SU2Lattice.RepresentationBasis
import LGTLean.Realization.SU2Normalization

/-!
# Untruncated `SU(2)` lattice gauge theory with fermions

The Kogut–Susskind Hamiltonian of `SU(2)` on an arbitrary lattice, with two-colour fermions on
the vertices and on every link the untruncated representation basis over all spins `k/2`,
`k = 0, 1, 2, …` (finitely supported wave functions), its link variable given by the explicit
Clebsch–Gordan coupling, normalized so that the link is invertible
(`LGT.SU2Irreps.normCoupling`, `LGT.SU2Irreps.normCoupling_isInvertible`). The electric energy
on the block of spin `j` is `(g²/2) j (j + 1)`. The truncation to spins `j ≤ J_max` is the
restriction of the coupling to the blocks `k ≤ 2 J_max`.

The gauge group is any group `G` mapped into `SL(2, ℂ)` by `D`, in particular `SU(2)` itself.

**Scope restriction (normalization and basis):** the link variable is that of the sources up to a
nonzero factor on every pair of blocks and a change of basis on every block; see the module
docstring of `LGT.SU2Irreps.coupling` and `docs/paper-gaps/su2_monomial_coupling.tex`.

Sources: Kogut and Susskind; Zohar and Burrello, arXiv:1409.3085v2, Propositions 3 and 4, lines
458–493; Zohar, Cirac and Reznik, arXiv:1503.02312v2, lines 450–530 and 2199–2251.

## Main definitions

* `LGT.SU2Lattice.Untruncated.casimir` — the electric energy `(g²/2) j (j + 1)`, `j = k/2`.
* `LGT.SU2Lattice.Untruncated.hamiltonian` — the untruncated Hamiltonian.
* `LGT.SU2Lattice.Untruncated.truncatedHamiltonian` — its truncation at `j ≤ J_max`.

## Main results

* `LGT.SU2Lattice.Untruncated.commute_gauge_hamiltonian`,
  `LGT.SU2Lattice.Untruncated.commute_gauge_truncatedHamiltonian` — **gauge invariance**.
* `LGT.SU2Lattice.Untruncated.U_mul_Urev`, `LGT.SU2Lattice.Untruncated.Urev_mul_U` — the
  untruncated link is invertible.
-/

noncomputable section

namespace LGT

namespace SU2Lattice

namespace Untruncated

variable {G : Type*} [Group G] (D : G →* Matrix (Fin 2) (Fin 2) ℂ) (hD : ∀ g, (D g).det = 1)
  {V E : Type*} [DecidableEq V] [DecidableEq E] (Λ : Lattice V E)
  [LinearOrder V] [Fintype V] [Fintype E] {P : Type*} [Fintype P]

/-- The electric energy `(g²/2) j (j + 1)` on the block of spin `j = k/2`. -/
def casimir (g2 : ℂ) (k : ℕ) : ℂ :=
  g2 / 2 * ((k : ℂ) / 2 * ((k : ℂ) / 2 + 1))

/-- **The untruncated Kogut–Susskind Hamiltonian of `SU(2)` with fermions**, on the lattice `Λ`:
electric energy `casimir g2`, masses `m`, magnetic couplings `β` of the closed paths `plaq`, and
hopping amplitudes `t` along and `t'` against every link. -/
def hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℂ) (m : V → ℂ)
    (t t' : E → ℂ) :
    Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  RepBasis.hamiltonian D (SU2Irreps.normCoupling D hD) Λ plaq β (casimir g2) m t t'

/-- **Gauge invariance of the untruncated theory.** -/
theorem commute_gauge_hamiltonian (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℂ)
    (m : V → ℂ) (t t' : E → ℂ) (g : V → G) :
    Commute ((RepBasis.system D (SU2Irreps.normCoupling D hD) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
      (hamiltonian D hD Λ plaq β g2 m t t') :=
  RepBasis.commute_gauge_hamiltonian D _ Λ plaq β (casimir g2) m t t' g

omit [LinearOrder V] [Fintype V] [Fintype E] in
/-- **The untruncated link is invertible on every link of the lattice**: `U_e U'_e = 1`. -/
theorem U_mul_Urev (e : E) :
    (RepBasis.system D (SU2Irreps.normCoupling D hD) Λ).U e *
      (RepBasis.system D (SU2Irreps.normCoupling D hD) Λ).Urev e = 1 :=
  GaugeSystem.U_mul_Urev _ e (SU2Irreps.normCoupling_isInvertible hD)

omit [LinearOrder V] [Fintype V] [Fintype E] in
/-- **The untruncated link is invertible on every link of the lattice**: `U'_e U_e = 1`. -/
theorem Urev_mul_U (e : E) :
    (RepBasis.system D (SU2Irreps.normCoupling D hD) Λ).Urev e *
      (RepBasis.system D (SU2Irreps.normCoupling D hD) Λ).U e = 1 :=
  GaugeSystem.Urev_mul_U _ e (SU2Irreps.normCoupling_isInvertible hD)

/-- The coupling truncated to the spins `j ≤ J_max`, that is to the blocks `k ≤ N = 2 J_max`. -/
def truncatedCoupling (N : ℕ) :
    LGT.RepBasis.Coupling (d := fun k : ℕ ↦ Fin (k + 1)) (SU2Irreps.irrep D) D :=
  (SU2Irreps.normCoupling D hD).restrict (fun J K ↦ J ≤ N ∧ K ≤ N) fun _ _ ↦ 1

/-- **The Kogut–Susskind Hamiltonian truncated at `j ≤ N/2`.** -/
def truncatedHamiltonian (N : ℕ) (plaq : P → Σ x : V, Λ.Path x x) (β : P → ℂ) (g2 : ℂ)
    (m : V → ℂ) (t t' : E → ℂ) :
    Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E) :=
  RepBasis.hamiltonian D (truncatedCoupling D hD N) Λ plaq β (casimir g2) m t t'

/-- **Gauge invariance of the truncated theory**, for every cutoff. -/
theorem commute_gauge_truncatedHamiltonian (N : ℕ) (plaq : P → Σ x : V, Λ.Path x x)
    (β : P → ℂ) (g2 : ℂ) (m : V → ℂ) (t t' : E → ℂ) (g : V → G) :
    Commute ((RepBasis.system D (truncatedCoupling D hD N) Λ).gauge g :
        Module.End ℂ (RepBasis.StateSpace (fun k : ℕ ↦ Fin (k + 1)) V E))
      (truncatedHamiltonian D hD Λ N plaq β g2 m t t') :=
  RepBasis.commute_gauge_hamiltonian D _ Λ plaq β (casimir g2) m t t' g

end Untruncated

end SU2Lattice

end LGT

end
